module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2501_18928.CayleyDensity
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.ProductTVD
public import Papers.arxiv_2501_18928.QFSSScheme

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# No-Go Theorems, Theorem 2 Repair, and Corollary 1 (`arXiv:2501.18928`, Section 4.1)

This module formalizes Section 4.1 of Alex B. Grilo and Ramis Movassagh,
*"Quantum function secret sharing"* (`arXiv:2501.18928`):

* `single_gate_statDist_lower_bound` (Section 4.1, `main.tex:515-648`): for any distinct gates
  `G₁ ≠ G₂` in `U(ι)`, `statDist (cayleyGateLaw G₁ (1 - δ)) (cayleyGateLaw G₂ (1 - δ)) ≥ c δ`
  for all sufficiently small `δ > 0`.
* `tvd_product_overlap_counterexample` and `theorem2_literal_omega_m_delta_false`: Case-1
  counterexamples disproving the product-overlap inequality `main.tex:657` and the literal
  `Ω(m Δ)` scaling claimed in Theorem 2 (`main.tex:652-660`).
* `theorem2_no_go_repaired` (**Theorem 2**, `thm:no-go`, sharp repair): `O(√m |δ|)` and
  `O(m |δ|)` upper bounds together with the unconditional `Ω(δ)` lower bound for any `B ≠ C`.
* `corollary1_not_qfss_of_inv_poly_delta` (**Corollary 1**, `main.tex:664-667`): non-negligible
  `Δ` (in particular `Δ = 1 / poly(λ)`) breaks 1-party statistical security of `cayleyQFSSScheme`.
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

/-! ### Single-Gate Lower Bound (Section 4.1, `main.tex:515-648`) -/

section SingleGateLowerBound

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Positivity of the first-order Haar trace-difference integral for any `G ≠ 1` in `U(ι)`. -/
private theorem integral_abs_trace_diff_pos {G : Matrix.unitaryGroup ι ℂ} (hG : G ≠ 1) :
    0 < ∫ x : Matrix.unitaryGroup ι ℂ,
      |((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re -
        (((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) +
          star ((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re|
      ∂(haarUnitary ι) := by
  let F : Matrix.unitaryGroup ι ℂ → ℝ := fun x ↦
    |((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re -
      (((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) +
        star ((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re|
  have hcont : Continuous F := by
    have h1 : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
        ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re) :=
      Complex.continuous_re.comp
        ((continuous_subtype_val.add continuous_subtype_val.star).matrix_trace)
    have h2 : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
        (((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) +
          star ((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re) :=
      h1.comp (continuous_const_mul G⁻¹)
    exact (h1.sub h2).abs
  have hF1_pos : 0 < F 1 := by
    have htr_id : ((1 : Matrix ι ι ℂ) + star (1 : Matrix ι ι ℂ) -
        ((G⁻¹ : Matrix.unitaryGroup ι ℂ).val + star (G⁻¹ : Matrix.unitaryGroup ι ℂ).val)).trace.re =
        ∑ i : ι, ∑ j : ι, ‖((1 : Matrix ι ι ℂ) - (G : Matrix ι ι ℂ)) i j‖ ^ 2 := by
      have hGinv : ((G⁻¹ : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) = star (G : Matrix ι ι ℂ) := rfl
      have hGstar : (G : Matrix ι ι ℂ) * star (G : Matrix ι ι ℂ) = 1 :=
        Matrix.mem_unitaryGroup_iff.mp G.2
      have hmat : (1 : Matrix ι ι ℂ) + star (1 : Matrix ι ι ℂ) -
          (star (G : Matrix ι ι ℂ) + star (star (G : Matrix ι ι ℂ))) =
          ((1 : Matrix ι ι ℂ) - (G : Matrix ι ι ℂ)) *
            star ((1 : Matrix ι ι ℂ) - (G : Matrix ι ι ℂ)) := by
        rw [star_sub, star_one, star_star, sub_mul, mul_sub, mul_sub, one_mul, mul_one, hGstar]
        ext i j; simp; ring
      rw [hGinv, hmat, Matrix.trace]
      simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hsub_ne : (1 : Matrix ι ι ℂ) - (G : Matrix ι ι ℂ) ≠ 0 := by
      intro h0
      apply hG
      apply Subtype.ext
      exact (sub_eq_zero.mp h0).symm
    have hex : ∃ i j : ι, ((1 : Matrix ι ι ℂ) - (G : Matrix ι ι ℂ)) i j ≠ 0 := by
      by_contra h
      push Not at h
      exact hsub_ne (Matrix.ext h)
    obtain ⟨i₀, j₀, hij⟩ := hex
    have hsum_pos : 0 < ∑ i : ι, ∑ j : ι, ‖((1 : Matrix ι ι ℂ) - (G : Matrix ι ι ℂ)) i j‖ ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
        ⟨i₀, Finset.mem_univ _, Finset.sum_pos' (fun j _ ↦ sq_nonneg _)
          ⟨j₀, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hij)⟩⟩
    have hF1 : F 1 =
        |((1 : Matrix ι ι ℂ) + star (1 : Matrix ι ι ℂ) -
          ((G⁻¹ : Matrix.unitaryGroup ι ℂ).val +
            star (G⁻¹ : Matrix.unitaryGroup ι ℂ).val)).trace.re| := by
      simp only [F, mul_one, OneMemClass.coe_one, Matrix.trace_sub, Complex.sub_re]
    rw [hF1, htr_id, abs_of_pos hsum_pos]
    exact hsum_pos
  let U : Set (Matrix.unitaryGroup ι ℂ) := {x | F 1 / 2 < F x}
  have hU_open : IsOpen U := isOpen_lt continuous_const hcont
  have hU_nonempty : U.Nonempty := ⟨1, by change F 1 / 2 < F 1; linarith⟩
  have hU_pos : 0 < (haarUnitary ι).real U := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Measure.IsOpenPosMeasure.open_pos U hU_open hU_nonempty)
      (measure_ne_top _ _)
  have hF_int : Integrable F (haarUnitary ι) :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hind_int : Integrable (U.indicator (fun _ ↦ F 1 / 2)) (haarUnitary ι) :=
    (integrable_const (F 1 / 2)).indicator hU_open.measurableSet
  have hle : ∫ x, U.indicator (fun _ ↦ F 1 / 2) x ∂(haarUnitary ι) ≤
      ∫ x, F x ∂(haarUnitary ι) := by
    refine integral_mono hind_int hF_int fun x ↦ ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]; exact le_of_lt hx
    · rw [Set.indicator_of_notMem hx]; exact abs_nonneg _
  rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul] at hle
  have hpos_prod : 0 < (haarUnitary ι).real U * (F 1 / 2) := by positivity
  linarith

/-- Exact `statDist` between two Cayley gate laws as a Haar integral of density differences. -/
theorem statDist_cayleyGateLaw_eq_integral (G₁ G₂ : Matrix.unitaryGroup ι ℂ)
    {θ : ℝ} (hθ : 0 < θ) :
    statDist (cayleyGateLaw G₁ θ) (cayleyGateLaw G₂ θ) =
      (∫ x : Matrix.unitaryGroup ι ℂ,
        |cayleyDensity θ x - cayleyDensity θ ((G₁⁻¹ * G₂)⁻¹ * x)| ∂(haarUnitary ι)) / 2 := by
  rw [cayleyGateLaw_eq_withDensity G₁ hθ, cayleyGateLaw_eq_withDensity G₂ hθ]
  let f : Matrix.unitaryGroup ι ℂ → ℝ := fun x ↦ cayleyDensity θ (G₁⁻¹ * x)
  let g : Matrix.unitaryGroup ι ℂ → ℝ := fun x ↦ cayleyDensity θ (G₂⁻¹ * x)
  have hf_cont : Continuous f := (continuous_cayleyDensity hθ).comp (continuous_const_mul G₁⁻¹)
  have hg_cont : Continuous g := (continuous_cayleyDensity hθ).comp (continuous_const_mul G₂⁻¹)
  have hg_pos : ∀ x, 0 < g x := fun x ↦ cayleyDensity_pos hθ _
  have hf_bdd : ∃ C, ∀ x, f x ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf_cont.continuousOn
    exact ⟨C, fun x ↦ le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ _))⟩
  have hg_bdd : ∃ C, ∀ x, g x ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hg_cont.continuousOn
    exact ⟨C, fun x ↦ le_trans (le_abs_self _)
      (by simpa [Real.norm_eq_abs] using hC x (Set.mem_univ _))⟩
  have hg_lb : ∃ c, 0 < c ∧ ∀ x, c ≤ g x := by
    by_cases hne : (Set.univ : Set (Matrix.unitaryGroup ι ℂ)).Nonempty
    · obtain ⟨x₀, _, hx₀⟩ := isCompact_univ.exists_isMinOn hne hg_cont.continuousOn
      exact ⟨g x₀, hg_pos x₀, fun x ↦ hx₀ (Set.mem_univ x)⟩
    · exact ⟨1, zero_lt_one, fun x ↦ absurd ⟨x, Set.mem_univ x⟩ hne⟩
  rw [statDist_withDensity_withDensity (haarUnitary ι) hf_cont.measurable hg_cont.measurable
    (fun _ ↦ cayleyDensity_nonneg hθ _) (fun _ ↦ cayleyDensity_nonneg hθ _)
    hg_pos hf_bdd hg_bdd hg_lb (integral_cayleyDensity G₂ hθ)]
  congr 1
  have hshift : ∫ x : Matrix.unitaryGroup ι ℂ,
        |cayleyDensity θ (G₁⁻¹ * (G₁ * x)) - cayleyDensity θ (G₂⁻¹ * (G₁ * x))| ∂(haarUnitary ι) =
      ∫ x : Matrix.unitaryGroup ι ℂ, |f x - g x| ∂(haarUnitary ι) := by
    have hmap : (haarUnitary ι).map (fun x : Matrix.unitaryGroup ι ℂ ↦ G₁ * x) = haarUnitary ι :=
      Measure.IsMulLeftInvariant.map_mul_left_eq_self G₁
    conv_rhs => rw [← hmap]
    have hfg_abs : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦ |f x - g x|) :=
      (hf_cont.sub hg_cont).abs
    exact (integral_map (continuous_const_mul G₁).measurable.aemeasurable
      hfg_abs.aestronglyMeasurable).symm
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1 : G₁⁻¹ * (G₁ * x) = x := by group
  have h2 : G₂⁻¹ * (G₁ * x) = (G₁⁻¹ * G₂)⁻¹ * x := by group
  rw [h1, h2]

/-- **Single-gate TVD lower bound (`arXiv:2501.18928`, Section 4.1, `main.tex:515-648`)**:
for any distinct gates `G₁ ≠ G₂` in `U(ι)`, there exist `c > 0` and `δ₀ ∈ (0, 1/2]` such that
`c * δ ≤ statDist (cayleyGateLaw G₁ (1 - δ)) (cayleyGateLaw G₂ (1 - δ))` for all `0 < δ ≤ δ₀`. -/
theorem single_gate_statDist_lower_bound {G₁ G₂ : Matrix.unitaryGroup ι ℂ} (hne : G₁ ≠ G₂) :
    ∃ c > 0, ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        c * δ ≤ statDist (cayleyGateLaw G₁ (1 - δ)) (cayleyGateLaw G₂ (1 - δ)) := by
  let G : Matrix.unitaryGroup ι ℂ := G₁⁻¹ * G₂
  have hG_ne : G ≠ 1 := by
    intro h1
    apply hne
    have hmul : G₁ * G = G₂ := by dsimp [G]; group
    rw [h1, mul_one] at hmul
    exact hmul
  have hNonempty : Nonempty ι := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    apply hne
    apply Subtype.ext
    ext i
    exact IsEmpty.elim hempty i
  let N : ℕ := Fintype.card ι
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := ι)
  let F : Matrix.unitaryGroup ι ℂ → ℝ := fun x ↦
    |((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re -
      (((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) +
        star ((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re|
  let IG : ℝ := ∫ x, F x ∂(haarUnitary ι)
  have hIG_pos : 0 < IG := integral_abs_trace_diff_pos hG_ne
  let K2 : ℝ := (4 : ℝ) ^ (N ^ 2) *
    (13 * (N ^ 4 : ℝ) * (3 : ℝ) ^ (N ^ 2) * (1 + (N ^ 2 : ℝ)) + 3 * (N ^ 4 : ℝ) + (N ^ 2 : ℝ))
  have hK2_nonneg : 0 ≤ K2 := by positivity
  let c : ℝ := ((N : ℝ) / 8) * IG
  let δ₀ : ℝ := min (1 / 2) (((N : ℝ) * IG) / (8 * (K2 + 1)))
  have hc_pos : 0 < c := by positivity
  have hδ₀_pos : 0 < δ₀ := lt_min (by norm_num) (by positivity)
  have hδ₀_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  refine ⟨c, hc_pos, δ₀, hδ₀_pos, hδ₀_half, fun δ hδ_pos hδ_le ↦ ?_⟩
  have hδ_abs : |δ| ≤ 1 / 2 := by rw [abs_of_pos hδ_pos]; exact hδ_le.trans hδ₀_half
  have hθ_pos : 0 < 1 - δ := by linarith [hδ_le.trans hδ₀_half]
  rw [statDist_cayleyGateLaw_eq_integral G₁ G₂ hθ_pos]
  have hpt : ∀ x : Matrix.unitaryGroup ι ℂ,
      ((N : ℝ) / 2) * δ * F x - 2 * K2 * δ ^ 2 ≤
        |cayleyDensity (1 - δ) x - cayleyDensity (1 - δ) (G⁻¹ * x)| := by
    intro x
    have h1 := cayleyDensity_first_order x hδ_abs
    have h2 := cayleyDensity_first_order (G⁻¹ * x) hδ_abs
    set A : ℝ := cayleyDensity (1 - δ) x
    set B : ℝ := cayleyDensity (1 - δ) (G⁻¹ * x)
    set L1 : ℝ := 1 + ((N : ℝ) / 2) * δ *
      (((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re)
    set L2 : ℝ := 1 + ((N : ℝ) / 2) * δ *
      ((((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) +
        star ((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re)
    have hLdiff : |L1 - L2| = ((N : ℝ) / 2) * δ * F x := by
      have hsub : L1 - L2 = ((N : ℝ) / 2) * δ *
          ((((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re) -
            ((((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ) +
              star ((G⁻¹ * x : Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).trace.re)) := by
        dsimp [L1, L2]; ring
      rw [hsub, abs_mul, abs_of_nonneg (by positivity)]
    have htri : |L1 - L2| ≤ |A - B| + |A - L1| + |B - L2| := by
      have hid : L1 - L2 = (A - B) - (A - L1) + (B - L2) := by ring
      calc |L1 - L2| = |(A - B) - (A - L1) + (B - L2)| := by rw [hid]
        _ ≤ |(A - B) - (A - L1)| + |B - L2| := abs_add_le _ _
        _ ≤ |A - B| + |A - L1| + |B - L2| := by gcongr; exact abs_sub _ _
    linarith
  have hF_cont : Continuous F := by
    have h1 : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
        ((x : Matrix ι ι ℂ) + star (x : Matrix ι ι ℂ)).trace.re) :=
      Complex.continuous_re.comp
        ((continuous_subtype_val.add continuous_subtype_val.star).matrix_trace)
    exact (h1.sub (h1.comp (continuous_const_mul G⁻¹))).abs
  have hF_int : Integrable F (haarUnitary ι) :=
    hF_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_cont : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
      |cayleyDensity (1 - δ) x - cayleyDensity (1 - δ) (G⁻¹ * x)|) :=
    ((continuous_cayleyDensity hθ_pos).sub
      ((continuous_cayleyDensity hθ_pos).comp (continuous_const_mul G⁻¹))).abs
  have hdiff_int : Integrable (fun x : Matrix.unitaryGroup ι ℂ ↦
      |cayleyDensity (1 - δ) x - cayleyDensity (1 - δ) (G⁻¹ * x)|) (haarUnitary ι) :=
    hdiff_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ x, (((N : ℝ) / 2) * δ * F x - 2 * K2 * δ ^ 2) ∂(haarUnitary ι) ≤
      ∫ x, |cayleyDensity (1 - δ) x - cayleyDensity (1 - δ) (G⁻¹ * x)| ∂(haarUnitary ι) :=
    integral_mono ((hF_int.const_mul _).sub (integrable_const _)) hdiff_int hpt
  rw [integral_sub (hF_int.const_mul _) (integrable_const _), integral_const_mul] at hint_le
  simp only [integral_const, probReal_univ, one_smul] at hint_le
  have hK2_δ : K2 * δ ≤ ((N : ℝ) * IG) / 8 := by
    have hle1 : δ ≤ ((N : ℝ) * IG) / (8 * (K2 + 1)) := hδ_le.trans (min_le_right _ _)
    have hKpos : 0 < 8 * (K2 + 1) := by positivity
    have h1 : K2 * δ ≤ (K2 + 1) * δ := by nlinarith
    have h2 : (K2 + 1) * δ ≤ (K2 + 1) * (((N : ℝ) * IG) / (8 * (K2 + 1))) :=
      mul_le_mul_of_nonneg_left hle1 (by positivity)
    have h3 : (K2 + 1) * (((N : ℝ) * IG) / (8 * (K2 + 1))) = ((N : ℝ) * IG) / 8 := by
      have : K2 + 1 ≠ 0 := by positivity
      field_simp
    linarith
  have hK2_δ2 : K2 * δ ^ 2 ≤ ((N : ℝ) * IG / 8) * δ := by
    have := mul_le_mul_of_nonneg_right hK2_δ hδ_pos.le
    linarith
  dsimp only [c, IG] at *
  linarith

/-- Uniform linear lower bound on `statDist (cayleyGateLaw 1 (1 - δ)) (cayleyGateLaw (-1) (1 - δ))`
across the ENTIRE interval `0 ≤ δ ≤ 1 / 2` for any nonempty `ι`. -/
theorem statDist_cayleyGateLaw_one_negOne_ge [Nonempty ι] :
    ∃ c > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 →
      c * δ ≤ statDist (cayleyGateLaw (1 : Matrix.unitaryGroup ι ℂ) (1 - δ))
        (cayleyGateLaw ⟨-(1 : Matrix ι ι ℂ), by
          rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
            Matrix.one_mul]⟩ (1 - δ)) := by
  let negOne : Matrix.unitaryGroup ι ℂ :=
    ⟨-(1 : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
        Matrix.one_mul]⟩
  have hne : (1 : Matrix.unitaryGroup ι ℂ) ≠ negOne := by
    intro h
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have h0 := congrArg (fun U : Matrix.unitaryGroup ι ℂ ↦ (U : Matrix ι ι ℂ) i₀ i₀) h
    simp only [OneMemClass.coe_one, Matrix.one_apply_eq, negOne, Matrix.neg_apply] at h0
    norm_num at h0
  obtain ⟨c₁, hc₁, δ₀, hδ₀, hδ₀_half, hsmall⟩ := single_gate_statDist_lower_bound hne
  let U : Set (Matrix.unitaryGroup ι ℂ) :=
    {x | ∑ i : ι, ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ ^ 2 < 1 / 4}
  have hU_open : IsOpen U := by
    have hsum_eq : (fun x : Matrix.unitaryGroup ι ℂ ↦
        ∑ i : ι, ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ ^ 2) =
      fun x : Matrix.unitaryGroup ι ℂ ↦
        (((x : Matrix ι ι ℂ) - 1) * star ((x : Matrix ι ι ℂ) - 1)).trace.re := by
      ext x
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Complex.re_sum, Matrix.mul_apply, Matrix.star_apply,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    have hcont : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
        ∑ i : ι, ∑ j : ι, ‖((x : Matrix ι ι ℂ) - 1) i j‖ ^ 2) := by
      rw [hsum_eq]
      exact Complex.continuous_re.comp
        (((continuous_subtype_val.sub continuous_const).mul
          (continuous_subtype_val.sub continuous_const).star).matrix_trace)
    exact isOpen_lt hcont continuous_const
  have hU_nonempty : U.Nonempty := ⟨1, by simp [U]⟩
  have hU_pos : 0 < (haarUnitary ι).real U := by
    rw [Measure.real]
    exact ENNReal.toReal_pos (Measure.IsOpenPosMeasure.open_pos U hU_open hU_nonempty)
      (measure_ne_top _ _)
  let gap : ℝ := 1 - (1 / (1 + δ₀ / 2)) ^ (Fintype.card ι ^ 2)
  have hgap_pos : 0 < gap := by
    dsimp [gap]
    have hlt1 : 1 / (1 + δ₀ / 2) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have hN2_pos : 0 < Fintype.card ι ^ 2 := pow_pos Fintype.card_pos 2
    have hpow_lt : (1 / (1 + δ₀ / 2)) ^ (Fintype.card ι ^ 2) < 1 :=
      pow_lt_one₀ (by positivity) hlt1 hN2_pos.ne'
    linarith
  let c₂ : ℝ := gap * (haarUnitary ι).real U
  refine ⟨min c₁ c₂, lt_min hc₁ (by positivity), fun δ hδ0 hδ_half ↦ ?_⟩
  by_cases hδz : δ = 0
  · subst hδz; simp [statDist_nonneg]
  · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hδz)
    by_cases hle : δ ≤ δ₀
    · exact (mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hδ0).trans (hsmall δ hδ_pos hle)
    · push Not at hle
      have hθ_pos : 0 < 1 - δ := by linarith
      rw [statDist_cayleyGateLaw_eq_integral 1 negOne hθ_pos]
      have hneg_mul : ∀ x : Matrix.unitaryGroup ι ℂ,
          (((1 : Matrix.unitaryGroup ι ℂ)⁻¹ * negOne)⁻¹ * x) =
            ⟨-(x : Matrix ι ι ℂ), by
              rw [Matrix.mem_unitaryGroup_iff, star_neg, neg_mul, mul_neg, neg_neg]
              exact Matrix.mem_unitaryGroup_iff.mp x.2⟩ := by
        intro x
        apply Subtype.ext
        rw [inv_one, one_mul, Submonoid.coe_mul]
        change star negOne.val * x.val = -x.val
        simp [negOne, star_neg, star_one]
      have hdiff_cont : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦
          |cayleyDensity (1 - δ) x - cayleyDensity (1 -
            δ) (((1 : Matrix.unitaryGroup ι ℂ)⁻¹ * negOne)⁻¹ * x)|) :=
        ((continuous_cayleyDensity hθ_pos).sub
          ((continuous_cayleyDensity hθ_pos).comp (continuous_const_mul _))).abs
      have hdiff_int : Integrable (fun x : Matrix.unitaryGroup ι ℂ ↦
          |cayleyDensity (1 - δ) x - cayleyDensity (1 -
            δ) (((1 : Matrix.unitaryGroup ι ℂ)⁻¹ * negOne)⁻¹ * x)|)
          (haarUnitary ι) :=
        hdiff_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hind_int : Integrable (U.indicator (fun _ ↦ gap)) (haarUnitary ι) :=
        (integrable_const gap).indicator hU_open.measurableSet
      have hint_ge : ∫ x, U.indicator (fun _ ↦ gap) x ∂(haarUnitary ι) ≤
          ∫ x, |cayleyDensity (1 - δ) x -
            cayleyDensity (1 - δ) (((1 : Matrix.unitaryGroup ι ℂ)⁻¹ * negOne)⁻¹ * x)|
            ∂(haarUnitary ι) := by
        refine integral_mono hind_int hdiff_int fun x ↦ ?_
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx, hneg_mul x]
          exact (cayleyDensity_sub_neg_ge_of_frob_lt x hx hδ₀ hle.le hδ_half).trans (le_abs_self _)
        · rw [Set.indicator_of_notMem hx]; exact abs_nonneg _
      rw [integral_indicator_const _ hU_open.measurableSet, smul_eq_mul] at hint_ge
      calc min c₁ c₂ * δ ≤ c₂ * (1 / 2) :=
            mul_le_mul (min_le_right c₁ c₂) hδ_half hδ0 (by positivity)
        _ = ((haarUnitary ι).real U * gap) / 2 := by dsimp [c₂]; ring
        _ ≤ _ := div_le_div_of_nonneg_right hint_ge (by norm_num)

end SingleGateLowerBound

/-! ### Case-1 Counterexamples to Literal Theorem 2 and Sharp Repair (`main.tex:652-660`) -/

section Theorem2

/-- Exact `statDist` formula on finite discrete probability spaces. -/
private theorem statDist_fintype_eq {α : Type*} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    statDist μ ν = (∑ a : α, |μ.real {a} - ν.real {a}|) / 2 := by
  classical
  have hge : (∑ a : α, |μ.real {a} - ν.real {a}|) / 2 ≤ statDist μ ν := by
    let S : Finset α := Finset.univ.filter fun a ↦ ν.real {a} ≤ μ.real {a}
    have hS_meas : MeasurableSet (S : Set α) := S.measurableSet
    have hdiff_S : μ.real (S : Set α) - ν.real (S : Set α) =
        ∑ a ∈ S, (μ.real {a} - ν.real {a}) := by
      have hμS : μ.real (S : Set α) = ∑ a ∈ S, μ.real {a} := by
        rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _)]
        congr 1; ext x; simp
      have hνS : ν.real (S : Set α) = ∑ a ∈ S, ν.real {a} := by
        rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _)]
        congr 1; ext x; simp
      rw [hμS, hνS, Finset.sum_sub_distrib]
    have hsum_zero : ∑ a : α, (μ.real {a} - ν.real {a}) = 0 := by
      rw [Finset.sum_sub_distrib]
      have h1 : ∀ (ξ : Measure α) [IsProbabilityMeasure ξ], ∑ a : α, ξ.real {a} = 1 := by
        intro ξ _
        rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _)]
        have : (⋃ a ∈ (Finset.univ : Finset α), ({a} : Set α)) = Set.univ := by ext; simp
        rw [this, probReal_univ]
      rw [h1 μ, h1 ν, sub_self]
    have hsum_abs : ∑ a : α, |μ.real {a} - ν.real {a}| =
        2 * (μ.real (S : Set α) - ν.real (S : Set α)) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a ↦ ν.real {a} ≤ μ.real {a})]
      have hpos : ∑ a ∈ S, |μ.real {a} - ν.real {a}| = ∑ a ∈ S, (μ.real {a} - ν.real {a}) :=
        Finset.sum_congr rfl fun a ha ↦ abs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp ha).2)
      have hneg : ∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
            |μ.real {a} - ν.real {a}| =
          -∑ a ∈ Finset.univ.filter (fun a ↦ ¬ ν.real {a} ≤ μ.real {a}),
            (μ.real {a} - ν.real {a}) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        have hlt : μ.real {a} < ν.real {a} := lt_of_not_ge (Finset.mem_filter.mp ha).2
        exact abs_of_neg (sub_neg.mpr hlt)
      have hsplit0 := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun a ↦ ν.real {a} ≤ μ.real {a}) (fun a ↦ μ.real {a} - ν.real {a})
      rw [hsum_zero] at hsplit0
      rw [hpos, hneg, hdiff_S]
      linarith
    have hle_sd := abs_measureReal_sub_le_statDist μ ν hS_meas
    have hnonneg : 0 ≤ μ.real (S : Set α) - ν.real (S : Set α) := by
      rw [hdiff_S]
      exact Finset.sum_nonneg fun a ha ↦ sub_nonneg.mpr (Finset.mem_filter.mp ha).2
    rw [abs_of_nonneg hnonneg] at hle_sd
    linarith
  have hle : statDist μ ν ≤ (∑ a : α, |μ.real {a} - ν.real {a}|) / 2 := by
    rw [statDist_eq_tvDist_div_two]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
    refine ciSup_le fun P ↦ ?_
    have hpart : ∀ p ∈ P.parts,
        |μ.real (p : Set α) - ν.real (p : Set α)| ≤
          ∑ a ∈ Finset.univ.filter (fun a : α ↦ a ∈ (p : Set α)), |μ.real {a} - ν.real {a}| := by
      intro p _
      have hfin : ∀ (ξ : Measure α) [IsFiniteMeasure ξ],
          ξ.real (p : Set α) =
            ∑ a ∈ Finset.univ.filter (fun a : α ↦ a ∈ (p : Set α)), ξ.real {a} := fun ξ _ ↦ by
        rw [← measureReal_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
          (fun _ _ ↦ measurableSet_singleton _)]
        congr 1; ext x; simp
      rw [hfin μ, hfin ν, ← Finset.sum_sub_distrib]
      exact Finset.abs_sum_le_sum_abs _ _
    calc ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)|
        ≤ ∑ p ∈ P.parts, ∑ a ∈ Finset.univ.filter (fun a : α ↦ a ∈ (p : Set α)),
            |μ.real {a} - ν.real {a}| := Finset.sum_le_sum hpart
      _ = ∑ a : α, ∑ p ∈ P.parts, if a ∈ (p : Set α) then |μ.real {a} - ν.real {a}| else 0 := by
          simp_rw [Finset.sum_filter]
          exact Finset.sum_comm
      _ = ∑ a : α, |μ.real {a} - ν.real {a}| := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          have hcov : a ∈ (Set.univ : Set α) := Set.mem_univ a
          have hsup_val : ∀ s : Finset (Subtype (MeasurableSet (α := α))),
              ((s.sup id : Subtype (MeasurableSet (α := α))) : Set α) = ⋃ p ∈ s, p.1 := by
            intro s
            induction s using Finset.cons_induction with
            | empty => simp
            | cons b s hb ih =>
              rw [Finset.sup_cons, id_eq]
              change b.1 ∪ ((s.sup id : Subtype (MeasurableSet (α := α))) : Set α) = _
              rw [ih]; ext y; simp
          have hsup : (⋃ p ∈ P.parts, p.1) = Set.univ := by
            rw [← hsup_val P.parts]; exact congrArg Subtype.val P.sup_parts
          rw [← hsup, Set.mem_iUnion₂] at hcov
          obtain ⟨p₀, hp₀, hap₀⟩ := hcov
          rw [Finset.sum_eq_single p₀]
          · simp [hap₀]
          · intro p hp hne
            have hdisj : Disjoint p.1 p₀.1 := Set.disjoint_iff_inter_eq_empty.mpr
              (congrArg Subtype.val (P.disjoint hp hp₀ hne).eq_bot)
            have hnot : a ∉ p.1 := fun hap ↦ Set.disjoint_left.mp hdisj hap hap₀
            simp [hnot]
          · intro hnot; exact absurd hp₀ hnot
  linarith

/-- **Case-1 counterexample to the product-overlap inequality (`main.tex:657`)**:
for `P = Bernoulli(1/2)` and `Q = Bernoulli(3/4)`, `statDist P Q = 1 / 4`, so
`(1 - statDist P Q)² = 9 / 16`, whereas `1 - statDist (P ⊗ P) (Q ⊗ Q) = 11 / 16 > 9 / 16`,
refuting `1 - TVD(P^{⊗ m}, Q^{⊗ m}) ≤ (1 - TVD(P, Q))^m`. -/
theorem tvd_product_overlap_counterexample :
    let P : Measure Bool := (bernoulliPMF (1 / 2) (by norm_num) (by norm_num)).toMeasure
    let Q : Measure Bool := (bernoulliPMF (3 / 4) (by norm_num) (by norm_num)).toMeasure
    statDist P Q = 1 / 4 ∧
    statDist (P.prod P) (Q.prod Q) = 5 / 16 ∧
    (1 - statDist P Q) ^ 2 < 1 - statDist (P.prod P) (Q.prod Q) := by
  intro P Q
  have hP_t : P.real {true} = 1 / 2 := by
    simp [P, Measure.real, bernoulliPMF_true]
  have hP_f : P.real {false} = 1 / 2 := by
    simp [P, Measure.real, bernoulliPMF_false]; norm_num
  have hQ_t : Q.real {true} = 3 / 4 := by
    simp [Q, Measure.real, bernoulliPMF_true]; norm_num
  have hQ_f : Q.real {false} = 1 / 4 := by
    simp [Q, Measure.real, bernoulliPMF_false]; norm_num
  have h1 : statDist P Q = 1 / 4 := by
    rw [statDist_fintype_eq P Q, Fintype.sum_bool, hP_t, hP_f, hQ_t, hQ_f]
    norm_num
  have hprod_sing : ∀ (μ : Measure Bool) [IsProbabilityMeasure μ] (a b : Bool),
      (μ.prod μ).real {(a, b)} = μ.real {a} * μ.real {b} := fun μ _ a b ↦ by
    have hset : ({(a, b)} : Set (Bool × Bool)) = {a} ×ˢ {b} := by ext ⟨x, y⟩; simp
    rw [Measure.real, hset, Measure.prod_prod, ENNReal.toReal_mul]
    rfl
  have h2 : statDist (P.prod P) (Q.prod Q) = 5 / 16 := by
    rw [statDist_fintype_eq (P.prod P) (Q.prod Q), Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hprod_sing, hP_t, hP_f, hQ_t, hQ_f]
    norm_num
  exact ⟨h1, h2, by rw [h1, h2]; norm_num⟩

/-- **Case-1 counterexample to the literal `Ω(m Δ)` claim of Theorem 2 (`main.tex:652-660`)**:
for any constant `c > 0`, there exist `m ≥ 1`, a 1-qubit architecture `A` of `m` gates, and two
circuits `B, C : ArchCircuit A` differing on every gate (`∀ k, B k ≠ C k`) such that at
`Δ = 1 / (2 * m)`, `statDist (C.cayleyLaw (1 - Δ)) (B.cayleyLaw (1 - Δ)) < c * (m * Δ)`
(since the left-hand side is `O(1 / √m) → 0` by `statDist_cayleyLaw_haar_le_sqrt_exp` while
`c * (m * Δ) = c / 2` is constant). -/
theorem theorem2_literal_omega_m_delta_false {c : ℝ} (hc : 0 < c) :
    ∃ (m : ℕ) (A : CircuitArchitecture m m) (B C : ArchCircuit A),
      0 < m ∧
      (∀ k : Fin m, B k ≠ C k) ∧
      statDist (C.cayleyLaw (1 - 1 / (2 * (m : ℝ)))) (B.cayleyLaw (1 - 1 / (2 * (m : ℝ)))) <
        c * ((m : ℝ) * (1 / (2 * (m : ℝ)))) := by
  let K : ℝ := 4 * (12 : ℝ) ^ (4 ^ 1) * (4 ^ 1 : ℝ)
  have hK_pos : 0 < K := by positivity
  -- Choose `m` large enough that `K² / (4 m) ≤ min 1 (c² / 16)`.
  let u : ℝ := min 1 (c ^ 2 / 16)
  have hu_pos : 0 < u := lt_min zero_lt_one (by positivity)
  let m : ℕ := Nat.ceil (K ^ 2 / (4 * u)) + 1
  have hm_pos : 0 < m := Nat.succ_pos _
  have hm_ge : K ^ 2 / (4 * u) < (m : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (K ^ 2 / (4 * u))]
  let A : CircuitArchitecture m m := fun k ↦
    { arity := 1
      wires := ⟨fun _ ↦ k, fun a b _ ↦ Subsingleton.elim a b⟩ }
  let negOne : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
    ⟨-(1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
        Matrix.one_mul]⟩
  let B : ArchCircuit A := fun _ ↦ 1
  let C : ArchCircuit A := fun _ ↦ negOne
  have hBC : ∀ k : Fin m, B k ≠ C k := fun k h ↦ by
    have h0 := congrArg (fun U : Matrix.unitaryGroup (Fin 1 → Bool) ℂ ↦
      U.val (fun _ ↦ false) (fun _ ↦ false)) h
    simp only [B, C, negOne, OneMemClass.coe_one, Matrix.neg_apply, Matrix.one_apply_eq] at h0
    norm_num at h0
  refine ⟨m, A, B, C, hm_pos, hBC, ?_⟩
  let δ : ℝ := 1 / (2 * (m : ℝ))
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : |δ| ≤ 1 / 2 := by
    rw [abs_of_pos hδ_pos]
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have harity : ∀ k : Fin m, (A k).arity ≤ 1 := fun _ ↦ le_rfl
  have hC := statDist_cayleyLaw_haar_le_sqrt_exp harity C hδ_le
  have hB := statDist_cayleyLaw_haar_le_sqrt_exp harity B hδ_le
  have htri := statDist_triangle (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A)
    (B.cayleyLaw (1 - δ))
  rw [statDist_comm (ArchCircuit.haarMeasure A)] at htri
  have hexp_arg : (m : ℝ) * (K * |δ|) ^ 2 < u := by
    rw [abs_of_pos hδ_pos]
    have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have heq : (m : ℝ) * (K * (1 / (2 * (m : ℝ)))) ^ 2 = K ^ 2 / (4 * (m : ℝ)) := by
      field_simp; ring
    rw [heq]
    rw [div_lt_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * u)).mp hm_ge
    linarith
  have hu_le1 : u ≤ 1 := min_le_left _ _
  have hu_le_c : u ≤ c ^ 2 / 16 := min_le_right _ _
  -- For `0 ≤ x ≤ 1`, `exp x - 1 ≤ 3 x` (via `exp (x / 2) ≤ 1 / (1 - x / 2)`).
  have hexp_le : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → Real.exp x - 1 ≤ 3 * x := by
    intro x hx0 hx1
    have h2 : Real.exp (x / 2) ≤ 1 / (1 - x / 2) := by
      have hpos : 0 < 1 - x / 2 := by linarith
      rw [le_div_iff₀ hpos]
      have hsub : 1 - x / 2 ≤ Real.exp (-(x / 2)) := by
        have := Real.add_one_le_exp (-(x / 2)); linarith
      calc Real.exp (x / 2) * (1 - x / 2)
          ≤ Real.exp (x / 2) * Real.exp (-(x / 2)) :=
            mul_le_mul_of_nonneg_left hsub (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    have hsq : Real.exp x ≤ (1 / (1 - x / 2)) ^ 2 := by
      have hx_split : Real.exp x = Real.exp (x / 2) ^ 2 := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      rw [hx_split]
      exact pow_le_pow_left₀ (Real.exp_pos _).le h2 2
    have hden_pos : 0 < (1 - x / 2) ^ 2 := by nlinarith
    have hrat : (1 / (1 - x / 2)) ^ 2 - 1 ≤ 3 * x := by
      rw [div_pow, one_pow, sub_le_iff_le_add, div_le_iff₀ hden_pos]
      have hpoly : (3 * x + 1) * (1 - x / 2) ^ 2 - 1 = x * (1 - x) * (8 - 3 * x) / 4 := by ring
      have hnn : 0 ≤ x * (1 - x) * (8 - 3 * x) / 4 := by
        have h1x : 0 ≤ 1 - x := by linarith
        have h83 : 0 ≤ 8 - 3 * x := by linarith
        positivity
      linarith
    linarith
  have harg_nn : 0 ≤ (m : ℝ) * (K * |δ|) ^ 2 := by positivity
  have harg_le1 : (m : ℝ) * (K * |δ|) ^ 2 ≤ 1 := hexp_arg.le.trans hu_le1
  have hsqrt_lt : Real.sqrt (Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1) < c / 2 := by
    have h1 : Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1 < (c / 2) ^ 2 := by
      calc Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1
          ≤ 3 * ((m : ℝ) * (K * |δ|) ^ 2) := hexp_le _ harg_nn harg_le1
        _ < 3 * u := by linarith
        _ ≤ 3 * (c ^ 2 / 16) := by linarith
        _ < (c / 2) ^ 2 := by nlinarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ c / 2)]
    exact Real.sqrt_lt_sqrt (by linarith [Real.add_one_le_exp ((m : ℝ) * (K * |δ|) ^ 2)]) h1
  have hrhs : c * ((m : ℝ) * δ) = c / 2 := by
    dsimp [δ]; have hm_ne : (m : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hrhs]
  have hbound : statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ)) ≤
      Real.sqrt (Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1) := by
    calc statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ))
        ≤ statDist (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A) +
            statDist (B.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A) := htri
      _ ≤ (1 / 2) * Real.sqrt (Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1) +
            (1 / 2) * Real.sqrt (Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1) := add_le_add hC hB
      _ = Real.sqrt (Real.exp ((m : ℝ) * (K * |δ|) ^ 2) - 1) := by ring
  exact lt_of_le_of_lt hbound hsqrt_lt

/-- **Theorem 2 (`thm:no-go`, `main.tex:652-660`, sharp repair)**:
for any architecture `A` of bounded gate arity `≤ r` and any two distinct circuits `B ≠ C`:
1. (`O(m |δ|)` upper bound) `statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ)) ≤ 2 m K_r |δ|`;
2. (`O(√m |δ|)` sharp chi-squared upper bound)
   `statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ)) ≤ √(exp (m (2 K_r |δ|)²) - 1)`;
3. (`Ω(δ)` unconditional lower bound) there exist `c > 0` and `δ₀ ∈ (0, 1/2]` such that
   `c * δ ≤ statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ))` for all `0 < δ ≤ δ₀`. -/
theorem theorem2_no_go_repaired {n m r : ℕ} {A : CircuitArchitecture n m}
    (harity : ∀ k : Fin m, (A k).arity ≤ r) {B C : ArchCircuit A} (hBC : B ≠ C) :
    (∀ δ : ℝ, |δ| ≤ 1 / 2 →
      statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ)) ≤
        (2 * (m : ℝ) * (2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ))) * |δ|) ∧
    (∀ δ : ℝ, |δ| ≤ 1 / 2 →
      statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ)) ≤
        Real.sqrt (Real.exp ((m : ℝ) *
          ((4 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ)) * |δ|) ^ 2) - 1)) ∧
    (∃ c > 0, ∃ δ₀ > 0, δ₀ ≤ 1 / 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        c * δ ≤ statDist (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro δ hδ
    have htri := statDist_triangle (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A)
      (B.cayleyLaw (1 - δ))
    rw [statDist_comm (ArchCircuit.haarMeasure A)] at htri
    have hC := prop2_statistical_distance C hδ
    have hB := prop2_statistical_distance B hδ
    have hsum : (∑ k : Fin m, 2 * (12 : ℝ) ^ (4 ^ (A k).arity) * (4 ^ (A k).arity : ℝ)) ≤
        (m : ℝ) * (2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ)) := by
      calc ∑ k : Fin m, 2 * (12 : ℝ) ^ (4 ^ (A k).arity) * (4 ^ (A k).arity : ℝ)
          ≤ ∑ _k : Fin m, (2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hle : 4 ^ (A k).arity ≤ 4 ^ r := Nat.pow_le_pow_right (by norm_num) (harity k)
            have h12 : (12 : ℝ) ^ (4 ^ (A k).arity) ≤ (12 : ℝ) ^ (4 ^ r) :=
              pow_le_pow_right₀ (by norm_num) hle
            have h4 : (4 ^ (A k).arity : ℝ) ≤ (4 ^ r : ℝ) := by exact_mod_cast hle
            gcongr
        _ = (m : ℝ) * (2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ)) := by simp
    have hmul : (∑ k : Fin m, 2 * (12 : ℝ) ^ (4 ^ (A k).arity) * (4 ^ (A k).arity : ℝ)) * |δ| ≤
        ((m : ℝ) * (2 * (12 : ℝ) ^ (4 ^ r) * (4 ^ r : ℝ))) * |δ| :=
      mul_le_mul_of_nonneg_right hsum (abs_nonneg δ)
    linarith
  · intro δ hδ
    have htri := statDist_triangle (C.cayleyLaw (1 - δ)) (ArchCircuit.haarMeasure A)
      (B.cayleyLaw (1 - δ))
    rw [statDist_comm (ArchCircuit.haarMeasure A)] at htri
    have hC := statDist_cayleyLaw_haar_le_sqrt_exp harity C hδ
    have hB := statDist_cayleyLaw_haar_le_sqrt_exp harity B hδ
    linarith
  · have hex : ∃ k : Fin m, C k ≠ B k := by
      by_contra h
      push Not at h
      exact hBC (funext fun k ↦ (h k).symm)
    obtain ⟨k₀, hk₀⟩ := hex
    obtain ⟨c, hc, δ₀, hδ₀, hδ₀_half, hgate⟩ := single_gate_statDist_lower_bound hk₀
    refine ⟨c, hc, δ₀, hδ₀, hδ₀_half, fun δ hδ_pos hδ_le ↦ ?_⟩
    have hproj : ∀ D : ArchCircuit A,
        (D.cayleyLaw (1 - δ)).map (fun X : ArchCircuit A ↦ X k₀) =
          cayleyGateLaw (D k₀) (1 - δ) := by
      intro D
      rw [ArchCircuit.cayleyLaw_eq_pi]
      exact (measurePreserving_eval (fun k ↦ cayleyGateLaw (D k) (1 - δ)) k₀).map_eq
    have hdp := statDist_map_le (C.cayleyLaw (1 - δ)) (B.cayleyLaw (1 - δ)) (measurable_pi_apply k₀)
    rw [hproj C, hproj B] at hdp
    exact (hgate δ hδ_pos hδ_le).trans hdp

end Theorem2

/-! ### Corollary 1 (`main.tex:664-667`): Non-Negligible `Δ` Breaks 1-Party Security -/

section Corollary1

/-- Optimal density-difference distinguisher achieves `(1 / 2) * statDist` for two Cayley gate
laws. -/
private theorem integral_optimal_test_sub_eq_statDist {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₁ G₂ : Matrix.unitaryGroup ι ℂ) {θ : ℝ} (hθ : 0 < θ) :
    let S : Set (Matrix.unitaryGroup ι ℂ) :=
      {x | cayleyDensity θ (G₂⁻¹ * x) ≤ cayleyDensity θ (G₁⁻¹ * x)}
    (∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw G₁ θ)) -
      (∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw G₂ θ)) =
      statDist (cayleyGateLaw G₁ θ) (cayleyGateLaw G₂ θ) := by
  intro S
  let f : Matrix.unitaryGroup ι ℂ → ℝ := fun x ↦ cayleyDensity θ (G₁⁻¹ * x)
  let g : Matrix.unitaryGroup ι ℂ → ℝ := fun x ↦ cayleyDensity θ (G₂⁻¹ * x)
  have hf_cont : Continuous f := (continuous_cayleyDensity hθ).comp (continuous_const_mul G₁⁻¹)
  have hg_cont : Continuous g := (continuous_cayleyDensity hθ).comp (continuous_const_mul G₂⁻¹)
  have hS_meas : MeasurableSet S := (isClosed_le hg_cont hf_cont).measurableSet
  have hf_int : Integrable f (haarUnitary ι) :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg_int : Integrable g (haarUnitary ι) :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint_wd : ∀ (G : Matrix.unitaryGroup ι ℂ),
      ∫ x, S.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw G θ) =
        ∫ x, S.indicator (fun y ↦ cayleyDensity θ (G⁻¹ * y)) x ∂(haarUnitary ι) := by
    intro G
    have hgm : Measurable (fun x : Matrix.unitaryGroup ι ℂ ↦
        ENNReal.ofReal (cayleyDensity θ (G⁻¹ * x))) :=
      ENNReal.measurable_ofReal.comp
        ((continuous_cayleyDensity hθ).comp (continuous_const_mul G⁻¹)).measurable
    rw [cayleyGateLaw_eq_withDensity G hθ,
      integral_withDensity_eq_integral_toReal_smul hgm
        (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (cayleyDensity_nonneg hθ _), smul_eq_mul]
    by_cases hx : x ∈ S <;> simp [hx]
  rw [hint_wd G₁, hint_wd G₂]
  have hf_ind : Integrable (S.indicator f) (haarUnitary ι) := hf_int.indicator hS_meas
  have hg_ind : Integrable (S.indicator g) (haarUnitary ι) := hg_int.indicator hS_meas
  rw [← integral_sub hf_ind hg_ind]
  have hhalf : ∫ x, (S.indicator f x - S.indicator g x) ∂(haarUnitary ι) =
      (∫ x, |f x - g x| ∂(haarUnitary ι)) / 2 := by
    have hzero : ∫ x, (f x - g x) ∂(haarUnitary ι) = 0 := by
      rw [integral_sub hf_int hg_int, integral_cayleyDensity G₁ hθ, integral_cayleyDensity G₂ hθ,
        sub_self]
    have hpt : ∀ x, 2 * (S.indicator f x - S.indicator g x) = |f x - g x| + (f x - g x) := by
      intro x
      by_cases hx : x ∈ S
      · have hle : g x ≤ f x := hx
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_of_nonneg (sub_nonneg.mpr hle)]
        ring
      · have hlt : f x < g x := lt_of_not_ge hx
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_of_neg (sub_neg.mpr hlt)]
        ring
    have h2 : 2 * ∫ x, (S.indicator f x - S.indicator g x) ∂(haarUnitary ι) =
        ∫ x, |f x - g x| ∂(haarUnitary ι) := by
      rw [← integral_const_mul]
      simp_rw [hpt]
      have hfg_int : Integrable (fun x ↦ f x - g x) (haarUnitary ι) := hf_int.sub hg_int
      rw [integral_add hfg_int.abs hfg_int, hzero, add_zero]
    linarith
  rw [hhalf, statDist_cayleyGateLaw_eq_integral G₁ G₂ hθ]
  congr 1
  have hshift : ∫ x : Matrix.unitaryGroup ι ℂ,
        |cayleyDensity θ (G₁⁻¹ * (G₁ * x)) - cayleyDensity θ (G₂⁻¹ * (G₁ * x))| ∂(haarUnitary ι) =
      ∫ x : Matrix.unitaryGroup ι ℂ, |f x - g x| ∂(haarUnitary ι) := by
    have hmap : (haarUnitary ι).map (fun x : Matrix.unitaryGroup ι ℂ ↦ G₁ * x) = haarUnitary ι :=
      Measure.IsMulLeftInvariant.map_mul_left_eq_self G₁
    conv_rhs => rw [← hmap]
    have hfg_abs : Continuous (fun x : Matrix.unitaryGroup ι ℂ ↦ |f x - g x|) :=
      (hf_cont.sub hg_cont).abs
    exact (integral_map (continuous_const_mul G₁).measurable.aemeasurable
      hfg_abs.aestronglyMeasurable).symm
  rw [← hshift]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  have h1 : G₁⁻¹ * (G₁ * x) = x := by group
  have h2 : G₂⁻¹ * (G₁ * x) = (G₁⁻¹ * G₂)⁻¹ * x := by group
  rw [h1, h2]

/-- **Corollary 1 (`main.tex:664-667`)**:
for any architecture family `A lam` of bounded gate arity `≤ r` with `m lam > 0` for all
sufficiently large `λ`, `p lam ≥ 1`, and step size `Δ : ℕ → ℝ≥0` satisfying `Δ lam ≤ 1 / 2`:
if `Δ` is **not** negligible (in particular if `Δ = 1 / poly(λ)`), then `cayleyQFSSScheme` is
**not** 1-party statistically secure (`¬ S.StatisticallySecure 1`). -/
theorem corollary1_not_qfss_of_inv_poly_delta
    (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam) (r : ℕ)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
    (hm : ∃ N₀, ∀ lam ≥ N₀, 0 < m lam)
    (harity : ∀ lam (j : Fin (m lam)), (A lam j).arity ≤ r)
    (hp : ∀ lam, 0 < p lam)
    (Δ : ℕ → ℝ≥0) (hΔ_half : ∀ lam, (Δ lam : ℝ) ≤ 1 / 2)
    (hΔ_not_negl : ¬ Cslib.Crypto.Negligible Δ)
    (ℓ : ℕ → ℕ) :
    ¬ (cayleyQFSSScheme n m p k hk A (fun lam ↦ (Δ lam : ℝ)) ℓ).StatisticallySecure 1 := by
  intro hsec
  rw [QFSSScheme.statisticallySecure_iff] at hsec
  apply hΔ_not_negl
  obtain ⟨N₀, hN₀⟩ := hm
  let S := cayleyQFSSScheme n m p k hk A (fun lam ↦ (Δ lam : ℝ)) ℓ
  -- Uniform lower-bound constant `c_min > 0` over all gate arities `a ≤ r`.
  have hcarity : ∀ a : Fin (r + 1), ∃ c > 0, ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 / 2 →
      c * δ ≤ statDist
        (cayleyGateLaw (1 : Matrix.unitaryGroup (Fin a.1 → Bool) ℂ) (1 - δ))
        (cayleyGateLaw ⟨-(1 : Matrix (Fin a.1 → Bool) (Fin a.1 → Bool) ℂ), by
          rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
            Matrix.one_mul]⟩ (1 - δ)) :=
    fun a ↦ statDist_cayleyGateLaw_one_negOne_ge (ι := Fin a.1 → Bool)
  choose c_a hc_a_pos hc_a_bound using hcarity
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c_a
  have hc_min_pos : 0 < c_min := by
    rw [Finset.lt_inf'_iff]
    intro a _; exact hc_a_pos a
  have hc_min_le : ∀ a : Fin (r + 1), c_min ≤ c_a a := fun a ↦
    Finset.inf'_le c_a (Finset.mem_univ a)
  -- Construct the explicit 1-party adversary corrupting party `0` and testing gate `0`.
  let i0 : ∀ lam, Fin (p lam) := fun lam ↦ ⟨0, hp lam⟩
  let T : ∀ lam, Finset (Fin (p lam)) := fun lam ↦ {i0 lam}
  let Ts : ∀ lam, Finset (Fin (S.parties lam)) := fun lam ↦ T lam
  have hT_card : ∀ lam, (Ts lam).card ≤ 1 := fun lam ↦ by
    change ({i0 lam} : Finset (Fin (p lam))).card ≤ 1; simp
  let i0T : ∀ lam, T lam := fun lam ↦ ⟨i0 lam, Finset.mem_singleton_self _⟩
  let negOne : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Matrix.unitaryGroup ι ℂ :=
    fun ι _ _ ↦ ⟨-(1 : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
        Matrix.one_mul]⟩
  let c0 : ∀ lam, ArchCircuit (A lam) := fun _ _ ↦ 1
  let c1 : ∀ lam, ArchCircuit (A lam) := fun lam j ↦
    if j.1 = 0 then negOne (Fin (A lam j).arity → Bool) else 1
  let adv : ∀ lam, S.Adversary lam (Ts lam) := fun lam ↦
    if hm0 : 0 < m lam then
      let g0 : Fin (m lam) := ⟨0, hm0⟩
      let θ : ℝ := 1 - (Δ lam : ℝ)
      let E : Set (Matrix.unitaryGroup (Fin (A lam g0).arity → Bool) ℂ) :=
        {x | cayleyDensity θ ((negOne (Fin (A lam g0).arity → Bool))⁻¹ * x) ≤
          cayleyDensity θ ((1 : Matrix.unitaryGroup _ ℂ)⁻¹ * x)}
      have hθ : 0 < θ := by dsimp [θ]; linarith [hΔ_half lam]
      have hE_meas : MeasurableSet E :=
        (isClosed_le ((continuous_cayleyDensity hθ).comp (continuous_const_mul _))
          ((continuous_cayleyDensity hθ).comp (continuous_const_mul _))).measurableSet
      have hproj_meas : Measurable (fun v : ∀ i : T lam, ArchCircuit (A lam) ↦ v (i0T lam) g0) :=
        (measurable_pi_apply g0).comp (measurable_pi_apply (i0T lam))
      { c0 := c0 lam
        c1 := c1 lam
        acceptProb := fun v ↦ E.indicator (fun _ ↦ (1 : ℝ)) (v (i0T lam) g0)
        measurable_acceptProb := (measurable_const.indicator hE_meas).comp hproj_meas
        acceptProb_mem_Icc := fun v ↦ by
          let v' : T lam → ArchCircuit (A lam) := v
          change E.indicator (fun _ ↦ (1 : ℝ)) (v' (i0T lam) g0) ∈ Set.Icc (0 : ℝ) 1
          by_cases hv : v' (i0T lam) g0 ∈ E
          · rw [Set.indicator_of_mem hv]; norm_num
          · rw [Set.indicator_of_notMem hv]; norm_num }
    else
      { c0 := c0 lam
        c1 := c1 lam
        acceptProb := fun _ ↦ 0
        measurable_acceptProb := measurable_const
        acceptProb_mem_Icc := fun _ ↦ ⟨le_rfl, zero_le_one⟩ }
  -- For every `lam ≥ N₀`, `indQFSSAdvantage lam ≥ (c_min / 2) * Δ lam`.
  have hadv_ge : ∀ lam ≥ N₀, (c_min / 2) * (Δ lam : ℝ) ≤
      (S.indQFSSAdvantage lam (Ts lam) (adv lam) : ℝ) := by
    intro lam hlam
    have hm0 : 0 < m lam := hN₀ lam hlam
    let g0 : Fin (m lam) := ⟨0, hm0⟩
    let θ : ℝ := 1 - (Δ lam : ℝ)
    have hθ : 0 < θ := by dsimp [θ]; linarith [hΔ_half lam]
    let E : Set (Matrix.unitaryGroup (Fin (A lam g0).arity → Bool) ℂ) :=
      {x | cayleyDensity θ ((negOne (Fin (A lam g0).arity → Bool))⁻¹ * x) ≤
        cayleyDensity θ ((1 : Matrix.unitaryGroup _ ℂ)⁻¹ * x)}
    have hE_meas : MeasurableSet E :=
      (isClosed_le ((continuous_cayleyDensity hθ).comp (continuous_const_mul _))
        ((continuous_cayleyDensity hθ).comp (continuous_const_mul _))).measurableSet
    have hproj_meas : Measurable (fun v : ∀ i : T lam, ArchCircuit (A lam) ↦ v (i0T lam) g0) :=
      (measurable_pi_apply g0).comp (measurable_pi_apply (i0T lam))
    -- Pushforward of `shareView C` along `v ↦ v i0T g0` is `cayleyGateLaw (C g0) θ`.
    let sv : ArchCircuit (A lam) → Measure (T lam → ArchCircuit (A lam)) :=
      fun C ↦ (cayleyGen (A lam) (p lam) (Δ lam : ℝ) C).map
        (fun q : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) ↦
          fun i : T lam ↦ q.2 i.1)
    have hpush : ∀ C : ArchCircuit (A lam),
        (sv C).map (fun v : T lam → ArchCircuit (A lam) ↦ v (i0T lam) g0) =
          cayleyGateLaw (C g0) θ := by
      intro C
      dsimp only [sv]
      rw [cayleyGen_eq_map]
      have hmeas1 : Measurable (fun H : ArchCircuit (A lam) ↦
          (H, fun i : Fin (p lam) ↦ C.cayleyPath H (cayleyNode (Δ lam : ℝ) i.1))) :=
        measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
          ArchCircuit.measurable_cayleyPath C (cayleyNode (Δ lam : ℝ) i.1))
      have hmeas2 : Measurable (fun q : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) ↦
          fun i : T lam ↦ q.2 i.1) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd
      rw [Measure.map_map hproj_meas hmeas2, Measure.map_map (hproj_meas.comp hmeas2) hmeas1]
      have hcomp : (((fun v : T lam → ArchCircuit (A lam) ↦ v (i0T lam) g0) ∘
            (fun q : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) ↦
              fun i : T lam ↦ q.2 i.1)) ∘
            (fun H : ArchCircuit (A lam) ↦
              (H, fun i : Fin (p lam) ↦ C.cayleyPath H (cayleyNode (Δ lam : ℝ) i.1)))) =
          (fun U ↦ cayleyGatePath (C g0) U θ) ∘ (fun H : ArchCircuit (A lam) ↦ H g0) := by
        funext H
        simp only [Function.comp_apply, i0T, i0, ArchCircuit.cayleyPath_apply, cayleyNode_eq, θ]
        norm_num
      rw [hcomp, ← Measure.map_map (measurable_cayleyGatePath (C g0) θ) (measurable_pi_apply g0)]
      have hmp : (ArchCircuit.haarMeasure (A lam)).map (fun H : ArchCircuit (A lam) ↦ H g0) =
          haarUnitary (Fin (A lam g0).arity → Bool) := by
        rw [ArchCircuit.haarMeasure_eq_pi]
        exact (measurePreserving_eval (fun j ↦ haarUnitary (Fin (A lam j).arity → Bool)) g0).map_eq
      rw [hmp, ← cayleyGateLaw_eq_map]
    have hint_sv : ∀ C : ArchCircuit (A lam),
        ∫ v : T lam → ArchCircuit (A lam), E.indicator (fun _ ↦ (1 : ℝ)) (v (i0T lam) g0) ∂(sv C) =
          ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw (C g0) θ) := by
      intro C
      rw [← hpush C, integral_map hproj_meas.aemeasurable
        (measurable_const.indicator hE_meas).aestronglyMeasurable]
    have hint_eq : ∀ C : ArchCircuit (A lam),
        ∫ v : (i : Ts lam) → S.Share lam i.1,
            E.indicator (fun _ ↦ (1 : ℝ)) ((v (i0T lam) : ArchCircuit (A lam)) g0)
            ∂(S.shareView lam (Ts lam) (C : S.Circ lam)) =
          ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw (C g0) θ) := by
      intro C
      rw [QFSSScheme.shareView_eq_map S lam (Ts lam) (C : S.Circ lam)]
      exact hint_sv C
    have hadv_eq : (S.indQFSSAdvantage lam (Ts lam) (adv lam) : ℝ) =
        (1 / 2) * statDist (cayleyGateLaw (1 : Matrix.unitaryGroup (Fin (A lam g0).arity →
          Bool) ℂ) θ)
          (cayleyGateLaw (negOne (Fin (A lam g0).arity → Bool)) θ) := by
      rw [QFSSScheme.coe_indQFSSAdvantage, QFSSScheme.indQFSSWinProb_eq]
      have hacc : (adv lam).acceptProb =
          fun v ↦ E.indicator (fun _ ↦ (1 : ℝ)) (v (i0T lam) g0) := by
        simp [adv, hm0, g0, θ, E]
      have hc0_eq : (adv lam).c0 = c0 lam := by simp [adv, hm0]; rfl
      have hc1_eq : (adv lam).c1 = c1 lam := by simp [adv, hm0]; rfl
      rw [hacc, hc0_eq, hc1_eq]
      have hI0 := hint_eq (c0 lam)
      have hI1 := hint_eq (c1 lam)
      rw [hI0, hI1]
      have hgate0 : c0 lam g0 = 1 := rfl
      have hgate1 : c1 lam g0 = negOne (Fin (A lam g0).arity → Bool) := by simp [c1, g0]
      rw [hgate0, hgate1]
      have hdiff : (1 / 2 : ℝ) * (∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw 1 θ)) +
          (1 / 2 : ℝ) * (1 - ∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x
            ∂(cayleyGateLaw (negOne (Fin (A lam g0).arity → Bool)) θ)) - 1 / 2 =
          (1 / 2 : ℝ) * ((∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x ∂(cayleyGateLaw 1 θ)) -
            (∫ x, E.indicator (fun _ ↦ (1 : ℝ)) x
              ∂(cayleyGateLaw (negOne (Fin (A lam g0).arity → Bool)) θ))) := by ring
      rw [hdiff, integral_optimal_test_sub_eq_statDist 1 (negOne (Fin (A lam g0).arity → Bool)) hθ,
        abs_of_nonneg (mul_nonneg (by norm_num) (statDist_nonneg _ _))]
    rw [hadv_eq]
    let a : Fin (r + 1) := ⟨(A lam g0).arity, Nat.lt_succ_of_le (harity lam g0)⟩
    have hgate_lb := hc_a_bound a (Δ lam : ℝ) (NNReal.coe_nonneg _) (hΔ_half lam)
    have hc_le : c_min ≤ c_a a := hc_min_le a
    calc (c_min / 2) * (Δ lam : ℝ)
        ≤ (1 / 2) * (c_a a * (Δ lam : ℝ)) := by nlinarith [NNReal.coe_nonneg (Δ lam)]
      _ ≤ (1 / 2) * statDist (cayleyGateLaw 1 θ)
            (cayleyGateLaw (negOne (Fin (A lam g0).arity → Bool)) θ) := by
          gcongr
  have hnegl_adv := hsec Ts hT_card adv
  let invC : ℝ≥0 := ⟨2 / c_min, by positivity⟩
  have hnegl_scaled := negligible_const_mul (c := invC) hnegl_adv
  refine Cslib.Crypto.negligible_of_eventually_le hnegl_scaled
    (Filter.eventually_atTop.mpr ⟨N₀, fun lam hlam ↦ ?_⟩)
  rw [← NNReal.coe_le_coe]
  push_cast
  have h1 := hadv_ge lam hlam
  have h2 : (invC : ℝ) * ((c_min / 2) * (Δ lam : ℝ)) = (Δ lam : ℝ) := by
    change (2 / c_min) * ((c_min / 2) * (Δ lam : ℝ)) = (Δ lam : ℝ)
    field_simp [hc_min_pos.ne']
  have h3 := mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg invC)
  linarith

end Corollary1

end Papers.arxiv_2501_18928
