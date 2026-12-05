module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Alcala, Yat Tin Chow, Mahesh Sunkula,
   "Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor",
   arXiv:2506.07290, https://arxiv.org/abs/2506.07290. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07290.StochasticConvergence
public import Papers.arxiv_2506_07290.PopovSeparationWitness
public import Mathlib.Probability.ProductMeasure

import Mathlib.Probability.Independence.InfinitePi

/-!
# Stochastic Moving-Anchor EAG-V: Non-Degenerate Intended-Domain Witness

This module constructs the canonical infinite product probability space `StochasticOmega` and a
genuinely non-degenerate 2D stochastic oracle `almostBilinearLocalizedOracle` with strictly
positive initial operator norm and strictly positive initial oracle variance, jointly satisfying all
hypotheses of the repaired Theorems 4.8 and 4.9 in Section 4 of Alcala, Chow, and Sunkula,
*Stochastic Moving Anchor Algorithms and a Popov's Scheme with Moving Anchor*
(`arXiv:2506.07290v1`), using standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_07290.StochasticOmega`,
  `Papers.arxiv_2506_07290.instMeasurableSpaceStochasticOmega`,
  `Papers.arxiv_2506_07290.stochasticOmegaMeasure`,
  `Papers.arxiv_2506_07290.instIsProbabilityMeasureStochasticOmega`,
  `Papers.arxiv_2506_07290.isIIDUniformTriples_stochasticOmega`: infinite product probability
  space `Ω = ℕ → (Fin N)³` with i.i.d. uniform coordinate triples.
- `Papers.arxiv_2506_07290.almostBilinearLocalizedOracle`: 2-component stochastic oracle on
  `EuclideanSpace ℝ (Fin 2)` with `G = almostBilinearOp (4 / 3)`, localized Lipschitz perturbation
  supported outside `{‖z‖ ≤ 9 / 10}`, `R = 2`, `C_G_bar = 26 / 25`, and `K_G_bar = 52 / 25`.
- `Papers.arxiv_2506_07290.stochastic_eagv_intended_domain_witness`: joint non-degenerate
  intended-domain witness satisfying all hypotheses of `stochastic_lyapunov_convergence_repaired`
  and `stochastic_eagv_convergence_rate_of_summabilityCondition` with `z₀ ≠ 0`, `‖G(z₀)‖² = 25 / 9`,
  and `oracleVar O z₀ = 1 / 900`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.07290v1`):

- Section 4, Conditions 1–3, Condition 4.1, Theorems 4.8–4.9 (lines 226–266, 602–646):
  `almostBilinearLocalizedOracle`, `stochastic_eagv_intended_domain_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_07290

/-! ### Canonical infinite product probability space -/

section ProductSpace

/-- Canonical infinite product probability space `Ω = ℕ → Fin N × Fin N × Fin N` equipped with
the i.i.d. uniform product measure `Measure.infinitePi (fun _ ↦ uniformOn Set.univ)`. -/
@[expose] def StochasticOmega (N : ℕ) : Type :=
  ℕ → Fin N × Fin N × Fin N

/-- Product measurable space on `StochasticOmega N`. -/
instance instMeasurableSpaceStochasticOmega (N : ℕ) :
    MeasurableSpace (StochasticOmega N) :=
  MeasurableSpace.pi

/-- Product probability measure `∏_{k ∈ ℕ} Uniform((Fin N)^3)` on `StochasticOmega N`. -/
@[expose] def stochasticOmegaMeasure (N : ℕ) : Measure (StochasticOmega N) :=
  Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))

/-- Definitional unfolding of `stochasticOmegaMeasure`. -/
@[simp]
theorem stochasticOmegaMeasure_def (N : ℕ) :
    stochasticOmegaMeasure N =
      Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin N × Fin N × Fin N)) := by
  rfl

/-- `stochasticOmegaMeasure N` is a probability measure whenever `[NeZero N]`. -/
instance instIsProbabilityMeasureStochasticOmega (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (stochasticOmegaMeasure N) :=
  inferInstanceAs
    (IsProbabilityMeasure
      (Measure.infinitePi fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))))

/-- Coordinate projections `ω ↦ ω k` on `StochasticOmega N` form `IsIIDUniformTriples` under
`stochasticOmegaMeasure N` whenever `[NeZero N]`. -/
theorem isIIDUniformTriples_stochasticOmega (N : ℕ) [NeZero N] :
    IsIIDUniformTriples (fun (k : ℕ) (ω : StochasticOmega N) ↦ ω k)
      (stochasticOmegaMeasure N) := by
  refine ⟨fun k ↦ measurable_pi_apply k, ?_, fun k ↦ ?_⟩
  · rw [stochasticOmegaMeasure_def]
    exact iIndepFun_infinitePi
      (P := fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin N × Fin N × Fin N)))
      (X := fun (_ : ℕ) (x : Fin N × Fin N × Fin N) ↦ x)
      (fun _ ↦ measurable_id)
  · rw [stochasticOmegaMeasure_def]
    exact Measure.infinitePi_map_eval
      (μ := fun _ : ℕ ↦ uniformOn (Set.univ : Set (Fin N × Fin N × Fin N))) k

end ProductSpace

/-! ### Localized almost-bilinear stochastic oracle -/

section LocalizedOracle

private lemma norm_single_zero_one :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))]

private def localizedPerturb (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10)) • EuclideanSpace.single 0 (1 : ℝ)

private lemma norm_localizedPerturb (z : EuclideanSpace ℝ (Fin 2)) :
    ‖localizedPerturb z‖ = (1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10) := by
  have hnonneg : 0 ≤ (1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10) := by positivity
  rw [localizedPerturb, norm_smul, Real.norm_of_nonneg hnonneg, norm_single_zero_one, mul_one]

private lemma localizedPerturb_eq_zero_of_norm_le {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ≤ 9 / 10) : localizedPerturb z = 0 := by
  have hmax : max 0 (‖z‖ - 9 / 10) = 0 := max_eq_left (by linarith)
  simp [localizedPerturb, hmax]

private lemma norm_localizedPerturb_sub_le (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖localizedPerturb z₁ - localizedPerturb z₂‖ ≤ (1 / 3 : ℝ) * ‖z₁ - z₂‖ := by
  have hsub :
      localizedPerturb z₁ - localizedPerturb z₂ =
        ((1 / 3 : ℝ) * (max 0 (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10))) •
          EuclideanSpace.single 0 (1 : ℝ) := by
    simp only [localizedPerturb]
    module
  rw [hsub, norm_smul, norm_single_zero_one, mul_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  have hmax :
      |max (0 : ℝ) (‖z₁‖ - 9 / 10) - max 0 (‖z₂‖ - 9 / 10)| ≤
        |(‖z₁‖ - 9 / 10) - (‖z₂‖ - 9 / 10)| := by
    rcases le_total 0 (‖z₁‖ - 9 / 10) with h1 | h1 <;>
      rcases le_total 0 (‖z₂‖ - 9 / 10) with h2 | h2
    · rw [max_eq_right h1, max_eq_right h2]
    · rw [max_eq_right h1, max_eq_left h2, sub_zero, abs_of_nonneg h1,
        abs_of_nonneg (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_right h2, zero_sub, abs_neg, abs_of_nonneg h2,
        abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left h1, max_eq_left h2, sub_self, abs_zero]
      exact abs_nonneg _
  have hnorm : |(‖z₁‖ - 9 / 10) - (‖z₂‖ - 9 / 10)| ≤ ‖z₁ - z₂‖ := by
    rw [show (‖z₁‖ - 9 / 10) - (‖z₂‖ - 9 / 10) = ‖z₁‖ - ‖z₂‖ by ring]
    exact abs_norm_sub_norm_le z₁ z₂
  exact mul_le_mul_of_nonneg_left (hmax.trans hnorm) (by norm_num)

private lemma norm_almostBilinearOp_four_thirds (z : EuclideanSpace ℝ (Fin 2)) :
    ‖almostBilinearOp (4 / 3) z‖ = (5 / 3 : ℝ) * ‖z‖ := by
  rw [norm_almostBilinearOp]
  have hsq : Real.sqrt ((4 / 3 : ℝ) ^ 2 + 1) = 5 / 3 := by
    rw [show (4 / 3 : ℝ) ^ 2 + 1 = (5 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]

private lemma norm_almostBilinearOp_four_thirds_sub (z₁ z₂ : EuclideanSpace ℝ (Fin 2)) :
    ‖almostBilinearOp (4 / 3) z₁ - almostBilinearOp (4 / 3) z₂‖ = (5 / 3 : ℝ) * ‖z₁ - z₂‖ := by
  have hsub : almostBilinearOp (4 / 3) (z₁ - z₂) =
      almostBilinearOp (4 / 3) z₁ - almostBilinearOp (4 / 3) z₂ := by
    ext i; fin_cases i <;> simp <;> ring
  rw [← hsub, norm_almostBilinearOp_four_thirds]

/-- Non-degenerate 2-component stochastic oracle on `EuclideanSpace ℝ (Fin 2)` with exact
operator `G = almostBilinearOp (4 / 3)` (strongly monotone with constant `4 / 3` and `(5 / 3)`-
Lipschitz), a localized `(1 / 3)`-Lipschitz perturbation vanishing on `{‖z‖ ≤ 9 / 10}`, uniform
Lipschitz bound `R = 2`, local condition bound `C_G z = 1` on `{‖z‖ ≤ 9 / 10}` and `26 / 25`
outside, and uniform constants `C_G_bar = 26 / 25`, `K_G_bar = 52 / 25`. -/
@[expose] def almostBilinearLocalizedOracle : StochasticOracle (EuclideanSpace ℝ (Fin 2)) 2 where
  G := almostBilinearOp (4 / 3)
  comp i z :=
    if i = 0 then
      almostBilinearOp (4 / 3) z +
        ((1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10)) • EuclideanSpace.single 0 (1 : ℝ)
    else
      almostBilinearOp (4 / 3) z -
        ((1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10)) • EuclideanSpace.single 0 (1 : ℝ)
  R := 2
  compLip _ := 2
  C_G z := if ‖z‖ ≤ 9 / 10 then 1 else 26 / 25
  C_G_bar := 26 / 25
  hN_pos := by norm_num
  hR_pos := by norm_num
  hmono := isMonotoneOperatorOn_almostBilinearOp (by norm_num)
  hlip z₁ z₂ := by
    rw [norm_almostBilinearOp_four_thirds_sub]
    nlinarith [norm_nonneg (z₁ - z₂)]
  hunbiased z := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    module
  hCG_ge_one z := by
    split_ifs <;> norm_num
  hCG_le_bar z := by
    split_ifs <;> norm_num
  hCG_bar_le_N := by norm_num
  hsecond_moment z := by
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
    change (2 : ℝ)⁻¹ *
        (‖almostBilinearOp (4 / 3) z + localizedPerturb z‖ ^ 2 +
          ‖almostBilinearOp (4 / 3) z - localizedPerturb z‖ ^ 2) ≤
      (if ‖z‖ ≤ 9 / 10 then 1 else 26 / 25) * ‖almostBilinearOp (4 / 3) z‖ ^ 2
    have hpar :
        ‖almostBilinearOp (4 / 3) z + localizedPerturb z‖ ^ 2 +
            ‖almostBilinearOp (4 / 3) z - localizedPerturb z‖ ^ 2 =
          2 * ‖almostBilinearOp (4 / 3) z‖ ^ 2 + 2 * ‖localizedPerturb z‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real]
      ring
    rw [hpar]
    have hGsq : ‖almostBilinearOp (4 / 3) z‖ ^ 2 = (25 / 9 : ℝ) * ‖z‖ ^ 2 := by
      rw [norm_almostBilinearOp_four_thirds]
      ring
    split_ifs with hz
    · rw [localizedPerturb_eq_zero_of_norm_le hz, norm_zero, zero_pow (by norm_num), mul_zero,
        add_zero]
      linarith
    · have hlt : 9 / 10 < ‖z‖ := lt_of_not_ge hz
      have hf : ‖localizedPerturb z‖ = (1 / 3 : ℝ) * (‖z‖ - 9 / 10) := by
        rw [norm_localizedPerturb, max_eq_right (by linarith)]
      have hfle : ‖localizedPerturb z‖ ^ 2 ≤ (1 / 9 : ℝ) * ‖z‖ ^ 2 := by
        rw [hf]
        have h0 : 0 ≤ ‖z‖ - 9 / 10 := by linarith
        nlinarith [norm_nonneg z]
      rw [hGsq]
      linarith
  hcompLip_nonneg _ := by norm_num
  hcomp_lip i z₁ z₂ := by
    have hG := norm_almostBilinearOp_four_thirds_sub z₁ z₂
    have hf := norm_localizedPerturb_sub_le z₁ z₂
    change ‖(if i = 0 then almostBilinearOp (4 / 3) z₁ + localizedPerturb z₁
          else almostBilinearOp (4 / 3) z₁ - localizedPerturb z₁) -
        (if i = 0 then almostBilinearOp (4 / 3) z₂ + localizedPerturb z₂
          else almostBilinearOp (4 / 3) z₂ - localizedPerturb z₂)‖ ≤
      2 * ‖z₁ - z₂‖
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, ↓reduceIte]
      have heq :
          almostBilinearOp (4 / 3) z₁ + localizedPerturb z₁ -
              (almostBilinearOp (4 / 3) z₂ + localizedPerturb z₂) =
            (almostBilinearOp (4 / 3) z₁ - almostBilinearOp (4 / 3) z₂) +
              (localizedPerturb z₁ - localizedPerturb z₂) := by
        abel
      rw [heq]
      exact (norm_add_le _ _).trans (by linarith)
    · simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte]
      have heq :
          almostBilinearOp (4 / 3) z₁ - localizedPerturb z₁ -
              (almostBilinearOp (4 / 3) z₂ - localizedPerturb z₂) =
            (almostBilinearOp (4 / 3) z₁ - almostBilinearOp (4 / 3) z₂) -
              (localizedPerturb z₁ - localizedPerturb z₂) := by
        abel
      rw [heq]
      exact (norm_sub_le _ _).trans (by linarith)
  hR_eq_sqrt := by
    rw [Fin.sum_univ_two]
    norm_num
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

@[simp]
theorem almostBilinearLocalizedOracle_G :
    almostBilinearLocalizedOracle.G = almostBilinearOp (4 / 3) := rfl

@[simp]
theorem almostBilinearLocalizedOracle_R : almostBilinearLocalizedOracle.R = 2 := rfl

@[simp]
theorem almostBilinearLocalizedOracle_C_G_bar :
    almostBilinearLocalizedOracle.C_G_bar = 26 / 25 := rfl

theorem almostBilinearLocalizedOracle_K_G_bar :
    almostBilinearLocalizedOracle.K_G_bar = 52 / 25 := by
  rw [StochasticOracle.K_G_bar_def, almostBilinearLocalizedOracle_C_G_bar]
  norm_num

@[simp]
theorem almostBilinearLocalizedOracle_C_G (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearLocalizedOracle.C_G z = if ‖z‖ ≤ 9 / 10 then 1 else 26 / 25 := rfl

@[simp]
theorem almostBilinearLocalizedOracle_comp (i : Fin 2) (z : EuclideanSpace ℝ (Fin 2)) :
    almostBilinearLocalizedOracle.comp i z =
      if i = 0 then
        almostBilinearOp (4 / 3) z +
          ((1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10)) • EuclideanSpace.single 0 (1 : ℝ)
      else
        almostBilinearOp (4 / 3) z -
          ((1 / 3 : ℝ) * max 0 (‖z‖ - 9 / 10)) • EuclideanSpace.single 0 (1 : ℝ) := rfl

private lemma almostBilinearLocalizedOracle_comp_eq_G {z : EuclideanSpace ℝ (Fin 2)}
    (hz : ‖z‖ ≤ 9 / 10) (i : Fin 2) :
    almostBilinearLocalizedOracle.comp i z = almostBilinearLocalizedOracle.G z := by
  rw [almostBilinearLocalizedOracle_comp, almostBilinearLocalizedOracle_G]
  change (if i = 0 then almostBilinearOp (4 / 3) z + localizedPerturb z
    else almostBilinearOp (4 / 3) z - localizedPerturb z) = almostBilinearOp (4 / 3) z
  rw [localizedPerturb_eq_zero_of_norm_le hz]
  split_ifs <;> simp

end LocalizedOracle

/-! ### Elementary trajectory invariants and joint intended-domain witness -/

section Witness

private lemma almostBilinearLocalizedOracle_quarter_mem :
    (1 / 4 : ℝ) ∈
      Set.Ioo 0 (eagvEta almostBilinearLocalizedOracle.R almostBilinearLocalizedOracle.K_G_bar)
        := by
  rw [almostBilinearLocalizedOracle_R, almostBilinearLocalizedOracle_K_G_bar, eagvEta_def]
  refine ⟨by norm_num, lt_min ?_ ?_⟩
  · have hpos : 0 < Real.sqrt (52 / 25) := Real.sqrt_pos.mpr (by norm_num)
    have hlt : Real.sqrt (52 / 25) < 3 / 2 := by
      have hsq : Real.sqrt (52 / 25) ^ 2 < (3 / 2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    linarith
  · have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hlt : Real.sqrt 2 < 2 := by
      have hsq : Real.sqrt 2 ^ 2 < (2 : ℝ) ^ 2 := by
        rw [Real.sq_sqrt (by norm_num)]
        norm_num
      nlinarith
    rw [lt_div_iff₀ (by positivity)]
    linarith

private lemma alpha_mem_Icc_witness (k : ℕ) :
    eagvAlpha 2 (1 / 4) k ∈ Set.Icc (3 / 16 : ℝ) (1 / 4) := by
  have hα₀_wide : (1 / 4 : ℝ) ∈ Set.Ioo 0 (3 / (4 * (2 : ℝ))) := by norm_num
  have hmem := eagvAlpha_mem_Icc (R := 2) (α₀ := 1 / 4) (by norm_num) hα₀_wide k
  have hlb := (normal_alpha_lemma (R := 2) (α₀ := 1 / 4) (by norm_num) hα₀_wide).2.1
  norm_num at hlb
  exact ⟨hlb.trans hmem.1, hmem.2⟩

private lemma c_ge_fifty_witness (k : ℕ) :
    (50 : ℝ) ≤ eagvC 100 benchmarkDelta k := by
  have hc := half_mul_le_eagvCInf_benchmarkDelta (c₀ := 100) (by norm_num)
  have hle := eagvCInf_le_eagvC (c₀ := 100) (δ := benchmarkDelta) (by norm_num)
    (fun j ↦ (benchmarkDelta_pos j).le) k
  linarith

private lemma eagvLyapunov_anchor_lb_witness (k : ℕ) (z zBar : EuclideanSpace ℝ (Fin 2)) :
    (134 / 3 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zBar‖ ^ 2 ≤
      eagvLyapunov (almostBilinearOp (4 / 3)) 0
        (eagvA (eagvAlpha 2 (1 / 4)) stdBeta) (eagvB stdBeta) (eagvC 100 benchmarkDelta)
        k z zBar := by
  set α := eagvAlpha 2 (1 / 4)
  set A_k := eagvA α stdBeta k
  set B_k := eagvB stdBeta k
  set c_k := eagvC 100 benchmarkDelta k
  have hαk := alpha_mem_Icc_witness k
  have hαk_pos : 0 < α k := lt_of_lt_of_le (by norm_num) hαk.1
  have hBk_eq : B_k = (k : ℝ) + 1 := eagvB_stdBeta k
  have hAk_eq : A_k = α k * ((k : ℝ) + 1) * ((k : ℝ) + 2) / 2 := eagvA_stdBeta α k
  have hBk_pos : 0 < B_k := by rw [hBk_eq]; positivity
  have hAk_pos : 0 < A_k := by rw [hAk_eq]; positivity
  have hmono_z : 0 ≤ inner ℝ (almostBilinearOp (4 / 3) z) (z - 0) := by
    have hm := isMonotoneOperatorOn_almostBilinearOp (ε := 4 / 3) (by norm_num) z trivial 0 trivial
    have h0 : almostBilinearOp (4 / 3) 0 = 0 := (almostBilinearOp_eq_zero_iff (4 / 3) 0).mpr rfl
    simpa [h0] using hm
  have hsplit_inner :
      inner ℝ (almostBilinearOp (4 / 3) z) (z - zBar) =
        inner ℝ (almostBilinearOp (4 / 3) z) (z - 0) +
          inner ℝ (almostBilinearOp (4 / 3) z) (0 - zBar) := by
    have hsub : z - zBar = (z - 0) + (0 - zBar) := by abel
    rw [hsub, inner_add_right]
  have hinner_ge :
      B_k * inner ℝ (almostBilinearOp (4 / 3) z) (0 - zBar) ≤
        B_k * inner ℝ (almostBilinearOp (4 / 3) z) (z - zBar) := by
    rw [hsplit_inner, mul_add]
    linarith [mul_nonneg hBk_pos.le hmono_z]
  have hyoung :
      0 ≤ (1 / (2 * A_k)) *
        ‖A_k • almostBilinearOp (4 / 3) z +
          B_k • ((0 : EuclideanSpace ℝ (Fin 2)) - zBar)‖ ^ 2 :=
    mul_nonneg (by positivity) (sq_nonneg _)
  have hyoung_expand :
      (1 / (2 * A_k)) *
          ‖A_k • almostBilinearOp (4 / 3) z +
            B_k • ((0 : EuclideanSpace ℝ (Fin 2)) - zBar)‖ ^ 2 =
        (A_k / 2) * ‖almostBilinearOp (4 / 3) z‖ ^ 2 +
          B_k * inner ℝ (almostBilinearOp (4 / 3) z) (0 - zBar) +
          (B_k ^ 2 / (2 * A_k)) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zBar‖ ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg hAk_pos.le,
      Real.norm_of_nonneg hBk_pos.le, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right]
    have hAk_ne : A_k ≠ 0 := hAk_pos.ne'
    field_simp
  have hratio_le : B_k ^ 2 / (2 * A_k) ≤ 16 / 3 := by
    have h1 : B_k ^ 2 / (2 * A_k) = ((k : ℝ) + 1) / (α k * ((k : ℝ) + 2)) := by
      rw [hBk_eq, hAk_eq]
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
      have hα_ne : α k ≠ 0 := hαk_pos.ne'
      field_simp
    have h2 : ((k : ℝ) + 1) / (α k * ((k : ℝ) + 2)) ≤ 1 / α k := by
      rw [div_le_div_iff₀ (by positivity) hαk_pos]
      linarith
    have h3 : 1 / α k ≤ 1 / (3 / 16 : ℝ) := one_div_le_one_div_of_le (by norm_num) hαk.1
    linarith
  have hc_ge : (50 : ℝ) ≤ c_k := c_ge_fifty_witness k
  have hanchor_le :
      (134 / 3 : ℝ) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zBar‖ ^ 2 ≤
        (c_k - B_k ^ 2 / (2 * A_k)) * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zBar‖ ^ 2 := by
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hgrad_nonneg : 0 ≤ (A_k / 2) * ‖almostBilinearOp (4 / 3) z‖ ^ 2 := by positivity
  rw [eagvLyapunov_def]
  change _ ≤ A_k * ‖almostBilinearOp (4 / 3) z‖ ^ 2 +
    B_k * inner ℝ (almostBilinearOp (4 / 3) z) (z - zBar) +
    c_k * ‖(0 : EuclideanSpace ℝ (Fin 2)) - zBar‖ ^ 2
  linarith

private lemma norm_sub_smul_almostBilinearOp_sq (s t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖s • w - t • almostBilinearOp (4 / 3) w‖ ^ 2 =
      ((s - (4 / 3 : ℝ) * t) ^ 2 + t ^ 2) * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    almostBilinearOp_apply_zero, almostBilinearOp_apply_one]
  ring

private lemma norm_eagv_step_quad_sq (s t : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    ‖s • w - (s * t) • almostBilinearOp (4 / 3) w +
        t ^ 2 • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) w)‖ ^ 2 =
      ((s * (1 - (4 / 3 : ℝ) * t) + (7 / 9 : ℝ) * t ^ 2) ^ 2 +
        (-s * t + (8 / 3 : ℝ) * t ^ 2) ^ 2) * ‖w‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    almostBilinearOp_apply_zero, almostBilinearOp_apply_one]
  ring

private lemma stoch_witness_step0_bounds (ω : StochasticOmega 2) :
    (∀ i₁ : Fin 2,
      ‖stochEagvHalf almostBilinearLocalizedOracle.comp
        (eagvAlpha almostBilinearLocalizedOracle.R (1 / 4) 0) (stdBeta 0)
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) i₁‖ ≤ 9 / 10) ∧
      ‖(stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) 1 ω).1‖ ≤ 9 / 10 ∧
      ‖(stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) 1 ω).2‖ ≤ 27 / 20 ∧
      eagvLyapunov almostBilinearLocalizedOracle.G 0
        (eagvA (eagvAlpha almostBilinearLocalizedOracle.R (1 / 4)) stdBeta)
        (eagvB stdBeta) (eagvC 100 benchmarkDelta) 1
        (stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
          (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) 1 ω).1
        (stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
          (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) 1 ω).2 ≤ 77 := by
  let O := almostBilinearLocalizedOracle
  let α₀ : ℝ := 1 / 4
  let c₀ : ℝ := 100
  let δ := benchmarkDelta
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let idx : ℕ → StochasticOmega 2 → Fin 2 × Fin 2 × Fin 2 := fun k ω ↦ ω k
  let α := eagvAlpha O.R α₀
  let A := eagvA α stdBeta
  let B := eagvB stdBeta
  let c := eagvC c₀ δ
  let st1 := stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx 1 ω
  change (∀ i₁ : Fin 2, ‖stochEagvHalf O.comp (α 0) (stdBeta 0) z₀ z₀ i₁‖ ≤ 9 / 10) ∧
      ‖st1.1‖ ≤ 9 / 10 ∧ ‖st1.2‖ ≤ 27 / 20 ∧ eagvLyapunov O.G 0 A B c 1 st1.1 st1.2 ≤ 77
  have hα0 : α 0 = 1 / 4 := eagvAlpha_zero O.R α₀
  have hα1 : α 1 = 2 / 9 := by
    dsimp only [α, O, α₀]
    rw [eagvAlpha_succ, eagvAlpha_zero, almostBilinearLocalizedOracle_R]
    norm_num
  have hA1 : A 1 = 2 / 3 := by
    dsimp only [A]
    rw [eagvA_stdBeta, hα1]
    norm_num
  have hB1 : B 1 = 2 := by
    dsimp only [B]
    rw [eagvB_stdBeta]
    norm_num
  have hc1 : c 1 = 75 := by
    dsimp only [c, c₀, δ]
    rw [eagvC_succ, eagvC_zero, benchmarkDelta_def]
    norm_num
  have hγ0 : stochEagvGamma O.K_G_bar B c δ 0 = 1 / 312 := by
    dsimp only [δ]
    rw [stochEagvGamma_def, almostBilinearLocalizedOracle_K_G_bar, hB1, hc1, benchmarkDelta_def]
    norm_num
  have hz₀_norm : ‖z₀‖ = 1 := by
    have hsq : ‖z₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [z₀]
    nlinarith [norm_nonneg z₀]
  have hf_z₀ : localizedPerturb z₀ = (1 / 30 : ℝ) • EuclideanSpace.single 0 (1 : ℝ) := by
    rw [localizedPerturb, hz₀_norm]
    norm_num
  have hG_z₀ : almostBilinearOp (4 / 3) z₀ = WithLp.toLp 2 ![4 / 3, -1] := by
    ext i
    fin_cases i <;> simp [z₀]
  have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
  have hhalf0 : stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ 0 =
      WithLp.toLp 2 ![79 / 120, 1 / 4] := by
    have hcomp0 : O.comp 0 z₀ = almostBilinearOp (4 / 3) z₀ + localizedPerturb z₀ := by
      dsimp only [O]
      rw [almostBilinearLocalizedOracle_comp]
      simp [localizedPerturb]
    rw [stochEagvHalf_def, hcomp0, hf_z₀, hG_z₀, stdBeta_def]
    ext i
    fin_cases i <;> simp [z₀]; norm_num
  have hhalf1 : stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ 1 =
      WithLp.toLp 2 ![81 / 120, 1 / 4] := by
    have hcomp1 : O.comp 1 z₀ = almostBilinearOp (4 / 3) z₀ - localizedPerturb z₀ := by
      dsimp only [O]
      rw [almostBilinearLocalizedOracle_comp]
      simp [localizedPerturb]
    rw [stochEagvHalf_def, hcomp1, hf_z₀, hG_z₀, stdBeta_def]
    ext i
    fin_cases i <;> simp [z₀]; norm_num
  have hzh : ∀ i₁ : Fin 2, ‖stochEagvHalf O.comp (α 0) (stdBeta 0) z₀ z₀ i₁‖ ≤ 9 / 10 := by
    intro i₁
    have hα_eq : α 0 = 1 / 4 := hα0
    rw [hα_eq]
    have hsq : ‖stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      rcases hfin2 i₁ with rfl | rfl
      · rw [hhalf0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
      · rw [hhalf1, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
    nlinarith [norm_nonneg (stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁)]
  have hz1_0 : ∀ i₂ : Fin 2,
      stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ 0 i₂ =
        WithLp.toLp 2 ![517 / 720, 13 / 160] := by
    intro i₂
    have hcomp2 :
        O.comp i₂ (stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ 0) =
          almostBilinearOp (4 / 3) (stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ 0) :=
      almostBilinearLocalizedOracle_comp_eq_G (by simpa [hα0] using hzh 0) i₂
    rw [stochEagvNext_def, hcomp2, hhalf0]
    ext i
    fin_cases i <;> simp [stdBeta_def, z₀] <;> norm_num
  have hz1_1 : ∀ i₂ : Fin 2,
      stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ 1 i₂ =
        WithLp.toLp 2 ![57 / 80, 41 / 480] := by
    intro i₂
    have hcomp2 :
        O.comp i₂ (stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ 1) =
          almostBilinearOp (4 / 3) (stochEagvHalf O.comp (1 / 4) (stdBeta 0) z₀ z₀ 1) :=
      almostBilinearLocalizedOracle_comp_eq_G (by simpa [hα0] using hzh 1) i₂
    rw [stochEagvNext_def, hcomp2, hhalf1]
    ext i
    fin_cases i <;> simp [stdBeta_def, z₀] <;> norm_num
  have hst1_eq :
      st1 =
        let z1 := stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ (idx 0 ω).1 (idx 0 ω).2.1
        (z1, stochEagvAnchorNext O.comp (1 / 312) z₀ z1 (idx 0 ω).2.2) := by
    dsimp only [st1]
    rw [stochEagvTrajectory_def, stochEagvIter_succ, stochEagvIter_zero]
    change (let z1 := stochEagvNext O.comp (α 0) (stdBeta 0) z₀ z₀ (idx 0 ω).1 (idx 0 ω).2.1;
      (z1, stochEagvAnchorNext O.comp (stochEagvGamma O.K_G_bar B c δ 0) z₀ z1 (idx 0 ω).2.2)) = _
    rw [hα0, hγ0]
  have hz1_norm : ∀ i₁ i₂ : Fin 2,
      ‖stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁ i₂‖ ≤ 9 / 10 := by
    intro i₁ i₂
    have hsq : ‖stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁ i₂‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by
      rcases hfin2 i₁ with rfl | rfl
      · rw [hz1_0 i₂, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
      · rw [hz1_1 i₂, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
        norm_num
    nlinarith [norm_nonneg (stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁ i₂)]
  have hV1 : eagvLyapunov O.G 0 A B c 1 st1.1 st1.2 ≤ 77 := by
    rw [hst1_eq]
    dsimp only []
    set i₁ := (idx 0 ω).1
    set i₂ := (idx 0 ω).2.1
    set i₃ := (idx 0 ω).2.2
    have hcomp3 :
        O.comp i₃ (stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁ i₂) =
          almostBilinearOp (4 / 3) (stochEagvNext O.comp (1 / 4) (stdBeta 0) z₀ z₀ i₁ i₂) :=
      almostBilinearLocalizedOracle_comp_eq_G (hz1_norm i₁ i₂) i₃
    rw [eagvLyapunov_def, hA1, hB1, hc1, stochEagvAnchorNext_def, hcomp3]
    rcases hfin2 i₁ with h0 | h1
    · rw [h0, hz1_0 i₂, almostBilinearLocalizedOracle_G]
      rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Fin.sum_univ_two, Fin.isValue, star_trivial, dotProduct,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        almostBilinearOp_apply_zero, almostBilinearOp_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, z₀]
      norm_num
    · rw [h1, hz1_1 i₂, almostBilinearLocalizedOracle_G]
      rw [zero_sub, norm_neg, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.inner_eq_star_dotProduct]
      simp only [Fin.sum_univ_two, Fin.isValue, star_trivial, dotProduct,
        PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        almostBilinearOp_apply_zero, almostBilinearOp_apply_one,
        Matrix.cons_val_zero, Matrix.cons_val_one, z₀]
      norm_num
  have hst1_norm : ‖st1.1‖ ≤ 9 / 10 := by
    rw [hst1_eq]
    exact hz1_norm (idx 0 ω).1 (idx 0 ω).2.1
  have hzBar1_norm : ‖st1.2‖ ≤ 27 / 20 := by
    have hlb := eagvLyapunov_anchor_lb_witness 1 st1.1 st1.2
    rw [zero_sub, norm_neg] at hlb
    have hV1' := hV1
    dsimp only [O, α, A, B, c, α₀, c₀, δ] at hV1'
    rw [almostBilinearLocalizedOracle_G, almostBilinearLocalizedOracle_R] at hV1'
    have hsq : ‖st1.2‖ ^ 2 ≤ (27 / 20 : ℝ) ^ 2 := by nlinarith
    nlinarith [norm_nonneg st1.2]
  exact ⟨hzh, hst1_norm, hzBar1_norm, hV1⟩

private lemma half_contract_quad (β α : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3)
    (hα0 : 3 / 16 ≤ α) (hα1 : α ≤ 1 / 4) :
    (1 - β - (4 / 3 : ℝ) * α) ^ 2 + α ^ 2 ≤ (4 / 5 - (9 / 10 : ℝ) * β) ^ 2 := by
  have h1 : 0 ≤ 1 - β - (4 / 3 : ℝ) * α := by linarith
  have h2 : 1 - β - (4 / 3 : ℝ) * α ≤ 3 / 4 - β := by linarith
  have hsq1 : (1 - β - (4 / 3 : ℝ) * α) ^ 2 ≤ (3 / 4 - β) ^ 2 := by nlinarith
  have hsq2 : α ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith
  have hpoly : (3 / 4 - β) ^ 2 + (1 / 4 : ℝ) ^ 2 ≤ (4 / 5 - (9 / 10 : ℝ) * β) ^ 2 := by
    have hdiff : (4 / 5 - (9 / 10 : ℝ) * β) ^ 2 - ((3 / 4 - β) ^ 2 + (1 / 4 : ℝ) ^ 2) =
        (3 + 12 * β - 38 * β ^ 2) / 200 := by ring
    have hpos : 0 ≤ 3 + 12 * β - 38 * β ^ 2 := by nlinarith
    linarith
  linarith

private lemma next_contract_quad (β α : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1 / 3)
    (hα0 : 3 / 16 ≤ α) (hα1 : α ≤ 1 / 4) :
    ((1 - β) * (1 - (4 / 3 : ℝ) * α) + (7 / 9 : ℝ) * α ^ 2) ^ 2 +
        (-(1 - β) * α + (8 / 3 : ℝ) * α ^ 2) ^ 2 ≤
      (4 / 5 - (3 / 4 : ℝ) * β) ^ 2 := by
  set s := 1 - β
  have hs0 : 2 / 3 ≤ s := by dsimp only [s]; linarith
  have hs1 : s ≤ 1 := by dsimp only [s]; linarith
  have ha_nonneg : 0 ≤ s * (1 - (4 / 3 : ℝ) * α) + (7 / 9 : ℝ) * α ^ 2 := by
    have h1 : 0 ≤ 1 - (4 / 3 : ℝ) * α := by linarith
    nlinarith [sq_nonneg α]
  have ha_le : s * (1 - (4 / 3 : ℝ) * α) + (7 / 9 : ℝ) * α ^ 2 ≤ (3 / 4 : ℝ) * s + 7 / 256 := by
    have hdiff :
        (3 / 4 : ℝ) * s + 7 / 256 - (s * (1 - (4 / 3 : ℝ) * α) + (7 / 9 : ℝ) * α ^ 2) =
          (α - 3 / 16) * ((4 / 3 : ℝ) * s - (7 / 9 : ℝ) * (α + 3 / 16)) := by ring
    have hfac : 0 ≤ (4 / 3 : ℝ) * s - (7 / 9 : ℝ) * (α + 3 / 16) := by linarith
    have hmul : 0 ≤ (α - 3 / 16) * ((4 / 3 : ℝ) * s - (7 / 9 : ℝ) * (α + 3 / 16)) :=
      mul_nonneg (by linarith) hfac
    linarith
  have hb_nonpos : -(s * α) + (8 / 3 : ℝ) * α ^ 2 ≤ 0 := by
    have hfac : (8 / 3 : ℝ) * α - s ≤ 0 := by linarith
    have heq : -(s * α) + (8 / 3 : ℝ) * α ^ 2 = α * ((8 / 3 : ℝ) * α - s) := by ring
    rw [heq]
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith) hfac
  have hb_ge : -(3 / 16 : ℝ) * s + 3 / 32 ≤ -(s * α) + (8 / 3 : ℝ) * α ^ 2 := by
    have hdiff :
        -(s * α) + (8 / 3 : ℝ) * α ^ 2 - (-(3 / 16 : ℝ) * s + 3 / 32) =
          (α - 3 / 16) * ((8 / 3 : ℝ) * (α + 3 / 16) - s) := by ring
    have hfac : 0 ≤ (8 / 3 : ℝ) * (α + 3 / 16) - s := by linarith
    have hmul : 0 ≤ (α - 3 / 16) * ((8 / 3 : ℝ) * (α + 3 / 16) - s) :=
      mul_nonneg (by linarith) hfac
    linarith
  have hsq_a : (s * (1 - (4 / 3 : ℝ) * α) + (7 / 9 : ℝ) * α ^ 2) ^ 2 ≤
      (199 / 256 - (3 / 4 : ℝ) * β) ^ 2 := by
    have hle : s * (1 - (4 / 3 : ℝ) * α) + (7 / 9 : ℝ) * α ^ 2 ≤ 199 / 256 - (3 / 4 : ℝ) * β := by
      dsimp only [s] at ha_le
      linarith
    nlinarith
  have hsq_b : (-s * α + (8 / 3 : ℝ) * α ^ 2) ^ 2 ≤ (3 / 32 - (3 / 16 : ℝ) * β) ^ 2 := by
    have hge' : -(3 / 32 - (3 / 16 : ℝ) * β) ≤ -s * α + (8 / 3 : ℝ) * α ^ 2 := by
      dsimp only [s] at hb_ge
      linarith
    have hle' : -s * α + (8 / 3 : ℝ) * α ^ 2 ≤ 0 := by linarith
    nlinarith
  have hpoly :
      (199 / 256 - (3 / 4 : ℝ) * β) ^ 2 + (3 / 32 - (3 / 16 : ℝ) * β) ^ 2 ≤
        (4 / 5 - (3 / 4 : ℝ) * β) ^ 2 := by
    have hdiff :
        (4 / 5 - (3 / 4 : ℝ) * β) ^ 2 -
            ((199 / 256 - (3 / 4 : ℝ) * β) ^ 2 + (3 / 32 - (3 / 16 : ℝ) * β) ^ 2) =
          44151 / 1638400 + (3 / 2560 : ℝ) * β - (9 / 256 : ℝ) * β ^ 2 := by
      ring
    have hsq_le : β ^ 2 ≤ 1 / 9 := by nlinarith
    linarith
  have heq : -(1 - β) * α + (8 / 3 : ℝ) * α ^ 2 = -s * α + (8 / 3 : ℝ) * α ^ 2 := rfl
  rw [heq]
  linarith

private lemma stoch_witness_ind_step {k : ℕ} (hk : 1 ≤ k)
    {z zBar : EuclideanSpace ℝ (Fin 2)} (hz : ‖z‖ ≤ 9 / 10) (hzBar : ‖zBar‖ ≤ 27 / 20)
    (hV : eagvLyapunov (almostBilinearOp (4 / 3)) 0
      (eagvA (eagvAlpha 2 (1 / 4)) stdBeta) (eagvB stdBeta) (eagvC 100 benchmarkDelta)
      k z zBar ≤ 77) (i₁ i₂ i₃ : Fin 2) :
    let O := almostBilinearLocalizedOracle
    let α := eagvAlpha O.R (1 / 4)
    let A := eagvA α stdBeta
    let B := eagvB stdBeta
    let c := eagvC 100 benchmarkDelta
    let γ := stochEagvGamma O.K_G_bar B c benchmarkDelta
    let zh := stochEagvHalf O.comp (α k) (stdBeta k) z zBar i₁
    let zn := stochEagvNext O.comp (α k) (stdBeta k) z zBar i₁ i₂
    let zbn := stochEagvAnchorNext O.comp (γ k) zBar zn i₃
    ‖zh‖ ≤ 9 / 10 ∧ ‖zn‖ ≤ 9 / 10 ∧ ‖zbn‖ ≤ 27 / 20 ∧
      eagvLyapunov O.G 0 A B c (k + 1) zn zbn ≤ 77 := by
  intro O α A B c γ zh zn zbn
  have hαk := alpha_mem_Icc_witness k
  have hβk0 : 0 ≤ stdBeta k := (stdBeta_pos k).le
  have hβk1 : stdBeta k ≤ 1 / 3 := by
    rw [stdBeta_def, one_div_le_one_div (by positivity) (by norm_num)]
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcomp1 : O.comp i₁ z = almostBilinearOp (4 / 3) z :=
    almostBilinearLocalizedOracle_comp_eq_G hz i₁
  have hzh_eq : zh = ((1 - stdBeta k) • z - α k • almostBilinearOp (4 / 3) z) +
      stdBeta k • zBar := by
    dsimp only [zh]
    rw [stochEagvHalf_def, hcomp1]
    module
  have hzh1_norm :
      ‖(1 - stdBeta k) • z - α k • almostBilinearOp (4 / 3) z‖ ≤
        (4 / 5 - (9 / 10 : ℝ) * stdBeta k) * (9 / 10) := by
    have hquad := half_contract_quad (stdBeta k) (α k) hβk0 hβk1 hαk.1 hαk.2
    have hcoef_nonneg : 0 ≤ 4 / 5 - (9 / 10 : ℝ) * stdBeta k := by linarith
    have hsq :
        ‖(1 - stdBeta k) • z - α k • almostBilinearOp (4 / 3) z‖ ^ 2 ≤
          ((4 / 5 - (9 / 10 : ℝ) * stdBeta k) * (9 / 10)) ^ 2 := by
      rw [norm_sub_smul_almostBilinearOp_sq]
      have hzsq : ‖z‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg z]
      calc ((1 - stdBeta k - 4 / 3 * α k) ^ 2 + α k ^ 2) * ‖z‖ ^ 2
          ≤ (4 / 5 - 9 / 10 * stdBeta k) ^ 2 * (9 / 10) ^ 2 :=
            mul_le_mul hquad hzsq (sq_nonneg _) (sq_nonneg _)
        _ = ((4 / 5 - 9 / 10 * stdBeta k) * (9 / 10)) ^ 2 := by ring
    nlinarith [norm_nonneg ((1 - stdBeta k) • z - α k • almostBilinearOp (4 / 3) z)]
  have hzh_norm : ‖zh‖ ≤ 9 / 10 := by
    rw [hzh_eq]
    have htri := norm_add_le ((1 - stdBeta k) • z - α k • almostBilinearOp (4 / 3) z)
      (stdBeta k • zBar)
    have hbar_term : ‖stdBeta k • zBar‖ ≤ stdBeta k * (27 / 20) := by
      rw [norm_smul, Real.norm_of_nonneg hβk0]
      exact mul_le_mul_of_nonneg_left hzBar hβk0
    linarith
  have hcomp2 : O.comp i₂ zh = almostBilinearOp (4 / 3) zh :=
    almostBilinearLocalizedOracle_comp_eq_G hzh_norm i₂
  have hG_lin : ∀ a b : ℝ, ∀ u v : EuclideanSpace ℝ (Fin 2),
      almostBilinearOp (4 / 3) (a • u + b • v) =
        a • almostBilinearOp (4 / 3) u + b • almostBilinearOp (4 / 3) v := by
    intro a b u v
    ext i; fin_cases i <;> simp <;> ring
  have hG_sub : ∀ u v : EuclideanSpace ℝ (Fin 2),
      almostBilinearOp (4 / 3) (u - v) =
        almostBilinearOp (4 / 3) u - almostBilinearOp (4 / 3) v := by
    intro u v
    ext i; fin_cases i <;> simp <;> ring
  have hG_smul : ∀ c : ℝ, ∀ u : EuclideanSpace ℝ (Fin 2),
      almostBilinearOp (4 / 3) (c • u) = c • almostBilinearOp (4 / 3) u := by
    intro c u
    ext i; fin_cases i <;> simp <;> ring
  have hzn_eq :
      zn =
        ((1 - stdBeta k) • z - ((1 - stdBeta k) * α k) • almostBilinearOp (4 / 3) z +
            α k ^ 2 • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) z)) +
          stdBeta k • (zBar - α k • almostBilinearOp (4 / 3) zBar) := by
    have hzh_simp : zh =
      ((1 - stdBeta k) • z + stdBeta k • zBar) - α k • almostBilinearOp (4 / 3) z := by
      rw [hzh_eq]; module
    have hGzh :
        almostBilinearOp (4 / 3) zh =
          (1 - stdBeta k) • almostBilinearOp (4 / 3) z +
            stdBeta k • almostBilinearOp (4 / 3) zBar -
            α k • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) z) := by
      rw [hzh_simp, hG_sub, hG_lin, hG_smul]
    dsimp only [zn]
    rw [stochEagvNext_def, hcomp2, hGzh]
    module
  have hzn1_norm :
      ‖(1 - stdBeta k) • z - ((1 - stdBeta k) * α k) • almostBilinearOp (4 / 3) z +
          α k ^ 2 • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) z)‖ ≤
        (4 / 5 - (3 / 4 : ℝ) * stdBeta k) * (9 / 10) := by
    have hquad := next_contract_quad (stdBeta k) (α k) hβk0 hβk1 hαk.1 hαk.2
    have hcoef_nonneg : 0 ≤ 4 / 5 - (3 / 4 : ℝ) * stdBeta k := by linarith
    have hzsq : ‖z‖ ^ 2 ≤ (9 / 10 : ℝ) ^ 2 := by nlinarith [norm_nonneg z]
    have hsq :
        ‖(1 - stdBeta k) • z - ((1 - stdBeta k) * α k) • almostBilinearOp (4 / 3) z +
            α k ^ 2 • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) z)‖ ^ 2 ≤
          ((4 / 5 - (3 / 4 : ℝ) * stdBeta k) * (9 / 10)) ^ 2 := by
      rw [norm_eagv_step_quad_sq]
      calc (((1 - stdBeta k) * (1 - 4 / 3 * α k) + 7 / 9 * α k ^ 2) ^ 2 +
              (-(1 - stdBeta k) * α k + 8 / 3 * α k ^ 2) ^ 2) * ‖z‖ ^ 2
          ≤ (4 / 5 - 3 / 4 * stdBeta k) ^ 2 * (9 / 10) ^ 2 :=
            mul_le_mul hquad hzsq (sq_nonneg _) (sq_nonneg _)
        _ = ((4 / 5 - 3 / 4 * stdBeta k) * (9 / 10)) ^ 2 := by ring
    nlinarith [norm_nonneg ((1 - stdBeta k) • z -
      ((1 - stdBeta k) * α k) • almostBilinearOp (4 / 3) z +
      α k ^ 2 • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) z))]
  have hzn2_norm : ‖zBar - α k • almostBilinearOp (4 / 3) zBar‖ ≤ (4 / 5 : ℝ) * (27 / 20) := by
    have hquad := half_contract_quad 0 (α k) le_rfl (by norm_num) hαk.1 hαk.2
    have hquad' : (1 - (4 / 3 : ℝ) * α k) ^ 2 + α k ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by linarith
    have hsq : ‖zBar - α k • almostBilinearOp (4 / 3) zBar‖ ^ 2 ≤
        ((4 / 5 : ℝ) * (27 / 20)) ^ 2 := by
      have h1 : ‖(1 : ℝ) • zBar - α k • almostBilinearOp (4 / 3) zBar‖ ^ 2 =
          ((1 - (4 / 3 : ℝ) * α k) ^ 2 + α k ^ 2) * ‖zBar‖ ^ 2 :=
        norm_sub_smul_almostBilinearOp_sq 1 (α k) zBar
      rw [one_smul] at h1
      rw [h1]
      have hzbsq : ‖zBar‖ ^ 2 ≤ (27 / 20 : ℝ) ^ 2 := by nlinarith [norm_nonneg zBar]
      calc ((1 - 4 / 3 * α k) ^ 2 + α k ^ 2) * ‖zBar‖ ^ 2
          ≤ (4 / 5 : ℝ) ^ 2 * (27 / 20 : ℝ) ^ 2 :=
            mul_le_mul hquad' hzbsq (sq_nonneg _) (by norm_num)
        _ = ((4 / 5 : ℝ) * (27 / 20)) ^ 2 := by ring
    nlinarith [norm_nonneg (zBar - α k • almostBilinearOp (4 / 3) zBar)]
  have hzn_norm : ‖zn‖ ≤ 9 / 10 := by
    rw [hzn_eq]
    have htri := norm_add_le
      ((1 - stdBeta k) • z - ((1 - stdBeta k) * α k) • almostBilinearOp (4 / 3) z +
        α k ^ 2 • almostBilinearOp (4 / 3) (almostBilinearOp (4 / 3) z))
      (stdBeta k • (zBar - α k • almostBilinearOp (4 / 3) zBar))
    have hbar_term : ‖stdBeta k • (zBar - α k • almostBilinearOp (4 / 3) zBar)‖ ≤
        stdBeta k * ((4 / 5 : ℝ) * (27 / 20)) := by
      rw [norm_smul, Real.norm_of_nonneg hβk0]
      exact mul_le_mul_of_nonneg_left hzn2_norm hβk0
    linarith
  have hcomp3 : O.comp i₃ zn = almostBilinearOp (4 / 3) zn :=
    almostBilinearLocalizedOracle_comp_eq_G hzn_norm i₃
  have hzn_det : zn = detEagvNext (almostBilinearOp (4 / 3)) α stdBeta k z zBar := by
    have hzh_val : zh = z + stdBeta k • (zBar - z) - α k • almostBilinearOp (4 / 3) z := by
      dsimp only [zh]
      rw [stochEagvHalf_def, hcomp1]
    dsimp only [zn]
    rw [stochEagvNext_def, hcomp2, hzh_val, detEagvNext_def, detEagvHalf_def]
  have hzbn_det : zbn = detEagvAnchorNext (almostBilinearOp (4 / 3)) γ k zn zBar := by
    dsimp only [zbn]
    rw [stochEagvAnchorNext_def, hcomp3, detEagvAnchorNext_def]
  have hV_next : eagvLyapunov O.G 0 A B c (k + 1) zn zbn ≤ 77 := by
    have hα₀_wide : (1 / 4 : ℝ) ∈ Set.Ioo 0 (3 / (4 * (2 : ℝ))) := by norm_num
    have hα_gen : eagvGenAlpha 2 (1 / 4) stdBeta = α :=
      funext (eagvGenAlpha_stdBeta_eq_eagvAlpha (by norm_num) hα₀_wide)
    have hγ_mem :
        γ k ∈ Set.Icc 0 (eagvGamma (eagvB stdBeta) (eagvC 100 benchmarkDelta) benchmarkDelta k)
          := by
      have hBk1 : 0 < B (k + 1) := eagvB_pos (fun j ↦ (stdBeta_mem_Ioo j).2) (k + 1)
      have hck1 : 0 < c (k + 1) :=
        eagvC_pos (by norm_num) (fun j ↦ (benchmarkDelta_pos j).le) (k + 1)
      have hδk : 0 < benchmarkDelta k := benchmarkDelta_pos k
      have hKG : 1 ≤ O.K_G_bar := O.one_le_K_G_bar
      refine ⟨?_, ?_⟩
      · dsimp only [γ]; rw [stochEagvGamma_def]; positivity
      · dsimp only [γ]; rw [stochEagvGamma_def, eagvGamma_def]
        refine div_le_div_of_nonneg_left hBk1.le (by positivity) ?_
        have hmul : c (k + 1) * 1 ≤ c (k + 1) * O.K_G_bar :=
          mul_le_mul_of_nonneg_left hKG hck1.le
        rw [mul_one] at hmul
        exact mul_le_mul_of_nonneg_right hmul (by positivity)
    have hdesc := eagvLyapunov_succ_le_of_gamma_mem_Icc (G := almostBilinearOp (4 / 3))
      (R := 2) (α₀ := 1 / 4) (β := stdBeta) (c₀ := 100) (δ := benchmarkDelta) (γ := γ) (k := k)
      (by norm_num) stdBeta_mem_Ioo
      (by rw [hα_gen]; exact eagvAlpha_mem_Ioo_inv (by norm_num) hα₀_wide k)
      (by norm_num) benchmarkDelta_pos hγ_mem
      O.hmono O.hlip 0 z zBar
    dsimp only at hdesc
    rw [hα_gen, ← hzn_det, ← hzbn_det] at hdesc
    change eagvLyapunov (almostBilinearOp (4 / 3)) 0 A B c (k + 1) zn zbn ≤ 77
    exact hdesc.trans hV
  have hzbn_norm : ‖zbn‖ ≤ 27 / 20 := by
    have hlb := eagvLyapunov_anchor_lb_witness (k + 1) zn zbn
    rw [zero_sub, norm_neg] at hlb
    have hV' : eagvLyapunov (almostBilinearOp (4 / 3)) 0 A B c (k + 1) zn zbn ≤ 77 := hV_next
    dsimp only [O, α, A, B, c] at hV'
    rw [almostBilinearLocalizedOracle_R] at hV'
    have hsq : ‖zbn‖ ^ 2 ≤ (27 / 20 : ℝ) ^ 2 := by nlinarith
    nlinarith [norm_nonneg zbn]
  exact ⟨hzh_norm, hzn_norm, hzbn_norm, hV_next⟩

private lemma stoch_witness_traj_bounds (ω : StochasticOmega 2) :
    (∀ k : ℕ, 1 ≤ k →
      ‖(stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
        (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) k ω).1‖ ≤ 9 / 10) ∧
      (∀ k : ℕ, ∀ i₁ : Fin 2,
        ‖stochEagvHalf almostBilinearLocalizedOracle.comp
          (eagvAlpha almostBilinearLocalizedOracle.R (1 / 4) k) (stdBeta k)
          (stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
            (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) k ω).1
          (stochEagvTrajectory almostBilinearLocalizedOracle (1 / 4) 100 benchmarkDelta
            (WithLp.toLp 2 ![1, 0]) (WithLp.toLp 2 ![1, 0]) (fun k ω ↦ ω k) k ω).2 i₁‖ ≤
          9 / 10) := by
  let O := almostBilinearLocalizedOracle
  let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let idx : ℕ → StochasticOmega 2 → Fin 2 × Fin 2 × Fin 2 := fun k ω ↦ ω k
  let st := stochEagvTrajectory O (1 / 4) 100 benchmarkDelta z₀ z₀ idx
  let α := eagvAlpha O.R (1 / 4)
  let A := eagvA α stdBeta
  let B := eagvB stdBeta
  let c := eagvC 100 benchmarkDelta
  let α₀ : ℝ := 1 / 4
  let δ := benchmarkDelta
  change (∀ k : ℕ, 1 ≤ k → ‖(st k ω).1‖ ≤ 9 / 10) ∧
      (∀ k : ℕ, ∀ i₁ : Fin 2,
        ‖stochEagvHalf O.comp (α k) (stdBeta k) (st k ω).1 (st k ω).2 i₁‖ ≤ 9 / 10)
  have hmain : ∀ k : ℕ, 1 ≤ k →
      ‖(st k ω).1‖ ≤ 9 / 10 ∧ ‖(st k ω).2‖ ≤ 27 / 20 ∧
        eagvLyapunov O.G 0 A B c k (st k ω).1 (st k ω).2 ≤ 77 := by
    intro k hk
    induction k with
    | zero => omega
    | succ m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · obtain ⟨_, h1, h2, hV⟩ := stoch_witness_step0_bounds ω
        exact ⟨h1, h2, hV⟩
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
        obtain ⟨hzm, hzbar, hVm⟩ := ih hm1
        have hstep := stoch_witness_ind_step hm1 hzm hzbar hVm
          (idx m ω).1 (idx m ω).2.1 (idx m ω).2.2
        have heq : st (m + 1) ω =
            (stochEagvNext O.comp (α m) (stdBeta m) (st m ω).1 (st m ω).2
                (idx m ω).1 (idx m ω).2.1,
              stochEagvAnchorNext O.comp
                (stochEagvGamma O.K_G_bar B c δ m) (st m ω).2
                (stochEagvNext O.comp (α m) (stdBeta m) (st m ω).1 (st m ω).2
                  (idx m ω).1 (idx m ω).2.1)
                (idx m ω).2.2) := by
          dsimp only [st]
          rw [stochEagvTrajectory_def, stochEagvIter_succ]
        rw [heq]
        exact ⟨hstep.2.1, hstep.2.2.1, hstep.2.2.2⟩
  refine ⟨fun k hk ↦ (hmain k hk).1, fun k i₁ ↦ ?_⟩
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : st 0 ω = (z₀, z₀) := by
      dsimp only [st]
      rw [stochEagvTrajectory_def, stochEagvIter_zero]
    rw [h0]
    exact (stoch_witness_step0_bounds ω).1 i₁
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
    obtain ⟨hz, hzbar, hV⟩ := hmain k hk1
    exact (stoch_witness_ind_step hk1 hz hzbar hV i₁ 0 0).1

/-- **Joint non-degenerate intended-domain inhabitation witness for stochastic moving-anchor
EAG-V**: on `StochasticOmega 2` with `almostBilinearLocalizedOracle` (`N = 2`, `R = 2`,
`K_G_bar = 52 / 25`), `α₀ = 1 / 4 ∈ (0, eagvEta 2 (52 / 25))`, `c₀ = 100`, `δ = benchmarkDelta`,
and `z₀ = z̄₀ = (1, 0) ≠ 0`, `z^* = 0`, all hypotheses of the repaired Theorems 4.8 and 4.9 hold
simultaneously on a strongly monotone operator with strictly positive initial operator norm
`‖G(z₀)‖² = 25 / 9` and strictly positive initial oracle variance `oracleVar O z₀ = 1 / 900`. -/
theorem stochastic_eagv_intended_domain_witness :
    let O := almostBilinearLocalizedOracle
    let α₀ : ℝ := 1 / 4
    let c₀ : ℝ := 100
    let δ := benchmarkDelta
    let z₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let idx : ℕ → StochasticOmega 2 → Fin 2 × Fin 2 × Fin 2 := fun k ω ↦ ω k
    let μ := stochasticOmegaMeasure 2
    z₀ ≠ 0 ∧
      IsProbabilityMeasure μ ∧
      IsIIDUniformTriples idx μ ∧
      oracleVar O z₀ = 1 / 900 ∧
      ‖O.G z₀‖ ^ 2 = 25 / 9 ∧
      α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar) ∧
      1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀ ∧
      Summable (fun k ↦ Real.log (1 + δ k)) ∧
      SatisfiesSummabilityCondition O α₀ c₀ δ z₀ z₀ idx 1 1 ∧
      (∀ᵐ ω ∂μ, ∃ v ≥ 0,
        Filter.Tendsto (fun k ↦ stochEagvLyapunovProc O 0 α₀ c₀ δ z₀ z₀ idx k ω)
          Filter.atTop (𝓝 v)) ∧
      ∀ k : ℕ,
        ∫ ω, ‖O.G (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1‖ ^ 2 ∂μ ≤
          4 * ((α₀ * O.R ^ 2 + c₀) * ‖z₀ - 0‖ ^ 2 +
                α₀ * (1 + 4 * α₀ * O.R) * (1 + 1) *
                  ∑ j ∈ Finset.range k, (1 : ℝ) / ((j : ℝ) + 1) ^ 2) /
              (eagvAlphaInf O.R α₀ * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  intro O α₀ c₀ δ z₀ idx μ
  have hz₀_ne : z₀ ≠ 0 := by
    intro h
    have h0 : z₀ 0 = 0 := by rw [h]; rfl
    norm_num [z₀] at h0
  have hprob : IsProbabilityMeasure μ := inferInstance
  have hidx : IsIIDUniformTriples idx μ := isIIDUniformTriples_stochasticOmega 2
  have hz₀_norm : ‖z₀‖ = 1 := by
    have hsq : ‖z₀‖ ^ 2 = 1 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [z₀]
    nlinarith [norm_nonneg z₀]
  have hvar0 : oracleVar O z₀ = 1 / 900 := by
    have hf_sq : ‖localizedPerturb z₀‖ ^ 2 = 1 / 900 := by
      rw [norm_localizedPerturb, hz₀_norm]
      norm_num
    rw [oracleVar_def, Fin.sum_univ_two]
    dsimp only [O]
    rw [almostBilinearLocalizedOracle_comp, almostBilinearLocalizedOracle_comp,
      almostBilinearLocalizedOracle_G]
    change (2 : ℝ)⁻¹ *
        (‖(almostBilinearOp (4 / 3) z₀ + localizedPerturb z₀) - almostBilinearOp (4 / 3) z₀‖ ^ 2 +
          ‖(almostBilinearOp (4 / 3) z₀ - localizedPerturb z₀) - almostBilinearOp (4 / 3) z₀‖ ^ 2) =
      1 / 900
    simp only [add_sub_cancel_left, sub_sub_cancel_left, norm_neg, hf_sq]
    norm_num
  have hG0_sq : ‖O.G z₀‖ ^ 2 = 25 / 9 := by
    rw [almostBilinearLocalizedOracle_G, norm_almostBilinearOp_four_thirds, hz₀_norm]
    norm_num
  have hα₀_mem : α₀ ∈ Set.Ioo 0 (eagvEta O.R O.K_G_bar) :=
    almostBilinearLocalizedOracle_quarter_mem
  have hcα : 1 ≤ eagvCInf c₀ δ * eagvAlphaInf O.R α₀ := by
    have hc_lb : (50 : ℝ) ≤ eagvCInf c₀ δ := by
      have h := half_mul_le_eagvCInf_benchmarkDelta (c₀ := c₀) (by norm_num)
      dsimp only [c₀, δ] at h ⊢
      linarith
    have hα_lb : (3 / 16 : ℝ) ≤ eagvAlphaInf O.R α₀ := by
      have hα₀_wide : α₀ ∈ Set.Ioo 0 (3 / (4 * O.R)) := by
        rw [almostBilinearLocalizedOracle_R]
        norm_num [α₀]
      have h := (normal_alpha_lemma O.hR_pos hα₀_wide).2.1
      rw [almostBilinearLocalizedOracle_R] at h
      dsimp only [α₀] at h
      norm_num at h
      exact h
    nlinarith
  have hlog : Summable (fun k ↦ Real.log (1 + δ k)) := summable_log_one_add_benchmarkDelta
  have hsumm : SatisfiesSummabilityCondition O α₀ c₀ δ z₀ z₀ idx 1 1 := by
    refine ⟨zero_lt_one, zero_lt_one, fun k ω ↦ ?_, fun k ω ↦ ?_⟩
    · rcases eq_or_ne k 0 with rfl | hk
      · have h0 : stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx 0 ω = (z₀, z₀) := by
          rw [stochEagvTrajectory_def, stochEagvIter_zero]
        dsimp only []
        rw [h0]
        dsimp only [O]
        rw [almostBilinearLocalizedOracle_C_G, hz₀_norm,
          ite_eq_right_iff.mpr (by intro h; exfalso; linarith), hG0_sq]
        norm_num
      · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
        have hz := (stoch_witness_traj_bounds ω).1 k hk1
        dsimp only [O, α₀, c₀, δ, z₀, idx]
        rw [almostBilinearLocalizedOracle_C_G,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h hz)), sub_self, zero_mul]
        positivity
    · have hhalf := (stoch_witness_traj_bounds ω).2 k
      have hsum0 :
          (∑ i₁ : Fin 2,
            let zh := stochEagvHalf O.comp (eagvAlpha O.R α₀ k) (stdBeta k)
              (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).1
              (stochEagvTrajectory O α₀ c₀ δ z₀ z₀ idx k ω).2 i₁
            (O.C_G zh - 1) * ‖O.G zh‖ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun i₁ _ ↦ ?_
        dsimp only [O, α₀, c₀, δ, z₀, idx]
        rw [almostBilinearLocalizedOracle_C_G,
          ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hhalf i₁))), sub_self, zero_mul]
      dsimp only []
      rw [hsum0, mul_zero]
      positivity
  have hG0 : O.G 0 = 0 := by
    rw [almostBilinearLocalizedOracle_G, almostBilinearOp_eq_zero_iff]
  have has := stochastic_lyapunov_convergence_repaired O hα₀_mem (by norm_num)
    benchmarkDelta_pos hcα hG0 z₀ z₀ hidx hsumm
  have hrate := stochastic_eagv_convergence_rate_of_summabilityCondition O hα₀_mem (by norm_num)
    benchmarkDelta_pos hcα hG0 z₀ hidx hsumm
  exact ⟨hz₀_ne, hprob, hidx, hvar0, hG0_sq, hα₀_mem, hcα, hlog, hsumm, has, hrate⟩

end Witness

end Papers.arxiv_2506_07290

end
