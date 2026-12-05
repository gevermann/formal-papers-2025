module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Definitions and Geometric Preliminaries for Limsup Sets of Annuli

This module formalizes the Diophantine approximation sets, geometric shells, dimension formulas,
and structural decompositions for limsup sets of annuli on `[0, 1]^n` (`Set.Icc 0 1` in
`Fin n → ℝ`), where `‖·‖` is the canonical maximum norm on `Fin n → ℝ`.

## Main declarations

- **Rational centers and max-norm annular approximation**:
  `Papers.arxiv_2502_09807.ratPoint`, `Papers.arxiv_2502_09807.psiApproxSet`,
  `Papers.arxiv_2502_09807.maxNormAnnulus`, `Papers.arxiv_2502_09807.annulusApproxSet`,
  `Papers.arxiv_2502_09807.annulusApproxSet_subset_psiApproxSet`,
  `Papers.arxiv_2502_09807.annulusApproxSet_eq_limsup_biUnion`,
  `Papers.arxiv_2502_09807.annulusApproxSet_eq_limsup_nonneg_norm_le`,
  `Papers.arxiv_2502_09807.annulusDimFormula`, `Papers.arxiv_2502_09807.annulusDim_regime_iff`,
  `Papers.arxiv_2502_09807.tendsto_annulusDimFormula_atTop`,
  `Papers.arxiv_2502_09807.annulusDimFormula_eq_of_ge`.
- **Exact approximation sets**:
  `Papers.arxiv_2502_09807.exactApproxSet`,
  `Papers.arxiv_2502_09807.mem_exactApproxSet_iff_exists_tendsto_one`,
  `Papers.arxiv_2502_09807.rateExactApproxSet`,
  `Papers.arxiv_2502_09807.rateExactApproxSet_subset_exactApproxSet`,
  `Papers.arxiv_2502_09807.dimH_rateExactApproxSet_le_exactApproxSet`,
  `Papers.arxiv_2502_09807.rateExactApproxSet_one_sub_subset_annulusApproxSet`.
- **Quasi-annuli between `L^∞` and `L^ρ` norms**:
  `Papers.arxiv_2502_09807.lpQuasiNorm`, `Papers.arxiv_2502_09807.lpQuasiNorm_eq_norm_toLp`,
  `Papers.arxiv_2502_09807.lpQuasiNorm_le_rpow_card_mul_norm`,
  `Papers.arxiv_2502_09807.lpOpenBall`, `Papers.arxiv_2502_09807.lpClosedBall`,
  `Papers.arxiv_2502_09807.normQuasiAnnulus`, `Papers.arxiv_2502_09807.normAnnulusApproxSet`,
  `Papers.arxiv_2502_09807.normAnnulusApproxSet_eq_limsup_biUnion`,
  `Papers.arxiv_2502_09807.normExactApproxSet`,
  `Papers.arxiv_2502_09807.ball_shifted_subset_normQuasiAnnulus`,
  `Papers.arxiv_2502_09807.normAnnulusApproxSet_dim_one_eq_empty`,
  `Papers.arxiv_2502_09807.dimH_normAnnulusApproxSet_dim_one_counterexample`,
  `Papers.arxiv_2502_09807.normAnnulusApproxSet_top_eq_empty`,
  `Papers.arxiv_2502_09807.dimH_normAnnulusApproxSet_top`,
  `Papers.arxiv_2502_09807.not_subset_normQuasiAnnulus_paper_offset`.
- **Rectangular annuli, perturbed approximation, and shifted hyperrectangles**:
  `Papers.arxiv_2502_09807.rectAnnulus`, `Papers.arxiv_2502_09807.rectAnnulusApproxSet`,
  `Papers.arxiv_2502_09807.rectAnnulusApproxSet_eq_limsup_biUnion`,
  `Papers.arxiv_2502_09807.rectAnnulusApproxSet_const_eq`,
  `Papers.arxiv_2502_09807.rectAnnulusTau`, `Papers.arxiv_2502_09807.rectAnnulusDimForCoord`,
  `Papers.arxiv_2502_09807.rectAnnulusDimFormula`,
  `Papers.arxiv_2502_09807.rectAnnulusDimFormula_const_eq`,
  `Papers.arxiv_2502_09807.perturbedApproxSet`,
  `Papers.arxiv_2502_09807.norm_smul_sub_add_lt_iff_mem_ball`,
  `Papers.arxiv_2502_09807.shiftedRectPos`, `Papers.arxiv_2502_09807.shiftedRectNeg`,
  `Papers.arxiv_2502_09807.shiftedRectLevelPos`,
  `Papers.arxiv_2502_09807.shiftedRectLevelNeg`,
  `Papers.arxiv_2502_09807.shiftedRectApproxSet`,
  `Papers.arxiv_2502_09807.shiftedRectApproxSet_subset_rectAnnulusApproxSet`,
  `Papers.arxiv_2502_09807.rectAnnulus_eq_iUnion_shiftedRect`.

## Source correspondence

- `main.tex` (`arXiv:2502.09807`):
  - Section 1, lines 25–96: `W_n(ψ)`, `W_n(ψ, φ)`, `A(x; r₁, r₂)`,
    `Exact_n(ψ)`, `Exact_n(f, ψ)`, and exponent threshold/limit identities.
  - Subsection 1.1, lines 101–141 and Section 2, lines 257–264:
    `W_n(ψ, ‖·‖, ‖·‖_ρ)`, `A^{ρ₁}_{ρ₂}(x; r)`, `Exact^*_n(ψ, ‖·‖, ‖·‖_ρ)`, and inscribed
    shifted max-norm balls inside `A^∞_ρ(c; r)`.
  - Subsection 1.2, lines 163–204: `A_{p,q}(Ψ, Φ)`, `W_n(Ψ, Φ)`, `τ_{k(j)}`, and specialization
    to isotropic exponents.
  - Section 2, lines 217–223: `W^γ_n(ψ)`.
  - Section 4, lines 554–606: `R^{j,±}_{p,q}(Ψ, Φ)`, `R^{j,±}_q(Ψ, Φ)`,
    `\widetilde{W}^j_n(Ψ, Φ)`, inclusion in `W_n(Ψ, Φ)`, and decomposition of `A_{p,q}(Ψ, Φ)`.

## Formalization Notes

- In Subsection 1.1 (`\label{eucildean norm}`, lines 118–123) and Section 2 (lines 257–264),
  three statement/proof discrepancies arise if `n`, `ρ`, and the shifted-ball parameters are read
  without restriction:
  1. When `n = 1` and `0 < ρ`, `‖y‖_ρ = |y_0| = ‖y‖` on `ℝ¹`, so `W_1(ψ, ‖·‖, ‖·‖_ρ) = ∅` has
     Hausdorff dimension `0` rather than `(1 + 1) / (1 + τ_ψ)`
     (`Papers.arxiv_2502_09807.normAnnulusApproxSet_dim_one_eq_empty`,
     `Papers.arxiv_2502_09807.dimH_normAnnulusApproxSet_dim_one_counterexample`).
  2. When `ρ = ∞`, `‖y‖_∞ = ‖y‖`, so `W_n(ψ, ‖·‖, ‖·‖_∞) = ∅` (`2 ≤ n` and `0 < ρ < ∞` are
     required; see `Papers.arxiv_2502_09807.normAnnulusApproxSet_top_eq_empty`).
  3. On line 259, the displayed shifted ball uses coordinate offset `r (n^{1/ρ} + n^{-1/ρ}) / 2`
     and radius `r (n^{1/ρ} - n^{-1/ρ})`, which places its center outside `B_∞(c, r)` whenever
     `2 ≤ n` and `0 < ρ < ∞` (`Papers.arxiv_2502_09807.not_subset_normQuasiAnnulus_paper_offset`).
     Replacing `n^{1/ρ}` by `1` and dividing the radius by `2` yields offset
     `r (1 + n^{-1/ρ}) / 2` and positive radius `r (1 - n^{-1/ρ}) / 2`, for which the shifted ball
     lies strictly inside `A^∞_ρ(c; r)`
     (`Papers.arxiv_2502_09807.ball_shifted_subset_normQuasiAnnulus`).
-/

@[expose] public section

open Filter Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Rational Lattice Centers and Coordinate Helpers -/

/-- The rational point `p / q` in `Fin n → ℝ` with numerator `p : Fin n → ℤ` and denominator `q`. -/
noncomputable def ratPoint {n : ℕ} (p : Fin n → ℤ) (q : ℕ) : Fin n → ℝ :=
  fun i ↦ (p i : ℝ) / (q : ℝ)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.ratPoint`. -/
theorem ratPoint_def {n : ℕ} (p : Fin n → ℤ) (q : ℕ) :
    ratPoint p q = fun i ↦ (p i : ℝ) / (q : ℝ) := rfl

@[simp, grind =]
theorem ratPoint_apply {n : ℕ} (p : Fin n → ℤ) (q : ℕ) (i : Fin n) :
    ratPoint p q i = (p i : ℝ) / (q : ℝ) := rfl

private lemma nonneg_and_norm_le_natCast_iff {n : ℕ} {p : Fin n → ℤ} {q : ℕ} :
    (0 ≤ p ∧ ‖p‖ ≤ (q : ℝ)) ↔ ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ) := by
  rw [Pi.le_def, pi_norm_le_iff_of_nonneg (Nat.cast_nonneg q)]
  refine ⟨fun ⟨h0, hq⟩ i ↦ ⟨h0 i, ?_⟩, fun h ↦ ⟨fun i ↦ (h i).1, fun i ↦ ?_⟩⟩
  · have hi := hq i
    rw [Int.norm_eq_abs, abs_of_nonneg (Int.cast_nonneg_iff.mpr (h0 i))] at hi
    exact Int.cast_le.mp hi
  · rw [Int.norm_eq_abs, abs_of_nonneg (Int.cast_nonneg_iff.mpr (h i).1)]
    exact Int.cast_le.mpr (h i).2

private lemma int_coord_bounds_of_Icc_of_abs_sub_lt {x_i : ℝ} (hx0 : 0 ≤ x_i) (hx1 : x_i ≤ 1)
    {p_i : ℤ} {q : ℕ} (hq : 1 ≤ q) {r : ℝ} (hr : r ≤ 1)
    (hdist : |x_i - (p_i : ℝ) / (q : ℝ)| < r / (q : ℝ)) :
    0 ≤ p_i ∧ p_i ≤ (q : ℤ) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hlt1 : |x_i - (p_i : ℝ) / (q : ℝ)| < 1 / (q : ℝ) :=
    hdist.trans_le (div_le_div_of_nonneg_right hr hq_pos.le)
  have hmul : |(q : ℝ) * x_i - (p_i : ℝ)| < 1 := by
    have h := mul_lt_mul_of_pos_left hlt1 hq_pos
    have hrew : (q : ℝ) * |x_i - (p_i : ℝ) / (q : ℝ)| = |(q : ℝ) * x_i - (p_i : ℝ)| := by
      calc (q : ℝ) * |x_i - (p_i : ℝ) / (q : ℝ)|
          = |(q : ℝ)| * |x_i - (p_i : ℝ) / (q : ℝ)| := by rw [abs_of_pos hq_pos]
        _ = |(q : ℝ) * (x_i - (p_i : ℝ) / (q : ℝ))| := (abs_mul _ _).symm
        _ = |(q : ℝ) * x_i - (p_i : ℝ)| := by rw [mul_sub, mul_div_cancel₀ _ hq_pos.ne']
    rwa [hrew, mul_one_div_cancel hq_pos.ne'] at h
  rw [abs_lt] at hmul
  have hqx0 : 0 ≤ (q : ℝ) * x_i := mul_nonneg hq_pos.le hx0
  have hqx1 : (q : ℝ) * x_i ≤ (q : ℝ) := mul_le_of_le_one_right hq_pos.le hx1
  have hp_gt : (-1 : ℤ) < p_i := by exact_mod_cast (by linarith : (-1 : ℝ) < (p_i : ℝ))
  have hp_lt : p_i < (q : ℤ) + 1 := by exact_mod_cast (by linarith : (p_i : ℝ) < (q : ℝ) + 1)
  omega

private lemma mem_Icc_of_frequently_ratPoint_approx {n : ℕ} {x : Fin n → ℝ} {Ψ : Fin n → ℕ → ℝ}
    (hΨ : ∀ i : Fin n, Filter.Tendsto (Ψ i) Filter.atTop (𝓝 0))
    (hfreq : ∃ᶠ q : ℕ in Filter.atTop, ∃ p : Fin n → ℤ,
      (∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)) ∧
        ∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) :
    x ∈ Set.Icc (0 : Fin n → ℝ) 1 := by
  have haux : ∀ (i : Fin n) (ε : ℝ), 0 < ε → -ε < x i ∧ x i < 1 + ε := fun i ε hε ↦ by
    have hev : ∀ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ Ψ i q < ε :=
      (Filter.eventually_ge_atTop 1).and ((hΨ i).eventually (gt_mem_nhds hε))
    rcases (hfreq.and_eventually hev).exists with ⟨q, ⟨p, hp, hdist⟩, hq1, hΨε⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hdiv_lt : Ψ i q / (q : ℝ) < ε := (div_lt_iff₀ hq_pos).mpr
      (hΨε.trans_le (le_mul_of_one_le_right hε.le (Nat.one_le_cast.mpr hq1)))
    have h0 : 0 ≤ (p i : ℝ) / (q : ℝ) := div_nonneg (Int.cast_nonneg_iff.mpr (hp i).1) hq_pos.le
    have h1 : (p i : ℝ) / (q : ℝ) ≤ 1 := (div_le_one hq_pos).mpr (by exact_mod_cast (hp i).2)
    rcases abs_lt.mp ((hdist i).trans hdiv_lt) with ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [Pi.zero_apply]
    exact le_of_forall_pos_lt_add fun ε hε ↦ by linarith [(haux i ε hε).1]
  · simp only [Pi.one_apply]
    exact le_of_forall_pos_lt_add fun ε hε ↦ (haux i ε hε).2

/-! ### Section 1: Max-Norm `ψ`-Approximable and Annular Sets -/

/-- The classical set `W_n(ψ)` of `ψ`-approximable points in `[0, 1]^n` with respect to the
maximum norm: points `x ∈ [0, 1]^n` with `‖x - p / q‖ < ψ(q) / q` for infinitely many `q ≥ 1`
and `p ∈ ℤ^n`. -/
noncomputable def psiApproxSet (n : ℕ) (ψ : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
    1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.psiApproxSet`. -/
theorem psiApproxSet_def (n : ℕ) (ψ : ℕ → ℝ) :
    psiApproxSet n ψ = {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)} := rfl

@[simp, grind =]
theorem mem_psiApproxSet {n : ℕ} {ψ : ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ psiApproxSet n ψ ↔ x ∈ Set.Icc 0 1 ∧ ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ) := Iff.rfl

/-- The max-norm spherical shell `A(c; r₁, r₂) = B(c, r₁) \ B̄(c, r₂)` in `Fin n → ℝ` with outer
radius `r₁` and inner radius `r₂`, cut out by `r₂ < ‖x - c‖ < r₁`. -/
def maxNormAnnulus {n : ℕ} (c : Fin n → ℝ) (r₁ r₂ : ℝ) : Set (Fin n → ℝ) :=
  Metric.ball c r₁ \ Metric.closedBall c r₂

/-- Definitional unfolding of `Papers.arxiv_2502_09807.maxNormAnnulus`. -/
theorem maxNormAnnulus_def {n : ℕ} (c : Fin n → ℝ) (r₁ r₂ : ℝ) :
    maxNormAnnulus c r₁ r₂ = Metric.ball c r₁ \ Metric.closedBall c r₂ := rfl

@[simp, grind =]
theorem mem_maxNormAnnulus {n : ℕ} {c x : Fin n → ℝ} {r₁ r₂ : ℝ} :
    x ∈ maxNormAnnulus c r₁ r₂ ↔ r₂ < dist x c ∧ dist x c < r₁ := by
  simp only [maxNormAnnulus_def, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall, not_le,
    and_comm]

/-- Norm characterization of membership in `Papers.arxiv_2502_09807.maxNormAnnulus`. -/
theorem mem_maxNormAnnulus_iff_norm {n : ℕ} {c x : Fin n → ℝ} {r₁ r₂ : ℝ} :
    x ∈ maxNormAnnulus c r₁ r₂ ↔ r₂ < ‖x - c‖ ∧ ‖x - c‖ < r₁ := by
  rw [mem_maxNormAnnulus, dist_eq_norm]

/-- The max-norm annular Diophantine approximation set `W_n(ψ, φ)` in `[0, 1]^n`, consisting of
points `x ∈ [0, 1]^n` satisfying `(1 - φ(q)) ψ(q) / q < ‖x - p / q‖ < ψ(q) / q` for infinitely
many `q ≥ 1` and `p ∈ ℤ^n`. -/
noncomputable def annulusApproxSet (n : ℕ) (ψ φ : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ,
    (1 - φ q) * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖ ∧ ‖x - ratPoint p q‖ < ψ q / (q : ℝ)}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.annulusApproxSet`. -/
theorem annulusApproxSet_def (n : ℕ) (ψ φ : ℕ → ℝ) :
    annulusApproxSet n ψ φ = {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, (1 - φ q) * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖ ∧
        ‖x - ratPoint p q‖ < ψ q / (q : ℝ)} := rfl

@[simp, grind =]
theorem mem_annulusApproxSet {n : ℕ} {ψ φ : ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ annulusApproxSet n ψ φ ↔ x ∈ Set.Icc 0 1 ∧ ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, (1 - φ q) * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖ ∧
        ‖x - ratPoint p q‖ < ψ q / (q : ℝ) := Iff.rfl

/-- Every point of `annulusApproxSet n ψ φ` belongs to `psiApproxSet n ψ`. -/
theorem annulusApproxSet_subset_psiApproxSet (n : ℕ) (ψ φ : ℕ → ℝ) :
    annulusApproxSet n ψ φ ⊆ psiApproxSet n ψ := fun _ hx ↦
  ⟨hx.1, hx.2.mono fun _ ⟨hq, p, _, hlt⟩ ↦ ⟨hq, p, hlt⟩⟩

/-- When `ψ(q) → 0` as `q → ∞`, `annulusApproxSet n ψ φ` equals the `limsup` of finite unions of
max-norm annuli centered at `p / q` over integer tuples `0 ≤ p_i ≤ q`. -/
theorem annulusApproxSet_eq_limsup_biUnion {n : ℕ} {ψ : ℕ → ℝ} (φ : ℕ → ℝ)
    (hψ : Filter.Tendsto ψ Filter.atTop (𝓝 0)) :
    annulusApproxSet n ψ φ =
      Filter.limsup (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
        maxNormAnnulus (ratPoint p q) (ψ q / (q : ℝ)) ((1 - φ q) * (ψ q / (q : ℝ))))
        Filter.atTop := by
  ext x
  rw [mem_annulusApproxSet, Filter.mem_limsup_iff_frequently_mem]
  simp only [Set.mem_iUnion, mem_maxNormAnnulus_iff_norm]
  constructor
  · rintro ⟨hxIcc, hfreq⟩
    have hev : ∀ᶠ q : ℕ in Filter.atTop, ψ q ≤ 1 :=
      (hψ.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine (hfreq.and_eventually hev).mono fun q ⟨⟨hq1, p, hlow, hup⟩, hψ1⟩ ↦
      ⟨p, fun i ↦ ?_, hlow, hup⟩
    exact int_coord_bounds_of_Icc_of_abs_sub_lt (hxIcc.1 i) (hxIcc.2 i) hq1 hψ1
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - ratPoint p q) i).trans_lt hup)
  · intro hfreq
    refine ⟨mem_Icc_of_frequently_ratPoint_approx (fun _ ↦ hψ)
      (hfreq.mono fun q ⟨p, hp, _, hup⟩ ↦ ⟨p, hp, fun i ↦
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - ratPoint p q) i).trans_lt hup⟩), ?_⟩
    exact (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono
      fun _ ⟨⟨p, _, hlow, hup⟩, hq1⟩ ↦ ⟨hq1, p, hlow, hup⟩

/-- Equivalent `limsup` union representation of `annulusApproxSet n ψ φ` over `0 ≤ p` and
`‖p‖ ≤ q`. -/
theorem annulusApproxSet_eq_limsup_nonneg_norm_le {n : ℕ} {ψ : ℕ → ℝ} (φ : ℕ → ℝ)
    (hψ : Filter.Tendsto ψ Filter.atTop (𝓝 0)) :
    annulusApproxSet n ψ φ =
      Filter.limsup (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : 0 ≤ p ∧ ‖p‖ ≤ (q : ℝ)),
        maxNormAnnulus (ratPoint p q) (ψ q / (q : ℝ)) ((1 - φ q) * (ψ q / (q : ℝ))))
        Filter.atTop := by
  rw [annulusApproxSet_eq_limsup_biUnion φ hψ]
  congr 1; funext q; ext x; simp only [Set.mem_iUnion, nonneg_and_norm_le_natCast_iff]

/-- The Hausdorff dimension formula for `annulusApproxSet n ψ φ` under `ψ(q) = q^{-τ_ψ}` and
`φ(q) = q^{-τ_φ}`: `min ((n + 1) / (1 + τ_ψ)) ((n + 1 + (n - 1) τ_φ) / (1 + τ_ψ + τ_φ))`. -/
noncomputable def annulusDimFormula (n : ℕ) (τ_ψ τ_φ : ℝ) : ℝ :=
  min (((n : ℝ) + 1) / (1 + τ_ψ)) (((n : ℝ) + 1 + ((n : ℝ) - 1) * τ_φ) / (1 + τ_ψ + τ_φ))

/-- Definitional unfolding of `Papers.arxiv_2502_09807.annulusDimFormula`. -/
theorem annulusDimFormula_def (n : ℕ) (τ_ψ τ_φ : ℝ) :
    annulusDimFormula n τ_ψ τ_φ = min (((n : ℝ) + 1) / (1 + τ_ψ))
      (((n : ℝ) + 1 + ((n : ℝ) - 1) * τ_φ) / (1 + τ_ψ + τ_φ)) := rfl

/-- For `n ≥ 2`, `0 < τ_ψ`, and `0 < τ_φ`, the annular-thickness branch of `annulusDimFormula` is
at most `(n + 1) / (1 + τ_ψ)` if and only if `τ_ψ ≤ 2 / (n - 1)`. -/
theorem annulusDim_regime_iff {n : ℕ} (hn : 2 ≤ n) {τ_ψ τ_φ : ℝ}
    (hψ : 0 < τ_ψ) (hφ : 0 < τ_φ) :
    τ_ψ ≤ 2 / ((n : ℝ) - 1) ↔
      ((n : ℝ) + 1 + ((n : ℝ) - 1) * τ_φ) / (1 + τ_ψ + τ_φ) ≤ ((n : ℝ) + 1) / (1 + τ_ψ) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hd1 : 0 < 1 + τ_ψ := by linarith
  have hd2 : 0 < 1 + τ_ψ + τ_φ := by linarith
  rw [le_div_iff₀ hn1, div_le_div_iff₀ hd2 hd1]
  have hident : ((n : ℝ) + 1 + ((n : ℝ) - 1) * τ_φ) * (1 + τ_ψ) -
      ((n : ℝ) + 1) * (1 + τ_ψ + τ_φ) = (τ_ψ * ((n : ℝ) - 1) - 2) * τ_φ := by ring
  constructor <;> intro h
  · have hnp : (τ_ψ * ((n : ℝ) - 1) - 2) * τ_φ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hφ.le
    linarith
  · have hnp : (τ_ψ * ((n : ℝ) - 1) - 2) * τ_φ ≤ 0 := by linarith
    by_contra hpos; push Not at hpos
    linarith [mul_pos (sub_pos.mpr hpos) hφ]

/-- For `n ≥ 2` and `0 < τ_ψ ≤ 2 / (n - 1)`, `annulusDimFormula n τ_ψ τ_φ → n - 1` as
`τ_φ → ∞`. -/
theorem tendsto_annulusDimFormula_atTop {n : ℕ} (hn : 2 ≤ n) {τ_ψ : ℝ}
    (hψ : 0 < τ_ψ) (hψ_le : τ_ψ ≤ 2 / ((n : ℝ) - 1)) :
    Filter.Tendsto (fun τ_φ : ℝ ↦ annulusDimFormula n τ_ψ τ_φ)
      Filter.atTop (𝓝 ((n : ℝ) - 1)) := by
  have hden : Filter.Tendsto (fun τ_φ : ℝ ↦ 1 + τ_ψ + τ_φ) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_left _ (1 + τ_ψ) Filter.tendsto_id
  have hlim : Filter.Tendsto
      (fun τ_φ : ℝ ↦ ((n : ℝ) - 1) + (2 - ((n : ℝ) - 1) * τ_ψ) / (1 + τ_ψ + τ_φ))
      Filter.atTop (𝓝 ((n : ℝ) - 1)) := by
    simpa [add_zero] using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  refine hlim.congr' ((Filter.eventually_gt_atTop 0).mono fun τ_φ hφ ↦ ?_)
  dsimp only
  rw [annulusDimFormula_def, min_eq_right ((annulusDim_regime_iff hn hψ hφ).mp hψ_le)]
  have hd : 1 + τ_ψ + τ_φ ≠ 0 := by linarith
  rw [add_div' _ _ _ hd]
  congr 1; ring

/-- For `n ≥ 2`, `τ_ψ ≥ 2 / (n - 1)`, and `0 < τ_φ`, `annulusDimFormula n τ_ψ τ_φ` equals
`(n + 1) / (1 + τ_ψ)` independently of `τ_φ`. -/
theorem annulusDimFormula_eq_of_ge {n : ℕ} (hn : 2 ≤ n) {τ_ψ τ_φ : ℝ}
    (hψ_ge : 2 / ((n : ℝ) - 1) ≤ τ_ψ) (hφ : 0 < τ_φ) :
    annulusDimFormula n τ_ψ τ_φ = ((n : ℝ) + 1) / (1 + τ_ψ) := by
  have hn1 : 0 < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn
    linarith
  have hψ_pos : 0 < τ_ψ := (div_pos zero_lt_two hn1).trans_le hψ_ge
  have hd1 : 0 < 1 + τ_ψ := by linarith
  have hd2 : 0 < 1 + τ_ψ + τ_φ := by linarith
  have hmul : 0 ≤ (τ_ψ * ((n : ℝ) - 1) - 2) * τ_φ :=
    mul_nonneg (sub_nonneg.mpr ((div_le_iff₀ hn1).mp hψ_ge)) hφ.le
  rw [annulusDimFormula_def, min_eq_left]
  rw [div_le_div_iff₀ hd1 hd2]
  have hident : ((n : ℝ) + 1 + ((n : ℝ) - 1) * τ_φ) * (1 + τ_ψ) -
      ((n : ℝ) + 1) * (1 + τ_ψ + τ_φ) = (τ_ψ * ((n : ℝ) - 1) - 2) * τ_φ := by ring
  linarith

/-! ### Exact Diophantine Approximation Sets -/

/-- The set `Exact_n(ψ)` of points in `[0, 1]^n` of exact `ψ`-approximation order: points that are
`ψ`-approximable while, for every `c ∈ (0, 1)`, eventually satisfying
`c ψ(q) / q < ‖x - p / q‖` for all `p ∈ ℤ^n`. -/
noncomputable def exactApproxSet (n : ℕ) (ψ : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 |
    (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, c * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.exactApproxSet`. -/
theorem exactApproxSet_def (n : ℕ) (ψ : ℕ → ℝ) :
    exactApproxSet n ψ = {x ∈ Set.Icc 0 1 |
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
        ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ q : ℕ in Filter.atTop,
          ∀ p : Fin n → ℤ, c * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖} := rfl

@[simp, grind =]
theorem mem_exactApproxSet {n : ℕ} {ψ : ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ exactApproxSet n ψ ↔ x ∈ Set.Icc 0 1 ∧
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∀ c : ℝ, 0 < c → c < 1 → ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, c * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖ :=
  ⟨fun ⟨hx, hf, hc⟩ ↦ ⟨hx, hf, hc⟩, fun ⟨hx, hf, hc⟩ ↦ ⟨hx, hf, hc⟩⟩

private lemma ne_ratPoint_of_mem_exactApproxSet {n : ℕ} {ψ : ℕ → ℝ}
    (hψ : ∀ q : ℕ, 1 ≤ q → 0 < ψ q) {x : Fin n → ℝ} (hx : x ∈ exactApproxSet n ψ)
    {q₀ : ℕ} (hq₀ : 1 ≤ q₀) (p₀ : Fin n → ℤ) : x ≠ ratPoint p₀ q₀ := by
  intro heq
  rcases Filter.eventually_atTop.mp (hx.2.2 (1 / 2) (by norm_num) (by norm_num)) with ⟨Q, hQ⟩
  let k : ℕ := max 1 Q
  have hk1 : 1 ≤ k := le_max_left 1 Q
  have hkq_ge : Q ≤ k * q₀ := (le_max_right 1 Q).trans (Nat.le_mul_of_pos_right k hq₀)
  have hkq1 : 1 ≤ k * q₀ := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hlt := hQ (k * q₀) hkq_ge (fun i ↦ (k : ℤ) * p₀ i)
  have hrat : ratPoint (fun i ↦ (k : ℤ) * p₀ i) (k * q₀) = ratPoint p₀ q₀ := by
    ext i; simp only [ratPoint_apply, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
    exact mul_div_mul_left (p₀ i : ℝ) (q₀ : ℝ) (Nat.cast_ne_zero.mpr (by omega))
  rw [hrat, heq, sub_self, norm_zero] at hlt
  have hpos : 0 < (1 / 2 : ℝ) * (ψ (k * q₀) / ((k * q₀ : ℕ) : ℝ)) :=
    mul_pos (by norm_num) (div_pos (hψ _ hkq1) (Nat.cast_pos.mpr hkq1))
  linarith

/-- Sequence characterization of `exactApproxSet n ψ`: when `ψ(q) > 0` for all `q ≥ 1`, `x` lies
in `exactApproxSet n ψ` if and only if `x ∈ [0, 1]^n`, `x` is `ψ`-approximable, and there exists
`c : ℕ → ℝ` converging to `1` such that `c(q) ψ(q) / q < ‖x - p / q‖` for all `q ≥ 1` and `p`. -/
theorem mem_exactApproxSet_iff_exists_tendsto_one {n : ℕ} {ψ : ℕ → ℝ}
    (hψ : ∀ q : ℕ, 1 ≤ q → 0 < ψ q) {x : Fin n → ℝ} :
    x ∈ exactApproxSet n ψ ↔ x ∈ Set.Icc 0 1 ∧
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∃ c : ℕ → ℝ, Filter.Tendsto c Filter.atTop (𝓝 1) ∧
        ∀ q : ℕ, 1 ≤ q → ∀ p : Fin n → ℤ, c q * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖ := by
  rw [mem_exactApproxSet]
  refine ⟨fun ⟨hxIcc, hfreq, hlow⟩ ↦ ⟨hxIcc, hfreq, ?_⟩,
    fun ⟨hxIcc, hfreq, c, hc_lim, hc_lt⟩ ↦ ⟨hxIcc, hfreq, fun c₀ _ hc₀1 ↦ ?_⟩⟩
  · have hne : ∀ q : ℕ, 1 ≤ q → ∀ p : Fin n → ℤ, x ≠ ratPoint p q := fun q hq p ↦
      ne_ratPoint_of_mem_exactApproxSet hψ ⟨hxIcc, hfreq, hlow⟩ hq p
    let R : ℕ → ℝ := fun q ↦ max 1 (ψ q / (q : ℝ))
    let M : ℕ → ℤ := fun q ↦ (⌈R q * (q : ℝ)⌉₊ : ℤ) + (q : ℤ) + 1
    let box : ℕ → Finset (Fin n → ℤ) := fun q ↦
      Fintype.piFinset fun _ : Fin n ↦ Finset.Icc (-M q) (M q)
    have h0 : ∀ q : ℕ, (0 : Fin n → ℤ) ∈ box q := fun q ↦
      Fintype.mem_piFinset.mpr fun _ ↦ Finset.mem_Icc.mpr ⟨by dsimp [M]; omega, by dsimp [M]; omega⟩
    let g : ℕ → ℝ := fun q ↦ min (R q) ((box q).inf' ⟨0, h0 q⟩ fun p ↦ ‖x - ratPoint p q‖)
    have hg_le : ∀ q : ℕ, 1 ≤ q → ∀ p : Fin n → ℤ, g q ≤ ‖x - ratPoint p q‖ := fun q hq p ↦ by
      by_cases hp : p ∈ box q
      · exact (min_le_right _ _).trans (Finset.inf'_le _ hp)
      · refine (min_le_left _ _).trans ?_
        by_contra hlt; push Not at hlt
        refine hp (Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_Icc.mpr ?_)
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
        have hcoord : |x i - (p i : ℝ) / (q : ℝ)| ≤ R q :=
          (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - ratPoint p q) i).trans hlt.le
        have hmul : |(q : ℝ) * x i - (p i : ℝ)| ≤ R q * (q : ℝ) := by
          have h := mul_le_mul_of_nonneg_right hcoord hq_pos.le
          have hrew : |x i - (p i : ℝ) / (q : ℝ)| * (q : ℝ) = |(q : ℝ) * x i - (p i : ℝ)| := by
            calc |x i - (p i : ℝ) / (q : ℝ)| * (q : ℝ)
                = |x i - (p i : ℝ) / (q : ℝ)| * |(q : ℝ)| := by rw [abs_of_pos hq_pos]
              _ = |(x i - (p i : ℝ) / (q : ℝ)) * (q : ℝ)| := (abs_mul _ _).symm
              _ = |(q : ℝ) * x i - (p i : ℝ)| := by
                rw [sub_mul, div_mul_cancel₀ _ hq_pos.ne', mul_comm (x i) (q : ℝ)]
          rwa [hrew] at h
        have hceil : R q * (q : ℝ) ≤ (⌈R q * (q : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
        have hqx0 : 0 ≤ (q : ℝ) * x i := mul_nonneg hq_pos.le (hxIcc.1 i)
        have hqx1 : (q : ℝ) * x i ≤ (q : ℝ) := mul_le_of_le_one_right hq_pos.le (hxIcc.2 i)
        rw [abs_le] at hmul
        have hM_lo : ((-M q : ℤ) : ℝ) ≤ (p i : ℝ) := by push_cast [M]; linarith
        have hM_hi : (p i : ℝ) ≤ (M q : ℝ) := by push_cast [M]; linarith
        exact ⟨Int.cast_le.mp hM_lo, Int.cast_le.mp hM_hi⟩
    have hg_pos : ∀ q : ℕ, 1 ≤ q → 0 < g q := fun q hq ↦
      lt_min (zero_lt_one.trans_le (le_max_left _ _))
        ((Finset.lt_inf'_iff _).mpr fun p _ ↦ norm_sub_pos_iff.mpr (hne q hq p))
    let c : ℕ → ℝ := fun q ↦
      min (1 - 1 / ((q : ℝ) + 1)) ((g q / (ψ q / (q : ℝ))) * (1 - 1 / ((q : ℝ) + 2)))
    refine ⟨c, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, fun q hq p ↦ ?_⟩
    · let δ : ℝ := min (ε / 2) (1 / 2)
      have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
      have hδ_lt1 : δ < 1 := (min_le_right _ _).trans_lt (by norm_num)
      have hev1 := hlow (1 - δ) (sub_pos.mpr hδ_lt1) (sub_lt_self 1 hδ_pos)
      have hev2 : ∀ᶠ q : ℕ in Filter.atTop, 1 / ((q : ℝ) + 1) < ε :=
        (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hε)
      have hev3 : ∀ᶠ q : ℕ in Filter.atTop, 1 / ((q : ℝ) + 2) < δ :=
        (tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2
          tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds hδ_pos)
      rcases Filter.eventually_atTop.mp
          (((Filter.eventually_ge_atTop 1).and hev1).and (hev2.and hev3)) with ⟨N, hN⟩
      refine ⟨N, fun q hqN ↦ ?_⟩
      rcases hN q hqN with ⟨⟨hq1, hall⟩, hinv1, hinv2⟩
      have hψq_pos : 0 < ψ q / (q : ℝ) := div_pos (hψ q hq1) (Nat.cast_pos.mpr hq1)
      have hle_g : (1 - δ) * (ψ q / (q : ℝ)) ≤ g q := le_min
        ((mul_le_of_le_one_left hψq_pos.le (sub_lt_self 1 hδ_pos).le).trans (le_max_right _ _))
        ((Finset.le_inf'_iff _ _).mpr fun p _ ↦ (hall p).le)
      have hdiv_ge : 1 - δ ≤ g q / (ψ q / (q : ℝ)) := (le_div_iff₀ hψq_pos).mpr hle_g
      have hprod_ge : (1 - δ) * (1 - δ) ≤ (g q / (ψ q / (q : ℝ))) * (1 - 1 / ((q : ℝ) + 2)) :=
        mul_le_mul hdiv_ge (by linarith) (sub_pos.mpr hδ_lt1).le
          ((sub_pos.mpr hδ_lt1).le.trans hdiv_ge)
      have hsq : 1 - ε < (1 - δ) * (1 - δ) := by
        have h2δ : 2 * δ ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2)]
        have hexp : (1 - δ) * (1 - δ) = 1 - 2 * δ + δ * δ := by ring
        linarith [mul_pos hδ_pos hδ_pos]
      have hc_gt : 1 - ε < c q := lt_min (by linarith) (hsq.trans_le hprod_ge)
      have hc_lt1 : c q < 1 := (min_le_left _ _).trans_lt
        (sub_lt_self 1 (div_pos one_pos (by positivity)))
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩
    · have hψq_pos : 0 < ψ q / (q : ℝ) := div_pos (hψ q hq) (Nat.cast_pos.mpr hq)
      have hc_min : c q ≤ (g q / (ψ q / (q : ℝ))) * (1 - 1 / ((q : ℝ) + 2)) := min_le_right _ _
      have hc_le : c q * (ψ q / (q : ℝ)) ≤ g q * (1 - 1 / ((q : ℝ) + 2)) := by
        have h := mul_le_mul_of_nonneg_right hc_min hψq_pos.le
        rwa [mul_right_comm, div_mul_cancel₀ _ hψq_pos.ne'] at h
      have hstrict : g q * (1 - 1 / ((q : ℝ) + 2)) < g q :=
        mul_lt_of_lt_one_right (hg_pos q hq) (sub_lt_self 1 (div_pos one_pos (by positivity)))
      exact (hc_le.trans_lt hstrict).trans_le (hg_le q hq p)
  · refine ((Filter.eventually_ge_atTop 1).and
      ((hc_lim.eventually (lt_mem_nhds hc₀1)).mono fun _ h ↦ h.le)).mono fun q ⟨hq1, hc_le⟩ p ↦ ?_
    exact (mul_le_mul_of_nonneg_right hc_le
      (div_pos (hψ q hq1) (Nat.cast_pos.mpr hq1)).le).trans_lt (hc_lt q hq1 p)

/-- The set `Exact_n(f, ψ)` of points in `[0, 1]^n` of `(f, ψ)`-exact approximation order: points
that are `ψ`-approximable while eventually satisfying `f(q) ψ(q) / q < ‖x - p / q‖` for all `p`. -/
noncomputable def rateExactApproxSet (n : ℕ) (f ψ : ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 |
    (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∀ᶠ q : ℕ in Filter.atTop, ∀ p : Fin n → ℤ, f q * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.rateExactApproxSet`. -/
theorem rateExactApproxSet_def (n : ℕ) (f ψ : ℕ → ℝ) :
    rateExactApproxSet n f ψ = {x ∈ Set.Icc 0 1 |
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
        ∀ᶠ q : ℕ in Filter.atTop,
          ∀ p : Fin n → ℤ, f q * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖} := rfl

@[simp, grind =]
theorem mem_rateExactApproxSet {n : ℕ} {f ψ : ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ rateExactApproxSet n f ψ ↔ x ∈ Set.Icc 0 1 ∧
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∀ᶠ q : ℕ in Filter.atTop, ∀ p : Fin n → ℤ, f q * (ψ q / (q : ℝ)) < ‖x - ratPoint p q‖ :=
  ⟨fun ⟨hx, hf, hc⟩ ↦ ⟨hx, hf, hc⟩, fun ⟨hx, hf, hc⟩ ↦ ⟨hx, hf, hc⟩⟩

/-- When `f(q) → 1` as `q → ∞`, `rateExactApproxSet n f ψ` is contained in `exactApproxSet n ψ`. -/
theorem rateExactApproxSet_subset_exactApproxSet {n : ℕ} {f : ℕ → ℝ} (ψ : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop (𝓝 1)) :
    rateExactApproxSet n f ψ ⊆ exactApproxSet n ψ := by
  rintro x ⟨hxIcc, hfreq, hev⟩
  refine ⟨hxIcc, hfreq, fun c hc0 hc1 ↦ ?_⟩
  refine (hev.and (hf.eventually (lt_mem_nhds hc1))).mono fun q ⟨hq, hcf⟩ p ↦ ?_
  rcases le_or_gt 0 (ψ q / (q : ℝ)) with hnonneg | hneg
  · exact (mul_le_mul_of_nonneg_right hcf.le hnonneg).trans_lt (hq p)
  · exact (mul_neg_of_pos_of_neg hc0 hneg).trans_le (norm_nonneg _)

/-- When `f(q) → 1` as `q → ∞`, `dimH (rateExactApproxSet n f ψ) ≤ dimH (exactApproxSet n ψ)`. -/
theorem dimH_rateExactApproxSet_le_exactApproxSet {n : ℕ} {f : ℕ → ℝ} (ψ : ℕ → ℝ)
    (hf : Filter.Tendsto f Filter.atTop (𝓝 1)) :
    dimH (rateExactApproxSet n f ψ) ≤ dimH (exactApproxSet n ψ) :=
  dimH_mono (rateExactApproxSet_subset_exactApproxSet ψ hf)

/-- `rateExactApproxSet n (fun q ↦ 1 - φ q) ψ` lies inside `annulusApproxSet n ψ φ`. -/
theorem rateExactApproxSet_one_sub_subset_annulusApproxSet (n : ℕ) (ψ φ : ℕ → ℝ) :
    rateExactApproxSet n (fun q ↦ 1 - φ q) ψ ⊆ annulusApproxSet n ψ φ :=
  fun _ ⟨hxIcc, hfreq, hev⟩ ↦ ⟨hxIcc, (hfreq.and_eventually hev).mono
    fun _ ⟨⟨hq1, p, hup⟩, hlow⟩ ↦ ⟨hq1, p, hlow p, hup⟩⟩

/-! ### Subsection 1.1: Annuli Defined by Different `ρ`-Norms -/

/-- The `ℓ^ρ` quasi-norm on `Fin n → ℝ` for `ρ : ℝ≥0∞`: `‖x‖` when `ρ = ⊤`, `0` when `ρ = 0`,
and `(∑ i, |x i| ^ ρ.toReal) ^ (1 / ρ.toReal)` for `0 < ρ < ⊤`. -/
noncomputable def lpQuasiNorm {n : ℕ} (ρ : ℝ≥0∞) (x : Fin n → ℝ) : ℝ :=
  if ρ = ⊤ then ‖x‖ else if ρ = 0 then 0 else (∑ i : Fin n, |x i| ^ ρ.toReal) ^ (1 / ρ.toReal)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.lpQuasiNorm`. -/
theorem lpQuasiNorm_def {n : ℕ} (ρ : ℝ≥0∞) (x : Fin n → ℝ) :
    lpQuasiNorm ρ x = if ρ = ⊤ then ‖x‖ else if ρ = 0 then 0
      else (∑ i : Fin n, |x i| ^ ρ.toReal) ^ (1 / ρ.toReal) := rfl

@[simp, grind =]
theorem lpQuasiNorm_top {n : ℕ} (x : Fin n → ℝ) : lpQuasiNorm ⊤ x = ‖x‖ := by
  simp [lpQuasiNorm_def]

@[simp, grind =]
theorem lpQuasiNorm_zero_param {n : ℕ} (x : Fin n → ℝ) : lpQuasiNorm 0 x = 0 := by
  simp [lpQuasiNorm_def]

@[simp, grind =]
theorem lpQuasiNorm_zero {n : ℕ} (ρ : ℝ≥0∞) : lpQuasiNorm ρ (0 : Fin n → ℝ) = 0 := by
  rw [lpQuasiNorm_def]
  split_ifs with htop hzero
  · exact norm_zero
  · rfl
  · have hp : 0 < ρ.toReal := ENNReal.toReal_pos hzero htop
    simp [one_div, Real.zero_rpow hp.ne', Real.zero_rpow (inv_pos.mpr hp).ne']

/-- Explicit `ℓ^ρ` power-sum formula for `lpQuasiNorm ρ x` when `0 < ρ < ⊤`. -/
theorem lpQuasiNorm_of_pos_of_lt_top {n : ℕ} {ρ : ℝ≥0∞} (hρ0 : 0 < ρ) (hρ_top : ρ < ⊤)
    (x : Fin n → ℝ) :
    lpQuasiNorm ρ x = (∑ i : Fin n, |x i| ^ ρ.toReal) ^ (1 / ρ.toReal) := by
  simp only [lpQuasiNorm_def, hρ_top.ne, hρ0.ne', ↓reduceIte]

/-- For `ρ ≥ 1`, `lpQuasiNorm ρ x` agrees with Mathlib's `PiLp` norm `‖WithLp.toLp ρ x‖`. -/
theorem lpQuasiNorm_eq_norm_toLp {n : ℕ} {ρ : ℝ≥0∞} (hρ : 1 ≤ ρ) (x : Fin n → ℝ) :
    lpQuasiNorm ρ x = ‖WithLp.toLp ρ x‖ := by
  have hρ0 : ρ ≠ 0 := (zero_lt_one.trans_le hρ).ne'
  by_cases htop : ρ = ⊤
  · subst htop
    rw [lpQuasiNorm_top, PiLp.norm_eq_ciSup]
    by_cases hn : n = 0
    · subst hn; simp [Subsingleton.elim x 0]
    · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      have hfn : (fun i ↦ ‖(WithLp.toLp ⊤ x).ofLp i‖) = (fun i ↦ ‖x i‖) := rfl
      rw [hfn]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg (Real.iSup_nonneg fun _ ↦ norm_nonneg _)).mpr
        fun i ↦ le_ciSup (Finite.bddAbove_range (fun j : Fin n ↦ ‖x j‖)) i)
        (ciSup_le fun i ↦ norm_le_pi_norm x i)
  · have hp : 0 < ρ.toReal := ENNReal.toReal_pos hρ0 htop
    simp only [lpQuasiNorm_def, htop, hρ0, ↓reduceIte]
    rw [PiLp.norm_eq_sum hp]
    simp [Real.norm_eq_abs]

/-- `lpQuasiNorm ρ x` is non-negative for all `ρ : ℝ≥0∞` and `x : Fin n → ℝ`. -/
theorem lpQuasiNorm_nonneg {n : ℕ} (ρ : ℝ≥0∞) (x : Fin n → ℝ) : 0 ≤ lpQuasiNorm ρ x := by
  rw [lpQuasiNorm_def]; split_ifs
  · exact norm_nonneg x
  · exact le_rfl
  · exact Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

/-- Positive homogeneity of `lpQuasiNorm`: `lpQuasiNorm ρ (a • x) = |a| * lpQuasiNorm ρ x`. -/
theorem lpQuasiNorm_smul {n : ℕ} (ρ : ℝ≥0∞) (a : ℝ) (x : Fin n → ℝ) :
    lpQuasiNorm ρ (a • x) = |a| * lpQuasiNorm ρ x := by
  rw [lpQuasiNorm_def, lpQuasiNorm_def]; split_ifs with htop hzero
  · rw [norm_smul, Real.norm_eq_abs]
  · ring
  · have hp : 0 < ρ.toReal := ENNReal.toReal_pos hzero htop
    have hsum : (∑ i : Fin n, |(a • x) i| ^ ρ.toReal) =
        |a| ^ ρ.toReal * ∑ i : Fin n, |x i| ^ ρ.toReal := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact Real.mul_rpow (abs_nonneg a) (abs_nonneg (x i))
    rw [hsum, Real.mul_rpow (Real.rpow_nonneg (abs_nonneg a) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg a), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Every coordinate magnitude `|x i|` is bounded above by `lpQuasiNorm ρ x` when `0 < ρ`. -/
theorem le_lpQuasiNorm_of_coord {n : ℕ} {ρ : ℝ≥0∞} (hρ : 0 < ρ) (x : Fin n → ℝ) (i : Fin n) :
    |x i| ≤ lpQuasiNorm ρ x := by
  by_cases htop : ρ = ⊤
  · subst htop; simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
  · have hp : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    rw [lpQuasiNorm_of_pos_of_lt_top hρ (lt_top_iff_ne_top.mpr htop)]
    have hsingle : |x i| ^ ρ.toReal ≤ ∑ j : Fin n, |x j| ^ ρ.toReal :=
      Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (abs_nonneg (x j)) _) (Finset.mem_univ i)
    calc
      |x i| = (|x i| ^ ρ.toReal) ^ (1 / ρ.toReal) := by
        rw [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]
      _ ≤ (∑ j : Fin n, |x j| ^ ρ.toReal) ^ (1 / ρ.toReal) :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hsingle (one_div_pos.mpr hp).le

/-- The maximum norm `‖x‖` is bounded above by `lpQuasiNorm ρ x` whenever `0 < ρ`. -/
theorem norm_le_lpQuasiNorm {n : ℕ} {ρ : ℝ≥0∞} (hρ : 0 < ρ) (x : Fin n → ℝ) :
    ‖x‖ ≤ lpQuasiNorm ρ x :=
  (pi_norm_le_iff_of_nonneg (lpQuasiNorm_nonneg ρ x)).mpr fun i ↦ by
    simpa [Real.norm_eq_abs] using le_lpQuasiNorm_of_coord hρ x i

/-- Upper bound comparing `lpQuasiNorm ρ x` with the maximum norm: for `1 ≤ n` and `0 < ρ`,
`lpQuasiNorm ρ x ≤ n ^ (1 / ρ.toReal) * ‖x‖`. -/
theorem lpQuasiNorm_le_rpow_card_mul_norm {n : ℕ} (hn : 1 ≤ n) {ρ : ℝ≥0∞} (hρ : 0 < ρ)
    (x : Fin n → ℝ) :
    lpQuasiNorm ρ x ≤ (n : ℝ) ^ (1 / ρ.toReal) * ‖x‖ := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpow_pos : 0 < (n : ℝ) ^ (1 / ρ.toReal) := Real.rpow_pos_of_pos hn_pos _
  rw [← div_le_iff₀' hpow_pos]
  by_cases htop : ρ = ⊤
  · subst htop; simp
  · have hp : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
    rw [lpQuasiNorm_of_pos_of_lt_top hρ (lt_top_iff_ne_top.mpr htop)]
    have hsum : (∑ i : Fin n, |x i| ^ ρ.toReal) ≤ (n : ℝ) * ‖x‖ ^ ρ.toReal :=
      (Finset.sum_le_sum fun i _ ↦ Real.rpow_le_rpow (abs_nonneg _)
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm x i) hp.le).trans_eq (by simp)
    have hle := Real.rpow_le_rpow
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hsum (one_div_pos.mpr hp).le
    rw [Real.mul_rpow hn_pos.le (Real.rpow_nonneg (norm_nonneg x) _),
      ← Real.rpow_mul (norm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one] at hle
    exact (div_le_iff₀' hpow_pos).mpr hle

/-- Open `ℓ^ρ` ball `{x | lpQuasiNorm ρ (x - c) < r}` in `Fin n → ℝ`. -/
def lpOpenBall {n : ℕ} (ρ : ℝ≥0∞) (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | lpQuasiNorm ρ (x - c) < r}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.lpOpenBall`. -/
theorem lpOpenBall_def {n : ℕ} (ρ : ℝ≥0∞) (c : Fin n → ℝ) (r : ℝ) :
    lpOpenBall ρ c r = {x | lpQuasiNorm ρ (x - c) < r} := rfl

@[simp, grind =]
theorem mem_lpOpenBall {n : ℕ} {ρ : ℝ≥0∞} {c x : Fin n → ℝ} {r : ℝ} :
    x ∈ lpOpenBall ρ c r ↔ lpQuasiNorm ρ (x - c) < r := Iff.rfl

@[simp, grind =]
theorem lpOpenBall_top {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    lpOpenBall ⊤ c r = Metric.ball c r := by ext x; simp [dist_eq_norm]

/-- Closed `ℓ^ρ` ball `{x | lpQuasiNorm ρ (x - c) ≤ r}` in `Fin n → ℝ`. -/
def lpClosedBall {n : ℕ} (ρ : ℝ≥0∞) (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  {x | lpQuasiNorm ρ (x - c) ≤ r}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.lpClosedBall`. -/
theorem lpClosedBall_def {n : ℕ} (ρ : ℝ≥0∞) (c : Fin n → ℝ) (r : ℝ) :
    lpClosedBall ρ c r = {x | lpQuasiNorm ρ (x - c) ≤ r} := rfl

@[simp, grind =]
theorem mem_lpClosedBall {n : ℕ} {ρ : ℝ≥0∞} {c x : Fin n → ℝ} {r : ℝ} :
    x ∈ lpClosedBall ρ c r ↔ lpQuasiNorm ρ (x - c) ≤ r := Iff.rfl

@[simp, grind =]
theorem lpClosedBall_top {n : ℕ} (c : Fin n → ℝ) (r : ℝ) :
    lpClosedBall ⊤ c r = Metric.closedBall c r := by ext x; simp [dist_eq_norm]

/-- Two-norm quasi-annulus `A^{ρ₁}_{ρ₂}(c; r) = B_{ρ₁}(c, r) \ B̄_{ρ₂}(c, r)` in `Fin n → ℝ`. -/
def normQuasiAnnulus {n : ℕ} (ρ₁ ρ₂ : ℝ≥0∞) (c : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  lpOpenBall ρ₁ c r \ lpClosedBall ρ₂ c r

/-- Definitional unfolding of `Papers.arxiv_2502_09807.normQuasiAnnulus`. -/
theorem normQuasiAnnulus_def {n : ℕ} (ρ₁ ρ₂ : ℝ≥0∞) (c : Fin n → ℝ) (r : ℝ) :
    normQuasiAnnulus ρ₁ ρ₂ c r = lpOpenBall ρ₁ c r \ lpClosedBall ρ₂ c r := rfl

@[simp, grind =]
theorem mem_normQuasiAnnulus {n : ℕ} {ρ₁ ρ₂ : ℝ≥0∞} {c x : Fin n → ℝ} {r : ℝ} :
    x ∈ normQuasiAnnulus ρ₁ ρ₂ c r ↔
      lpQuasiNorm ρ₁ (x - c) < r ∧ r < lpQuasiNorm ρ₂ (x - c) := by
  simp only [normQuasiAnnulus_def, Set.mem_sdiff, mem_lpOpenBall, mem_lpClosedBall, not_le]

/-- Two-norm annular Diophantine approximation set `W_n(ψ, ‖·‖, ‖·‖_ρ)` in `[0, 1]^n`. -/
noncomputable def normAnnulusApproxSet (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ≥0∞) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ,
    ‖x - ratPoint p q‖ < ψ q / (q : ℝ) ∧ ψ q / (q : ℝ) < lpQuasiNorm ρ (x - ratPoint p q)}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.normAnnulusApproxSet`. -/
theorem normAnnulusApproxSet_def (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ≥0∞) :
    normAnnulusApproxSet n ψ ρ = {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ) ∧
        ψ q / (q : ℝ) < lpQuasiNorm ρ (x - ratPoint p q)} := rfl

@[simp, grind =]
theorem mem_normAnnulusApproxSet {n : ℕ} {ψ : ℕ → ℝ} {ρ : ℝ≥0∞} {x : Fin n → ℝ} :
    x ∈ normAnnulusApproxSet n ψ ρ ↔ x ∈ Set.Icc 0 1 ∧ ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ) ∧
        ψ q / (q : ℝ) < lpQuasiNorm ρ (x - ratPoint p q) := Iff.rfl

/-- Every point of `normAnnulusApproxSet n ψ ρ` lies in `psiApproxSet n ψ`. -/
theorem normAnnulusApproxSet_subset_psiApproxSet (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ≥0∞) :
    normAnnulusApproxSet n ψ ρ ⊆ psiApproxSet n ψ := fun _ hx ↦
  ⟨hx.1, hx.2.mono fun _ ⟨hq, p, hlt, _⟩ ↦ ⟨hq, p, hlt⟩⟩

/-- When `ψ(q) → 0` as `q → ∞`, `normAnnulusApproxSet n ψ ρ` equals the `limsup` of finite unions
of `normQuasiAnnulus ⊤ ρ (p / q) (ψ(q) / q)` over integer tuples `0 ≤ p_i ≤ q`. -/
theorem normAnnulusApproxSet_eq_limsup_biUnion {n : ℕ} {ψ : ℕ → ℝ} (ρ : ℝ≥0∞)
    (hψ : Filter.Tendsto ψ Filter.atTop (𝓝 0)) :
    normAnnulusApproxSet n ψ ρ =
      Filter.limsup (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
        normQuasiAnnulus ⊤ ρ (ratPoint p q) (ψ q / (q : ℝ))) Filter.atTop := by
  ext x
  rw [mem_normAnnulusApproxSet, Filter.mem_limsup_iff_frequently_mem]
  simp only [Set.mem_iUnion, mem_normQuasiAnnulus, lpQuasiNorm_top]
  constructor
  · rintro ⟨hxIcc, hfreq⟩
    have hev : ∀ᶠ q : ℕ in Filter.atTop, ψ q ≤ 1 :=
      (hψ.eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine (hfreq.and_eventually hev).mono fun q ⟨⟨hq1, p, hup, hlow⟩, hψ1⟩ ↦
      ⟨p, fun i ↦ ?_, hup, hlow⟩
    exact int_coord_bounds_of_Icc_of_abs_sub_lt (hxIcc.1 i) (hxIcc.2 i) hq1 hψ1
      ((Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - ratPoint p q) i).trans_lt hup)
  · intro hfreq
    refine ⟨mem_Icc_of_frequently_ratPoint_approx (fun _ ↦ hψ)
      (hfreq.mono fun q ⟨p, hp, hup, _⟩ ↦ ⟨p, hp, fun i ↦
        (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - ratPoint p q) i).trans_lt hup⟩), ?_⟩
    exact (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono
      fun _ ⟨⟨p, _, hup, hlow⟩, hq1⟩ ↦ ⟨hq1, p, hup, hlow⟩

/-- Equivalent `limsup` union representation of `normAnnulusApproxSet n ψ ρ` over `0 ≤ p` and
`‖p‖ ≤ q`. -/
theorem normAnnulusApproxSet_eq_limsup_nonneg_norm_le {n : ℕ} {ψ : ℕ → ℝ} (ρ : ℝ≥0∞)
    (hψ : Filter.Tendsto ψ Filter.atTop (𝓝 0)) :
    normAnnulusApproxSet n ψ ρ =
      Filter.limsup (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : 0 ≤ p ∧ ‖p‖ ≤ (q : ℝ)),
        normQuasiAnnulus ⊤ ρ (ratPoint p q) (ψ q / (q : ℝ))) Filter.atTop := by
  rw [normAnnulusApproxSet_eq_limsup_biUnion ρ hψ]
  congr 1; funext q; ext x; simp only [Set.mem_iUnion, nonneg_and_norm_le_natCast_iff]

/-- Two-norm exact-type approximation set `Exact^*_n(ψ, ‖·‖, ‖·‖_ρ)` in `[0, 1]^n`: points that
are `ψ`-approximable in the maximum norm while eventually satisfying
`ψ(q) / q < lpQuasiNorm ρ (x - p / q)` for all `p ∈ ℤ^n`. -/
noncomputable def normExactApproxSet (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ≥0∞) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 |
    (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, ψ q / (q : ℝ) < lpQuasiNorm ρ (x - ratPoint p q)}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.normExactApproxSet`. -/
theorem normExactApproxSet_def (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ≥0∞) :
    normExactApproxSet n ψ ρ = {x ∈ Set.Icc 0 1 |
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
        ∀ᶠ q : ℕ in Filter.atTop,
          ∀ p : Fin n → ℤ, ψ q / (q : ℝ) < lpQuasiNorm ρ (x - ratPoint p q)} := rfl

@[simp, grind =]
theorem mem_normExactApproxSet {n : ℕ} {ψ : ℕ → ℝ} {ρ : ℝ≥0∞} {x : Fin n → ℝ} :
    x ∈ normExactApproxSet n ψ ρ ↔ x ∈ Set.Icc 0 1 ∧
      (∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖x - ratPoint p q‖ < ψ q / (q : ℝ)) ∧
      ∀ᶠ q : ℕ in Filter.atTop,
        ∀ p : Fin n → ℤ, ψ q / (q : ℝ) < lpQuasiNorm ρ (x - ratPoint p q) :=
  ⟨fun ⟨hx, hf, hc⟩ ↦ ⟨hx, hf, hc⟩, fun ⟨hx, hf, hc⟩ ↦ ⟨hx, hf, hc⟩⟩

/-- Every point of `normExactApproxSet n ψ ρ` belongs to `normAnnulusApproxSet n ψ ρ`. -/
theorem normExactApproxSet_subset_normAnnulusApproxSet (n : ℕ) (ψ : ℕ → ℝ) (ρ : ℝ≥0∞) :
    normExactApproxSet n ψ ρ ⊆ normAnnulusApproxSet n ψ ρ :=
  fun _ ⟨hxIcc, hfreq, hev⟩ ↦ ⟨hxIcc, (hfreq.and_eventually hev).mono
    fun _ ⟨⟨hq1, p, hup⟩, hlow⟩ ↦ ⟨hq1, p, hup, hlow p⟩⟩

/-! ### Inscribed Shifted Balls and Boundary/Offset Counterexample Witnesses -/

/-- For `2 ≤ n`, `0 < ρ < ⊤`, `0 < r`, any center `c : Fin n → ℝ`, and any sign vector
`σ : Fin n → ℝ` with `σ i ∈ {1, -1}`, the shifted max-norm ball with coordinate offset
`r * (1 + n ^ (-(1 / ρ.toReal))) / 2` and radius `r * (1 - n ^ (-(1 / ρ.toReal))) / 2` has
strictly positive radius and lies inside `normQuasiAnnulus ⊤ ρ c r`. -/
theorem ball_shifted_subset_normQuasiAnnulus {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ≥0∞}
    (hρ0 : 0 < ρ) (hρ_top : ρ < ⊤) {r : ℝ} (hr : 0 < r) (c : Fin n → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ i : Fin n, σ i = 1 ∨ σ i = -1) :
    let offset : ℝ := r * (1 + (n : ℝ) ^ (-(1 / ρ.toReal))) / 2
    let rad : ℝ := r * (1 - (n : ℝ) ^ (-(1 / ρ.toReal))) / 2
    0 < rad ∧ Metric.ball (fun i ↦ c i + σ i * offset) rad ⊆ normQuasiAnnulus ⊤ ρ c r := by
  intro offset rad
  have hp : 0 < ρ.toReal := ENNReal.toReal_pos hρ0.ne' hρ_top.ne
  have hn1 : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans hn1
  set α : ℝ := (n : ℝ) ^ (-(1 / ρ.toReal))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα_lt1 : α < 1 := Real.rpow_lt_one_of_one_lt_of_neg hn1 (neg_neg_of_pos (one_div_pos.mpr hp))
  have hrad_pos : 0 < rad := div_pos (mul_pos hr (sub_pos.mpr hα_lt1)) zero_lt_two
  have hoffset_pos : 0 < offset := div_pos (mul_pos hr (by linarith)) zero_lt_two
  refine ⟨hrad_pos, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hx
  rw [mem_normQuasiAnnulus, lpQuasiNorm_top, lpQuasiNorm_of_pos_of_lt_top hρ0 hρ_top]
  have hcoord_ball : ∀ i : Fin n, |x i - (c i + σ i * offset)| < rad := fun i ↦
    (Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - fun j ↦ c j + σ j * offset) i).trans_lt hx
  have hσ_abs : ∀ i : Fin n, |σ i * offset| = offset := fun i ↦ by
    rcases hσ i with h | h <;> simp [h, abs_of_pos hoffset_pos]
  refine ⟨(pi_norm_lt_iff hr).mpr fun i ↦ ?_, ?_⟩
  · rw [Pi.sub_apply, Real.norm_eq_abs]
    have htri : |x i - c i| ≤ |x i - (c i + σ i * offset)| + |σ i * offset| := by
      simpa [sub_add_eq_sub_sub] using abs_add_le (x i - (c i + σ i * offset)) (σ i * offset)
    have hsum_eq : rad + offset = r := by dsimp only [rad, offset]; ring
    linarith [hcoord_ball i, hσ_abs i]
  · have hcoord_low : ∀ i : Fin n, r * α < |x i - c i| := fun i ↦ by
      have hrev := abs_sub_abs_le_abs_sub (σ i * offset) ((c i + σ i * offset) - x i)
      rw [abs_sub_comm (c i + σ i * offset) (x i),
        show σ i * offset - (c i + σ i * offset - x i) = x i - c i by ring] at hrev
      have hdiff_eq : offset - rad = r * α := by dsimp only [offset, rad]; ring
      linarith [hcoord_ball i, hσ_abs i]
    have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (by omega)
    have hrα_pos : 0 < r * α := mul_pos hr hα_pos
    have hsum_gt : (∑ _ : Fin n, (r * α) ^ ρ.toReal) < ∑ i : Fin n, |x i - c i| ^ ρ.toReal :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦
        Real.rpow_lt_rpow hrα_pos.le (hcoord_low i) hp
    have hsum_lhs : (∑ _ : Fin n, (r * α) ^ ρ.toReal) = r ^ ρ.toReal := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Real.mul_rpow hr.le hα_pos.le, ← Real.rpow_mul hn_pos.le,
        neg_mul, one_div_mul_cancel hp.ne', Real.rpow_neg_one]
      field_simp [hn_pos.ne']
    rw [hsum_lhs] at hsum_gt
    calc
      r = (r ^ ρ.toReal) ^ (1 / ρ.toReal) := by
        rw [← Real.rpow_mul hr.le, mul_one_div_cancel hp.ne', Real.rpow_one]
      _ < (∑ i : Fin n, |x i - c i| ^ ρ.toReal) ^ (1 / ρ.toReal) :=
        Real.rpow_lt_rpow (Real.rpow_pos_of_pos hr _).le hsum_gt (one_div_pos.mpr hp)

/-- In dimension `1`, `lpQuasiNorm ρ y = ‖y‖` for every `0 < ρ`, so `normAnnulusApproxSet 1 ψ ρ`
is empty for every approximation function `ψ`. -/
theorem normAnnulusApproxSet_dim_one_eq_empty (ψ : ℕ → ℝ) {ρ : ℝ≥0∞} (hρ : 0 < ρ) :
    normAnnulusApproxSet 1 ψ ρ = ∅ := by
  have h1norm : ∀ y : Fin 1 → ℝ, lpQuasiNorm ρ y = ‖y‖ := fun y ↦ by
    have hnorm : ‖y‖ = |y 0| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by
        fin_cases i; simp [Real.norm_eq_abs])
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm y 0)
    by_cases htop : ρ = ⊤
    · subst htop; exact lpQuasiNorm_top y
    · have hp : 0 < ρ.toReal := ENNReal.toReal_pos hρ.ne' htop
      rw [lpQuasiNorm_of_pos_of_lt_top hρ (lt_top_iff_ne_top.mpr htop), Fin.sum_univ_one,
        ← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one, hnorm]
  ext x
  simp only [mem_normAnnulusApproxSet, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hfreq
  rcases hfreq.exists with ⟨q, _, p, hlt, hgt⟩
  rw [h1norm] at hgt
  exact lt_asymm hlt hgt

/-- Dimension-one counterexample witness: for `τ_ψ ≥ 1` and `ρ = 2`,
`dimH (normAnnulusApproxSet 1 (fun q ↦ q ^ (-τ_ψ)) 2) = 0`, whereas `(1 + 1) / (1 + τ_ψ) ≠ 0`. -/
theorem dimH_normAnnulusApproxSet_dim_one_counterexample {τ_ψ : ℝ} (hτ : 1 ≤ τ_ψ) :
    dimH (normAnnulusApproxSet 1 (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ)) 2) = 0 ∧
      ((1 : ℝ) + 1) / (1 + τ_ψ) ≠ 0 := by
  rw [normAnnulusApproxSet_dim_one_eq_empty _ zero_lt_two, dimH_empty]
  exact ⟨rfl, div_ne_zero (by norm_num) (by linarith)⟩

/-- When `ρ = ⊤`, `normAnnulusApproxSet n ψ ⊤` is empty for all `n : ℕ` and `ψ : ℕ → ℝ`. -/
@[simp, grind =]
theorem normAnnulusApproxSet_top_eq_empty (n : ℕ) (ψ : ℕ → ℝ) :
    normAnnulusApproxSet n ψ ⊤ = ∅ := by
  ext x
  simp only [mem_normAnnulusApproxSet, lpQuasiNorm_top, Set.mem_empty_iff_false, iff_false, not_and]
  intro _ hfreq
  rcases hfreq.exists with ⟨q, _, p, hlt, hgt⟩
  exact lt_asymm hlt hgt

/-- Hausdorff dimension vanishing when `ρ = ⊤`: for all `n : ℕ` and `τ_ψ : ℝ`,
`dimH (normAnnulusApproxSet n (fun q ↦ q ^ (-τ_ψ)) ⊤) = 0`. -/
theorem dimH_normAnnulusApproxSet_top (n : ℕ) (τ_ψ : ℝ) :
    dimH (normAnnulusApproxSet n (fun q : ℕ ↦ (q : ℝ) ^ (-τ_ψ)) ⊤) = 0 := by
  rw [normAnnulusApproxSet_top_eq_empty, dimH_empty]

/-- Disproof of the unedited shifted-ball inclusion: for `2 ≤ n`, `0 < ρ < ⊤`, `0 < r`, any
center `c : Fin n → ℝ`, and any `σ : Fin n → ℝ` with `|σ i| = 1`, the max-norm ball centered at
`c + σ * (r * (n ^ (1 / ρ.toReal) + n ^ (-(1 / ρ.toReal))) / 2)` of radius
`r * (n ^ (1 / ρ.toReal) - n ^ (-(1 / ρ.toReal)))` is not a subset of
`normQuasiAnnulus ⊤ ρ c r`. -/
theorem not_subset_normQuasiAnnulus_paper_offset {n : ℕ} (hn : 2 ≤ n) {ρ : ℝ≥0∞}
    (hρ0 : 0 < ρ) (hρ_top : ρ < ⊤) {r : ℝ} (hr : 0 < r) (c : Fin n → ℝ)
    {σ : Fin n → ℝ} (hσ : ∀ i : Fin n, |σ i| = 1) :
    ¬ (Metric.ball
        (fun i ↦ c i + σ i * (r * ((n : ℝ) ^ (1 / ρ.toReal) + (n : ℝ) ^ (-(1 / ρ.toReal))) / 2))
        (r * ((n : ℝ) ^ (1 / ρ.toReal) - (n : ℝ) ^ (-(1 / ρ.toReal)))) ⊆
      normQuasiAnnulus ⊤ ρ c r) := by
  intro hsub
  have hp : 0 < ρ.toReal := ENNReal.toReal_pos hρ0.ne' hρ_top.ne
  have hn1 : 1 < (n : ℝ) := Nat.one_lt_cast.mpr hn
  set u : ℝ := (n : ℝ) ^ (1 / ρ.toReal)
  set v : ℝ := (n : ℝ) ^ (-(1 / ρ.toReal))
  have hu_gt1 : 1 < u := Real.one_lt_rpow hn1 (one_div_pos.mpr hp)
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt1
  have hv_eq_inv : v = u⁻¹ := Real.rpow_neg (zero_le_one.trans hn1.le) (1 / ρ.toReal)
  have hv_pos : 0 < v := hv_eq_inv ▸ inv_pos.mpr hu_pos
  have hv_lt1 : v < 1 := hv_eq_inv ▸ inv_lt_one_of_one_lt₀ hu_gt1
  set c' : Fin n → ℝ := fun i ↦ c i + σ i * (r * (u + v) / 2)
  have hmem_ann := hsub (Metric.mem_ball_self (mul_pos hr (by linarith)))
  rw [mem_normQuasiAnnulus, lpQuasiNorm_top] at hmem_ann
  let i₀ : Fin n := ⟨0, by omega⟩
  have hcoord : |(c' - c) i₀| ≤ ‖c' - c‖ :=
    Real.norm_eq_abs _ ▸ norm_le_pi_norm (c' - c) i₀
  have huv_pos : 0 < r * (u + v) / 2 := div_pos (mul_pos hr (by linarith)) zero_lt_two
  have hval : |(c' - c) i₀| = r * (u + v) / 2 := by
    simp only [c', Pi.sub_apply, add_sub_cancel_left, abs_mul, hσ i₀, one_mul, abs_of_pos huv_pos]
  have hamgm : 1 < (u + v) / 2 := by
    rw [hv_eq_inv]
    have hsq : 0 < (u - 1) ^ 2 / (2 * u) :=
      div_pos (sq_pos_of_pos (sub_pos.mpr hu_gt1)) (mul_pos zero_lt_two hu_pos)
    have hident : (u + u⁻¹) / 2 - 1 = (u - 1) ^ 2 / (2 * u) := by
      field_simp [hu_pos.ne']; ring
    linarith
  linarith [hmem_ann.1, mul_lt_mul_of_pos_left hamgm hr]

/-! ### Subsection 1.2 & Section 2: Rectangular Annuli and Perturbed Approximation -/

/-- Rectangular annulus `A_{p,q}(Ψ, Φ)` around `p / q` in `Fin n → ℝ`: the difference between the
open outer hyperrectangle `∏ i, B(p_i / q, Ψ_i(q) / q)` and the closed inner hyperrectangle
`∏ i, B̄(p_i / q, (1 - Φ_i(q)) Ψ_i(q) / q)`. -/
noncomputable def rectAnnulus {n : ℕ} (p : Fin n → ℤ) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  ({x : Fin n → ℝ | ∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)}) \
    ({x : Fin n → ℝ |
      ∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| ≤ (1 - Φ i q) * (Ψ i q / (q : ℝ))})

/-- Definitional unfolding of `Papers.arxiv_2502_09807.rectAnnulus`. -/
theorem rectAnnulus_def {n : ℕ} (p : Fin n → ℤ) (q : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) :
    rectAnnulus p q Ψ Φ =
      ({x : Fin n → ℝ | ∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)}) \
        ({x : Fin n → ℝ |
          ∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| ≤ (1 - Φ i q) * (Ψ i q / (q : ℝ))}) := rfl

@[simp, grind =]
theorem mem_rectAnnulus {n : ℕ} {p : Fin n → ℤ} {q : ℕ} {Ψ Φ : Fin n → ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ rectAnnulus p q Ψ Φ ↔
      (∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
        ∃ j : Fin n, (1 - Φ j q) * (Ψ j q / (q : ℝ)) < |x j - (p j : ℝ) / (q : ℝ)| := by
  simp only [rectAnnulus_def, Set.mem_sdiff, Set.mem_ofPred, not_forall, not_le]

/-- Weighted Diophantine approximation set by rectangular annuli `W_n(Ψ, Φ)` in `[0, 1]^n`. -/
noncomputable def rectAnnulusApproxSet (n : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop, 1 ≤ q ∧ ∃ p : Fin n → ℤ,
    (∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
      ∃ j : Fin n, (1 - Φ j q) * (Ψ j q / (q : ℝ)) < |x j - (p j : ℝ) / (q : ℝ)|}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.rectAnnulusApproxSet`. -/
theorem rectAnnulusApproxSet_def (n : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) :
    rectAnnulusApproxSet n Ψ Φ = {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, (∀ i : Fin n, |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
        ∃ j : Fin n, (1 - Φ j q) * (Ψ j q / (q : ℝ)) < |x j - (p j : ℝ) / (q : ℝ)|} := rfl

@[simp, grind =]
theorem mem_rectAnnulusApproxSet {n : ℕ} {Ψ Φ : Fin n → ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ rectAnnulusApproxSet n Ψ Φ ↔
      x ∈ Set.Icc 0 1 ∧ ∃ᶠ q : ℕ in Filter.atTop,
        1 ≤ q ∧ ∃ p : Fin n → ℤ, x ∈ rectAnnulus p q Ψ Φ := by
  simp only [rectAnnulusApproxSet_def, Set.mem_sep_iff, mem_rectAnnulus]

/-- When `Ψ i q → 0` as `q → ∞` for every `i`, `rectAnnulusApproxSet n Ψ Φ` equals the `limsup`
of finite unions of `rectAnnulus p q Ψ Φ` over integer tuples `0 ≤ p_i ≤ q`. -/
theorem rectAnnulusApproxSet_eq_limsup_biUnion {n : ℕ} {Ψ : Fin n → ℕ → ℝ} (Φ : Fin n → ℕ → ℝ)
    (hΨ : ∀ i : Fin n, Filter.Tendsto (Ψ i) Filter.atTop (𝓝 0)) :
    rectAnnulusApproxSet n Ψ Φ =
      Filter.limsup (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
        rectAnnulus p q Ψ Φ) Filter.atTop := by
  ext x
  rw [mem_rectAnnulusApproxSet, Filter.mem_limsup_iff_frequently_mem]
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨hxIcc, hfreq⟩
    have hev : ∀ᶠ q : ℕ in Filter.atTop, ∀ i : Fin n, Ψ i q ≤ 1 :=
      Filter.eventually_all.mpr fun i ↦
        ((hΨ i).eventually (gt_mem_nhds zero_lt_one)).mono fun _ h ↦ h.le
    refine (hfreq.and_eventually hev).mono fun q ⟨⟨hq1, p, hmem⟩, hΨ1⟩ ↦ ⟨p, fun i ↦ ?_, hmem⟩
    exact int_coord_bounds_of_Icc_of_abs_sub_lt (hxIcc.1 i) (hxIcc.2 i) hq1 (hΨ1 i)
      ((mem_rectAnnulus.mp hmem).1 i)
  · intro hfreq
    refine ⟨mem_Icc_of_frequently_ratPoint_approx hΨ
      (hfreq.mono fun q ⟨p, hp, hmem⟩ ↦ ⟨p, hp, (mem_rectAnnulus.mp hmem).1⟩), ?_⟩
    exact (hfreq.and_eventually (Filter.eventually_ge_atTop 1)).mono
      fun _ ⟨⟨p, _, hmem⟩, hq1⟩ ↦ ⟨hq1, p, hmem⟩

/-- Equivalent `limsup` union representation of `rectAnnulusApproxSet n Ψ Φ` over `0 ≤ p` and
`‖p‖ ≤ q`. -/
theorem rectAnnulusApproxSet_eq_limsup_nonneg_norm_le {n : ℕ} {Ψ : Fin n → ℕ → ℝ}
    (Φ : Fin n → ℕ → ℝ) (hΨ : ∀ i : Fin n, Filter.Tendsto (Ψ i) Filter.atTop (𝓝 0)) :
    rectAnnulusApproxSet n Ψ Φ =
      Filter.limsup (fun q : ℕ ↦ ⋃ (p : Fin n → ℤ) (_ : 0 ≤ p ∧ ‖p‖ ≤ (q : ℝ)),
        rectAnnulus p q Ψ Φ) Filter.atTop := by
  rw [rectAnnulusApproxSet_eq_limsup_biUnion Φ hΨ]
  congr 1; funext q; ext x; simp only [Set.mem_iUnion, nonneg_and_norm_le_natCast_iff]

/-- For `1 ≤ n`, a rectangular annulus with constant coordinate profiles `Ψ i = ψ` and `Φ i = φ`
equals `maxNormAnnulus (ratPoint p q) (ψ q / q) ((1 - φ q) * (ψ q / q))`. -/
theorem rectAnnulus_const_eq {n : ℕ} (hn : 1 ≤ n) (p : Fin n → ℤ) (q : ℕ) (ψ φ : ℕ → ℝ) :
    rectAnnulus p q (fun _ ↦ ψ) (fun _ ↦ φ) =
      maxNormAnnulus (ratPoint p q) (ψ q / (q : ℝ)) ((1 - φ q) * (ψ q / (q : ℝ))) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  ext x
  rw [mem_rectAnnulus, mem_maxNormAnnulus_iff_norm]
  have hnorm_eq : ‖x - ratPoint p q‖ =
      Finset.univ.sup' Finset.univ_nonempty (fun i : Fin n ↦ |x i - (p i : ℝ) / (q : ℝ)|) := by
    apply le_antisymm
    · refine (pi_norm_le_iff_of_nonneg ?_).mpr fun i ↦ ?_
      · obtain ⟨i₀⟩ := ‹Nonempty (Fin n)›
        exact (abs_nonneg _).trans (Finset.le_sup' (fun j ↦ |x j - (p j : ℝ) / (q : ℝ)|)
          (Finset.mem_univ i₀))
      · rw [Pi.sub_apply, ratPoint_apply, Real.norm_eq_abs]
        exact Finset.le_sup' (fun j ↦ |x j - (p j : ℝ) / (q : ℝ)|) (Finset.mem_univ i)
    · exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦
        Real.norm_eq_abs _ ▸ norm_le_pi_norm (x - ratPoint p q) i
  rw [hnorm_eq, Finset.lt_sup'_iff, Finset.sup'_lt_iff, and_comm]; simp

/-- For `1 ≤ n`, specializing `rectAnnulusApproxSet n` to constant coordinate profiles `Ψ i = ψ`
and `Φ i = φ` recovers `annulusApproxSet n ψ φ`. -/
theorem rectAnnulusApproxSet_const_eq {n : ℕ} (hn : 1 ≤ n) (ψ φ : ℕ → ℝ) :
    rectAnnulusApproxSet n (fun _ ↦ ψ) (fun _ ↦ φ) = annulusApproxSet n ψ φ := by
  ext x; simp [mem_rectAnnulusApproxSet, rectAnnulus_const_eq hn, dist_eq_norm]

/-- Modified covering exponent `τ_{k(j)}` for coordinate `j` and scale index `k`: equal to
`τ_ψ j + τ_φ j` when `k = j`, and `τ_ψ k` when `k ≠ j`. -/
def rectAnnulusTau {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) (j k : Fin n) : ℝ :=
  if k = j then τ_ψ j + τ_φ j else τ_ψ k

/-- Definitional unfolding of `Papers.arxiv_2502_09807.rectAnnulusTau`. -/
theorem rectAnnulusTau_def {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) (j k : Fin n) :
    rectAnnulusTau τ_ψ τ_φ j k = if k = j then τ_ψ j + τ_φ j else τ_ψ k := rfl

@[simp, grind =]
theorem rectAnnulusTau_self {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) (j : Fin n) :
    rectAnnulusTau τ_ψ τ_φ j j = τ_ψ j + τ_φ j := by simp [rectAnnulusTau_def]

/-- When `k ≠ j`, `rectAnnulusTau τ_ψ τ_φ j k` equals `τ_ψ k`. -/
theorem rectAnnulusTau_of_ne {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) {j k : Fin n} (hk : k ≠ j) :
    rectAnnulusTau τ_ψ τ_φ j k = τ_ψ k := by simp [rectAnnulusTau_def, hk]

/-- Coordinate-wise Hausdorff dimension exponent for the `j`-th shifted rectangular family, given
by minimizing the covering ratio over `k : Fin n`. -/
noncomputable def rectAnnulusDimForCoord {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) (j : Fin n) : ℝ :=
  let _ : Nonempty (Fin n) := ⟨j⟩
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
    ((n : ℝ) + 1 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
        (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
      max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j)) /
      (1 + rectAnnulusTau τ_ψ τ_φ j k)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.rectAnnulusDimForCoord`. -/
theorem rectAnnulusDimForCoord_def {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) (j : Fin n) :
    let _ : Nonempty (Fin n) := ⟨j⟩
    rectAnnulusDimForCoord τ_ψ τ_φ j =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin n ↦
        ((n : ℝ) + 1 +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
            (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
          max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j)) /
          (1 + rectAnnulusTau τ_ψ τ_φ j k) := rfl

/-- `rectAnnulusDimForCoord τ_ψ τ_φ j` is bounded above by the covering ratio at any `k`. -/
theorem rectAnnulusDimForCoord_le {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ) (j k : Fin n) :
    rectAnnulusDimForCoord τ_ψ τ_φ j ≤
      ((n : ℝ) + 1 +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
          (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
        max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j)) /
        (1 + rectAnnulusTau τ_ψ τ_φ j k) := by
  let _ : Nonempty (Fin n) := ⟨j⟩
  exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Characterization of lower bounds on `rectAnnulusDimForCoord τ_ψ τ_φ j`. -/
theorem le_rectAnnulusDimForCoord_iff {n : ℕ} {τ_ψ τ_φ : Fin n → ℝ} {j : Fin n} {c : ℝ} :
    c ≤ rectAnnulusDimForCoord τ_ψ τ_φ j ↔
      ∀ k : Fin n, c ≤
        ((n : ℝ) + 1 +
          (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i ≠ j ∧ τ_ψ i < rectAnnulusTau τ_ψ τ_φ j k),
            (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ i)) +
          max 0 (rectAnnulusTau τ_ψ τ_φ j k - τ_ψ j - τ_φ j)) /
          (1 + rectAnnulusTau τ_ψ τ_φ j k) := by
  let _ : Nonempty (Fin n) := ⟨j⟩
  simp [rectAnnulusDimForCoord_def, Finset.le_inf'_iff]

/-- Hausdorff dimension formula for `rectAnnulusApproxSet n Ψ Φ` under power-law profiles
`Ψ i q = q^{-τ_ψ i}` and `Φ i q = q^{-τ_φ i}`: `0` when `n = 0`, and
`max_{j : Fin n} rectAnnulusDimForCoord τ_ψ τ_φ j` when `1 ≤ n`. -/
noncomputable def rectAnnulusDimFormula (n : ℕ) (τ_ψ τ_φ : Fin n → ℝ) : ℝ :=
  if hn : n = 0 then 0
  else
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
    Finset.univ.sup' Finset.univ_nonempty (rectAnnulusDimForCoord τ_ψ τ_φ)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.rectAnnulusDimFormula`. -/
theorem rectAnnulusDimFormula_def (n : ℕ) (τ_ψ τ_φ : Fin n → ℝ) :
    rectAnnulusDimFormula n τ_ψ τ_φ = if hn : n = 0 then 0 else
      let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hn)
      Finset.univ.sup' Finset.univ_nonempty (rectAnnulusDimForCoord τ_ψ τ_φ) := rfl

@[simp, grind =]
theorem rectAnnulusDimFormula_zero (τ_ψ τ_φ : Fin 0 → ℝ) :
    rectAnnulusDimFormula 0 τ_ψ τ_φ = 0 := by simp [rectAnnulusDimFormula_def]

/-- Each coordinate exponent `rectAnnulusDimForCoord τ_ψ τ_φ j` is bounded above by
`rectAnnulusDimFormula n τ_ψ τ_φ`. -/
theorem rectAnnulusDimForCoord_le_rectAnnulusDimFormula {n : ℕ} (τ_ψ τ_φ : Fin n → ℝ)
    (j : Fin n) :
    rectAnnulusDimForCoord τ_ψ τ_φ j ≤ rectAnnulusDimFormula n τ_ψ τ_φ := by
  have hn : n ≠ 0 := (Fin.pos_iff_nonempty.mpr ⟨j⟩).ne'
  simp only [rectAnnulusDimFormula_def, hn, ↓reduceDIte]
  exact Finset.le_sup' (rectAnnulusDimForCoord τ_ψ τ_φ) (Finset.mem_univ j)

/-- For `1 ≤ n` and positive isotropic exponents `τ_ψ = fun _ ↦ t_ψ` and `τ_φ = fun _ ↦ t_φ`
(`0 < t_ψ`, `0 < t_φ`), `rectAnnulusDimFormula` reduces to `annulusDimFormula n t_ψ t_φ`. -/
theorem rectAnnulusDimFormula_const_eq {n : ℕ} (hn : 1 ≤ n) {t_ψ t_φ : ℝ}
    (hψ : 0 < t_ψ) (hφ : 0 < t_φ) :
    rectAnnulusDimFormula n (fun _ ↦ t_ψ) (fun _ ↦ t_φ) = annulusDimFormula n t_ψ t_φ := by
  have hn0 : n ≠ 0 := by omega
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hcoord : ∀ j : Fin n,
      rectAnnulusDimForCoord (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j = annulusDimFormula n t_ψ t_φ := by
    intro j
    have hkj :
        ((n : ℝ) + 1 + (∑ i ∈ Finset.univ.filter
            (fun i : Fin n ↦ i ≠ j ∧ t_ψ < rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j j),
            (rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j j - t_ψ)) +
          max 0 (rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j j - t_ψ - t_φ)) /
          (1 + rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j j) =
        ((n : ℝ) + 1 + ((n : ℝ) - 1) * t_φ) / (1 + t_ψ + t_φ) := by
      simp only [rectAnnulusTau_self, lt_add_iff_pos_right, hφ, and_true, add_sub_cancel_left,
        sub_self, max_self, add_zero]
      have hcard : (Finset.univ.filter fun i : Fin n ↦ i ≠ j).card = n - 1 := by
        rw [show (Finset.univ.filter fun i : Fin n ↦ i ≠ j) = Finset.univ.erase j by
          ext i; simp [and_comm]]
        simp
      rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one, ← add_assoc]
    have hkne : ∀ k : Fin n, k ≠ j →
        ((n : ℝ) + 1 + (∑ i ∈ Finset.univ.filter
            (fun i : Fin n ↦ i ≠ j ∧ t_ψ < rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j k),
            (rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j k - t_ψ)) +
          max 0 (rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j k - t_ψ - t_φ)) /
          (1 + rectAnnulusTau (fun _ ↦ t_ψ) (fun _ ↦ t_φ) j k) =
        ((n : ℝ) + 1) / (1 + t_ψ) := fun k hk ↦ by
      rw [rectAnnulusTau_of_ne _ _ hk]
      have hmax : max (0 : ℝ) (-t_φ) = 0 := max_eq_left (by linarith)
      simp [hmax]
    apply le_antisymm
    · by_cases hn2 : 2 ≤ n
      · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn2
        obtain ⟨k, hk⟩ : ∃ k : Fin n, k ≠ j := exists_ne j
        exact le_min ((rectAnnulusDimForCoord_le _ _ j k).trans_eq (hkne k hk))
          ((rectAnnulusDimForCoord_le _ _ j j).trans_eq hkj)
      · have hn_eq1 : n = 1 := by omega
        subst hn_eq1
        rw [annulusDimFormula_def, min_eq_right]
        · exact (rectAnnulusDimForCoord_le _ _ j j).trans_eq hkj
        · norm_num
          rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    · rw [le_rectAnnulusDimForCoord_iff]; intro k
      by_cases hk : k = j
      · subst hk; rw [hkj, annulusDimFormula_def]; exact min_le_right _ _
      · rw [hkne k hk, annulusDimFormula_def]; exact min_le_left _ _
  simp only [rectAnnulusDimFormula_def, hn0, ↓reduceDIte]
  refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun j _ ↦ (hcoord j).le) ?_
  obtain ⟨j₀⟩ := ‹Nonempty (Fin n)›
  exact (hcoord j₀).symm.le.trans (Finset.le_sup' _ (Finset.mem_univ j₀))

/-- The `γ`-perturbed `ψ`-approximable set `W^γ_n(ψ)` in `[0, 1]^n`: points `x ∈ [0, 1]^n`
satisfying `‖q • x - p + γ(p, q)‖ < ψ(q)` for infinitely many `q ≥ 1` and `p ∈ ℤ^n`. -/
noncomputable def perturbedApproxSet (n : ℕ) (ψ : ℕ → ℝ)
    (γ : (Fin n → ℤ) → ℕ → Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
    1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖(q : ℝ) • x - (fun i ↦ (p i : ℝ)) + γ p q‖ < ψ q}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.perturbedApproxSet`. -/
theorem perturbedApproxSet_def (n : ℕ) (ψ : ℕ → ℝ) (γ : (Fin n → ℤ) → ℕ → Fin n → ℝ) :
    perturbedApproxSet n ψ γ = {x ∈ Set.Icc 0 1 | ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖(q : ℝ) • x - (fun i ↦ (p i : ℝ)) + γ p q‖ < ψ q} := rfl

@[simp, grind =]
theorem mem_perturbedApproxSet {n : ℕ} {ψ : ℕ → ℝ} {γ : (Fin n → ℤ) → ℕ → Fin n → ℝ}
    {x : Fin n → ℝ} :
    x ∈ perturbedApproxSet n ψ γ ↔ x ∈ Set.Icc 0 1 ∧ ∃ᶠ q : ℕ in Filter.atTop,
      1 ≤ q ∧ ∃ p : Fin n → ℤ, ‖(q : ℝ) • x - (fun i ↦ (p i : ℝ)) + γ p q‖ < ψ q := Iff.rfl

/-- Ball reformulation of the perturbed approximation condition for `1 ≤ q`. -/
theorem norm_smul_sub_add_lt_iff_mem_ball {n : ℕ} {q : ℕ} (hq : 1 ≤ q)
    (x : Fin n → ℝ) (p : Fin n → ℤ) (γ : (Fin n → ℤ) → ℕ → Fin n → ℝ) (ψ : ℕ → ℝ) :
    ‖(q : ℝ) • x - (fun i ↦ (p i : ℝ)) + γ p q‖ < ψ q ↔
      x ∈ Metric.ball (ratPoint p q - (q : ℝ)⁻¹ • γ p q) (ψ q / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ hq_pos]
  have hvec : (q : ℝ) • (x - (ratPoint p q - (q : ℝ)⁻¹ • γ p q)) =
      (q : ℝ) • x - (fun i ↦ (p i : ℝ)) + γ p q := by
    ext i
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ratPoint_apply, smul_eq_mul]
    field_simp [hq_pos.ne']; ring
  rw [← hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hq_pos, mul_comm]

@[simp, grind =]
theorem perturbedApproxSet_zero (n : ℕ) (ψ : ℕ → ℝ) :
    perturbedApproxSet n ψ 0 = psiApproxSet n ψ := by
  ext x
  simp only [mem_perturbedApproxSet, mem_psiApproxSet, and_congr_right_iff]
  intro _
  refine Filter.frequently_congr (Eventually.of_forall fun q ↦ and_congr_right fun hq ↦ ?_)
  refine exists_congr fun p ↦ ?_
  rw [norm_smul_sub_add_lt_iff_mem_ball hq x p 0 ψ]
  simp [Metric.mem_ball, dist_eq_norm]

/-! ### Section 4: Shifted Hyperrectangles and Rectangular Annulus Decomposition -/

/-- Positive `j`-shifted open hyperrectangle `R^{j,+}_{p,q}(Ψ, Φ)` in `Fin n → ℝ`, with `j`-th
coordinate ball `B(p_j / q + (2 - Φ_j(q)) Ψ_j(q) / (2 q), Φ_j(q) Ψ_j(q) / (2 q))` and
`B(p_i / q, Ψ_i(q) / q)` for `i ≠ j`. -/
noncomputable def shiftedRectPos {n : ℕ} (j : Fin n) (p : Fin n → ℤ) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin n, i ≠ j → |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
      |x j - ((p j : ℝ) / (q : ℝ) + (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))| <
        Φ j q * Ψ j q / (2 * (q : ℝ))}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.shiftedRectPos`. -/
theorem shiftedRectPos_def {n : ℕ} (j : Fin n) (p : Fin n → ℤ) (q : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectPos j p q Ψ Φ = {x : Fin n → ℝ |
      (∀ i : Fin n, i ≠ j → |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
        |x j - ((p j : ℝ) / (q : ℝ) + (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))| <
          Φ j q * Ψ j q / (2 * (q : ℝ))} := rfl

@[simp, grind =]
theorem mem_shiftedRectPos {n : ℕ} {j : Fin n} {p : Fin n → ℤ} {q : ℕ}
    {Ψ Φ : Fin n → ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ shiftedRectPos j p q Ψ Φ ↔
      (∀ i : Fin n, i ≠ j → |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
        |x j - ((p j : ℝ) / (q : ℝ) + (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))| <
          Φ j q * Ψ j q / (2 * (q : ℝ)) := Iff.rfl

/-- Cartesian-product representation of `shiftedRectPos` as a product of 1D open balls. -/
theorem shiftedRectPos_eq_pi_ball {n : ℕ} (j : Fin n) (p : Fin n → ℤ) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectPos j p q Ψ Φ = Set.univ.pi fun i : Fin n ↦
      if i = j then
        Metric.ball ((p j : ℝ) / (q : ℝ) + (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))
          (Φ j q * Ψ j q / (2 * (q : ℝ)))
      else Metric.ball ((p i : ℝ) / (q : ℝ)) (Ψ i q / (q : ℝ)) := by
  ext x; simp only [mem_shiftedRectPos, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨hne, hj⟩ i
    split_ifs with hij
    · subst hij; simpa only [Metric.mem_ball, Real.dist_eq] using hj
    · simpa only [Metric.mem_ball, Real.dist_eq] using hne i hij
  · intro h
    refine ⟨fun i hij ↦ ?_, ?_⟩
    · have hi := h i
      simp only [hij, ↓reduceIte, Metric.mem_ball, Real.dist_eq] at hi
      exact hi
    · have hj := h j
      simp only [↓reduceIte, Metric.mem_ball, Real.dist_eq] at hj
      exact hj

/-- Negative `j`-shifted open hyperrectangle `R^{j,-}_{p,q}(Ψ, Φ)` in `Fin n → ℝ`, with `j`-th
coordinate ball `B(p_j / q - (2 - Φ_j(q)) Ψ_j(q) / (2 q), Φ_j(q) Ψ_j(q) / (2 q))` and
`B(p_i / q, Ψ_i(q) / q)` for `i ≠ j`. -/
noncomputable def shiftedRectNeg {n : ℕ} (j : Fin n) (p : Fin n → ℤ) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ |
    (∀ i : Fin n, i ≠ j → |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
      |x j - ((p j : ℝ) / (q : ℝ) - (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))| <
        Φ j q * Ψ j q / (2 * (q : ℝ))}

/-- Definitional unfolding of `Papers.arxiv_2502_09807.shiftedRectNeg`. -/
theorem shiftedRectNeg_def {n : ℕ} (j : Fin n) (p : Fin n → ℤ) (q : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectNeg j p q Ψ Φ = {x : Fin n → ℝ |
      (∀ i : Fin n, i ≠ j → |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
        |x j - ((p j : ℝ) / (q : ℝ) - (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))| <
          Φ j q * Ψ j q / (2 * (q : ℝ))} := rfl

@[simp, grind =]
theorem mem_shiftedRectNeg {n : ℕ} {j : Fin n} {p : Fin n → ℤ} {q : ℕ}
    {Ψ Φ : Fin n → ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ shiftedRectNeg j p q Ψ Φ ↔
      (∀ i : Fin n, i ≠ j → |x i - (p i : ℝ) / (q : ℝ)| < Ψ i q / (q : ℝ)) ∧
        |x j - ((p j : ℝ) / (q : ℝ) - (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))| <
          Φ j q * Ψ j q / (2 * (q : ℝ)) := Iff.rfl

/-- Cartesian-product representation of `shiftedRectNeg` as a product of 1D open balls. -/
theorem shiftedRectNeg_eq_pi_ball {n : ℕ} (j : Fin n) (p : Fin n → ℤ) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectNeg j p q Ψ Φ = Set.univ.pi fun i : Fin n ↦
      if i = j then
        Metric.ball ((p j : ℝ) / (q : ℝ) - (2 - Φ j q) * Ψ j q / (2 * (q : ℝ)))
          (Φ j q * Ψ j q / (2 * (q : ℝ)))
      else Metric.ball ((p i : ℝ) / (q : ℝ)) (Ψ i q / (q : ℝ)) := by
  ext x; simp only [mem_shiftedRectNeg, Set.mem_pi, Set.mem_univ, forall_true_left]
  constructor
  · rintro ⟨hne, hj⟩ i
    split_ifs with hij
    · subst hij; simpa only [Metric.mem_ball, Real.dist_eq] using hj
    · simpa only [Metric.mem_ball, Real.dist_eq] using hne i hij
  · intro h
    refine ⟨fun i hij ↦ ?_, ?_⟩
    · have hi := h i
      simp only [hij, ↓reduceIte, Metric.mem_ball, Real.dist_eq] at hi
      exact hi
    · have hj := h j
      simp only [↓reduceIte, Metric.mem_ball, Real.dist_eq] at hj
      exact hj

/-- Level-`q` union `R^{j,+}_q(Ψ, Φ)` of positive `j`-shifted hyperrectangles over `0 ≤ p_i ≤ q`. -/
noncomputable def shiftedRectLevelPos {n : ℕ} (j : Fin n) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)), shiftedRectPos j p q Ψ Φ

/-- Definitional unfolding of `Papers.arxiv_2502_09807.shiftedRectLevelPos`. -/
theorem shiftedRectLevelPos_def {n : ℕ} (j : Fin n) (q : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectLevelPos j q Ψ Φ =
      ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
        shiftedRectPos j p q Ψ Φ := rfl

@[simp, grind =]
theorem mem_shiftedRectLevelPos {n : ℕ} {j : Fin n} {q : ℕ} {Ψ Φ : Fin n → ℕ → ℝ}
    {x : Fin n → ℝ} :
    x ∈ shiftedRectLevelPos j q Ψ Φ ↔
      ∃ p : Fin n → ℤ, (∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)) ∧ x ∈ shiftedRectPos j p q Ψ Φ := by
  simp only [shiftedRectLevelPos_def, Set.mem_iUnion, exists_prop]

/-- Level-`q` union `R^{j,-}_q(Ψ, Φ)` of negative `j`-shifted hyperrectangles over `0 ≤ p_i ≤ q`. -/
noncomputable def shiftedRectLevelNeg {n : ℕ} (j : Fin n) (q : ℕ)
    (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)), shiftedRectNeg j p q Ψ Φ

/-- Definitional unfolding of `Papers.arxiv_2502_09807.shiftedRectLevelNeg`. -/
theorem shiftedRectLevelNeg_def {n : ℕ} (j : Fin n) (q : ℕ) (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectLevelNeg j q Ψ Φ =
      ⋃ (p : Fin n → ℤ) (_ : ∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)),
        shiftedRectNeg j p q Ψ Φ := rfl

@[simp, grind =]
theorem mem_shiftedRectLevelNeg {n : ℕ} {j : Fin n} {q : ℕ} {Ψ Φ : Fin n → ℕ → ℝ}
    {x : Fin n → ℝ} :
    x ∈ shiftedRectLevelNeg j q Ψ Φ ↔
      ∃ p : Fin n → ℤ, (∀ i : Fin n, 0 ≤ p i ∧ p i ≤ (q : ℤ)) ∧ x ∈ shiftedRectNeg j p q Ψ Φ := by
  simp only [shiftedRectLevelNeg_def, Set.mem_iUnion, exists_prop]

/-- The `j`-th positive shifted-hyperrectangle `limsup` set `\widetilde{W}^j_n(Ψ, Φ)`. -/
noncomputable def shiftedRectApproxSet {n : ℕ} (j : Fin n)
    (Ψ Φ : Fin n → ℕ → ℝ) : Set (Fin n → ℝ) :=
  Filter.limsup (fun q : ℕ ↦ shiftedRectLevelPos j q Ψ Φ) Filter.atTop

/-- Definitional unfolding of `Papers.arxiv_2502_09807.shiftedRectApproxSet`. -/
theorem shiftedRectApproxSet_def {n : ℕ} (j : Fin n) (Ψ Φ : Fin n → ℕ → ℝ) :
    shiftedRectApproxSet j Ψ Φ =
      Filter.limsup (fun q : ℕ ↦ shiftedRectLevelPos j q Ψ Φ) Filter.atTop := rfl

@[simp, grind =]
theorem mem_shiftedRectApproxSet {n : ℕ} {j : Fin n} {Ψ Φ : Fin n → ℕ → ℝ} {x : Fin n → ℝ} :
    x ∈ shiftedRectApproxSet j Ψ Φ ↔
      ∃ᶠ q : ℕ in Filter.atTop, x ∈ shiftedRectLevelPos j q Ψ Φ :=
  Filter.mem_limsup_iff_frequently_mem

private lemma coord_annulus_iff_shifted_intervals {c ψ φ : ℝ} {q : ℕ} (hq : 1 ≤ q)
    (hψ : 0 < ψ) (hφ_le : φ ≤ 1) {t : ℝ} :
    ((1 - φ) * (ψ / (q : ℝ)) < |t - c| ∧ |t - c| < ψ / (q : ℝ)) ↔
      |t - (c + (2 - φ) * ψ / (2 * (q : ℝ)))| < φ * ψ / (2 * (q : ℝ)) ∨
        |t - (c - (2 - φ) * ψ / (2 * (q : ℝ)))| < φ * ψ / (2 * (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hr_nonneg : 0 ≤ (1 - φ) * (ψ / (q : ℝ)) :=
    mul_nonneg (sub_nonneg.mpr hφ_le) (div_pos hψ hq_pos).le
  have hlo : (1 - φ) * (ψ / (q : ℝ)) =
      (2 - φ) * ψ / (2 * (q : ℝ)) - φ * ψ / (2 * (q : ℝ)) := by
    field_simp [hq_pos.ne']; ring
  have hhi : ψ / (q : ℝ) = (2 - φ) * ψ / (2 * (q : ℝ)) + φ * ψ / (2 * (q : ℝ)) := by
    field_simp [hq_pos.ne']; ring
  have hpos_iff : |t - (c + (2 - φ) * ψ / (2 * (q : ℝ)))| < φ * ψ / (2 * (q : ℝ)) ↔
      (1 - φ) * (ψ / (q : ℝ)) < t - c ∧ t - c < ψ / (q : ℝ) := by
    rw [abs_lt, hlo, hhi]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  have hneg_iff : |t - (c - (2 - φ) * ψ / (2 * (q : ℝ)))| < φ * ψ / (2 * (q : ℝ)) ↔
      -(ψ / (q : ℝ)) < t - c ∧ t - c < -((1 - φ) * (ψ / (q : ℝ))) := by
    rw [abs_lt, hlo, hhi]; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpos_iff, hneg_iff]
  constructor
  · rintro ⟨hgt, hlt⟩
    rcases le_or_gt 0 (t - c) with hnonneg | hneg
    · rw [abs_of_nonneg hnonneg] at hgt hlt; exact Or.inl ⟨hgt, hlt⟩
    · rw [abs_of_neg hneg] at hgt hlt; exact Or.inr ⟨by linarith, by linarith⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · rw [abs_of_pos (hr_nonneg.trans_lt h1)]; exact ⟨h1, h2⟩
    · rw [abs_of_neg (h2.trans_le (neg_nonpos.mpr hr_nonneg))]; exact ⟨by linarith, by linarith⟩

/-- Exact decomposition of a rectangular annulus into `2n` shifted open hyperrectangles: for
`1 ≤ q`, `0 < Ψ i q`, and `0 < Φ i q ≤ 1`,
`rectAnnulus p q Ψ Φ = ⋃ j : Fin n, (shiftedRectPos j p q Ψ Φ ∪ shiftedRectNeg j p q Ψ Φ)`. -/
theorem rectAnnulus_eq_iUnion_shiftedRect {n : ℕ} (p : Fin n → ℤ) {q : ℕ} (hq : 1 ≤ q)
    {Ψ Φ : Fin n → ℕ → ℝ} (hΨ : ∀ i : Fin n, 0 < Ψ i q)
    (hΦ : ∀ i : Fin n, 0 < Φ i q ∧ Φ i q ≤ 1) :
    rectAnnulus p q Ψ Φ =
      ⋃ j : Fin n, (shiftedRectPos j p q Ψ Φ ∪ shiftedRectNeg j p q Ψ Φ) := by
  ext x
  simp only [mem_rectAnnulus, Set.mem_iUnion, Set.mem_union, mem_shiftedRectPos, mem_shiftedRectNeg]
  constructor
  · rintro ⟨hall, j, hj⟩
    rcases (coord_annulus_iff_shifted_intervals hq (hΨ j) (hΦ j).2).mp ⟨hj, hall j⟩ with hp | hn
    · exact ⟨j, Or.inl ⟨fun i _ ↦ hall i, hp⟩⟩
    · exact ⟨j, Or.inr ⟨fun i _ ↦ hall i, hn⟩⟩
  · rintro ⟨j, ⟨hne, hpos⟩ | ⟨hne, hneg⟩⟩
    · rcases (coord_annulus_iff_shifted_intervals hq (hΨ j) (hΦ j).2).mpr (Or.inl hpos) with
        ⟨hj_lo, hj_hi⟩
      exact ⟨fun i ↦ if hij : i = j then hij ▸ hj_hi else hne i hij, j, hj_lo⟩
    · rcases (coord_annulus_iff_shifted_intervals hq (hΨ j) (hΦ j).2).mpr (Or.inr hneg) with
        ⟨hj_lo, hj_hi⟩
      exact ⟨fun i ↦ if hij : i = j then hij ▸ hj_hi else hne i hij, j, hj_lo⟩

/-- When `Ψ i q → 0` as `q → ∞` for each coordinate `i` and `0 < Ψ i q`, `0 < Φ i q ≤ 1` for all
`q ≥ 1`, `shiftedRectApproxSet j Ψ Φ` is contained in `rectAnnulusApproxSet n Ψ Φ`. -/
theorem shiftedRectApproxSet_subset_rectAnnulusApproxSet {n : ℕ} (j : Fin n)
    {Ψ Φ : Fin n → ℕ → ℝ}
    (hΨ_tendsto : ∀ i : Fin n, Filter.Tendsto (Ψ i) Filter.atTop (𝓝 0))
    (hΨΦ : ∀ q : ℕ, 1 ≤ q → ∀ i : Fin n, 0 < Ψ i q ∧ 0 < Φ i q ∧ Φ i q ≤ 1) :
    shiftedRectApproxSet j Ψ Φ ⊆ rectAnnulusApproxSet n Ψ Φ := by
  rw [rectAnnulusApproxSet_eq_limsup_biUnion Φ hΨ_tendsto]
  intro x hx
  rw [mem_shiftedRectApproxSet] at hx
  rw [Filter.mem_limsup_iff_frequently_mem]
  refine (hx.and_eventually (Filter.eventually_ge_atTop 1)).mono fun q ⟨hxq, hq1⟩ ↦ ?_
  rcases mem_shiftedRectLevelPos.mp hxq with ⟨p, hp, hpos⟩
  refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, ?_⟩⟩
  rw [rectAnnulus_eq_iUnion_shiftedRect p hq1 (fun i ↦ (hΨΦ q hq1 i).1)
    (fun i ↦ (hΨΦ q hq1 i).2)]
  exact Set.mem_iUnion.mpr ⟨j, Or.inl hpos⟩

end Papers.arxiv_2502_09807
