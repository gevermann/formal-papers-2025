module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Yu. Osipenko, "Exact inequalities and
   optimal recovery by inaccurate information", arXiv:2504.09139,
   https://arxiv.org/abs/2504.09139. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.FourierMultiplier
public import Papers.arxiv_2504_09139.ConvexHull
public import Papers.arxiv_2504_09139.Defs
public import Papers.arxiv_2504_09139.FourierOperators
public import Papers.arxiv_2504_09139.MultiplierBounds
import Mathlib.Analysis.MeanInequalities
import Papers.arxiv_2504_09139.GeneralResult

/-!
# Optimal Recovery of Differential Operators and Exact Multiplicative Inequalities

This module formalizes the optimal recovery of Fourier multiplier differential operators on
$L_2(\mathbb{R}^d)$ from inaccurate operator values, the exact multiplicative simplex inequalities
for operator norms, their specializations to Weyl fractional derivatives, anisotropic operators
$\Lambda_\theta^\alpha$, and fractional powers $(-\Delta)^\alpha$ of the negative Laplacian, the
bridge to the classical Laplacian on Schwartz space, and non-degenerate multidimensional joint
inhabitation witnesses under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2504_09139.optimalError_fourierClass_eq`,
  `Papers.arxiv_2504_09139.isOptimalMethod_linearFourierMethod`,
  `Papers.arxiv_2504_09139.exists_optimal_fourier_multiplier_family`,
  `Papers.arxiv_2504_09139.isOptimalMethod_zero_fourierClass`,
  `Papers.arxiv_2504_09139.norm_fourierTargetOp_le_simplex_prod`, and
  `Papers.arxiv_2504_09139.isExactInequalityReal_simplex_fourierOp`: optimal recovery error
  $e^{-S(\alpha^0)}$, optimality and existence of linear Fourier multiplier recovery methods,
  optimality of the zero method when $M = \emptyset$, and exactness of the $l$-term simplex
  inequality $\|\Lambda_0 x\|_{L_2} \le \prod_{s=1}^l \|\Lambda_{j_s} x\|_{L_2}^{\theta_{j_s}}$.
* `Papers.arxiv_2504_09139.optimalError_weylDerivClass_eq`,
  `Papers.arxiv_2504_09139.isOptimalMethod_linearFourierMethod_weylDeriv`,
  `Papers.arxiv_2504_09139.exists_optimal_weylDeriv_multiplier_family`,
  `Papers.arxiv_2504_09139.isOptimalMethod_zero_weylDerivClass`,
  `Papers.arxiv_2504_09139.norm_weylDerivTargetOp_le_simplex_prod`, and
  `Papers.arxiv_2504_09139.isExactInequalityReal_simplex_weylDerivOp`: specialization to Weyl
  fractional derivatives $D^\alpha$ on $L_2(\mathbb{R}^d)$ in arbitrary dimension $d$.
* `Papers.arxiv_2504_09139.exists_twoPoint_supportSimplex_anisotropic`,
  `Papers.arxiv_2504_09139.optimalError_anisotropicClass_eq`,
  `Papers.arxiv_2504_09139.isOptimalMethod_twoPoint_anisotropic`,
  `Papers.arxiv_2504_09139.exists_optimal_twoPoint_anisotropic_multipliers`,
  `Papers.arxiv_2504_09139.isOptimalMethod_zero_anisotropicClass`,
  `Papers.arxiv_2504_09139.norm_anisotropicTargetOp_le_twoPoint`, and
  `Papers.arxiv_2504_09139.isExactInequalityReal_twoPoint_anisotropicOp`: two-vertex support
  simplex reduction ($l = 2$ for $\alpha^0 \notin \mathcal{A}$), optimal recovery, and exact
  two-point inequality for anisotropic operators $\Lambda_\theta^\alpha$ ($d \ge 1$, $\theta > 0$).
* `Papers.arxiv_2504_09139.norm_fracNegLaplacianTargetOp_le_twoPoint`,
  `Papers.arxiv_2504_09139.isExactInequalityReal_twoPoint_fracNegLaplacianOp`, and
  `Papers.arxiv_2504_09139.norm_fracNegLaplacian_schwartz_le_norm_and_laplacian`: exact two-point
  inequality for fractional negative Laplacians $(-\Delta)^\alpha$ ($\theta = 2$) and the classical
  Schwartz-space inequality $\|(-\Delta)^t f\|_{L_2} \le \|f\|_{L_2}^{1-t} \|\Delta f\|_{L_2}^t$.
* `Papers.arxiv_2504_09139.exists_nondegenerate_weylDeriv_recovery_instance` and
  `Papers.arxiv_2504_09139.exists_nondegenerate_fracLaplacian_corollary_two_instance`:
  genuinely multidimensional ($d = 2$), multi-operator ($N = 3$, $m = 2$) joint inhabitation
  witnesses with both observed and tail constraints active, nonempty $M$, strictly positive finite
  optimal recovery error, and admissible functions with strictly positive target norm.

## Source correspondence

* Section 4 (`lines 479–499` of `main.tex`): general Fourier multiplier optimal recovery theorem
  and exact $l$-term simplex inequality.
* Section 4 (`lines 501–522` of `main.tex`): corollary for Weyl fractional derivatives $D^\alpha$.
* Section 4 (`lines 524–549` of `main.tex`): corollary for anisotropic operators
  $\Lambda_\theta^\alpha$ with $\alpha^0 \notin \mathcal{A}$ and $l = 2$.
* Section 4 (`lines 551–555` of `main.tex`): fractional negative Laplacian $(-\Delta)^\alpha$
  specialization at $\theta = 2$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Finset
open scoped ENNReal NNReal SchwartzMap Laplacian

namespace Papers.arxiv_2504_09139

/-! ### Auxiliary Lemmas for Weighted $L_2$ Simplex Inequalities and Barycentric Uniqueness -/

section SimplexInequalityHelpers

/-- Uniqueness of barycentric coordinates for an affinely independent tuple in `(Fin k → ℝ)`. -/
private lemma eq_of_convex_combo_affineIndependent {k l : ℕ} {p : Fin l → Fin k → ℝ}
    (haff : AffineIndependent ℝ p) {w₁ w₂ : Fin l → ℝ}
    (hw₁ : ∑ s : Fin l, w₁ s = 1) (hw₂ : ∑ s : Fin l, w₂ s = 1)
    (hcomb : ∑ s : Fin l, w₁ s • p s = ∑ s : Fin l, w₂ s • p s) :
    w₁ = w₂ := by
  have hcomb' : Finset.univ.affineCombination ℝ p w₁ = Finset.univ.affineCombination ℝ p w₂ := by
    rw [Finset.affineCombination_eq_linear_combination Finset.univ p w₁ hw₁,
      Finset.affineCombination_eq_linear_combination Finset.univ p w₂ hw₂, hcomb]
  have hind :=
    (affineIndependent_iff_indicator_eq_of_affineCombination_eq ℝ p).mp haff
      Finset.univ Finset.univ w₁ w₂ hw₁ hw₂ hcomb'
  simpa using hind

/-- Pointwise factoring of $|\varphi(\xi)|^{\alpha^0} c$ as $\prod_s (|\varphi(\xi)|^{\alpha^{j_s}}
c)^{\theta_s}$ at every point $\xi \in \mathbb{R}^d$, including where $c = 0$ or $\varphi_r(\xi) =
0$. -/
private lemma weightAbsProd_mul_eq_prod_rpow {k d N l : ℕ}
    (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ) {α : Fin N → Fin k → ℝ}
    (hα : ∀ j r, 0 ≤ α j r) {α₀ : Fin k → ℝ} {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hl : 0 < l) (hθ_pos : ∀ s, 0 < θ s) (hθ_sum : ∑ s, θ s = 1)
    (hcomb : ∑ s, θ s • α (idx s) = α₀) (ξ : EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : 0 ≤ c) :
    weightAbsProd φ α₀ ξ * c = ∏ s : Fin l, (weightAbsProd φ (α (idx s)) ξ * c) ^ θ s := by
  have hnonneg : ∀ s ∈ (Finset.univ : Finset (Fin l)), ∀ r, 0 ≤ (θ s • α (idx s)) r :=
    fun s _ r ↦ mul_nonneg (hθ_pos s).le (hα (idx s) r)
  have hw_eq : weightAbsProd φ α₀ ξ = ∏ s : Fin l, weightAbsProd φ (α (idx s)) ξ ^ θ s := by
    rw [← hcomb, weightAbsProd_sum φ Finset.univ hnonneg ξ]
    refine Finset.prod_congr rfl fun s _ ↦ ?_
    rw [weightAbsProd_rpow]
  have hc_eq : c = ∏ s : Fin l, c ^ θ s := by
    rcases eq_or_lt_of_le hc with rfl | hc_pos
    · symm
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, hl⟩)
        (Real.zero_rpow (hθ_pos ⟨0, hl⟩).ne')
    · rw [← Real.rpow_sum_of_pos hc_pos, hθ_sum, Real.rpow_one]
  calc
    weightAbsProd φ α₀ ξ * c
        = (∏ s : Fin l, weightAbsProd φ (α (idx s)) ξ ^ θ s) * (∏ s : Fin l, c ^ θ s) := by
          conv_lhs => rw [hw_eq, hc_eq]
    _ = ∏ s : Fin l, weightAbsProd φ (α (idx s)) ξ ^ θ s * c ^ θ s :=
          Finset.prod_mul_distrib.symm
    _ = ∏ s : Fin l, (weightAbsProd φ (α (idx s)) ξ * c) ^ θ s := by
          refine Finset.prod_congr rfl fun s _ ↦ ?_
          rw [Real.mul_rpow (weightAbsProd_nonneg φ (α (idx s)) ξ) hc]

/-- Upper bound $\|\Lambda_0 z\|_{L_2} \le \prod_{s=1}^l \|\Lambda_{j_s} z\|_{L_2}^{\theta_s}$ on
`WeightedDomain 2 φ α` for any positive convex combination of nonnegative exponent vectors. -/
private lemma norm_weightTargetOp_two_le_prod {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {α₀ : Fin k → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ} (hl : 0 < l)
    (hθ_pos : ∀ s, 0 < θ s) (hθ_sum : ∑ s, θ s = 1)
    (hcomb : ∑ s, θ s • α (idx s) = α₀) (z : WeightedDomain 2 φ α) :
    ‖weightTargetOp 2 hφ_cont hα hα₀ z‖ ≤
      ∏ s : Fin l, ‖weightOp 2 φ α (idx s) z‖ ^ θ s := by
  let w₀ : LpRd 2 d := weightTargetOp 2 hφ_cont hα hα₀ z
  let u : Fin l → LpRd 2 d := fun s ↦ weightOp 2 φ α (idx s) z
  have hae_prod : ∀ᵐ ξ ∂volume, ‖w₀ ξ‖ = ∏ s : Fin l, ‖u s ξ‖ ^ θ s := by
    filter_upwards [coeFn_weightTargetOp 2 hφ_cont hα hα₀ z,
      eventually_all.mpr fun s ↦ coeFn_weightOp 2 φ α (idx s) z] with ξ hw₀ hu
    have h0 : ‖w₀ ξ‖ = weightAbsProd φ α₀ ξ * ‖(z : LpRd 2 d) ξ‖ := by
      rw [hw₀, norm_mul, norm_weightProd]
    have hs : ∀ s : Fin l, ‖u s ξ‖ = weightAbsProd φ (α (idx s)) ξ * ‖(z : LpRd 2 d) ξ‖ := by
      intro s
      rw [hu s, norm_mul, norm_weightProd]
    rw [h0]
    simp_rw [hs]
    exact weightAbsProd_mul_eq_prod_rpow φ hα hl hθ_pos hθ_sum hcomb ξ (norm_nonneg _)
  by_cases hzero : ∃ s₀ : Fin l, ‖u s₀‖ = 0
  · obtain ⟨s₀, hs₀⟩ := hzero
    have hu0 : u s₀ = 0 := norm_eq_zero.mp hs₀
    have hu_s0_ae : (u s₀ : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume] 0 :=
      hu0 ▸ Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))
    have hw0_ae : w₀ =ᵐ[volume] (0 : LpRd 2 d) := by
      filter_upwards [hae_prod, hu_s0_ae,
        Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))] with ξ hξ hu_s0 h0_fn
      have hnorm0 : ‖w₀ ξ‖ = 0 := by
        rw [hξ]
        exact Finset.prod_eq_zero (Finset.mem_univ s₀)
          (by rw [hu_s0, Pi.zero_apply, norm_zero, Real.zero_rpow (hθ_pos s₀).ne'])
      change w₀ ξ = (0 : LpRd 2 d) ξ
      rw [norm_eq_zero.mp hnorm0, h0_fn, Pi.zero_apply]
    have hw0 : w₀ = 0 := Lp.ext hw0_ae
    change ‖w₀‖ ≤ ∏ s : Fin l, ‖u s‖ ^ θ s
    rw [hw0, norm_zero]
    exact Finset.prod_nonneg fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  · push Not at hzero
    have hu_pos : ∀ s : Fin l, 0 < ‖u s‖ :=
      fun s ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hzero s))
    set P : ℝ := ∏ s : Fin l, ‖u s‖ ^ θ s
    have hP_pos : 0 < P := Finset.prod_pos fun s _ ↦ Real.rpow_pos_of_pos (hu_pos s) _
    have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
    have h2_ne_top : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
    have hae_sq : ∀ᵐ ξ ∂volume,
        ‖w₀ ξ‖ ^ (2 : ℝ) ≤
          ∑ s : Fin l, (P ^ (2 : ℝ) * θ s / ‖u s‖ ^ (2 : ℝ)) * ‖u s ξ‖ ^ (2 : ℝ) := by
      filter_upwards [hae_prod] with ξ hξ
      have hprod_sq : ‖w₀ ξ‖ ^ (2 : ℝ) = ∏ s : Fin l, (‖u s ξ‖ ^ (2 : ℝ)) ^ θ s := by
        rw [hξ, ← Real.finsetProd_rpow Finset.univ _
          (fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) _) 2]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg _), mul_comm (θ s) 2, Real.rpow_mul (norm_nonneg _)]
      have hP_sq : P ^ (2 : ℝ) = ∏ s : Fin l, (‖u s‖ ^ (2 : ℝ)) ^ θ s := by
        dsimp only [P]
        rw [← Real.finsetProd_rpow Finset.univ _
          (fun s _ ↦ Real.rpow_nonneg (norm_nonneg _) _) 2]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [← Real.rpow_mul (norm_nonneg _), mul_comm (θ s) 2, Real.rpow_mul (norm_nonneg _)]
      have hquot : ∏ s : Fin l, (‖u s ξ‖ ^ (2 : ℝ) / ‖u s‖ ^ (2 : ℝ)) ^ θ s ≤
          ∑ s : Fin l, θ s * (‖u s ξ‖ ^ (2 : ℝ) / ‖u s‖ ^ (2 : ℝ)) :=
        Real.geom_mean_le_arith_mean_weighted Finset.univ θ
          (fun s ↦ ‖u s ξ‖ ^ (2 : ℝ) / ‖u s‖ ^ (2 : ℝ)) (fun s _ ↦ (hθ_pos s).le) hθ_sum
          fun s _ ↦ div_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
            (Real.rpow_nonneg (norm_nonneg _) _)
      have hlhs_eq : ‖w₀ ξ‖ ^ (2 : ℝ) =
          P ^ (2 : ℝ) * ∏ s : Fin l, (‖u s ξ‖ ^ (2 : ℝ) / ‖u s‖ ^ (2 : ℝ)) ^ θ s := by
        rw [hprod_sq, hP_sq, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Real.div_rpow (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _),
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos (hu_pos s) _) _).ne']
      calc
        ‖w₀ ξ‖ ^ (2 : ℝ)
            = P ^ (2 : ℝ) * ∏ s : Fin l, (‖u s ξ‖ ^ (2 : ℝ) / ‖u s‖ ^ (2 : ℝ)) ^ θ s := hlhs_eq
        _ ≤ P ^ (2 : ℝ) * ∑ s : Fin l, θ s * (‖u s ξ‖ ^ (2 : ℝ) / ‖u s‖ ^ (2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hquot (Real.rpow_nonneg hP_pos.le _)
        _ = ∑ s : Fin l, (P ^ (2 : ℝ) * θ s / ‖u s‖ ^ (2 : ℝ)) * ‖u s ξ‖ ^ (2 : ℝ) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              ring
    let c : Fin l → ℝ := fun s ↦ P ^ (2 : ℝ) * θ s / ‖u s‖ ^ (2 : ℝ)
    have hc_pos : ∀ s : Fin l, 0 < c s := fun s ↦
      div_pos (mul_pos (Real.rpow_pos_of_pos hP_pos _) (hθ_pos s))
        (Real.rpow_pos_of_pos (hu_pos s) _)
    have hu_lint : ∀ s : Fin l,
        ∫⁻ ξ, ‖u s ξ‖ₑ ^ (2 : ℝ) ∂volume = ENNReal.ofReal (‖u s‖ ^ (2 : ℝ)) := by
      intro s
      have heLp : (∫⁻ ξ, ‖u s ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) = ENNReal.ofReal ‖u s‖ := by
        have h1 := eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne_zero h2_ne_top
          (Lp.aestronglyMeasurable (u s))
        simpa [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (u s))] using h1.symm
      have hpow := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) heLp
      have h12 : (1 / (2 : ℝ)) * (2 : ℝ) = 1 := by norm_num
      rw [← ENNReal.rpow_mul, h12, ENNReal.rpow_one,
        ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (u s)) zero_le_two] at hpow
      exact hpow
    have hae_enn : ∀ᵐ ξ ∂volume,
        ‖w₀ ξ‖ₑ ^ (2 : ℝ) ≤ ∑ s : Fin l, ENNReal.ofReal (c s) * ‖u s ξ‖ₑ ^ (2 : ℝ) := by
      filter_upwards [hae_sq] with ξ hξ
      have h1 := ENNReal.ofReal_le_ofReal hξ
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm] at h1
      refine h1.trans_eq ?_
      rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦
        mul_nonneg (hc_pos s).le (Real.rpow_nonneg (norm_nonneg _) _)]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [ENNReal.ofReal_mul (hc_pos s).le,
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, ofReal_norm]
    have haem : ∀ s : Fin l, AEMeasurable (fun ξ ↦ ‖u s ξ‖ₑ ^ (2 : ℝ)) volume := fun s ↦
      ((Lp.aestronglyMeasurable (u s)).eNorm).pow_const 2
    have hlint_le : ∫⁻ ξ, ‖w₀ ξ‖ₑ ^ (2 : ℝ) ∂volume ≤ (ENNReal.ofReal P) ^ (2 : ℝ) := by
      calc
        ∫⁻ ξ, ‖w₀ ξ‖ₑ ^ (2 : ℝ) ∂volume
            ≤ ∫⁻ ξ, ∑ s : Fin l, ENNReal.ofReal (c s) * ‖u s ξ‖ₑ ^ (2 : ℝ) ∂volume :=
              lintegral_mono_ae hae_enn
        _ = ∑ s : Fin l, ∫⁻ ξ, ENNReal.ofReal (c s) * ‖u s ξ‖ₑ ^ (2 : ℝ) ∂volume :=
              lintegral_finsetSum' Finset.univ fun s _ ↦ (haem s).const_mul _
        _ = ∑ s : Fin l, ENNReal.ofReal (c s) * ∫⁻ ξ, ‖u s ξ‖ₑ ^ (2 : ℝ) ∂volume :=
              Finset.sum_congr rfl fun s _ ↦ lintegral_const_mul'' _ (haem s)
        _ = ∑ s : Fin l, ENNReal.ofReal (c s) * ENNReal.ofReal (‖u s‖ ^ (2 : ℝ)) :=
              Finset.sum_congr rfl fun s _ ↦ by rw [hu_lint s]
        _ = ENNReal.ofReal (∑ s : Fin l, c s * ‖u s‖ ^ (2 : ℝ)) := by
              rw [ENNReal.ofReal_sum_of_nonneg fun s _ ↦
                mul_nonneg (hc_pos s).le (Real.rpow_nonneg (norm_nonneg _) _)]
              exact Finset.sum_congr rfl fun s _ ↦ (ENNReal.ofReal_mul (hc_pos s).le).symm
        _ = ENNReal.ofReal (P ^ (2 : ℝ)) := by
              congr 1
              have hsum_c : ∑ s : Fin l, c s * ‖u s‖ ^ (2 : ℝ) =
                  P ^ (2 : ℝ) * ∑ s : Fin l, θ s := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun s _ ↦ ?_
                dsimp only [c]
                exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos (hu_pos s) _).ne'
              rw [hsum_c, hθ_sum, mul_one]
        _ = (ENNReal.ofReal P) ^ (2 : ℝ) :=
              (ENNReal.ofReal_rpow_of_nonneg hP_pos.le zero_le_two).symm
    have heLp_w : ENNReal.ofReal ‖w₀‖ ≤ ENNReal.ofReal P := by
      calc
        ENNReal.ofReal ‖w₀‖
            = eLpNorm w₀ 2 volume := by
              rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top w₀)]
        _ = (∫⁻ ξ, ‖w₀ ξ‖ₑ ^ (2 : ℝ) ∂volume) ^ (1 / (2 : ℝ)) := by
              simpa using eLpNorm_eq_lintegral_rpow_eNorm_toReal h2_ne_zero h2_ne_top
                (Lp.aestronglyMeasurable w₀)
        _ ≤ ((ENNReal.ofReal P) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) :=
              ENNReal.rpow_le_rpow hlint_le (by positivity)
        _ = ENNReal.ofReal P := by
              rw [← ENNReal.rpow_mul]
              norm_num
    exact (ENNReal.ofReal_le_ofReal_iff hP_pos.le).mp heLp_w

/-- Exactness of the $l$-term simplex inequality on `WeightedDomain 2 φ α` for any active
Carathéodory support simplex. -/
private lemma isExactInequalityReal_simplex_weightOp_two {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    IsExactInequalityReal (weightTargetOp 2 hφ_cont hα hα₀)
      (fun s ↦ weightOp 2 φ α (idx s))
      (fun d_sub ↦ ∏ s : Fin l, d_sub s ^ θ s) := by
  let Λ₀ := weightTargetOp 2 hφ_cont hα hα₀
  let Λ_sub : Fin l → WeightedDomain 2 φ α →ₗ[ℂ] LpRd 2 d := fun s ↦ weightOp 2 φ α (idx s)
  let κ : (Fin l → ℝ) → ℝ := fun d_sub ↦ ∏ s : Fin l, d_sub s ^ θ s
  have hmono : ∀ ⦃d₁ d₂ : Fin l → ℝ⦄, (∀ s, 0 ≤ d₁ s) → (∀ s, d₁ s ≤ d₂ s) → κ d₁ ≤ κ d₂ := by
    intro d₁ d₂ hd₁ hle
    dsimp only [κ]
    gcongr with s
    · intro i _
      exact Real.rpow_nonneg (hd₁ i) _
    · exact hd₁ s
    · exact hsimp.theta_nonneg s
    · exact hle s
  have hupper : ∀ z : WeightedDomain 2 φ α, ‖Λ₀ z‖ ≤ κ (opNormTuple Λ_sub z) := fun z ↦
    norm_weightTargetOp_two_le_prod hφ_cont hα hα₀ hsimp.pos hsimp.theta_pos hsimp.sum_theta
      hsimp.combo_alpha z
  rw [isExactInequalityReal_iff_supTargetNorm_eq Λ₀ Λ_sub hmono]
  refine ⟨fun z ↦ (norm_nonneg _).trans (hupper z), fun z₀ ↦ ?_⟩
  apply le_antisymm
  · refine iSup₂_le fun z hz ↦ ENNReal.ofReal_le_ofReal ?_
    exact (hupper z).trans (hmono (opNormTuple_nonneg Λ_sub z) hz)
  · set d_sub : Fin l → ℝ := opNormTuple Λ_sub z₀
    by_cases hzero : ∃ s₀ : Fin l, d_sub s₀ = 0
    · obtain ⟨s₀, hs₀⟩ := hzero
      have hκ0 : κ d_sub = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ s₀)
          (by rw [hs₀, Real.zero_rpow (hsimp.theta_pos s₀).ne'])
      simp [hκ0]
    · push Not at hzero
      have hd_pos : ∀ s : Fin l, 0 < d_sub s :=
        fun s ↦ lt_of_le_of_ne (opNormTuple_nonneg Λ_sub z₀ s) (Ne.symm (hzero s))
      have hα₀_sub : α₀ ∈ convexHull ℝ (Set.range (α ∘ idx)) :=
        mem_convexHull_range_iff.mpr ⟨θ, hsimp.theta_nonneg, hsimp.sum_theta, hsimp.combo_alpha⟩
      have hleast := isLeast_convexComboProds_exp_neg_upperEnvelope hd_pos hα₀_sub
      obtain ⟨w, -, hw₁, hw_combo, hw_prod⟩ := mem_convexComboProds.mp hleast.1
      have hw_eq : w = θ :=
        eq_of_convex_combo_affineIndependent hsimp.affineIndependent hw₁ hsimp.sum_theta
          (hw_combo.trans hsimp.combo_alpha.symm)
      have hexp_eq : Real.exp (-upperEnvelope (α ∘ idx) d_sub α₀) = κ d_sub := by
        rw [hw_prod, hw_eq]
      rw [← hexp_eq]
      exact le_supTargetNorm_subfamily_weightOp 2 hφ_cont hφ_range hα hα₀ idx hd_pos

end SimplexInequalityHelpers

/-! ### General Fourier Multiplier Differential Operators: Optimal Recovery and Exact Inequality -/

section GeneralFourierOperators

/-- Automatic $L_\infty(\mathbb{R}^d)$ membership of observed multipliers $a_i$ agreeing almost
everywhere on `activeObsIndices hm idx` with a simplex multiplier family satisfying the quadratic
bound $\sum_{s=1}^l \delta_{j_s}^2 |a_{j_s}(\xi)|^2 / \theta_s \le e^{-2 S_0}$. -/
theorem memLp_top_obs_of_quadratic_bound {d N m l : ℕ} {hm : m ≤ N}
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {S₀ : ℝ} {idx : Fin l ↪ Fin N}
    {θ : Fin l → ℝ} (hθ : ∀ s, 0 < θ s)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hquad : ∀ᵐ ξ ∂volume,
      ∑ s : Fin l, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / θ s ≤ Real.exp (-2 * S₀))
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) :
    ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume :=
  memLp_top_obs_of_isMultiplierBound (p := 2) hδ hθ (isMultiplierBound_two_iff.mpr hquad)
    ha_meas ha_agree

/-- Optimal recovery error for general Fourier multiplier operators on $L_2(\mathbb{R}^d)$:
$E(\Lambda_0, W_F^{\mathcal{A}}(\mathbb{R}^d), \delta) = e^{-S(\alpha^0)}$. -/
theorem optimalError_fourierClass_eq {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    optimalError (fourierTargetOp hφ_cont hα hα₀) (FourierClass φ α m δ)
        (obsOp hm (fourierOp φ α)) (obsDelta hm δ) =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  rw [optimalError_fourier_eq_weighted hm hφ_cont hα hα₀ δ,
    optimalError_weightedClass_eq 2 hm hφ_cont hφ_range hα hδ hα₀]

/-- Optimality of linear Fourier multiplier recovery methods
$\Phi(y) = F^{-1}(\sum_{i \in M} a_i F y_i)$ under `IsMultiplierConsistency` and
`IsMultiplierBound 2`. -/
theorem isOptimalMethod_linearFourierMethod_of_isMultiplierBound {k d N m l : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcons : IsMultiplierConsistency φ α α₀ idx a_simp)
    (hbound : IsMultiplierBound 2 δ (upperEnvelope α δ α₀) idx θ a_simp)
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) :
    IsOptimalMethod (fourierTargetOp hφ_cont hα hα₀) (FourierClass φ α m δ)
      (obsOp hm (fourierOp φ α)) (obsDelta hm δ)
      (linearFourierMethod (activeObsIndices hm idx) a
        (memLp_top_obs_of_isMultiplierBound (p := 2) hδ hsimp.theta_pos hbound
          ha_meas ha_agree)) := by
  let ha_top :=
    memLp_top_obs_of_isMultiplierBound (p := 2) hδ hsimp.theta_pos hbound ha_meas ha_agree
  rw [isOptimalMethod_linearFourierMethod_iff hm hφ_cont hα hα₀ δ (activeObsIndices hm idx)
    a ha_top]
  exact isOptimalMethod_linearWeightMethod 2 hm hφ_cont hφ_range hα hδ hα₀ hsimp
    hcons hbound ha_agree ha_top

/-- Optimality of linear Fourier multiplier recovery methods
$\Phi(y) = F^{-1}(\sum_{i \in M} a_i F y_i)$ whenever the simplex multipliers $a_{j_s}$ satisfy
$\sum_{s=1}^l \varphi^{\alpha^{j_s}}(\xi) a_{j_s}(\xi) = \varphi^{\alpha^0}(\xi)$ and
$\sum_{s=1}^l \delta_{j_s}^2 |a_{j_s}(\xi)|^2 / \theta_s \le e^{-2 S(\alpha^0)}$ almost
everywhere on $\mathbb{R}^d$. -/
theorem isOptimalMethod_linearFourierMethod {k d N m l : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcons : ∀ᵐ ξ ∂volume,
      ∑ s : Fin l, weightProd φ (α (idx s)) ξ * a_simp s ξ = weightProd φ α₀ ξ)
    (hquad : ∀ᵐ ξ ∂volume,
      ∑ s : Fin l, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / θ s ≤
        Real.exp (-2 * upperEnvelope α δ α₀))
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) :
    IsOptimalMethod (fourierTargetOp hφ_cont hα hα₀) (FourierClass φ α m δ)
      (obsOp hm (fourierOp φ α)) (obsDelta hm δ)
      (linearFourierMethod (activeObsIndices hm idx) a
        (memLp_top_obs_of_quadratic_bound hδ hsimp.theta_pos hquad ha_meas ha_agree)) :=
  isOptimalMethod_linearFourierMethod_of_isMultiplierBound hm hφ_cont hφ_range hα hδ hα₀
    hsimp (isMultiplierConsistency_iff.mpr hcons) (isMultiplierBound_two_iff.mpr hquad)
    ha_meas ha_agree

/-- Existence of Borel-measurable Fourier multiplier families $(a_{\mathrm{simp}}, a)$ satisfying
the simplex consistency identity, the quadratic multiplier bound, and optimal recovery on
`FourierClass φ α m δ`. -/
theorem exists_optimal_fourier_multiplier_family {k d N m l : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    ∃ (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ)
      (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ s, Measurable (a_simp s)) ∧
      (∀ i, Measurable (a i)) ∧
      (∀ᵐ ξ ∂volume,
        ∑ s : Fin l, weightProd φ (α (idx s)) ξ * a_simp s ξ = weightProd φ α₀ ξ) ∧
      (∀ᵐ ξ ∂volume,
        ∑ s : Fin l, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / θ s ≤
          Real.exp (-2 * upperEnvelope α δ α₀)) ∧
      (∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) ∧
      ∃ ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume,
        IsOptimalMethod (fourierTargetOp hφ_cont hα hα₀) (FourierClass φ α m δ)
          (obsOp hm (fourierOp φ α)) (obsDelta hm δ)
          (linearFourierMethod (activeObsIndices hm idx) a ha_top) := by
  obtain ⟨a_simp, a, ha_simp_meas, ha_meas, hcons, hbound, ha_agree, ha_top, hopt⟩ :=
    exists_optimal_multiplier_family 2 hm hφ_cont hφ_range hα hδ hα₀ hsupp hsimp
  refine ⟨a_simp, a, ha_simp_meas, ha_meas, isMultiplierConsistency_iff.mp hcons,
    isMultiplierBound_two_iff.mp hbound, ha_agree, ha_top, ?_⟩
  exact (isOptimalMethod_linearFourierMethod_iff hm hφ_cont hα hα₀ δ (activeObsIndices hm idx)
    a ha_top).mpr hopt

/-- When $M = \emptyset$, the zero recovery method $\Phi(y) = 0$ is optimal on
`FourierClass φ α m δ`. -/
theorem isOptimalMethod_zero_fourierClass {k d N m l : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    (hempty : activeObsIndices hm idx = ∅) :
    IsOptimalMethod (fourierTargetOp hφ_cont hα hα₀) (FourierClass φ α m δ)
      (obsOp hm (fourierOp φ α)) (obsDelta hm δ)
      (0 : (Fin m → LpRd 2 d) → LpRd 2 d) := by
  rw [isOptimalMethod_fourier_iff_weighted hm hφ_cont hα hα₀ δ]
  have hzero : (fun z : Fin m → LpRd 2 d ↦
      unitaryAngularFourier d ((0 : (Fin m → LpRd 2 d) → LpRd 2 d)
        (fun i ↦ (unitaryAngularFourier d).symm (z i)))) = 0 := by
    ext z : 1
    simp
  rw [hzero]
  exact isOptimalMethod_zero_of_activeObsIndices_empty 2 hm hφ_cont hφ_range hα hδ hα₀
    hsupp hsimp hempty

/-- Pointwise multiplicative simplex norm inequality
$\|\Lambda_0 x\|_{L_2(\mathbb{R}^d)} \le
\prod_{s=1}^l \|\Lambda_{j_s} x\|_{L_2(\mathbb{R}^d)}^{\theta_s}$
for general Fourier multiplier operators. -/
theorem norm_fourierTargetOp_le_simplex_prod {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) (x : FourierDomain φ α) :
    ‖fourierTargetOp hφ_cont hα hα₀ x‖ ≤
      ∏ s : Fin l, ‖fourierOp φ α (idx s) x‖ ^ θ s := by
  rw [norm_fourierTargetOp_eq]
  simp_rw [norm_fourierOp_eq]
  exact norm_weightTargetOp_two_le_prod hφ_cont hα hα₀ hsimp.pos hsimp.theta_pos hsimp.sum_theta
    hsimp.combo_alpha (fourierDomainEquiv φ α x)

/-- Exactness of the $l$-term multiplicative simplex inequality
$\|\Lambda_0 x\|_{L_2(\mathbb{R}^d)} \le
\prod_{s=1}^l \|\Lambda_{j_s} x\|_{L_2(\mathbb{R}^d)}^{\theta_s}$
for general Fourier multiplier operators on $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d)$. -/
theorem isExactInequalityReal_simplex_fourierOp {k d N l : ℕ}
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} {α₀ η : Fin k → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    IsExactInequalityReal (fourierTargetOp hφ_cont hα hα₀)
      (fun s ↦ fourierOp φ α (idx s))
      (fun d_sub ↦ ∏ s : Fin l, d_sub s ^ θ s) := by
  rw [isExactInequalityReal_fourier_subfamily_iff_weighted hφ_cont hα hα₀]
  exact isExactInequalityReal_simplex_weightOp_two hφ_cont hφ_range hα hα₀ hsimp

end GeneralFourierOperators

/-! ### Specialization to Weyl Fractional Derivatives $D^\alpha$ -/

section WeylFractionalDerivatives

/-- Optimal recovery error for Weyl fractional derivatives $D^\alpha$ on $L_2(\mathbb{R}^d)$:
$E(D^{\alpha^0}, W_F^{\mathcal{A}}(\mathbb{R}^d), \delta) = e^{-S(\alpha^0)}$. -/
theorem optimalError_weylDerivClass_eq {d N m : ℕ} (hm : m ≤ N)
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j)
    {α₀ : Fin d → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    optimalError (weylDerivTargetOp hα hα₀) (WeylDerivClass α m δ)
        (obsOp hm (weylDerivOp α)) (obsDelta hm δ) =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  have hfun : obsOp hm (weylDerivOp α) = obsOp hm (fourierOp (weylSymbol d) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, weylDerivOp_def]
  rw [weylDerivTargetOp_def, weylDerivClass_def, hfun]
  exact optimalError_fourierClass_eq hm (continuous_weylSymbol d) (hasFullModulusRange_weylSymbol d)
    hα hδ hα₀

/-- Optimality of linear Fourier multiplier recovery methods
$\Phi(y) = F^{-1}(\sum_{i \in M} a_i F y_i)$ for Weyl fractional derivatives $D^\alpha$ whenever
$\sum_{s=1}^l (i\xi)^{\alpha^{j_s}} a_{j_s}(\xi) = (i\xi)^{\alpha^0}$ and
$\sum_{s=1}^l \delta_{j_s}^2 |a_{j_s}(\xi)|^2 / \theta_s \le e^{-2 S(\alpha^0)}$ almost
everywhere on $\mathbb{R}^d$. -/
theorem isOptimalMethod_linearFourierMethod_weylDeriv {d N m l : ℕ} (hm : m ≤ N)
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin d → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    {a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ}
    (hcons : ∀ᵐ ξ ∂volume,
      ∑ s : Fin l, weightProd (weylSymbol d) (α (idx s)) ξ * a_simp s ξ =
        weightProd (weylSymbol d) α₀ ξ)
    (hquad : ∀ᵐ ξ ∂volume,
      ∑ s : Fin l, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / θ s ≤
        Real.exp (-2 * upperEnvelope α δ α₀))
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree : ∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) :
    IsOptimalMethod (weylDerivTargetOp hα hα₀) (WeylDerivClass α m δ)
      (obsOp hm (weylDerivOp α)) (obsDelta hm δ)
      (linearFourierMethod (activeObsIndices hm idx) a
        (memLp_top_obs_of_quadratic_bound hδ hsimp.theta_pos hquad ha_meas ha_agree)) := by
  have hfun : obsOp hm (weylDerivOp α) = obsOp hm (fourierOp (weylSymbol d) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, weylDerivOp_def]
  rw [weylDerivTargetOp_def, weylDerivClass_def, hfun]
  exact isOptimalMethod_linearFourierMethod hm (continuous_weylSymbol d)
    (hasFullModulusRange_weylSymbol d) hα hδ hα₀ hsimp hcons hquad ha_meas ha_agree

/-- Existence of Borel-measurable optimal Fourier multiplier families for Weyl fractional
derivatives $D^\alpha$. -/
theorem exists_optimal_weylDeriv_multiplier_family {d N m l : ℕ} (hm : m ≤ N)
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin d → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    ∃ (a_simp : Fin l → EuclideanSpace ℝ (Fin d) → ℂ)
      (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ),
      (∀ s, Measurable (a_simp s)) ∧
      (∀ i, Measurable (a i)) ∧
      (∀ᵐ ξ ∂volume,
        ∑ s : Fin l, weightProd (weylSymbol d) (α (idx s)) ξ * a_simp s ξ =
          weightProd (weylSymbol d) α₀ ξ) ∧
      (∀ᵐ ξ ∂volume,
        ∑ s : Fin l, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / θ s ≤
          Real.exp (-2 * upperEnvelope α δ α₀)) ∧
      (∀ (s : Fin l) (i : Fin m), Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s) ∧
      ∃ ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume,
        IsOptimalMethod (weylDerivTargetOp hα hα₀) (WeylDerivClass α m δ)
          (obsOp hm (weylDerivOp α)) (obsDelta hm δ)
          (linearFourierMethod (activeObsIndices hm idx) a ha_top) := by
  have hfun : obsOp hm (weylDerivOp α) = obsOp hm (fourierOp (weylSymbol d) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, weylDerivOp_def]
  rw [weylDerivTargetOp_def, weylDerivClass_def, hfun]
  exact exists_optimal_fourier_multiplier_family hm (continuous_weylSymbol d)
    (hasFullModulusRange_weylSymbol d) hα hδ hα₀ hsupp hsimp

/-- When $M = \emptyset$, the zero recovery method $\Phi(y) = 0$ is optimal on
`WeylDerivClass α m δ`. -/
theorem isOptimalMethod_zero_weylDerivClass {d N m l : ℕ} (hm : m ≤ N)
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin d → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ)
    (hempty : activeObsIndices hm idx = ∅) :
    IsOptimalMethod (weylDerivTargetOp hα hα₀) (WeylDerivClass α m δ)
      (obsOp hm (weylDerivOp α)) (obsDelta hm δ)
      (0 : (Fin m → LpRd 2 d) → LpRd 2 d) := by
  have hfun : obsOp hm (weylDerivOp α) = obsOp hm (fourierOp (weylSymbol d) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, weylDerivOp_def]
  rw [weylDerivTargetOp_def, weylDerivClass_def, hfun]
  exact isOptimalMethod_zero_fourierClass hm (continuous_weylSymbol d)
    (hasFullModulusRange_weylSymbol d) hα hδ hα₀ hsupp hsimp hempty

/-- Pointwise multiplicative simplex norm inequality
$\|D^{\alpha^0} x\|_{L_2(\mathbb{R}^d)} \le
\prod_{s=1}^l \|D^{\alpha^{j_s}} x\|_{L_2(\mathbb{R}^d)}^{\theta_s}$
for Weyl fractional derivatives. -/
theorem norm_weylDerivTargetOp_le_simplex_prod {d N l : ℕ}
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} {α₀ η : Fin d → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) (x : WeylDerivDomain α) :
    ‖weylDerivTargetOp hα hα₀ x‖ ≤
      ∏ s : Fin l, ‖weylDerivOp α (idx s) x‖ ^ θ s := by
  rw [weylDerivTargetOp_def]
  simp_rw [weylDerivOp_def]
  exact norm_fourierTargetOp_le_simplex_prod (continuous_weylSymbol d) hα hα₀ hsimp x

/-- Exactness of the $l$-term multiplicative simplex inequality
$\|D^{\alpha^0} x\|_{L_2(\mathbb{R}^d)} \le
\prod_{s=1}^l \|D^{\alpha^{j_s}} x\|_{L_2(\mathbb{R}^d)}^{\theta_s}$
for Weyl fractional derivatives on $\mathcal{W}_F^{\mathcal{A}}(\mathbb{R}^d)$. -/
theorem isExactInequalityReal_simplex_weylDerivOp {d N l : ℕ}
    {α : Fin N → Fin d → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} {α₀ η : Fin d → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {θ : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx θ) :
    IsExactInequalityReal (weylDerivTargetOp hα hα₀)
      (fun s ↦ weylDerivOp α (idx s))
      (fun d_sub ↦ ∏ s : Fin l, d_sub s ^ θ s) := by
  rw [weylDerivTargetOp_def]
  simp_rw [weylDerivOp_def]
  exact isExactInequalityReal_simplex_fourierOp (continuous_weylSymbol d)
    (hasFullModulusRange_weylSymbol d) hα hα₀ hsimp

end WeylFractionalDerivatives

/-! ### Anisotropic Operators $\Lambda_\theta^\alpha$ with Two-Vertex Simplex ($l = 2$) -/

section AnisotropicOperators

/-- For one-parameter exponent families (`k = 1`), any $\alpha^0 \in \mathrm{co}\,\mathcal{A}$ with
$\alpha^0 \notin \mathcal{A}$ admits a supporting hyperplane and a two-vertex active support
simplex (`l = 2`) with weights $w_0 \in (0, 1)$ and $w_1 = 1 - w_0$ satisfying
$w_0 \alpha^{j_1} + (1 - w_0) \alpha^{j_2} = \alpha^0$. -/
theorem exists_twoPoint_supportSimplex_anisotropic {N : ℕ} {α : Fin N → Fin 1 → ℝ}
    (δ : Fin N → ℝ) {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hnot : α₀ ∉ Set.range α) :
    ∃ (η : Fin 1 → ℝ) (a_hyp : ℝ) (idx : Fin 2 ↪ Fin N) (w : Fin 2 → ℝ),
      IsSupportHyperplane α δ α₀ η a_hyp ∧
      IsSupportSimplex α δ α₀ η a_hyp 2 idx w ∧
      0 < w 0 ∧ w 0 < 1 ∧ w 1 = 1 - w 0 ∧
      w 0 • α (idx 0) + (1 - w 0) • α (idx 1) = α₀ := by
  obtain ⟨η, a_hyp, l, idx, w, hsupp, hsimp⟩ := exists_supportHyperplane_and_simplex (δ := δ) hα₀
  have hl : l = 2 := hsimp.eq_two_of_notMem_range hnot
  subst hl
  have hw0 : 0 < w 0 := hsimp.theta_pos 0
  have hw1_eq : w 1 = 1 - w 0 := hsimp.theta_one_eq_sub
  have hw0_lt : w 0 < 1 := by linarith [hsimp.theta_pos 1]
  exact ⟨η, a_hyp, idx, w, hsupp, hsimp, hw0, hw0_lt, hw1_eq, hsimp.combo_alpha_two⟩

/-- Automatic $L_\infty(\mathbb{R}^d)$ membership of observed multipliers $a_i$ agreeing almost
everywhere on `activeObsIndices hm idx` with two-point multipliers $(a_0, a_1)$ satisfying
$\delta_{j_1}^2 |a_0(\xi)|^2 / w_0 + \delta_{j_2}^2 |a_1(\xi)|^2 / (1 - w_0) \le e^{-2 S_0}$. -/
theorem memLp_top_obs_of_twoPoint_bound {k d N m : ℕ} {hm : m ≤ N}
    {α : Fin N → Fin k → ℝ} {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {S₀ : ℝ}
    {α₀ η : Fin k → ℝ} {a_hyp : ℝ} {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w)
    {a₀_fn a₁_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hquad : ∀ᵐ ξ ∂volume,
      δ (idx 0) ^ 2 * ‖a₀_fn ξ‖ ^ 2 / w 0 + δ (idx 1) ^ 2 * ‖a₁_fn ξ‖ ^ 2 / (1 - w 0) ≤
        Real.exp (-2 * S₀))
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree₀ : ∀ i : Fin m, Fin.castLE hm i = idx 0 → a i =ᵐ[volume] a₀_fn)
    (ha_agree₁ : ∀ i : Fin m, Fin.castLE hm i = idx 1 → a i =ᵐ[volume] a₁_fn) :
    ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume := by
  let a_simp : Fin 2 → EuclideanSpace ℝ (Fin d) → ℂ := ![a₀_fn, a₁_fn]
  have hquad_simp : ∀ᵐ ξ ∂volume,
      ∑ s : Fin 2, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / w s ≤ Real.exp (-2 * S₀) := by
    filter_upwards [hquad] with ξ hξ
    simpa [Fin.sum_univ_two, a_simp, hsimp.theta_one_eq_sub] using hξ
  have ha_agree : ∀ (s : Fin 2) (i : Fin m),
      Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s := by
    intro s
    refine Fin.cases ?_ (fun t ↦ ?_) s
    · intro i hi
      exact ha_agree₀ i hi
    · rw [Fin.eq_zero t]
      intro i hi
      exact ha_agree₁ i hi
  exact memLp_top_obs_of_quadratic_bound hδ hsimp.theta_pos hquad_simp ha_meas ha_agree

/-- Optimal recovery error for the anisotropic operators $\Lambda_\theta^\alpha$ on
$L_2(\mathbb{R}^d)$ ($d \ge 1$, $\theta > 0$):
$E(\Lambda_\theta^{\alpha^0}, W_F^{\mathcal{A}}(\mathbb{R}^d), \delta) = e^{-S(\alpha^0)}$. -/
theorem optimalError_anisotropicClass_eq {d N m : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hm : m ≤ N) {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    optimalError (anisotropicTargetOp (d := d) hθ hα hα₀) (AnisotropicClass (d := d) θ α m δ)
        (obsOp hm (anisotropicOp (d := d) θ α)) (obsDelta hm δ) =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  have hfun : obsOp hm (anisotropicOp (d := d) θ α) =
      obsOp hm (fourierOp (anisotropicSymbol d θ) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, anisotropicOp_def]
  rw [anisotropicTargetOp_def, anisotropicClass_def, hfun]
  exact optimalError_fourierClass_eq hm (continuous_anisotropicSymbol d hθ)
    (hasFullModulusRange_anisotropicSymbol hd hθ) hα hδ hα₀

/-- Optimality of two-point linear Fourier multiplier recovery methods
$\Phi(y) = F^{-1}(\sum_{i \in M} a_i F y_i)$ for anisotropic operators $\Lambda_\theta^\alpha$
whenever $\psi_\theta^{\alpha^{j_1}}(\xi) a_0(\xi) + \psi_\theta^{\alpha^{j_2}}(\xi) a_1(\xi) =
\psi_\theta^{\alpha^0}(\xi)$ and
$\delta_{j_1}^2 |a_0(\xi)|^2 / w_0 + \delta_{j_2}^2 |a_1(\xi)|^2 / (1 - w_0) \le e^{-2 S(\alpha^0)}$
almost everywhere on $\mathbb{R}^d$. -/
theorem isOptimalMethod_twoPoint_anisotropic {d N m : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hm : m ≤ N) {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w)
    {a₀_fn a₁_fn : EuclideanSpace ℝ (Fin d) → ℂ}
    (hcons : ∀ᵐ ξ ∂volume,
      weightProd (anisotropicSymbol d θ) (α (idx 0)) ξ * a₀_fn ξ +
        weightProd (anisotropicSymbol d θ) (α (idx 1)) ξ * a₁_fn ξ =
        weightProd (anisotropicSymbol d θ) α₀ ξ)
    (hquad : ∀ᵐ ξ ∂volume,
      δ (idx 0) ^ 2 * ‖a₀_fn ξ‖ ^ 2 / w 0 +
        δ (idx 1) ^ 2 * ‖a₁_fn ξ‖ ^ 2 / (1 - w 0) ≤
        Real.exp (-2 * upperEnvelope α δ α₀))
    {a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ}
    (ha_meas : ∀ i ∈ activeObsIndices hm idx, AEStronglyMeasurable (a i) volume)
    (ha_agree₀ : ∀ i : Fin m, Fin.castLE hm i = idx 0 → a i =ᵐ[volume] a₀_fn)
    (ha_agree₁ : ∀ i : Fin m, Fin.castLE hm i = idx 1 → a i =ᵐ[volume] a₁_fn) :
    IsOptimalMethod (anisotropicTargetOp hθ hα hα₀) (AnisotropicClass θ α m δ)
      (obsOp hm (anisotropicOp θ α)) (obsDelta hm δ)
      (linearFourierMethod (activeObsIndices hm idx) a
        (memLp_top_obs_of_twoPoint_bound hδ hsimp hquad ha_meas ha_agree₀ ha_agree₁)) := by
  let a_simp : Fin 2 → EuclideanSpace ℝ (Fin d) → ℂ := ![a₀_fn, a₁_fn]
  have hcons_simp : ∀ᵐ ξ ∂volume,
      ∑ s : Fin 2, weightProd (anisotropicSymbol d θ) (α (idx s)) ξ * a_simp s ξ =
        weightProd (anisotropicSymbol d θ) α₀ ξ := by
    filter_upwards [hcons] with ξ hξ
    simpa [Fin.sum_univ_two, a_simp] using hξ
  have hquad_simp : ∀ᵐ ξ ∂volume,
      ∑ s : Fin 2, δ (idx s) ^ 2 * ‖a_simp s ξ‖ ^ 2 / w s ≤
        Real.exp (-2 * upperEnvelope α δ α₀) := by
    filter_upwards [hquad] with ξ hξ
    simpa [Fin.sum_univ_two, a_simp, hsimp.theta_one_eq_sub] using hξ
  have ha_agree : ∀ (s : Fin 2) (i : Fin m),
      Fin.castLE hm i = idx s → a i =ᵐ[volume] a_simp s := by
    intro s
    refine Fin.cases ?_ (fun t ↦ ?_) s
    · intro i hi
      exact ha_agree₀ i hi
    · rw [Fin.eq_zero t]
      intro i hi
      exact ha_agree₁ i hi
  have hfun : obsOp hm (anisotropicOp (d := d) θ α) =
      obsOp hm (fourierOp (anisotropicSymbol d θ) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, anisotropicOp_def]
  rw [anisotropicTargetOp_def, anisotropicClass_def, hfun]
  exact isOptimalMethod_linearFourierMethod hm (continuous_anisotropicSymbol d hθ)
    (hasFullModulusRange_anisotropicSymbol hd hθ) hα hδ hα₀ hsimp
    hcons_simp hquad_simp ha_meas ha_agree

/-- Existence of Borel-measurable two-point multipliers $(a_0, a_1)$ and observed multipliers $a$
satisfying the two-point consistency identity, quadratic multiplier bound, and optimal recovery on
`AnisotropicClass θ α m δ`. -/
theorem exists_optimal_twoPoint_anisotropic_multipliers {d N m : ℕ} (hd : 1 ≤ d)
    {θ : ℝ} (hθ : 0 < θ) (hm : m ≤ N) {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w) :
    ∃ (a₀_fn a₁_fn : EuclideanSpace ℝ (Fin d) → ℂ)
      (a : Fin m → EuclideanSpace ℝ (Fin d) → ℂ),
      Measurable a₀_fn ∧
      Measurable a₁_fn ∧
      (∀ i, Measurable (a i)) ∧
      (∀ᵐ ξ ∂volume,
        weightProd (anisotropicSymbol d θ) (α (idx 0)) ξ * a₀_fn ξ +
          weightProd (anisotropicSymbol d θ) (α (idx 1)) ξ * a₁_fn ξ =
          weightProd (anisotropicSymbol d θ) α₀ ξ) ∧
      (∀ᵐ ξ ∂volume,
        δ (idx 0) ^ 2 * ‖a₀_fn ξ‖ ^ 2 / w 0 +
          δ (idx 1) ^ 2 * ‖a₁_fn ξ‖ ^ 2 / (1 - w 0) ≤
          Real.exp (-2 * upperEnvelope α δ α₀)) ∧
      (∀ i : Fin m, Fin.castLE hm i = idx 0 → a i =ᵐ[volume] a₀_fn) ∧
      (∀ i : Fin m, Fin.castLE hm i = idx 1 → a i =ᵐ[volume] a₁_fn) ∧
      ∃ ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume,
        IsOptimalMethod (anisotropicTargetOp hθ hα hα₀) (AnisotropicClass θ α m δ)
          (obsOp hm (anisotropicOp θ α)) (obsDelta hm δ)
          (linearFourierMethod (activeObsIndices hm idx) a ha_top) := by
  obtain ⟨a_simp, a, ha_simp_meas, ha_meas, hcons, hquad, ha_agree, ha_top, hopt⟩ :=
    exists_optimal_fourier_multiplier_family hm (continuous_anisotropicSymbol d hθ)
      (hasFullModulusRange_anisotropicSymbol hd hθ) hα hδ hα₀ hsupp hsimp
  refine ⟨a_simp 0, a_simp 1, a, ha_simp_meas 0, ha_simp_meas 1, ha_meas, ?_, ?_,
    fun i hi ↦ ha_agree 0 i hi, fun i hi ↦ ha_agree 1 i hi, ha_top, ?_⟩
  · filter_upwards [hcons] with ξ hξ
    simpa [Fin.sum_univ_two] using hξ
  · filter_upwards [hquad] with ξ hξ
    simpa [Fin.sum_univ_two, hsimp.theta_one_eq_sub] using hξ
  · have hfun : obsOp hm (anisotropicOp (d := d) θ α) =
        obsOp hm (fourierOp (anisotropicSymbol d θ) α) := by
      ext i x
      rw [obsOp_apply, obsOp_apply, anisotropicOp_def]
    rw [anisotropicTargetOp_def, anisotropicClass_def, hfun]
    exact hopt

/-- When $M = \emptyset$, the zero recovery method $\Phi(y) = 0$ is optimal on
`AnisotropicClass θ α m δ`. -/
theorem isOptimalMethod_zero_anisotropicClass {d N m l : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    (hm : m ≤ N) {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin l ↪ Fin N} {w : Fin l → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsupp : IsSupportHyperplane α δ α₀ η a_hyp)
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp l idx w)
    (hempty : activeObsIndices hm idx = ∅) :
    IsOptimalMethod (anisotropicTargetOp hθ hα hα₀) (AnisotropicClass θ α m δ)
      (obsOp hm (anisotropicOp θ α)) (obsDelta hm δ)
      (0 : (Fin m → LpRd 2 d) → LpRd 2 d) := by
  have hfun : obsOp hm (anisotropicOp (d := d) θ α) =
      obsOp hm (fourierOp (anisotropicSymbol d θ) α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, anisotropicOp_def]
  rw [anisotropicTargetOp_def, anisotropicClass_def, hfun]
  exact isOptimalMethod_zero_fourierClass hm (continuous_anisotropicSymbol d hθ)
    (hasFullModulusRange_anisotropicSymbol hd hθ) hα hδ hα₀ hsupp hsimp hempty

/-- Pointwise two-point multiplicative inequality
$\|\Lambda_\theta^{\alpha^0} x\|_{L_2} \le
\|\Lambda_\theta^{\alpha^{j_1}} x\|_{L_2}^{w_0}
\|\Lambda_\theta^{\alpha^{j_2}} x\|_{L_2}^{1 - w_0}$
for anisotropic Fourier multiplier operators. -/
theorem norm_anisotropicTargetOp_le_twoPoint {d N : ℕ} {θ : ℝ} (hθ : 0 < θ)
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w)
    (x : AnisotropicDomain (d := d) θ α) :
    ‖anisotropicTargetOp hθ hα hα₀ x‖ ≤
      ‖anisotropicOp θ α (idx 0) x‖ ^ w 0 * ‖anisotropicOp θ α (idx 1) x‖ ^ (1 - w 0) := by
  have h := norm_fourierTargetOp_le_simplex_prod (continuous_anisotropicSymbol d hθ) hα hα₀
    hsimp x
  rw [Fin.prod_univ_two, hsimp.theta_one_eq_sub] at h
  rwa [anisotropicTargetOp_def, anisotropicOp_def, anisotropicOp_def]

/-- Exactness of the two-point multiplicative inequality
$\|\Lambda_\theta^{\alpha^0} x\|_{L_2} \le
\|\Lambda_\theta^{\alpha^{j_1}} x\|_{L_2}^{w_0}
\|\Lambda_\theta^{\alpha^{j_2}} x\|_{L_2}^{1 - w_0}$
for anisotropic operators $\Lambda_\theta^\alpha$ ($d \ge 1$, $\theta > 0$). -/
theorem isExactInequalityReal_twoPoint_anisotropicOp {d N : ℕ} (hd : 1 ≤ d) {θ : ℝ} (hθ : 0 < θ)
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w) :
    IsExactInequalityReal (anisotropicTargetOp hθ hα hα₀)
      (fun s : Fin 2 ↦ anisotropicOp (d := d) θ α (idx s))
      (fun d_sub ↦ d_sub 0 ^ w 0 * d_sub 1 ^ (1 - w 0)) := by
  have hκ : (fun d_sub : Fin 2 → ℝ ↦ d_sub 0 ^ w 0 * d_sub 1 ^ (1 - w 0)) =
      fun d_sub ↦ ∏ s : Fin 2, d_sub s ^ w s := by
    ext d_sub
    rw [Fin.prod_univ_two, hsimp.theta_one_eq_sub]
  rw [anisotropicTargetOp_def, hκ]
  simp_rw [anisotropicOp_def]
  exact isExactInequalityReal_simplex_fourierOp (continuous_anisotropicSymbol d hθ)
    (hasFullModulusRange_anisotropicSymbol hd hθ) hα hα₀ hsimp

end AnisotropicOperators

/-! ### Fractional Negative Laplacian $(-\Delta)^\alpha$ and Schwartz Laplacian Bridge -/

section FractionalLaplacian

/-- At zero exponent $\alpha^j = 0$, the Fourier multiplier operator `fourierOp φ α j` acts as the
canonical inclusion into $L_2(\mathbb{R}^d)$. -/
theorem fourierOp_eq_coe_of_eq_zero {k d N : ℕ} (φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ)
    {α : Fin N → Fin k → ℝ} {j : Fin N} (hj : α j = 0) (x : FourierDomain φ α) :
    fourierOp φ α j x = (x : LpRd 2 d) := by
  rw [fourierOp_apply]
  have htoLp : (x.2 j).toLp (fun ξ ↦ weightProd φ (α j) ξ * angularFourier d (x : LpRd 2 d) ξ) =
      angularFourier d (x : LpRd 2 d) := by
    apply Lp.ext
    filter_upwards [MemLp.coeFn_toLp (x.2 j)] with ξ hξ
    rw [hξ, hj, weightProd_zero, one_mul]
  rw [htoLp, angularFourierInv_angularFourier]

/-- Optimal recovery error for fractional powers $(-\Delta)^\alpha$ of the negative Laplacian
($d \ge 1$): $E((-\Delta)^{\alpha^0}, W_F^{\mathcal{A}}(\mathbb{R}^d), \delta) = e^{-S(\alpha^0)}$.
-/
theorem optimalError_fracLaplacianClass_eq {d N m : ℕ} (hd : 1 ≤ d) (hm : m ≤ N)
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j)
    {α₀ : Fin 1 → ℝ} (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    optimalError (fracNegLaplacianTargetOp (d := d) hα hα₀) (FracLaplacianClass (d := d) α m δ)
        (obsOp hm (fracNegLaplacianOp (d := d) α)) (obsDelta hm δ) =
      ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) := by
  have hfun : obsOp hm (fracNegLaplacianOp (d := d) α) =
      obsOp hm (anisotropicOp (d := d) 2 α) := by
    ext i x
    rw [obsOp_apply, obsOp_apply, fracNegLaplacianOp_def]
  rw [fracNegLaplacianTargetOp_def, fracLaplacianClass_def, hfun]
  exact optimalError_anisotropicClass_eq hd zero_lt_two hm hα hδ hα₀

/-- Pointwise two-point multiplicative inequality
$\|(-\Delta)^{\alpha^0} x\|_{L_2} \le
\|(-\Delta)^{\alpha^{j_1}} x\|_{L_2}^{w_0}
\|(-\Delta)^{\alpha^{j_2}} x\|_{L_2}^{1 - w_0}$
for fractional powers of the negative Laplacian. -/
theorem norm_fracNegLaplacianTargetOp_le_twoPoint {d N : ℕ}
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w)
    (x : FracLaplacianDomain (d := d) α) :
    ‖fracNegLaplacianTargetOp hα hα₀ x‖ ≤
      ‖fracNegLaplacianOp α (idx 0) x‖ ^ w 0 *
        ‖fracNegLaplacianOp α (idx 1) x‖ ^ (1 - w 0) := by
  rw [fracNegLaplacianTargetOp_def, fracNegLaplacianOp_def, fracNegLaplacianOp_def]
  exact norm_anisotropicTargetOp_le_twoPoint zero_lt_two hα hα₀ hsimp x

/-- Exactness of the two-point multiplicative inequality
$\|(-\Delta)^{\alpha^0} x\|_{L_2} \le
\|(-\Delta)^{\alpha^{j_1}} x\|_{L_2}^{w_0}
\|(-\Delta)^{\alpha^{j_2}} x\|_{L_2}^{1 - w_0}$
for fractional powers of the negative Laplacian ($d \ge 1$). -/
theorem isExactInequalityReal_twoPoint_fracNegLaplacianOp {d N : ℕ} (hd : 1 ≤ d)
    {α : Fin N → Fin 1 → ℝ} (hα : ∀ j s, 0 ≤ α j s)
    {δ : Fin N → ℝ} {α₀ η : Fin 1 → ℝ} {a_hyp : ℝ}
    {idx : Fin 2 ↪ Fin N} {w : Fin 2 → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α))
    (hsimp : IsSupportSimplex α δ α₀ η a_hyp 2 idx w) :
    IsExactInequalityReal (fracNegLaplacianTargetOp hα hα₀)
      (fun s : Fin 2 ↦ fracNegLaplacianOp (d := d) α (idx s))
      (fun d_sub ↦ d_sub 0 ^ w 0 * d_sub 1 ^ (1 - w 0)) := by
  rw [fracNegLaplacianTargetOp_def]
  simp_rw [fracNegLaplacianOp_def]
  exact isExactInequalityReal_twoPoint_anisotropicOp hd zero_lt_two hα hα₀ hsimp

/-- Classical Schwartz-space interpolation inequality for fractional powers of the negative
Laplacian: for $\alpha^1 = 0$, $\alpha^2 = 1$, any $t \in (0, 1)$, and any Schwartz function
$f \in \mathcal{S}(\mathbb{R}^d, \mathbb{C})$,
$\|(-\Delta)^t f\|_{L_2(\mathbb{R}^d)} \le
\|f\|_{L_2(\mathbb{R}^d)}^{1 - t} \|\Delta f\|_{L_2(\mathbb{R}^d)}^t$. -/
theorem norm_fracNegLaplacian_schwartz_le_norm_and_laplacian {d : ℕ}
    {α : Fin 2 → Fin 1 → ℝ} (hα0 : α 0 = 0) (hα1 : α 1 = fun _ ↦ 1)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    let hα : ∀ j s, 0 ≤ α j s := by
      intro j s; fin_cases j <;> simp [hα0, hα1]
    let hα₀ : (fun _ : Fin 1 ↦ t) ∈ convexHull ℝ (Set.range α) := by
      rw [mem_convexHull_range_iff]
      exact ⟨![1 - t, t], fun j ↦ by fin_cases j; exacts [sub_nonneg.mpr ht.2.le, ht.1.le],
        by simp [Fin.sum_univ_two], by ext s; simp [Fin.sum_univ_two, hα0, hα1]⟩
    ‖fracNegLaplacianTargetOp hα hα₀
        ⟨f.toLp 2 volume, schwartz_toLp_mem_fracLaplacianDomain hα f⟩‖ ≤
      ‖f.toLp 2 volume‖ ^ (1 - t) * ‖(Δ f).toLp 2 volume‖ ^ t := by
  intro hα hα₀
  set α₀ : Fin 1 → ℝ := fun _ ↦ t
  have hnot : α₀ ∉ Set.range α := by
    rintro ⟨j, hj⟩
    have hj0 := congrFun hj 0
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · simp only [hα0, Pi.zero_apply, α₀] at hj0
      linarith [ht.1]
    · simp only [hα1, α₀] at hj0
      linarith [ht.2]
  obtain ⟨η, a_hyp, idx, w, -, hsimp, -, -, -, hcomb⟩ :=
    exists_twoPoint_supportSimplex_anisotropic (fun _ : Fin 2 ↦ (1 : ℝ)) hα₀ hnot
  let x : FracLaplacianDomain (d := d) α :=
    ⟨f.toLp 2 volume, schwartz_toLp_mem_fracLaplacianDomain hα f⟩
  have hbound := norm_fracNegLaplacianTargetOp_le_twoPoint hα hα₀ hsimp x
  have h_op0 : ‖fracNegLaplacianOp α 0 x‖ = ‖f.toLp 2 volume‖ := by
    let x_F : FourierDomain (anisotropicSymbol d 2) α :=
      ⟨f.toLp 2 volume, schwartz_toLp_mem_fracLaplacianDomain hα f⟩
    change ‖fourierOp (anisotropicSymbol d 2) α 0 x_F‖ = ‖f.toLp 2 volume‖
    rw [fourierOp_eq_coe_of_eq_zero (anisotropicSymbol d 2) hα0 x_F]
  have h_op1 : ‖fracNegLaplacianOp α 1 x‖ = ‖(Δ f).toLp 2 volume‖ := by
    rw [fracNegLaplacianOp_schwartz_eq_neg_laplacian hα1 f x.2, norm_neg]
  have hcomb0 := congrFun hcomb 0
  rcases Fin.exists_fin_two.mp ⟨idx 0, rfl⟩ with h0 | h0
  · have h1 : idx 1 = 1 := by
      rcases Fin.exists_fin_two.mp ⟨idx 1, rfl⟩ with h1 | h1
      · exfalso
        exact (by decide : (1 : Fin 2) ≠ 0) (idx.injective (h1.trans h0.symm))
      · exact h1
    rw [h0, h1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hα0, hα1] at hcomb0
    simp only [Pi.zero_apply, smul_eq_mul, mul_zero, mul_one, zero_add] at hcomb0
    change 1 - w 0 = t at hcomb0
    have hw0 : w 0 = 1 - t := by linarith
    rw [h0, h1, h_op0, h_op1, hcomb0, hw0] at hbound
    exact hbound
  · have h1 : idx 1 = 0 := by
      rcases Fin.exists_fin_two.mp ⟨idx 1, rfl⟩ with h1 | h1
      · exact h1
      · exfalso
        exact (by decide : (1 : Fin 2) ≠ 0) (idx.injective (h1.trans h0.symm))
    rw [h0, h1, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hα0, hα1] at hcomb0
    simp only [Pi.zero_apply, smul_eq_mul, mul_zero, mul_one, add_zero] at hcomb0
    change w 0 = t at hcomb0
    rw [h0, h1, h_op0, h_op1, hcomb0, mul_comm] at hbound
    exact hbound

end FractionalLaplacian

/-! ### Non-Degenerate Multidimensional Intended-Domain Joint Inhabitation Witnesses -/

section NonVacuityWitnesses

/-- Every valid instance of the general Fourier multiplier recovery problem admits a non-zero
admissible element $x \in W_F^{\mathcal{A}}(\mathbb{R}^d)$ satisfying all operator bounds
$\|\Lambda_j x\|_{L_2} \le \delta_j$ and having strictly positive target norm
$\|\Lambda_0 x\|_{L_2} > 0$. -/
theorem exists_admissible_pos_fourierTargetOp {k d N m : ℕ} (hm : m ≤ N)
    {φ : Fin k → EuclideanSpace ℝ (Fin d) → ℂ} (hφ_cont : ∀ r, Continuous (φ r))
    (hφ_range : HasFullModulusRange φ) {α : Fin N → Fin k → ℝ} (hα : ∀ j r, 0 ≤ α j r)
    {δ : Fin N → ℝ} (hδ : ∀ j, 0 < δ j) {α₀ : Fin k → ℝ}
    (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)) :
    ∃ x : FourierDomain φ α,
      x ∈ FourierClass φ α m δ ∧
      (∀ j : Fin N, ‖fourierOp φ α j x‖ ≤ δ j) ∧
      x ≠ 0 ∧
      0 < ‖fourierTargetOp hφ_cont hα hα₀ x‖ := by
  have hpos_exp : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (-upperEnvelope α δ α₀)) :=
    ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  rw [← iSup_weightedClass_eq_exp_neg_upperEnvelope 2 hm hφ_cont hφ_range hα hδ hα₀] at hpos_exp
  rw [lt_iSup_iff] at hpos_exp
  obtain ⟨z, hpos_z⟩ := hpos_exp
  rw [lt_iSup_iff] at hpos_z
  obtain ⟨hzW, hpos_obs⟩ := hpos_z
  rw [lt_iSup_iff] at hpos_obs
  obtain ⟨hobs, hz_pos⟩ := hpos_obs
  have hz_norm_pos : 0 < ‖weightTargetOp 2 hφ_cont hα hα₀ z‖ := ENNReal.ofReal_pos.mp hz_pos
  have hall_z : ∀ j : Fin N, ‖weightOp 2 φ α j z‖ ≤ δ j :=
    (mem_constraintSet_and_obs_iff hm).mp ⟨hzW, hobs⟩
  let x : FourierDomain φ α := (fourierDomainEquiv φ α).symm z
  have hx_eq : fourierDomainEquiv φ α x = z := (fourierDomainEquiv φ α).apply_symm_apply z
  have hxW : x ∈ FourierClass φ α m δ := by
    rw [mem_fourierClass_iff_weightedClass, hx_eq]
    exact hzW
  have hall_x : ∀ j : Fin N, ‖fourierOp φ α j x‖ ≤ δ j := by
    intro j
    rw [norm_fourierOp_eq, hx_eq]
    exact hall_z j
  have hx_target_pos : 0 < ‖fourierTargetOp hφ_cont hα hα₀ x‖ := by
    rw [norm_fourierTargetOp_eq, hx_eq]
    exact hz_norm_pos
  have hx_ne : x ≠ 0 := by
    intro h0
    rw [h0, map_zero, norm_zero] at hx_target_pos
    exact lt_irrefl 0 hx_target_pos
  exact ⟨x, hxW, hall_x, hx_ne, hx_target_pos⟩

/-- Non-degenerate multidimensional ($d = 2$, $k = 2$), multi-operator ($N = 3$, $m = 2$) joint
inhabitation witness for Weyl fractional derivatives $D^\alpha$ with an affinely independent
three-vertex Carathéodory support simplex (`l = 3`), nonempty active observed set $M = \{0, 1\}$,
nonempty active tail set $\{2\}$, finite strictly positive optimal recovery error equal to $2$ on
both `WeightedClass 2` and `WeylDerivClass`, an optimal Fourier multiplier recovery method, an
exact three-term simplex inequality, and a concrete non-zero admissible function with strictly
positive target norm. -/
theorem exists_nondegenerate_weylDeriv_recovery_instance :
    ∃ (α : Fin 3 → Fin 2 → ℝ) (α₀ η : Fin 2 → ℝ) (δ : Fin 3 → ℝ)
      (idx : Fin 3 ↪ Fin 3) (θ : Fin 3 → ℝ) (hm : 2 ≤ 3),
      ∃ (hα : ∀ j s, 0 ≤ α j s) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)),
        (∀ j, 0 < δ j) ∧
        α₀ ∉ Set.range α ∧
        IsSupportHyperplane α δ α₀ η 0 ∧
        IsSupportSimplex α δ α₀ η 0 3 idx θ ∧
        (activeObsIndices hm idx).Nonempty ∧
        (simplexTailIndices 2 idx).Nonempty ∧
        optimalError (weightTargetOp 2 (continuous_weylSymbol 2) hα hα₀)
          (WeightedClass 2 (weylSymbol 2) α 2 δ)
          (obsOp hm (weightOp 2 (weylSymbol 2) α)) (obsDelta hm δ) = ENNReal.ofReal 2 ∧
        optimalError (weylDerivTargetOp hα hα₀) (WeylDerivClass α 2 δ)
          (obsOp hm (weylDerivOp α)) (obsDelta hm δ) = ENNReal.ofReal 2 ∧
        (∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ)
          (ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume),
          IsOptimalMethod (weylDerivTargetOp hα hα₀) (WeylDerivClass α 2 δ)
            (obsOp hm (weylDerivOp α)) (obsDelta hm δ)
            (linearFourierMethod (activeObsIndices hm idx) a ha_top)) ∧
        IsExactInequalityReal (weylDerivTargetOp hα hα₀)
          (fun s : Fin 3 ↦ weylDerivOp α (idx s))
          (fun d_sub ↦ ∏ s : Fin 3, d_sub s ^ θ s) ∧
        ∃ x : WeylDerivDomain α,
          x ∈ WeylDerivClass α 2 δ ∧
          (∀ j : Fin 3, ‖weylDerivOp α j x‖ ≤ δ j) ∧
          x ≠ 0 ∧
          0 < ‖weylDerivTargetOp hα hα₀ x‖ := by
  let α : Fin 3 → Fin 2 → ℝ := ![![0, 0], ![1, 0], ![0, 1]]
  let α₀ : Fin 2 → ℝ := ![1 / 3, 1 / 3]
  let η : Fin 2 → ℝ := ![-Real.log 2, -2 * Real.log 2]
  let δ : Fin 3 → ℝ := ![1, 2, 4]
  let idx : Fin 3 ↪ Fin 3 := Function.Embedding.refl (Fin 3)
  let θ : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have hm : 2 ≤ 3 := by decide
  have hα : ∀ j s, 0 ≤ α j s := by
    intro j s
    fin_cases j <;> fin_cases s <;> simp [α]
  have hδ : ∀ j, 0 < δ j := by
    intro j
    fin_cases j <;> norm_num [δ]
  have hθ_pos : ∀ s : Fin 3, 0 < θ s := by
    intro s
    fin_cases s <;> norm_num [θ]
  have hθ_sum : ∑ s : Fin 3, θ s = 1 := by
    simp [Fin.sum_univ_three, θ]
    ring
  have hcomb : ∑ s : Fin 3, θ s • α (idx s) = α₀ := by
    ext r
    fin_cases r <;> simp [Fin.sum_univ_three, α, α₀, θ, idx]
  have hα₀ : α₀ ∈ convexHull ℝ (Set.range α) :=
    mem_convexHull_range_iff.mpr ⟨θ, fun s ↦ (hθ_pos s).le, hθ_sum, hcomb⟩
  have hnot : α₀ ∉ Set.range α := by
    rintro ⟨j, hj⟩
    have hj0 := congrFun hj 0
    fin_cases j <;> norm_num [α, α₀] at hj0
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hon_hyp : ∀ j : Fin 3, Real.log (1 / δ j) = (∑ r : Fin 2, α j r * η r) + 0 := by
    intro j
    fin_cases j
    · simp [Fin.sum_univ_two, α, δ, η]
    · simp [Fin.sum_univ_two, α, δ, η]
    · simp [Fin.sum_univ_two, α, δ, η, hlog4]
  have haff : AffineIndependent ℝ (fun s : Fin 3 ↦ α (idx s)) := by
    rw [affineIndependent_iff_of_fintype]
    intro u hu hsub s
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hu] at hsub
    have h0 := congrFun hsub 0
    have h1 := congrFun hsub 1
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at h0 h1
    change u 0 * 0 + u 1 * 1 + u 2 * 0 = 0 at h0
    change u 0 * 0 + u 1 * 0 + u 2 * 1 = 0 at h1
    simp only [Fin.sum_univ_three] at hu
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 0 := by linarith
    have hu2 : u 2 = 0 := by linarith
    fin_cases s
    · exact hu0
    · exact hu1
    · exact hu2
  have hsum_val : ∑ s : Fin 3, θ s * Real.log (1 / δ s) = -Real.log 2 := by
    rw [Fin.sum_univ_three]
    change (1 / 3 : ℝ) * Real.log (1 / 1) + (1 / 3 : ℝ) * Real.log (1 / 2) +
      (1 / 3 : ℝ) * Real.log (1 / 4) = -Real.log 2
    rw [div_one, Real.log_one, one_div (2 : ℝ), one_div (4 : ℝ), Real.log_inv,
      Real.log_inv, hlog4]
    ring
  have hS_le : upperEnvelope α δ α₀ ≤ -Real.log 2 := by
    obtain ⟨w, -, hw₁, hw_α, hw_S⟩ := mem_hullSet_iff.mp (mem_hullSet_upperEnvelope hα₀)
    have hw_eq : w = θ := eq_of_convex_combo_affineIndependent haff hw₁ hθ_sum
      (hw_α.trans hcomb.symm)
    rw [← hw_S, hw_eq, hsum_val]
  have hS_ge : -Real.log 2 ≤ upperEnvelope α δ α₀ := by
    rw [← hsum_val]
    exact le_upperEnvelope (mem_hullSet_iff.mpr ⟨θ, fun s ↦ (hθ_pos s).le, hθ_sum, hcomb, rfl⟩)
  have hS_eq : upperEnvelope α δ α₀ = -Real.log 2 := le_antisymm hS_le hS_ge
  have hsupp : IsSupportHyperplane α δ α₀ η 0 := by
    rw [isSupportHyperplane_iff_vertex]
    refine ⟨fun j ↦ (hon_hyp j).le, ?_⟩
    rw [hS_eq]
    simp [Fin.sum_univ_two, α₀, η]
    ring
  have hsimp : IsSupportSimplex α δ α₀ η 0 3 idx θ := by
    rw [isSupportSimplex_def]
    exact ⟨by decide, by decide, hθ_pos, hθ_sum, hcomb, hon_hyp, haff⟩
  have hM_ne : (activeObsIndices hm idx).Nonempty :=
    ⟨0, mem_activeObsIndices_iff.mpr ⟨0, rfl⟩⟩
  have htail_ne : (simplexTailIndices 2 idx).Nonempty :=
    ⟨2, mem_simplexTailIndices_iff.mpr (by decide)⟩
  have hexp_eq : Real.exp (-upperEnvelope α δ α₀) = 2 := by
    rw [hS_eq, neg_neg]
    exact Real.exp_log zero_lt_two
  have hopt_weight : optimalError (weightTargetOp 2 (continuous_weylSymbol 2) hα hα₀)
      (WeightedClass 2 (weylSymbol 2) α 2 δ)
      (obsOp hm (weightOp 2 (weylSymbol 2) α)) (obsDelta hm δ) = ENNReal.ofReal 2 := by
    rw [optimalError_weightedClass_eq 2 hm (continuous_weylSymbol 2)
      (hasFullModulusRange_weylSymbol 2) hα hδ hα₀, hexp_eq]
  have hopt_weyl : optimalError (weylDerivTargetOp hα hα₀) (WeylDerivClass α 2 δ)
      (obsOp hm (weylDerivOp α)) (obsDelta hm δ) = ENNReal.ofReal 2 := by
    rw [optimalError_weylDerivClass_eq hm hα hδ hα₀, hexp_eq]
  obtain ⟨_, a, -, -, -, -, -, ha_top, hopt_method⟩ :=
    exists_optimal_weylDeriv_multiplier_family hm hα hδ hα₀ hsupp hsimp
  obtain ⟨x, hxW, hall_x, hx_ne, hx_pos⟩ :=
    exists_admissible_pos_fourierTargetOp hm (continuous_weylSymbol 2)
      (hasFullModulusRange_weylSymbol 2) hα hδ hα₀
  exact ⟨α, α₀, η, δ, idx, θ, hm, hα, hα₀, hδ, hnot, hsupp, hsimp, hM_ne, htail_ne,
    hopt_weight, hopt_weyl, ⟨a, ha_top, hopt_method⟩,
    isExactInequalityReal_simplex_weylDerivOp hα hα₀ hsimp,
    x, hxW, hall_x, hx_ne, hx_pos⟩

/-- Non-degenerate multidimensional ($d = 2$, $k = 1$, $\theta = 2$), multi-operator
($N = 3$, $m = 2$) joint inhabitation witness for fractional powers $(-\Delta)^\alpha$ of the
negative Laplacian with $\alpha = (0, 1, 2)$, $\alpha^0 = 1/2 \notin \mathcal{A}$,
$\delta = (1, 10, 4)$, an active two-vertex support simplex $j_1 = 0$ (observed), $j_2 = 2$ (tail)
with strictly inactive interior operator $j = 1$, nonempty active observed set $M = \{0\}$,
nonempty active tail set, finite strictly positive optimal recovery error $\sqrt{2}$, an optimal
two-point multiplier method, an exact two-point fractional Laplacian inequality, and a concrete
non-zero admissible function with strictly positive target norm. -/
theorem exists_nondegenerate_fracLaplacian_corollary_two_instance :
    ∃ (α : Fin 3 → Fin 1 → ℝ) (α₀ η : Fin 1 → ℝ) (δ : Fin 3 → ℝ)
      (idx : Fin 2 ↪ Fin 3) (w : Fin 2 → ℝ) (hm : 2 ≤ 3),
      ∃ (hα : ∀ j s, 0 ≤ α j s) (hα₀ : α₀ ∈ convexHull ℝ (Set.range α)),
        1 ≤ (2 : ℕ) ∧ (0 : ℝ) < 2 ∧
        (∀ j, 0 < δ j) ∧
        α₀ ∉ Set.range α ∧
        IsSupportHyperplane α δ α₀ η 0 ∧
        IsSupportSimplex α δ α₀ η 0 2 idx w ∧
        (activeObsIndices hm idx).Nonempty ∧
        (simplexTailIndices 2 idx).Nonempty ∧
        optimalError (fracNegLaplacianTargetOp (d := 2) hα hα₀)
          (FracLaplacianClass (d := 2) α 2 δ)
          (obsOp hm (fracNegLaplacianOp (d := 2) α)) (obsDelta hm δ) =
          ENNReal.ofReal (Real.sqrt 2) ∧
        (∃ (a : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℂ)
          (ha_top : ∀ i ∈ activeObsIndices hm idx, MemLp (a i) ∞ volume),
          IsOptimalMethod (fracNegLaplacianTargetOp (d := 2) hα hα₀)
            (FracLaplacianClass (d := 2) α 2 δ)
            (obsOp hm (fracNegLaplacianOp (d := 2) α)) (obsDelta hm δ)
            (linearFourierMethod (activeObsIndices hm idx) a ha_top)) ∧
        IsExactInequalityReal (fracNegLaplacianTargetOp (d := 2) hα hα₀)
          (fun s : Fin 2 ↦ fracNegLaplacianOp (d := 2) α (idx s))
          (fun d_sub ↦ d_sub 0 ^ w 0 * d_sub 1 ^ (1 - w 0)) ∧
        ∃ x : FracLaplacianDomain (d := 2) α,
          x ∈ FracLaplacianClass (d := 2) α 2 δ ∧
          (∀ j : Fin 3, ‖fracNegLaplacianOp (d := 2) α j x‖ ≤ δ j) ∧
          x ≠ 0 ∧
          0 < ‖fracNegLaplacianTargetOp (d := 2) hα hα₀ x‖ := by
  let α : Fin 3 → Fin 1 → ℝ := ![fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ 2]
  let α₀ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let η : Fin 1 → ℝ := fun _ ↦ -Real.log 2
  let δ : Fin 3 → ℝ := ![1, 10, 4]
  have hinj : Function.Injective (![0, 2] : Fin 2 → Fin 3) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢
  let idx : Fin 2 ↪ Fin 3 := ⟨![0, 2], hinj⟩
  let w : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  have hm : 2 ≤ 3 := by decide
  have hd : 1 ≤ (2 : ℕ) := by decide
  have hα : ∀ j s, 0 ≤ α j s := by
    intro j s
    fin_cases j <;> simp [α]
  have hδ : ∀ j, 0 < δ j := by
    intro j
    fin_cases j <;> norm_num [δ]
  have hw_pos : ∀ s : Fin 2, 0 < w s := by
    intro s
    fin_cases s <;> norm_num [w]
  have hw_sum : ∑ s : Fin 2, w s = 1 := by
    simp [Fin.sum_univ_two, w]
    ring
  have hcomb : ∑ s : Fin 2, w s • α (idx s) = α₀ := by
    ext s
    simp [Fin.sum_univ_two, α, α₀, w, idx]
    ring
  have hα₀ : α₀ ∈ convexHull ℝ (Set.range α) :=
    mem_convexHull_range_iff.mpr ⟨![3 / 4, 0, 1 / 4],
      fun j ↦ by fin_cases j <;> norm_num,
      by simp [Fin.sum_univ_three]; ring,
      by ext s; simp [Fin.sum_univ_three, α, α₀]; ring⟩
  have hnot : α₀ ∉ Set.range α := by
    rintro ⟨j, hj⟩
    have hj0 := congrFun hj 0
    fin_cases j <;> norm_num [α, α₀] at hj0
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have h4 : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    norm_num
  have hvert : ∀ j : Fin 3, Real.log (1 / δ j) ≤ (∑ r : Fin 1, α j r * η r) + 0 := by
    intro j
    fin_cases j
    · simp [α, δ, η]
    · dsimp only
      rw [Fin.sum_univ_one]
      change Real.log (1 / 10) ≤ 1 * (-Real.log 2) + 0
      rw [one_div, Real.log_inv, one_mul, add_zero, neg_le_neg_iff]
      exact Real.log_le_log zero_lt_two (by norm_num)
    · simp [α, δ, η, hlog4]
  have hon_hyp : ∀ s : Fin 2, Real.log (1 / δ (idx s)) = (∑ r : Fin 1, α (idx s) r * η r) + 0 := by
    intro s
    fin_cases s
    · simp [α, δ, η, idx]
    · simp [α, δ, η, idx, hlog4]
  have haff : AffineIndependent ℝ (fun s : Fin 2 ↦ α (idx s)) := by
    rw [affineIndependent_iff_of_fintype]
    intro u hu hsub s
    rw [Finset.weightedVSub_eq_linear_combination Finset.univ hu] at hsub
    have h0 := congrFun hsub 0
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Pi.zero_apply,
      smul_eq_mul] at h0
    change u 0 * 0 + u 1 * 2 = 0 at h0
    simp only [Fin.sum_univ_two] at hu
    have hu0 : u 0 = 0 := by linarith
    have hu1 : u 1 = 0 := by linarith
    fin_cases s
    · exact hu0
    · exact hu1
  have hS_le : upperEnvelope α δ α₀ ≤ -(1 / 2) * Real.log 2 := by
    obtain ⟨θ_hull, hθ₀, -, hθ_α, hθ_S⟩ :=
      mem_hullSet_iff.mp (mem_hullSet_upperEnvelope hα₀)
    rw [← hθ_S, Fin.sum_univ_three]
    have hα_eq := congrFun hθ_α 0
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hα_eq
    change θ_hull 0 * 0 + θ_hull 1 * 1 + θ_hull 2 * 2 = 1 / 2 at hα_eq
    have hθ1 : θ_hull 1 = 1 / 2 - 2 * θ_hull 2 := by linarith
    have hlog_le : Real.log 2 ≤ Real.log (10 : ℝ) :=
      Real.log_le_log zero_lt_two (by norm_num)
    have hmul : θ_hull 1 * (-Real.log (10 : ℝ)) ≤ θ_hull 1 * (-Real.log 2) :=
      mul_le_mul_of_nonneg_left (neg_le_neg hlog_le) (hθ₀ 1)
    change θ_hull 0 * Real.log (1 / 1) + θ_hull 1 * Real.log (1 / 10) +
      θ_hull 2 * Real.log (1 / 4) ≤ -(1 / 2) * Real.log 2
    rw [div_one, Real.log_one, one_div (10 : ℝ), one_div (4 : ℝ), Real.log_inv,
      Real.log_inv, hlog4]
    calc
      θ_hull 0 * 0 + θ_hull 1 * -Real.log 10 + θ_hull 2 * -(2 * Real.log 2)
          ≤ θ_hull 0 * 0 + θ_hull 1 * -Real.log 2 + θ_hull 2 * -(2 * Real.log 2) := by
            linarith [hmul]
      _ = -(1 / 2) * Real.log 2 := by
            rw [hθ1]
            ring
  have hS_ge : -(1 / 2) * Real.log 2 ≤ upperEnvelope α δ α₀ := by
    let θ_wit : Fin 3 → ℝ := ![3 / 4, 0, 1 / 4]
    have hval : ∑ j : Fin 3, θ_wit j * Real.log (1 / δ j) = -(1 / 2) * Real.log 2 := by
      rw [Fin.sum_univ_three]
      change (3 / 4 : ℝ) * Real.log (1 / 1) + 0 * Real.log (1 / 10) +
        (1 / 4 : ℝ) * Real.log (1 / 4) = -(1 / 2) * Real.log 2
      rw [div_one, Real.log_one, one_div (4 : ℝ), Real.log_inv, hlog4]
      ring
    rw [← hval]
    exact le_upperEnvelope (mem_hullSet_iff.mpr ⟨θ_wit,
      fun j ↦ by fin_cases j <;> norm_num [θ_wit],
      by simp [Fin.sum_univ_three, θ_wit]; ring,
      by ext s; simp [Fin.sum_univ_three, θ_wit, α, α₀]; ring, rfl⟩)
  have hS_eq : upperEnvelope α δ α₀ = -(1 / 2) * Real.log 2 := le_antisymm hS_le hS_ge
  have hsupp : IsSupportHyperplane α δ α₀ η 0 := by
    rw [isSupportHyperplane_iff_vertex]
    refine ⟨hvert, ?_⟩
    rw [hS_eq]
    simp [α₀, η]
  have hsimp : IsSupportSimplex α δ α₀ η 0 2 idx w := by
    rw [isSupportSimplex_def]
    exact ⟨by decide, by decide, hw_pos, hw_sum, hcomb, hon_hyp, haff⟩
  have hM_ne : (activeObsIndices hm idx).Nonempty :=
    ⟨0, mem_activeObsIndices_iff.mpr ⟨0, rfl⟩⟩
  have htail_ne : (simplexTailIndices 2 idx).Nonempty :=
    ⟨1, mem_simplexTailIndices_iff.mpr (by change 2 ≤ (2 : ℕ); decide)⟩
  have hexp_eq : Real.exp (-upperEnvelope α δ α₀) = Real.sqrt 2 := by
    rw [hS_eq, Real.sqrt_eq_rpow, Real.rpow_def_of_pos zero_lt_two]
    congr 1
    ring
  have hopt_err : optimalError (fracNegLaplacianTargetOp (d := 2) hα hα₀)
      (FracLaplacianClass (d := 2) α 2 δ)
      (obsOp hm (fracNegLaplacianOp (d := 2) α)) (obsDelta hm δ) =
      ENNReal.ofReal (Real.sqrt 2) := by
    rw [optimalError_fracLaplacianClass_eq hd hm hα hδ hα₀, hexp_eq]
  obtain ⟨_, _, a, -, -, -, -, -, -, -, ha_top, hopt_method⟩ :=
    exists_optimal_twoPoint_anisotropic_multipliers hd zero_lt_two hm hα hδ hα₀ hsupp hsimp
  have hopt_method' : IsOptimalMethod (fracNegLaplacianTargetOp (d := 2) hα hα₀)
      (FracLaplacianClass (d := 2) α 2 δ)
      (obsOp hm (fracNegLaplacianOp (d := 2) α)) (obsDelta hm δ)
      (linearFourierMethod (activeObsIndices hm idx) a ha_top) := by
    have hfun : obsOp hm (fracNegLaplacianOp (d := 2) α) =
        obsOp hm (anisotropicOp (d := 2) 2 α) := by
      ext i x
      rw [obsOp_apply, obsOp_apply, fracNegLaplacianOp_def]
    rw [fracNegLaplacianTargetOp_def, fracLaplacianClass_def, hfun]
    exact hopt_method
  obtain ⟨x, hxW, hall_x, hx_ne, hx_pos⟩ :=
    exists_admissible_pos_fourierTargetOp hm (continuous_anisotropicSymbol 2 zero_lt_two)
      (hasFullModulusRange_anisotropicSymbol hd zero_lt_two) hα hδ hα₀
  exact ⟨α, α₀, η, δ, idx, w, hm, hα, hα₀, hd, zero_lt_two, hδ, hnot, hsupp, hsimp,
    hM_ne, htail_ne, hopt_err, ⟨a, ha_top, hopt_method'⟩,
    isExactInequalityReal_twoPoint_fracNegLaplacianOp hd hα hα₀ hsimp,
    x, hxW, hall_x, hx_ne, hx_pos⟩

end NonVacuityWitnesses

end Papers.arxiv_2504_09139
