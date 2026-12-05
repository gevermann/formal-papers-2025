module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivek Borkar, Parthe Pandit, "Asymptotic
   convexity of wide and shallow neural networks", arXiv:2507.01044 (v1),
   https://arxiv.org/abs/2507.01044. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Bernoulli
public import Papers.arxiv_2507_01044.Notation
public import Papers.arxiv_2507_01044.SGDConvergence
public import Papers.arxiv_2507_01044.SquaredLoss

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Papers.arxiv_2507_01044.InProbabilityMinimizers

/-!
# Section V Counterexamples: Sharp Scope of Equation `(5.1)` and Squared Minorants

This module establishes three concrete counterexamples clarifying the sharp hypotheses required in
Section V (`ShallowAndWideConf.tex`, lines 290–321, including equation `(5.1)` `\label{InProb}`)
of Vivek S. Borkar and Parthe Pandit, *"Asymptotic convexity of wide and shallow neural networks"*
(`arXiv:2507.01044v1`), under standard Lean axioms:

1. `section_5_counterexample_nonrealizable_grad_sq`: non-realizable failure of
   `E[‖∇_β F(β_n, X_0)‖^2] → 0` when no common minimizer exists across inputs.
2. `section_5_counterexample_sign_indefinite_argmin_mismatch`: failure of literal equation `(5.1)`
   with `Argmin(f̃)` for a strictly convex, sign-indefinite minorant `f̃`.
3. `section_5_counterexample_sign_indefinite_spurious_local_min`: existence of a spurious strict
   local minimum of population expected risk `E[f̃(β, X_0)^2]` for sign-indefinite `f̃`, even when
   a common zero `βStar = 0` exists and `Argmin(f̃)` is replaced by `Argmin(F)`.
-/

public section

namespace Papers.arxiv_2507_01044

open Filter Topology Set MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

private lemma norm_fin_one_eq (u : EuclideanSpace ℝ (Fin 1)) : ‖u‖ = |u 0| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

private lemma ext_fin_one {u v : EuclideanSpace ℝ (Fin 1)} (h : u 0 = v 0) : u = v := by
  ext i
  fin_cases i
  exact h

private lemma box_fin_one_eq_closedBall (R : ℝ) :
    {β : EuclideanSpace ℝ (Fin 1) | β 0 ∈ Set.Icc (-R) R} = Metric.closedBall 0 R := by
  ext u
  simp only [Metric.mem_closedBall, dist_zero_right, norm_fin_one_eq, Set.mem_ofPred_eq,
    Set.mem_Icc, abs_le]

private lemma isCompact_and_convex_box_fin_one (R : ℝ) :
    IsCompact {β : EuclideanSpace ℝ (Fin 1) | β 0 ∈ Set.Icc (-R) R} ∧
      Convex ℝ {β : EuclideanSpace ℝ (Fin 1) | β 0 ∈ Set.Icc (-R) R} := by
  rw [box_fin_one_eq_closedBall R]
  exact ⟨isCompact_closedBall 0 R, convex_closedBall 0 R⟩

private lemma hasGradientAt_coord0 (u : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0)
      (EuclideanSpace.single 0 (1 : ℝ)) u := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have h0 : (fun h : EuclideanSpace ℝ (Fin 1) ↦
      (u + h) 0 - u 0 - ⟪EuclideanSpace.single 0 (1 : ℝ), h⟫) = 0 := by
    ext h
    simp only [PiLp.add_apply, EuclideanSpace.inner_single_left, map_one, one_mul, Pi.zero_apply]
    ring
  rw [h0]
  exact Asymptotics.isLittleO_zero _ _

private lemma hasGradientAt_comp_coord0 {φ : ℝ → ℝ} {φ' : ℝ} {u : EuclideanSpace ℝ (Fin 1)}
    (hφ : HasDerivAt φ φ' (u 0)) :
    HasGradientAt (fun v : EuclideanSpace ℝ (Fin 1) ↦ φ (v 0))
      (φ' • EuclideanSpace.single 0 (1 : ℝ)) u := by
  have hfd := hφ.comp_hasFDerivAt u (hasGradientAt_iff_hasFDerivAt.mp (hasGradientAt_coord0 u))
  rw [hasGradientAt_iff_hasFDerivAt]
  rwa [← map_smul] at hfd

private lemma quad_convexOn_fin_one (D : Set (EuclideanSpace ℝ (Fin 1))) (hD : Convex ℝ D)
    (c₁ c₂ c₀ : ℝ) (hc₁ : 0 ≤ c₁) :
    ConvexOn ℝ D (fun u : EuclideanSpace ℝ (Fin 1) ↦ c₁ * (u 0) ^ 2 + c₂ * u 0 + c₀) := by
  refine ⟨hD, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hsq : (a * x 0 + b * y 0) ^ 2 ≤ a * x 0 ^ 2 + b * y 0 ^ 2 := by
    have hid :
        a * x 0 ^ 2 + b * y 0 ^ 2 - (a * x 0 + b * y 0) ^ 2 =
          (1 - (a + b)) * (a * x 0 ^ 2 + b * y 0 ^ 2) + a * b * (x 0 - y 0) ^ 2 := by ring
    rw [hab, sub_self, zero_mul, zero_add] at hid
    have hnn : 0 ≤ a * b * (x 0 - y 0) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  have hlin : c₂ * (a * x 0 + b * y 0) = a * (c₂ * x 0) + b * (c₂ * y 0) := by ring
  have hconst : c₀ = a * c₀ + b * c₀ := by rw [← add_mul, hab, one_mul]
  nlinarith [mul_le_mul_of_nonneg_left hsq hc₁]

/-! ### 1. Non-Realizable Failure of Mean-Square Loss-Gradient Vanishing -/

/-- **Counterexample 1 (Non-Realizable Failure of `E[‖∇_β F(β_n, X_0)‖^2] → 0`)**:
with `Ω = Bool`, uniform measure `μ` (`ℙ({true}) = ℙ({false}) = 1 / 2`), compact convex
`D = {β ∈ ℝ^1 | β 0 ∈ [-2, 2]}`, `X true = e₀`, `X false = -e₀`, and convex nonnegative loss
`F u x = (u 0 - x 0)^2`, the population expected risk has unique minimizer `0` with
`gradient (expectedRisk μ F X) 0 = 0`, yet `4 ≤ ∫ ω, ‖gradient (fun v ↦ F v (X ω)) β‖ ^ 2 ∂μ`
for every `β : ℝ^1`, preventing `E[‖∇_β F(β_n, X_0)‖^2] → 0` for any sequence `β`. -/
theorem section_5_counterexample_nonrealizable_grad_sq :
    let μ : Measure Bool := bernoulliMeasure true false ⟨1 / 2, by norm_num⟩
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {β | β 0 ∈ Set.Icc (-2 : ℝ) 2}
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let X : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ if ω then e₀ else -e₀
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u x ↦ (u 0 - x 0) ^ 2
    IsProbabilityMeasure μ ∧ μ.real {true} = 1 / 2 ∧ μ.real {false} = 1 / 2 ∧
      X true 0 = 1 ∧ X false 0 = -1 ∧
      IsCompact D ∧ Convex ℝ D ∧
      (∀ x, ConvexOn ℝ D (fun u ↦ F u x)) ∧
      (∀ u x, 0 ≤ F u x) ∧
      (∀ u x, HasGradientAt (fun v ↦ F v x) (gradient (fun v ↦ F v x) u) u) ∧
      argminOn D (expectedRisk μ F X) = {0} ∧
      gradient (expectedRisk μ F X) 0 = 0 ∧
      (∫ ω, ‖gradient (fun v ↦ F v (X ω)) 0‖ ^ 2 ∂μ = 4) ∧
      (∀ β : EuclideanSpace ℝ (Fin 1),
        4 ≤ ∫ ω, ‖gradient (fun v ↦ F v (X ω)) β‖ ^ 2 ∂μ) ∧
      (∀ β : ℕ → Bool → EuclideanSpace ℝ (Fin 1),
        ¬ Tendsto (fun n ↦
            ∫ ω, ∫ ω', ‖gradient (fun v ↦ F v (X ω')) (β n ω)‖ ^ 2 ∂μ ∂μ)
          atTop (𝓝 0)) := by
  intro μ D e₀ X F
  have hprob : IsProbabilityMeasure μ := inferInstance
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_fin_one_eq, he₀, abs_one]
  have hX_true : X true 0 = 1 := by simp [X, he₀]
  have hX_false : X false 0 = -1 := by simp [X, he₀]
  obtain ⟨hD_comp, hD_conv⟩ := isCompact_and_convex_box_fin_one 2
  have hF_conv : ∀ x, ConvexOn ℝ D (fun u ↦ F u x) := fun x ↦ by
    have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ F u x) =
        fun u ↦ 1 * (u 0) ^ 2 + (-2 * x 0) * u 0 + (x 0) ^ 2 := by
      ext u; dsimp only [F]; ring
    rw [heq]
    exact quad_convexOn_fin_one D hD_conv 1 (-2 * x 0) ((x 0) ^ 2) zero_le_one
  have hF_grad_val :
      ∀ u x, HasGradientAt (fun v ↦ F v x) ((2 * (u 0 - x 0)) • e₀) u := fun u x ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ (t - x 0) ^ 2) (2 * (u 0 - x 0)) (u 0) := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ t - x 0) 1 (u 0) := (hasDerivAt_id (u 0)).sub_const (x 0)
      simpa using hd1.fun_pow 2
    exact hasGradientAt_comp_coord0 hd
  have hF_grad_eq : ∀ u x, gradient (fun v ↦ F v x) u = (2 * (u 0 - x 0)) • e₀ :=
    fun u x ↦ (hF_grad_val u x).gradient
  have hRisk_eq : ∀ u, expectedRisk μ F X u = (u 0) ^ 2 + 1 := fun u ↦ by
    rw [expectedRisk_def, integral_bernoulliMeasure]
    simp only [smul_eq_mul, F, hX_true, hX_false]
    norm_num
    ring
  have hRisk_argmin : argminOn D (expectedRisk μ F X) = {0} := by
    ext u
    simp only [mem_argminOn_iff, mem_singleton_iff, hRisk_eq]
    constructor
    · rintro ⟨_, hmin⟩
      have h0D : (0 : EuclideanSpace ℝ (Fin 1)) ∈ D := by simp [D]
      have hle := hmin 0 h0D
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add] at hle
      exact ext_fin_one (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    · rintro rfl
      refine ⟨by simp [D], fun y _ ↦ ?_⟩
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_add]
      linarith [sq_nonneg (y 0)]
  have hRisk_grad : ∀ u, HasGradientAt (expectedRisk μ F X) ((2 * u 0) • e₀) u := fun u ↦ by
    have hfun : expectedRisk μ F X = fun v ↦ (v 0) ^ 2 + 1 := funext hRisk_eq
    rw [hfun]
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u 0) (u 0) := by
      simpa using ((hasDerivAt_pow 2 (u 0)).add_const (1 : ℝ))
    exact hasGradientAt_comp_coord0 hd
  have hRisk_grad0 : gradient (expectedRisk μ F X) 0 = 0 := by
    rw [(hRisk_grad 0).gradient]
    simp
  have hgrad_sq_int : ∀ β : EuclideanSpace ℝ (Fin 1),
      (∫ ω, ‖gradient (fun v ↦ F v (X ω)) β‖ ^ 2 ∂μ) = 4 * (β 0) ^ 2 + 4 := fun β ↦ by
    have hpt : ∀ ω, ‖gradient (fun v ↦ F v (X ω)) β‖ ^ 2 = 4 * (β 0 - X ω 0) ^ 2 := fun ω ↦ by
      rw [hF_grad_eq β (X ω), norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    simp_rw [hpt]
    rw [integral_bernoulliMeasure]
    simp only [smul_eq_mul, hX_true, hX_false]
    norm_num
    ring
  have hgrad_sq_0 : (∫ ω, ‖gradient (fun v ↦ F v (X ω)) 0‖ ^ 2 ∂μ) = 4 := by
    rw [hgrad_sq_int 0]; simp
  have hgrad_sq_ge : ∀ β : EuclideanSpace ℝ (Fin 1),
      4 ≤ ∫ ω, ‖gradient (fun v ↦ F v (X ω)) β‖ ^ 2 ∂μ := fun β ↦ by
    rw [hgrad_sq_int β]
    linarith [sq_nonneg (β 0)]
  have hnot_lim : ∀ β : ℕ → Bool → EuclideanSpace ℝ (Fin 1),
      ¬ Tendsto (fun n ↦
          ∫ ω, ∫ ω', ‖gradient (fun v ↦ F v (X ω')) (β n ω)‖ ^ 2 ∂μ ∂μ)
        atTop (𝓝 0) := fun β hlim ↦ by
    have hge4 : ∀ n, 4 ≤ ∫ ω, ∫ ω', ‖gradient (fun v ↦ F v (X ω')) (β n ω)‖ ^ 2 ∂μ ∂μ :=
      fun n ↦ by
        have hint : Integrable
            (fun ω ↦ ∫ ω', ‖gradient (fun v ↦ F v (X ω')) (β n ω)‖ ^ 2 ∂μ) μ :=
          integrable_bernoulliMeasure true false _ _
        have hmono := integral_mono (integrable_const (4 : ℝ)) hint fun ω ↦ hgrad_sq_ge (β n ω)
        have h4 : (∫ _ : Bool, (4 : ℝ) ∂μ) = 4 := by rw [integral_const, probReal_univ, one_smul]
        exact h4 ▸ hmono
    have h04 : (4 : ℝ) ≤ 0 := ge_of_tendsto hlim (Eventually.of_forall hge4)
    norm_num at h04
  refine ⟨hprob, by simp [μ], by simp [μ]; norm_num, hX_true, hX_false, hD_comp, hD_conv,
    hF_conv, fun _ _ ↦ sq_nonneg _, fun u x ↦ ?_, hRisk_argmin, hRisk_grad0, hgrad_sq_0,
    hgrad_sq_ge, hnot_lim⟩
  rw [hF_grad_eq u x]
  exact hF_grad_val u x

/-! ### 2. Sign-Indefinite Failure of Literal Equation `(5.1)` with `Argmin(f̃)` -/

/-- **Counterexample 2 (Sign-Indefinite Failure of Literal `(5.1)` with `Argmin(f̃)`)**:
for compact convex `D = {β ∈ ℝ^1 | β 0 ∈ [-2, 2]}`, strictly convex sign-indefinite
`f̃ β = (β 0)^2 - 1`, `F = squaredLoss f̃`, harmonic Robbins–Monro step sizes
`a n = 1 / (n + 1)`, and SGD iterates starting at `β₀ = e₀`, we have `argminOn D f̃ = {0}` while
`e₀ ∈ argminOn D F` and `gradient F e₀ = 0`, so the SGD trajectory remains constant at `e₀` with
`Metric.infDist (β n) (argminOn D f̃) = 1` for all `n`. -/
theorem section_5_counterexample_sign_indefinite_argmin_mismatch :
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {β | β 0 ∈ Set.Icc (-2 : ℝ) 2}
    let fTilde : EuclideanSpace ℝ (Fin 1) → ℝ := fun β ↦ (β 0) ^ 2 - 1
    let F : EuclideanSpace ℝ (Fin 1) → ℝ := squaredLoss fTilde
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let β : ℕ → EuclideanSpace ℝ (Fin 1) :=
      Nat.rec e₀ (fun n prev ↦ sgdStep (a n) prev (gradient F prev))
    IsCompact D ∧ Convex ℝ D ∧ StrictConvexOn ℝ D fTilde ∧
      (∃ u ∈ D, fTilde u < 0) ∧ (∃ u ∈ D, 0 < fTilde u) ∧
      ProbabilityTheory.IsRobbinsMonroStepSize a ∧
      argminOn D fTilde = {0} ∧ e₀ ∈ argminOn D F ∧
      (∀ u, HasGradientAt F (gradient F u) u) ∧ gradient F e₀ = 0 ∧
      (∀ n, β n = e₀) ∧ (∀ n, β n ∈ D) ∧
      (∀ n, β (n + 1) = sgdStep (a n) (β n) (gradient F (β n))) ∧
      (∀ n, Metric.infDist (β n) (argminOn D fTilde) = 1) ∧
      ¬ Tendsto (fun n ↦ Metric.infDist (β n) (argminOn D fTilde)) atTop (𝓝 0) := by
  intro D fTilde F a e₀ β
  obtain ⟨hD_comp, hD_conv⟩ := isCompact_and_convex_box_fin_one 2
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have he₀_norm : ‖e₀‖ = 1 := by rw [norm_fin_one_eq, he₀, abs_one]
  have he₀D : e₀ ∈ D := by simp only [D, mem_ofPred_eq, mem_Icc, he₀]; norm_num
  have hf_strict : StrictConvexOn ℝ D fTilde := by
    refine ⟨hD_conv, fun x _ y _ hne c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
    have hxy0 : x 0 ≠ y 0 := fun h ↦ hne (ext_fin_one h)
    have hc₂_eq : c₂ = 1 - c₁ := by linarith
    simp only [fTilde, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid :
        c₁ * (x 0 ^ 2 - 1) + (1 - c₁) * (y 0 ^ 2 - 1) -
            ((c₁ * x 0 + (1 - c₁) * y 0) ^ 2 - 1) =
          c₁ * (1 - c₁) * (x 0 - y 0) ^ 2 := by ring
    have hpos : 0 < c₁ * c₂ * (x 0 - y 0) ^ 2 :=
      mul_pos (mul_pos hc₁ hc₂) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy0))
    rw [hc₂_eq] at hpos ⊢
    linarith
  have harg_f : argminOn D fTilde = {0} := by
    ext u
    simp only [mem_argminOn_iff, mem_singleton_iff, fTilde]
    constructor
    · rintro ⟨_, hmin⟩
      have hle := hmin 0 (by simp [D])
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_sub] at hle
      exact ext_fin_one (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))
    · rintro rfl
      refine ⟨by simp [D], fun y _ ↦ ?_⟩
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_sub]
      linarith [sq_nonneg (y 0)]
  have he₀_argF : e₀ ∈ argminOn D F :=
    (mem_argminOn_squaredLoss_of_eq_zero he₀D (by simp [fTilde, he₀])).2
  have hf_grad : ∀ u, HasGradientAt fTilde ((2 * u 0) • e₀) u := fun u ↦ by
    have hd : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * u 0) (u 0) := by
      simpa using (hasDerivAt_pow 2 (u 0)).sub_const (1 : ℝ)
    exact hasGradientAt_comp_coord0 hd
  have hF_grad_val : ∀ u, HasGradientAt F ((2 * fTilde u) • ((2 * u 0) • e₀)) u :=
    fun u ↦ hasGradientAt_squaredLoss (hf_grad u)
  have hF_grad_eq : ∀ u, gradient F u = (2 * fTilde u) • ((2 * u 0) • e₀) :=
    fun u ↦ (hF_grad_val u).gradient
  have hF_grad_e₀ : gradient F e₀ = 0 := by
    rw [hF_grad_eq e₀]
    simp [fTilde, he₀]
  have hβ_const : ∀ n, β n = e₀ := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      change sgdStep (a k) (β k) (gradient F (β k)) = e₀
      rw [ih, hF_grad_e₀, sgdStep_zero_grad]
  have hdist : ∀ n, Metric.infDist (β n) (argminOn D fTilde) = 1 := fun n ↦ by
    rw [hβ_const n, harg_f, Metric.infDist_singleton, dist_zero_right, he₀_norm]
  have hnot_lim : ¬ Tendsto (fun n ↦ Metric.infDist (β n) (argminOn D fTilde)) atTop (𝓝 0) := by
    intro hlim
    have hlim1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := hlim.congr (fun n ↦ hdist n)
    exact zero_ne_one (tendsto_nhds_unique hlim1 tendsto_const_nhds)
  refine ⟨hD_comp, hD_conv, hf_strict,
    ⟨0, by simp [D], by simp [fTilde]⟩,
    ⟨(2 : ℝ) • e₀, by simp [D, he₀], by simp [fTilde, he₀]⟩,
    ProbabilityTheory.isRobbinsMonroStepSize_one_div_succ,
    harg_f, he₀_argF,
    fun u ↦ by rw [hF_grad_eq u]; exact hF_grad_val u,
    hF_grad_e₀, hβ_const, fun n ↦ by rw [hβ_const n]; exact he₀D,
    fun _ ↦ rfl, hdist, hnot_lim⟩

/-! ### 3. Sign-Indefinite Spurious Strict Local Minimum of Expected Risk -/

/-- **Counterexample 3 (Sign-Indefinite Spurious Strict Local Minimum of Expected Risk)**:
with `Ω = Bool`, `μ = bernoulliMeasure true false ⟨99 / 100, _⟩`, compact convex
`D = {β ∈ ℝ^1 | β 0 ∈ [-3, 3]}`, `K_X = {x₁, x₂}` (`x₁ 0 = 1`, `x₂ 0 = 2`),
`f̃ u x = if x 0 = 1 then u 0 * (u 0 - 2) else u 0`, and `F u x = (f̃ u x)^2`, each `u ↦ f̃ u x`
is convex on `D`, `f̃ · x₁` is sign-indefinite on `D`, `βStar = 0 ∈ D` is a common zero across
`K_X` with `argminOn D (fun u ↦ F u x₂) = {0}`, yet the population expected risk
`Fbar u = (99 / 100) * (u 0 * (u 0 - 2))^2 + (1 / 100) * (u 0)^2` admits a spurious strict local
minimum `βHat ∈ interior D` with `3 / 2 < βHat 0 < 2`, `gradient Fbar βHat = 0`, `Fbar βHat > 0`,
`βHat ∉ argminOn D Fbar`, and `3 / 2 < Metric.infDist βHat (argminOn D (fun u ↦ F u x₂))`. -/
theorem section_5_counterexample_sign_indefinite_spurious_local_min :
    let μ : Measure Bool := bernoulliMeasure true false ⟨99 / 100, by norm_num⟩
    let D : Set (EuclideanSpace ℝ (Fin 1)) := {β | β 0 ∈ Set.Icc (-3 : ℝ) 3}
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let x₁ : EuclideanSpace ℝ (Fin 1) := e₀
    let x₂ : EuclideanSpace ℝ (Fin 1) := (2 : ℝ) • e₀
    let K_X : Set (EuclideanSpace ℝ (Fin 1)) := {x₁, x₂}
    let X : Bool → EuclideanSpace ℝ (Fin 1) := fun ω ↦ if ω then x₁ else x₂
    let fTilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u x ↦ if x 0 = 1 then u 0 * (u 0 - 2) else u 0
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun u x ↦ squaredLoss (fun v ↦ fTilde v x) u
    let Fbar : EuclideanSpace ℝ (Fin 1) → ℝ := expectedRisk μ F X
    IsProbabilityMeasure μ ∧ μ.real {true} = 99 / 100 ∧ μ.real {false} = 1 / 100 ∧
      x₁ 0 = 1 ∧ x₂ 0 = 2 ∧ (∀ ω, X ω ∈ K_X) ∧
      IsCompact D ∧ Convex ℝ D ∧
      (∀ x ∈ K_X, ConvexOn ℝ D (fun u ↦ fTilde u x)) ∧
      (∃ u ∈ D, fTilde u x₁ < 0) ∧ (∃ u ∈ D, 0 < fTilde u x₁) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ D ∧
      (∀ x ∈ K_X, fTilde 0 x = 0) ∧
      argminOn D (fun u ↦ F u x₂) = {0} ∧
      (∀ u, Fbar u = (99 / 100 : ℝ) * (u 0 * (u 0 - 2)) ^ 2 + (1 / 100 : ℝ) * (u 0) ^ 2) ∧
      (∀ u, HasGradientAt Fbar (gradient Fbar u) u) ∧
      ∃ βHat ∈ interior D, 3 / 2 < βHat 0 ∧ βHat 0 < 2 ∧
        IsLocalMin Fbar βHat ∧ IsLocalMinOn Fbar D βHat ∧
        (∀ᶠ z in 𝓝 βHat, z ≠ βHat → Fbar βHat < Fbar z) ∧
        gradient Fbar βHat = 0 ∧ 0 < Fbar βHat ∧ βHat ∉ argminOn D Fbar ∧
        3 / 2 < Metric.infDist βHat (argminOn D (fun u ↦ F u x₂)) := by
  intro μ D e₀ x₁ x₂ K_X X fTilde F Fbar
  have hprob : IsProbabilityMeasure μ := inferInstance
  have he₀ : e₀ 0 = 1 := by simp [e₀]
  have hx₁ : x₁ 0 = 1 := he₀
  have hx₂ : x₂ 0 = 2 := by simp [x₂, he₀]
  obtain ⟨hD_comp, hD_conv⟩ := isCompact_and_convex_box_fin_one 3
  have hf_conv : ∀ x ∈ K_X, ConvexOn ℝ D (fun u ↦ fTilde u x) := fun x _ ↦ by
    by_cases hx : x 0 = 1
    · have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ fTilde u x) =
          fun u ↦ 1 * (u 0) ^ 2 + (-2) * u 0 + 0 := by
        ext u; simp only [fTilde, hx, ↓reduceIte]; ring
      rw [heq]
      exact quad_convexOn_fin_one D hD_conv 1 (-2) 0 zero_le_one
    · have heq : (fun u : EuclideanSpace ℝ (Fin 1) ↦ fTilde u x) =
          fun u ↦ 0 * (u 0) ^ 2 + 1 * u 0 + 0 := by
        ext u; simp only [fTilde, hx, ↓reduceIte]; ring
      rw [heq]
      exact quad_convexOn_fin_one D hD_conv 0 1 0 le_rfl
  have harg_x₂ : argminOn D (fun u ↦ F u x₂) = {0} := by
    have hFx₂ : (fun u ↦ F u x₂) = fun u ↦ (u 0) ^ 2 := by
      ext u; simp [F, squaredLoss_apply, fTilde, hx₂]
    rw [hFx₂]
    ext u
    simp only [mem_argminOn_iff, mem_singleton_iff]
    constructor
    · rintro ⟨_, hmin⟩
      have hle := hmin 0 (by simp [D])
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hle
      exact ext_fin_one (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    · rintro rfl
      refine ⟨by simp [D], fun y _ ↦ ?_⟩
      simp only [PiLp.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact sq_nonneg (y 0)
  have hFbar_eq :
      ∀ u, Fbar u = (99 / 100 : ℝ) * (u 0 * (u 0 - 2)) ^ 2 + (1 / 100 : ℝ) * (u 0) ^ 2 :=
    fun u ↦ by
      dsimp only [Fbar]
      rw [expectedRisk_def, integral_bernoulliMeasure]
      simp only [smul_eq_mul, F, squaredLoss_apply, X, fTilde, ↓reduceIte, Bool.false_eq_true]
      rw [hx₁, hx₂]
      norm_num
  let φ : ℝ → ℝ := fun t ↦ (99 / 100 : ℝ) * (t * (t - 2)) ^ 2 + (1 / 100 : ℝ) * t ^ 2
  let φ' : ℝ → ℝ := fun t ↦ (t / 50) * (198 * (t - 1) * (t - 2) + 1)
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (s - 2)) (2 * t - 2) t := by
      simpa [show (2 : ℝ) * t - 2 = 1 * (t - 2) + t * 1 by ring] using
        (hasDerivAt_id' t).fun_mul ((hasDerivAt_id' t).sub_const (2 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ (s * (s - 2)) ^ 2) (2 * (t * (t - 2)) * (2 * t - 2)) t := by
      simpa using h1.fun_pow 2
    have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hsum := (h2.const_mul (99 / 100 : ℝ)).add (h3.const_mul (1 / 100 : ℝ))
    convert hsum using 1
    dsimp only [φ']
    ring
  have hFbar_grad_val : ∀ u, HasGradientAt Fbar (φ' (u 0) • e₀) u := fun u ↦ by
    have hfun : Fbar = fun v ↦ φ (v 0) := funext hFbar_eq
    rw [hfun]
    exact hasGradientAt_comp_coord0 (hφ_deriv (u 0))
  have hFbar_grad_eq : ∀ u, gradient Fbar u = φ' (u 0) • e₀ :=
    fun u ↦ (hFbar_grad_val u).gradient
  let t₀ : ℝ := 3 / 2 + Real.sqrt (97 / 396)
  have ht₀_sq : (t₀ - 3 / 2) ^ 2 = 97 / 396 := by
    dsimp only [t₀]
    rw [add_sub_cancel_left, Real.sq_sqrt (by norm_num)]
  have ht₀_gt : 3 / 2 < t₀ := by
    dsimp only [t₀]
    have hs : 0 < Real.sqrt (97 / 396) := Real.sqrt_pos.mpr (by norm_num)
    linarith
  have ht₀_lt : t₀ < 2 := by
    dsimp only [t₀]
    have hs : Real.sqrt (97 / 396) < 1 / 2 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith
  let βHat : EuclideanSpace ℝ (Fin 1) := t₀ • e₀
  have hβHat_coord : βHat 0 = t₀ := by simp [βHat, he₀]
  have hβHat_int : βHat ∈ interior D := by
    have hball_sub : Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 3 ⊆ D := by
      dsimp only [D]
      rw [box_fin_one_eq_closedBall 3]
      exact Metric.ball_subset_closedBall
    refine interior_maximal hball_sub Metric.isOpen_ball ?_
    rw [Metric.mem_ball, dist_zero_right, norm_fin_one_eq, hβHat_coord,
      abs_of_pos (by linarith)]
    linarith
  have hφ'_root : φ' t₀ = 0 := by
    dsimp only [φ']
    have hquad : 198 * (t₀ - 1) * (t₀ - 2) + 1 = 0 := by
      have hid : 198 * (t₀ - 1) * (t₀ - 2) + 1 = 198 * ((t₀ - 3 / 2) ^ 2 - 1 / 4) + 1 := by ring
      rw [hid, ht₀_sq]
      norm_num
    rw [hquad, mul_zero]
  have hgrad_βHat : gradient Fbar βHat = 0 := by
    rw [hFbar_grad_eq βHat, hβHat_coord, hφ'_root, zero_smul]
  have hFbar_strict_on_Ioo : ∀ t ∈ Set.Ioo (3 / 2 : ℝ) 2, t ≠ t₀ → φ t₀ < φ t := by
    intro t ht hne
    have hφ'_sign : ∀ c ∈ Set.Ioo (3 / 2 : ℝ) 2,
        φ' c = (c / 50) * (198 * (c + t₀ - 3)) * (c - t₀) := fun c _ ↦ by
      dsimp only [φ']
      have hid : 198 * (c - 1) * (c - 2) + 1 =
          198 * ((c - 3 / 2) ^ 2 - (t₀ - 3 / 2) ^ 2) := by
        rw [ht₀_sq]; ring
      rw [hid]
      ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hlt
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
      have hc_ioo : c ∈ Set.Ioo (3 / 2 : ℝ) 2 := ⟨ht.1.trans hc.1, hc.2.trans ht₀_lt⟩
      have hderiv_c : deriv φ c = φ' c := (hφ_deriv c).deriv
      rw [hderiv_c, hφ'_sign c hc_ioo] at hslope
      have hfac : 0 < (c / 50) * (198 * (c + t₀ - 3)) :=
        mul_pos (by linarith [hc_ioo.1]) (by linarith [hc_ioo.1, ht₀_gt])
      have hc_neg : c - t₀ < 0 := sub_neg.mpr hc.2
      have hslope_neg : (φ t₀ - φ t) / (t₀ - t) < 0 := by
        rw [← hslope]
        exact mul_neg_of_pos_of_neg hfac hc_neg
      have hdiff_neg : φ t₀ - φ t < 0 := (div_neg_iff.mp hslope_neg).elim
        (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hlt).le)) (fun h ↦ h.1)
      linarith
    · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope φ hgt
        (fun s _ ↦ (hφ_deriv s).continuousAt.continuousWithinAt)
        (fun s _ ↦ (hφ_deriv s).differentiableAt.differentiableWithinAt)
      have hc_ioo : c ∈ Set.Ioo (3 / 2 : ℝ) 2 := ⟨ht₀_gt.trans hc.1, hc.2.trans ht.2⟩
      have hderiv_c : deriv φ c = φ' c := (hφ_deriv c).deriv
      rw [hderiv_c, hφ'_sign c hc_ioo] at hslope
      have hfac : 0 < (c / 50) * (198 * (c + t₀ - 3)) :=
        mul_pos (by linarith [hc_ioo.1]) (by linarith [hc_ioo.1, ht₀_gt])
      have hc_pos : 0 < c - t₀ := sub_pos.mpr hc.1
      have hslope_pos : 0 < (φ t - φ t₀) / (t - t₀) := by
        rw [← hslope]
        exact mul_pos hfac hc_pos
      have hdiff_pos : 0 < φ t - φ t₀ := (div_pos_iff.mp hslope_pos).elim
        (fun h ↦ h.1) (fun h ↦ absurd h.2 (not_lt.mpr (sub_pos.mpr hgt).le))
      linarith
  let r : ℝ := min (t₀ - 3 / 2) (2 - t₀)
  have hr_pos : 0 < r := lt_min (sub_pos.mpr ht₀_gt) (sub_pos.mpr ht₀_lt)
  have hstrict_loc : ∀ᶠ z in 𝓝 βHat, z ≠ βHat → Fbar βHat < Fbar z := by
    filter_upwards [Metric.ball_mem_nhds βHat hr_pos] with z hz hne
    rw [Metric.mem_ball, dist_eq_norm, norm_fin_one_eq, PiLp.sub_apply, hβHat_coord,
      abs_sub_lt_iff] at hz
    have hz_ioo : z 0 ∈ Set.Ioo (3 / 2 : ℝ) 2 :=
      ⟨by linarith [hz.2, min_le_left (t₀ - 3 / 2) (2 - t₀)],
        by linarith [hz.1, min_le_right (t₀ - 3 / 2) (2 - t₀)]⟩
    have hz_ne : z 0 ≠ t₀ := fun h ↦ hne (ext_fin_one (h.trans hβHat_coord.symm))
    rw [hFbar_eq βHat, hFbar_eq z, hβHat_coord]
    exact hFbar_strict_on_Ioo (z 0) hz_ioo hz_ne
  have hloc_min : IsLocalMin Fbar βHat := hstrict_loc.mono fun z hz ↦ by
    by_cases h : z = βHat
    · subst h; exact le_rfl
    · exact (hz h).le
  have hFbar_pos : 0 < Fbar βHat := by
    rw [hFbar_eq βHat, hβHat_coord]
    have h1 : 0 ≤ (99 / 100 : ℝ) * (t₀ * (t₀ - 2)) ^ 2 := by positivity
    have h2 : 0 < (1 / 100 : ℝ) * t₀ ^ 2 := by nlinarith [ht₀_gt]
    linarith
  have hnot_arg : βHat ∉ argminOn D Fbar := fun hmem ↦ by
    have hle := (mem_argminOn_iff.mp hmem).2 0 (by simp [D])
    have hF0 : Fbar 0 = 0 := by rw [hFbar_eq 0]; simp
    linarith
  have hinf_gt : 3 / 2 < Metric.infDist βHat (argminOn D (fun u ↦ F u x₂)) := by
    rw [harg_x₂, Metric.infDist_singleton, dist_zero_right, norm_fin_one_eq, hβHat_coord,
      abs_of_pos (by linarith)]
    exact ht₀_gt
  refine ⟨hprob, by simp [μ], by simp [μ]; norm_num, hx₁, hx₂,
    fun ω ↦ by cases ω <;> simp [X, K_X],
    hD_comp, hD_conv, hf_conv,
    ⟨e₀, by simp [D, he₀]; norm_num, by simp [fTilde, hx₁, he₀]⟩,
    ⟨(3 : ℝ) • e₀, by simp [D, he₀], by simp [fTilde, hx₁, he₀]; norm_num⟩,
    by simp [D],
    fun x _ ↦ by simp only [fTilde, PiLp.zero_apply]; split_ifs <;> ring,
    harg_x₂, hFbar_eq,
    fun u ↦ by rw [hFbar_grad_eq u]; exact hFbar_grad_val u,
    βHat, hβHat_int, hβHat_coord ▸ ht₀_gt, hβHat_coord ▸ ht₀_lt,
    hloc_min, hloc_min.isLocalMinOn D, hstrict_loc,
    hgrad_βHat, hFbar_pos, hnot_arg, hinf_gt⟩

end Papers.arxiv_2507_01044
