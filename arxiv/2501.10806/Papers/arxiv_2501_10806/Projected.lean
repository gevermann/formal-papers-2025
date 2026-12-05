module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Chandak, "Nonexpansive Mappings
   in Two-Time-Scale Stochastic Approximation: Finite-Time Analysis", arXiv:2501.10806,
   https://arxiv.org/abs/2501.10806, DOI: https://doi.org/10.1137/25m1725000. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Papers.arxiv_2501_10806.MainIter

/-!
# Projected Two-Time-Scale Stochastic Approximation

This module formalizes Subsection 3.1 and Appendix B for the projected two-time-scale stochastic
approximation algorithm
`\label{iter-projected}`:
`x_{k+1} = P_X (x_k + α_k (f(x_k, y_k) - x_k + M_{k+1}))`,
`y_{k+1} = y_k + β_k (g(x_k, y_k) - y_k + M'_{k+1})`.

1. **Projected fast fixed-point map (`projFixedPointMap`)**: defined via
   `fixedPointMap (fun x y ↦ GameTheory.hilbertProjection X ... (f x y))`, with fixed-point
   equation, uniqueness, `X`-membership, and `(L / (1 - μ))`-Lipschitz stability.
2. **Main projected convergence theorem (`theorem_main_projected`, `theorem_main_projected_optimal`,
   `theorem_main_projected_optimal_66`)**: transfers both the `O(1 / (k + 1)^a)` /
   `O(1 / (k + 1)^(1 - b))` finite-time mean-square bounds and almost-sure convergence under
   `[ProperSpace E₂]` to arbitrary initializations `x 0 : Ω → E₁` (without requiring `x 0 ∈ X`
   or boundedness of `X`, using only nonempty closed convexity of `X`) via the one-step shift to
   `x 1 ∈ X`.
3. **Nontrivial witness (`exists_nontrivial_projected_convergent`)**: concrete verification on
   `X = [-1/2, 1/2] ⊆ ℝ` with initial state `x 0 = 2 ∉ X`, fair-coin Rademacher
   martingale-difference noise, `f(x, y) = x / 2 + y / 4`, and `g(x, y) = x / 2 + 3 * y / 4`.

## Main declarations

* `Papers.arxiv_2501_10806.projFixedPointMap`,
  `Papers.arxiv_2501_10806.projFixedPointMap_def`,
  `Papers.arxiv_2501_10806.projFixedPointMap_eq`,
  `Papers.arxiv_2501_10806.projFixedPointMap_unique`,
  `Papers.arxiv_2501_10806.projFixedPointMap_mem`,
  `Papers.arxiv_2501_10806.norm_projFixedPointMap_sub_le`
* `Papers.arxiv_2501_10806.theorem_main_projected`,
  `Papers.arxiv_2501_10806.theorem_main_projected_optimal`,
  `Papers.arxiv_2501_10806.theorem_main_projected_optimal_66`
* `Papers.arxiv_2501_10806.exists_nontrivial_projected_convergent`

## Source correspondence

All references are to `article_arXiv.tex`:

* `\label{iter-projected}`, `\label{thm:main-projected}` (lines 216–243),
  and Appendix B (`\label{app:projected-proof}`, lines 893–974): `projFixedPointMap` API and
  `theorem_main_projected`.

## Formalization Notes

* Same `γ₂` threshold repair `(1 - μ) * α` in place of `μ * α` (Erratum 1; see `Errata.lean`), and
  division-free `2 * L ^ 2 * β ≤ (1 - μ) * α`.
* The source prose requires `X` bounded, whereas Hilbert projection well-posedness and the full
  convergence proof hold for any nonempty closed convex `X : Set E₁`.
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2501_10806

/-! ### 1. Projected Fast-Time-Scale Fixed-Point Map -/

section ProjectedFixedPoint

/-- `1`-Lipschitzness of Hilbert metric projection onto a nonempty closed convex set. -/
lemma hilbertProjection_lip_one {E₁ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (x₁ x₂ : E₁) :
    ‖GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv x₁ -
        GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv x₂‖ ≤
      ‖x₁ - x₂‖ := by
  have h := (GameTheory.lipschitzWith_one_hilbertProjection X hX_ne hX_closed.isComplete
    hX_conv).dist_le_mul x₁ x₂
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm] using h

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]

/-- Unique projected fast-time-scale fixed-point map `y ↦ xHat(y)` solving
`P_X (f (xHat y) y) = xHat y`. -/
@[expose] noncomputable def projFixedPointMap
    (X : Set E₁) (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (f : E₁ → E₂ → E₁) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) : E₁ :=
  fixedPointMap
    (fun x y ↦ GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (f x y))
    hμ0 hμ1
    (comp_one_lipschitz_contraction (hilbertProjection_lip_one hX_ne hX_closed hX_conv) hμ) y

/-- Definitional unfolding of `projFixedPointMap`. -/
lemma projFixedPointMap_def
    (X : Set E₁) (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (f : E₁ → E₂ → E₁) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) :
    projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y =
      fixedPointMap
        (fun x y ↦ GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (f x y))
        hμ0 hμ1
        (comp_one_lipschitz_contraction (hilbertProjection_lip_one hX_ne hX_closed hX_conv) hμ) y :=
  rfl

/-- Projected fixed-point equation `P_X (f (xHat y) y) = xHat y`. -/
theorem projFixedPointMap_eq
    (X : Set E₁) (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (f : E₁ → E₂ → E₁) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) :
    GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
        (f (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y) y) =
      projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y :=
  fixedPointMap_eq
    (fun x y ↦ GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (f x y))
    hμ0 hμ1
    (comp_one_lipschitz_contraction (hilbertProjection_lip_one hX_ne hX_closed hX_conv) hμ) y

/-- Uniqueness of the projected fixed point `P_X (f x y) = x`. -/
theorem projFixedPointMap_unique
    (X : Set E₁) (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (f : E₁ → E₂ → E₁) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) {x : E₁} {y : E₂}
    (hx : GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (f x y) = x) :
    x = projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y :=
  fixedPointMap_unique
    (fun x y ↦ GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (f x y))
    hμ0 hμ1
    (comp_one_lipschitz_contraction (hilbertProjection_lip_one hX_ne hX_closed hX_conv) hμ) hx

/-- Every value `projFixedPointMap ... y` lies in the constraint set `X`. -/
theorem projFixedPointMap_mem
    (X : Set E₁) (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (f : E₁ → E₂ → E₁) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖) (y : E₂) :
    projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y ∈ X := by
  rw [← projFixedPointMap_eq X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y]
  exact GameTheory.hilbertProjection_mem X hX_ne hX_closed.isComplete hX_conv _

/-- `(L / (1 - μ))`-Lipschitz stability of `projFixedPointMap`. -/
theorem norm_projFixedPointMap_sub_le [NormedAddCommGroup E₂]
    (X : Set E₁) (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (f : E₁ → E₂ → E₁) {μ L : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ < 1)
    (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x y₁ y₂, ‖f x y₁ - f x y₂‖ ≤ L * ‖y₁ - y₂‖) (y₁ y₂ : E₂) :
    ‖projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₁ -
        projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₂‖ ≤
      (L / (1 - μ)) * ‖y₁ - y₂‖ :=
  norm_fixedPointMap_sub_le
    (fun x y ↦ GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv (f x y))
    hμ0 hμ1
    (comp_one_lipschitz_contraction (hilbertProjection_lip_one hX_ne hX_closed hX_conv) hμ)
    (comp_one_lipschitz_lipschitz (hilbertProjection_lip_one hX_ne hX_closed hX_conv) hL) y₁ y₂

end ProjectedFixedPoint

/-! ### 2. Main Theorem for Projected Two-Time-Scale SA -/

section ProjectedMain

private lemma div_nat_add_one_rpow_le_two_div_add_two_rpow {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (C : ℝ) (hC : 0 ≤ C) (m : ℕ) :
    C / ((m : ℝ) + 1) ^ p ≤ (2 * C) / (((m + 1 : ℕ) : ℝ) + 1) ^ p := by
  have hm1 : 0 < (m : ℝ) + 1 := by positivity
  have hm2_eq : ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 := by push_cast; ring
  rw [hm2_eq]
  have hle_base : (m : ℝ) + 2 ≤ 2 * ((m : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hrpow_le : ((m : ℝ) + 2) ^ p ≤ (2 : ℝ) * ((m : ℝ) + 1) ^ p := by
    calc ((m : ℝ) + 2) ^ p
        ≤ (2 * ((m : ℝ) + 1)) ^ p := Real.rpow_le_rpow (by positivity) hle_base hp0
      _ = (2 : ℝ) ^ p * ((m : ℝ) + 1) ^ p := Real.mul_rpow (by norm_num) hm1.le
      _ ≤ (2 : ℝ) ^ (1 : ℝ) * ((m : ℝ) + 1) ^ p :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp1)
            (Real.rpow_nonneg hm1.le p)
      _ = 2 * ((m : ℝ) + 1) ^ p := by rw [Real.rpow_one]
  have hpos1 : 0 < ((m : ℝ) + 1) ^ p := Real.rpow_pos_of_pos hm1 p
  have hpos2 : 0 < ((m : ℝ) + 2) ^ p := Real.rpow_pos_of_pos (by positivity) p
  rw [div_le_div_iff₀ hpos1 hpos2]
  nlinarith [mul_le_mul_of_nonneg_left hrpow_le hC]

/-- **Main Theorem for the Projected Variant**:
for any nonempty closed convex set `X : Set E₁` and arbitrary initialization `(x 0, y 0)`,
under Assumptions `\ref{f-contrac}`, `\ref{g-nonexp-proj}`, and
`\ref{Lipschitz}`–`\ref{assu:stepsize}` with `2 * L ^ 2 * β ≤ (1 - μ) * α` and
`max ((2 * a / ((1 - μ) * α)) ^ (1 / (1 - a))) ((2 * b / β) ^ (1 / (1 - b))) ≤ K₁`:
* `∃ C₁' C₂' > 0`, for all `k : ℕ`, `𝔼[‖x_k - xHat(y_k)‖^2] ≤ C₁' / (k + 1)^a` and
  `𝔼[‖g(xHat(y_k), y_k) - y_k‖^2] ≤ C₂' / (k + 1)^(1 - b)`;
* Under `[ProperSpace E₂]`, `‖x_k - xHat(y_k)‖ → 0` and `y_k` converges almost surely to a fixed
  point in `Yhat = {y | g (xHat(y), y) = y}` (and `dist(y_k, Yhat) → 0` almost surely). -/
theorem theorem_main_projected {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    (hh : ∀ y₁ y₂, ‖g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₁) y₁ -
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖)
    (hY_ne : ∃ yStar : E₂,
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ yStar) yStar = yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    {α β a b K₁ : ℝ} (hstep : IsMainStepSize α β a b K₁)
    (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize α K₁ a k • (f (x k ω) (y k ω) - x k ω + M k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ b k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2))
    (hK₁_ge : max ((2 * a / ((1 - μ) * α)) ^ (1 / (1 - a)))
      ((2 * b / β) ^ (1 / (1 - b))) ≤ K₁) :
    let xHat := projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ
    (∃ C₁' C₂' : ℝ, 0 < C₁' ∧ 0 < C₂' ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ a ∧
      ∫ ω, ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂' / ((k : ℝ) + 1) ^ (1 - b)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂,
      g (xHat yStar) yStar = yStar ∧ Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto
      (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xHat y) y = y}) atTop (𝓝 0) := by
  intro xHat
  let P_X : E₁ → E₁ := GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
  have hP_mem : ∀ z, P_X z ∈ X :=
    GameTheory.hilbertProjection_mem X hX_ne hX_closed.isComplete hX_conv
  have hP_idem : ∀ z ∈ X, P_X z = z := fun _ hz ↦
    GameTheory.hilbertProjection_eq_self hX_ne hX_closed.isComplete hX_conv hz
  have hP_inner : ∀ z, ∀ w ∈ X, ⟪z - P_X z, w - P_X z⟫_ℝ ≤ 0 := fun z _ hw ↦
    GameTheory.inner_hilbertProjection_le_zero hX_ne hX_closed.isComplete hX_conv z hw
  have hxHat : ∀ y, P_X (f (xHat y) y) = xHat y :=
    projFixedPointMap_eq X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ
  obtain ⟨y₀, hy₀⟩ := hY_ne
  obtain ⟨hx_adp, hy_adp, hx_L2, hy_L2⟩ := twoTimeScale_stronglyAdapted_and_memLp hP_mem hP_inner
    hL hc₁ hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
  let ℱ' : Filtration ℕ mΩ :=
    ⟨fun k ↦ ℱ (k + 1), fun _ _ h ↦ ℱ.mono (Nat.add_le_add_right h 1), fun k ↦ ℱ.le (k + 1)⟩
  have hx_rec' : ∀ k ω, x (k + 1 + 1) ω = P_X (x (k + 1) ω +
      polyStepSize α (K₁ + 1) a k • (f (x (k + 1) ω) (y (k + 1) ω) - x (k + 1) ω + M (k + 1) ω)) :=
    fun k ω ↦ by
      have hs : polyStepSize α (K₁ + 1) a k = polyStepSize α K₁ a (k + 1) := by
        rw [polyStepSize_apply, polyStepSize_apply]; push_cast; ring_nf
      rw [hs]; exact hx_rec (k + 1) ω
  have hy_rec' : ∀ k ω, y (k + 1 + 1) ω = y (k + 1) ω +
      polyStepSize β (K₁ + 1) b k • (g (x (k + 1) ω) (y (k + 1) ω) - y (k + 1) ω + M' (k + 1) ω) :=
    fun k ω ↦ by
      have hs : polyStepSize β (K₁ + 1) b k = polyStepSize β K₁ b (k + 1) := by
        rw [polyStepSize_apply, polyStepSize_apply]; push_cast; ring_nf
      rw [hs]; exact hy_rec (k + 1) ω
  have hx1_mem : ∀ᵐ ω ∂P, x 1 ω ∈ X := ae_of_all P fun ω ↦ by rw [hx_rec 0 ω]; exact hP_mem _
  obtain ⟨C₁_sh, C₂_sh, hC₁_sh, hC₂_sh, hbd_sh⟩ :=
    twoTimeScale_finite_time_rate (ℱ := ℱ') (P := P) hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL
      hc₁ hxHat hh (isMainStepSize_add_one hstep) hβα (hx_adp 1) (hx_L2 1) (hy_adp 1) (hy_L2 1)
      hx_rec' hy_rec' (isMartingaleDifference_shift_one hM_md)
      (isMartingaleDifference_shift_one hM'_md) (fun k ↦ hM_L2 (k + 1)) (fun k ↦ hM'_L2 (k + 1))
      (fun k ↦ hvar (k + 1)) hy₀
      ((le_of_max_le_left hK₁_ge).trans (by linarith))
      ((le_of_max_le_right hK₁_ge).trans (by linarith)) hx1_mem
  have hae := twoTimeScale_ae_tendsto_arbitrary_init hP_mem hP_idem hP_inner hμ0 hμ1 hμ hL hc₁
    hxHat hh hstep hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2
    hvar ⟨y₀, hy₀⟩
  set E₀₁ : ℝ := ∫ ω, ‖x 0 ω - xHat (y 0 ω)‖ ^ 2 ∂P
  set E₀₂ : ℝ := ∫ ω, ‖g (xHat (y 0 ω)) (y 0 ω) - y 0 ω‖ ^ 2 ∂P
  set C₁' : ℝ := max (2 * C₁_sh) (E₀₁ + 1)
  set C₂' : ℝ := max (2 * C₂_sh) (E₀₂ + 1)
  have hC₁'_pos : 0 < C₁' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hC₂'_pos : 0 < C₂' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨⟨C₁', C₂', hC₁'_pos, hC₂'_pos, fun k ↦ ?_⟩, hae.1, hae.2.1, hae.2.2⟩
  cases k with
  | zero =>
    have hr1 : ((0 : ℕ) : ℝ) + 1 = 1 := by norm_num
    rw [hr1, Real.one_rpow, Real.one_rpow, div_one, div_one]
    exact ⟨(by linarith : E₀₁ ≤ E₀₁ + 1).trans (le_max_right _ _),
      (by linarith : E₀₂ ≤ E₀₂ + 1).trans (le_max_right _ _)⟩
  | succ m =>
    have ha0 : 0 ≤ a := by linarith [hstep.half_lt_a]
    have ha1 : a ≤ 1 := by linarith [hstep.a_lt_b, hstep.b_lt_one]
    have hb0 : 0 ≤ 1 - b := by linarith [hstep.b_lt_one]
    have hb1 : 1 - b ≤ 1 := by linarith [hstep.half_lt_a, hstep.a_lt_b]
    refine ⟨(hbd_sh m).1.trans ((div_nat_add_one_rpow_le_two_div_add_two_rpow ha0 ha1 C₁_sh
        hC₁_sh.le m).trans ?_),
      (hbd_sh m).2.trans ((div_nat_add_one_rpow_le_two_div_add_two_rpow hb0 hb1 C₂_sh
        hC₂_sh.le m).trans ?_)⟩
    · exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)
    · exact div_le_div_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (by positivity) _)

end ProjectedMain

/-! ### 3. Optimal-Rate Projected Corollaries -/

section ProjectedOptimal

/-- Optimal-rate projected specialization with `a = 1 / 2 + (2 / 3) * ε` and `b = 3 / 4 + ε`
(`0 < ε < 1 / 4`). -/
theorem theorem_main_projected_optimal {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    (hh : ∀ y₁ y₂, ‖g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₁) y₁ -
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖)
    (hY_ne : ∃ yStar : E₂,
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ yStar) yStar = yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    {ε α β K₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβ2α3 : β ^ 2 ≤ α ^ 3) (hK₁ : 1 ≤ K₁) (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
    (hK₁_ge : max ((2 * (1 / 2 + (2 / 3) * ε) / ((1 - μ) * α)) ^
        (1 / (1 - (1 / 2 + (2 / 3) * ε))))
      ((2 * (3 / 4 + ε) / β) ^ (1 / (1 - (3 / 4 + ε)))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize α K₁ (1 / 2 + (2 / 3) * ε) k •
        (f (x k ω) (y k ω) - x k ω + M k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ (3 / 4 + ε) k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :
    let xHat := projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ
    (∃ C₁' C₂' : ℝ, 0 < C₁' ∧ 0 < C₂' ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
      ∫ ω, ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂' / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂, g (xHat yStar) yStar = yStar ∧
      Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xHat y) y = y}) atTop (𝓝 0) := by
  obtain ⟨⟨C₁', C₂', hC₁', hC₂', hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    theorem_main_projected hX_ne hX_closed hX_conv hμ0 hμ1 hμ hL hc₁ hh hY_ne
      (isMainStepSize_optimal hε0 hε1 hα0 hα1 hβ0 hβ1 hβ2α3 hK₁)
      hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hK₁_ge
  refine ⟨⟨C₁', C₂', hC₁', hC₂', fun k ↦ ⟨rate_half_le_of_le hC₁'.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_⟩⟩, hfast_ae, hy_ae, hdist_ae⟩
  simpa only [show 1 - (3 / 4 + ε) = 1 / 4 - ε by ring] using (hbd k).2

/-- Optimal-rate projected specialization with `a = 1 / 2 + (66 / 100) * ε` and `b = 3 / 4 + ε`
(`0 < ε < 1 / 4`), matching the step-size exponents stated in the paper's application
corollaries. -/
theorem theorem_main_projected_optimal_66 {Ω E₁ E₂ : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂] [ProperSpace E₂]
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ mΩ}
    {X : Set E₁} (hX_ne : X.Nonempty) (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    {f : E₁ → E₂ → E₁} {g : E₁ → E₂ → E₂} {μ L c₁ c₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ < 1) (hμ : ∀ x₁ x₂ y, ‖f x₁ y - f x₂ y‖ ≤ μ * ‖x₁ - x₂‖)
    (hL : ∀ x₁ x₂ y₁ y₂, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      L * (‖x₁ - x₂‖ + ‖y₁ - y₂‖))
    (hc₁ : ∀ x y, ‖f x y‖ + ‖g x y‖ ≤ c₁ * (1 + ‖x‖ + ‖y‖))
    (hh : ∀ y₁ y₂, ‖g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₁) y₁ -
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ y₂) y₂‖ ≤ ‖y₁ - y₂‖)
    (hY_ne : ∃ yStar : E₂,
      g (projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ yStar) yStar = yStar)
    {x : ℕ → Ω → E₁} {y : ℕ → Ω → E₂} {M : ℕ → Ω → E₁} {M' : ℕ → Ω → E₂}
    {ε α β K₁ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 2) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2)
    (hβ2α3 : β ^ 2 ≤ α ^ 3) (hK₁ : 1 ≤ K₁) (hβα : 2 * L ^ 2 * β ≤ (1 - μ) * α)
    (hK₁_ge : max ((2 * (1 / 2 + (66 / 100) * ε) / ((1 - μ) * α)) ^
        (1 / (1 - (1 / 2 + (66 / 100) * ε))))
      ((2 * (3 / 4 + ε) / β) ^ (1 / (1 - (3 / 4 + ε)))) ≤ K₁)
    (hx_meas0 : StronglyMeasurable[ℱ 0] (x 0)) (hx_L2_0 : MemLp (x 0) 2 P)
    (hy_meas0 : StronglyMeasurable[ℱ 0] (y 0)) (hy_L2_0 : MemLp (y 0) 2 P)
    (hx_rec : ∀ k ω, x (k + 1) ω = GameTheory.hilbertProjection X hX_ne hX_closed.isComplete
      hX_conv (x k ω + polyStepSize α K₁ (1 / 2 + (66 / 100) * ε) k •
        (f (x k ω) (y k ω) - x k ω + M k ω)))
    (hy_rec : ∀ k ω, y (k + 1) ω = y k ω +
      polyStepSize β K₁ (3 / 4 + ε) k • (g (x k ω) (y k ω) - y k ω + M' k ω))
    (hM_md : IsMartingaleDifference M ℱ P) (hM'_md : IsMartingaleDifference M' ℱ P)
    (hM_L2 : ∀ k, MemLp (M k) 2 P) (hM'_L2 : ∀ k, MemLp (M' k) 2 P)
    (hvar : ∀ k, P[fun ω ↦ ‖M k ω‖ ^ 2 + ‖M' k ω‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦ c₂ * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2)) :
    let xHat := projFixedPointMap X hX_ne hX_closed hX_conv f hμ0 hμ1 hμ
    (∃ C₁' C₂' : ℝ, 0 < C₁' ∧ 0 < C₂' ∧ ∀ k : ℕ,
      ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
      ∫ ω, ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤ C₂' / ((k : ℝ) + 1) ^ (1 / 4 - ε)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0)) ∧
    (∀ᵐ ω ∂P, ∃ yStar : E₂, g (xHat yStar) yStar = yStar ∧
      Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar)) ∧
    ∀ᵐ ω ∂P, Tendsto (fun k ↦ Metric.infDist (y k ω) {y : E₂ | g (xHat y) y = y}) atTop (𝓝 0) := by
  obtain ⟨⟨C₁', C₂', hC₁', hC₂', hbd⟩, hfast_ae, hy_ae, hdist_ae⟩ :=
    theorem_main_projected hX_ne hX_closed hX_conv hμ0 hμ1 hμ hL hc₁ hh hY_ne
      (isMainStepSize_optimal_66 hε0 hε1 hα0 hα1 hβ0 hβ1 hβ2α3 hK₁)
      hβα hx_meas0 hx_L2_0 hy_meas0 hy_L2_0 hx_rec hy_rec hM_md hM'_md hM_L2 hM'_L2 hvar hK₁_ge
  refine ⟨⟨C₁', C₂', hC₁', hC₂', fun k ↦ ⟨rate_half_le_of_le hC₁'.le (by linarith)
    (fun j ↦ (hbd j).1) k, ?_⟩⟩, hfast_ae, hy_ae, hdist_ae⟩
  simpa only [show 1 - (3 / 4 + ε) = 1 / 4 - ε by ring] using (hbd k).2

end ProjectedOptimal

/-! ### 4. Nontrivial Non-Vacuity Witness -/

section Witness

private noncomputable def projFairCoinFiltration :
    Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq | 0 => ⊥ | _ + 1 => ⊤
  mono' i j hij := by cases i with | zero => exact bot_le | succ _ => cases j <;> [omega; rfl]
  le' _ _ _ := trivial

private noncomputable def projFairCoinMeasure : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private lemma isProbabilityMeasure_projFairCoinMeasure :
    IsProbabilityMeasure projFairCoinMeasure where
  measure_univ := by simp [projFairCoinMeasure, ENNReal.inv_two_add_inv_two]

private lemma integral_projFairCoinMeasure (φ : Bool → ℝ) :
    ∫ b, φ b ∂projFairCoinMeasure = (1 / 2 : ℝ) * φ true + (1 / 2 : ℝ) * φ false := by
  rw [projFairCoinMeasure, integral_add_measure
      (Integrable.smul_measure Integrable.of_finite (by simp))
      (Integrable.smul_measure Integrable.of_finite (by simp)),
    integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]

private def projRademacherNoise : ℕ → Bool → ℝ
  | 0, false => -1
  | 0, true => 1
  | _ + 1, _ => 0

private noncomputable def projWitnessSeq (X : Set ℝ) (hX_ne : X.Nonempty)
    (hX_closed : IsClosed X) (hX_conv : Convex ℝ X)
    (α β K₁ a b : ℝ) : ℕ → Bool → ℝ × ℝ
  | 0, _ => (2, 1)
  | k + 1, ω =>
    let xy := projWitnessSeq X hX_ne hX_closed hX_conv α β K₁ a b k ω
    let αk := polyStepSize α K₁ a k
    let βk := polyStepSize β K₁ b k
    (GameTheory.hilbertProjection X hX_ne hX_closed.isComplete hX_conv
        (xy.1 + αk * (((1 / 2 : ℝ) * xy.1 + (1 / 4 : ℝ) * xy.2) - xy.1 +
          projRademacherNoise k ω)),
     xy.2 + βk * (((1 / 2 : ℝ) * xy.1 + (3 / 4 : ℝ) * xy.2) - xy.2 + projRademacherNoise k ω))

/-- Non-vacuity witness for `theorem_main_projected` and `theorem_main_projected_optimal` on
`X = [-1/2, 1/2] ⊆ ℝ` with arbitrary initialization `x 0 = 2 ∉ X`, `y 0 = 1`, fair-coin
Rademacher noise, `f(x, y) = x / 2 + y / 4`, and `g(x, y) = x / 2 + 3 * y / 4`. -/
theorem exists_nontrivial_projected_convergent :
    ∃ (P : Measure Bool) (ℱ : Filtration ℕ (inferInstance : MeasurableSpace Bool))
      (X : Set ℝ) (xHat : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (M M' : ℕ → Bool → ℝ)
      (x y : ℕ → Bool → ℝ) (C₁' C₂' : ℝ),
      IsProbabilityMeasure P ∧ IsClosed X ∧ Convex ℝ X ∧ Bornology.IsBounded X ∧
      IsMartingaleDifference M ℱ P ∧ IsMartingaleDifference M' ℱ P ∧
      M ≠ 0 ∧ M' ≠ 0 ∧ x 0 true ∉ X ∧ y 0 true = 1 ∧
      0 < C₁' ∧ 0 < C₂' ∧
      (∀ k : ℕ, ∫ ω, ‖x k ω - xHat (y k ω)‖ ^ 2 ∂P ≤ C₁' / ((k : ℝ) + 1) ^ (1 / 2 : ℝ) ∧
        ∫ ω, ‖g (xHat (y k ω)) (y k ω) - y k ω‖ ^ 2 ∂P ≤
          C₂' / ((k : ℝ) + 1) ^ (1 / 8 : ℝ)) ∧
      (∀ᵐ ω ∂P, Tendsto (fun k ↦ ‖x k ω - xHat (y k ω)‖) atTop (𝓝 0)) ∧
      ∀ᵐ ω ∂P, ∃ yStar : ℝ, Tendsto (fun k ↦ y k ω) atTop (𝓝 yStar) := by
  let : IsProbabilityMeasure projFairCoinMeasure := isProbabilityMeasure_projFairCoinMeasure
  let X : Set ℝ := Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
  have hX_ne : X.Nonempty := ⟨0, by simp [X]⟩
  have hX_closed : IsClosed X := isClosed_Icc
  have hX_conv : Convex ℝ X := convex_Icc _ _
  have hX_bdd : Bornology.IsBounded X := Metric.isBounded_Icc _ _
  have hM_md :
      IsMartingaleDifference projRademacherNoise projFairCoinFiltration projFairCoinMeasure := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun _ ↦ (@Measurable.of_discrete Bool ℝ ⊤ _ _ _).stronglyMeasurable,
      fun _ ↦ Integrable.of_finite, fun n ↦ ?_⟩
    cases n with
    | zero =>
      change projFairCoinMeasure[projRademacherNoise 0 | ⊥] =ᵐ[projFairCoinMeasure] 0
      rw [condExp_bot]
      exact ae_of_all _ fun _ ↦ by
        rw [integral_projFairCoinMeasure]; simp only [projRademacherNoise, Pi.zero_apply]; norm_num
    | succ k => rw [show projRademacherNoise (k + 1) = 0 by ext; rfl, condExp_zero]
  let f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (1 / 4 : ℝ) * y
  let g : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x + (3 / 4 : ℝ) * y
  have hμ : ∀ x₁ x₂ y : ℝ, ‖f x₁ y - f x₂ y‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ := fun x₁ x₂ y ↦ by
    have hsub : f x₁ y - f x₂ y = (1 / 2 : ℝ) * (x₁ - x₂) := by dsimp [f]; ring
    rw [hsub, norm_mul, Real.norm_of_nonneg (by norm_num)]
  have hL : ∀ x₁ x₂ y₁ y₂ : ℝ, ‖f x₁ y₁ - f x₂ y₂‖ + ‖g x₁ y₁ - g x₂ y₂‖ ≤
      (1 : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := fun x₁ x₂ y₁ y₂ ↦ by
    have h1 : ‖f x₁ y₁ - f x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (1 / 4 : ℝ) * ‖y₁ - y₂‖ := by
      have hs : f x₁ y₁ - f x₂ y₂ = (1 / 2 : ℝ) * (x₁ - x₂) + (1 / 4 : ℝ) * (y₁ - y₂) := by
        dsimp [f]; ring
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul,
        show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num,
        show ‖(1 / 4 : ℝ)‖ = 1 / 4 by norm_num]
    have h2 : ‖g x₁ y₁ - g x₂ y₂‖ ≤ (1 / 2 : ℝ) * ‖x₁ - x₂‖ + (3 / 4 : ℝ) * ‖y₁ - y₂‖ := by
      have hs : g x₁ y₁ - g x₂ y₂ = (1 / 2 : ℝ) * (x₁ - x₂) + (3 / 4 : ℝ) * (y₁ - y₂) := by
        dsimp [g]; ring
      rw [hs]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul,
        show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num,
        show ‖(3 / 4 : ℝ)‖ = 3 / 4 by norm_num]
    linarith
  have hc₁ : ∀ x y : ℝ, ‖f x y‖ + ‖g x y‖ ≤ (1 : ℝ) * (1 + ‖x‖ + ‖y‖) := fun x y ↦ by
    have hf0 : f 0 0 = 0 := by norm_num [f]
    have hg0 : g 0 0 = 0 := by norm_num [g]
    have hl := hL x 0 y 0
    rw [hf0, hg0, sub_zero, sub_zero, sub_zero, sub_zero] at hl
    linarith [norm_nonneg x, norm_nonneg y]
  let xHat := projFixedPointMap X hX_ne hX_closed hX_conv f (by norm_num) (by norm_num) hμ
  have hh : ∀ y₁ y₂ : ℝ, ‖g (xHat y₁) y₁ - g (xHat y₂) y₂‖ ≤ ‖y₁ - y₂‖ := fun y₁ y₂ ↦ by
    have hxHat_lip : ‖xHat y₁ - xHat y₂‖ ≤ ((1 / 4 : ℝ) / (1 - 1 / 2)) * ‖y₁ - y₂‖ :=
      norm_projFixedPointMap_sub_le X hX_ne hX_closed hX_conv f (by norm_num) (by norm_num) hμ
        (fun x z₁ z₂ ↦ by
          have hs : f x z₁ - f x z₂ = (1 / 4 : ℝ) * (z₁ - z₂) := by dsimp [f]; ring
          rw [hs, norm_mul, show ‖(1 / 4 : ℝ)‖ = 1 / 4 by norm_num]) y₁ y₂
    have hs : g (xHat y₁) y₁ - g (xHat y₂) y₂ =
        (1 / 2 : ℝ) * (xHat y₁ - xHat y₂) + (3 / 4 : ℝ) * (y₁ - y₂) := by
      dsimp [g]; ring
    rw [hs]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul,
      show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num,
      show ‖(3 / 4 : ℝ)‖ = 3 / 4 by norm_num]
    linarith [show (1 / 4 : ℝ) / (1 - 1 / 2) = 1 / 2 by norm_num]
  have hxHat0 : xHat 0 = 0 := by
    refine (projFixedPointMap_unique X hX_ne hX_closed hX_conv f (by norm_num) (by norm_num) hμ
      (x := 0) (y := 0) ?_).symm
    have h0 : f 0 0 = 0 := by norm_num [f]
    rw [h0]
    exact GameTheory.hilbertProjection_eq_self hX_ne hX_closed.isComplete hX_conv
      (by simp [X])
  have hY_ne : ∃ yStar : ℝ, g (xHat yStar) yStar = yStar := ⟨0, by rw [hxHat0]; norm_num [g]⟩
  let K₁ : ℝ := (14 : ℝ) ^ 8
  let seq := projWitnessSeq X hX_ne hX_closed hX_conv (1 / 2) (1 / 8) K₁ (7 / 12) (7 / 8)
  let x : ℕ → Bool → ℝ := fun k ω ↦ (seq k ω).1
  let y : ℕ → Bool → ℝ := fun k ω ↦ (seq k ω).2
  have hM_var : ∀ k : ℕ, projFairCoinMeasure[fun ω ↦
      ‖projRademacherNoise k ω‖ ^ 2 + ‖projRademacherNoise k ω‖ ^ 2 |
      projFairCoinFiltration k] ≤ᵐ[projFairCoinMeasure]
      fun ω ↦ (2 : ℝ) * (1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2) := fun k ↦ by
    have hpt : (fun ω ↦ ‖projRademacherNoise k ω‖ ^ 2 + ‖projRademacherNoise k ω‖ ^ 2) ≤
        fun _ ↦ (2 : ℝ) := fun ω ↦ by
      cases k with
      | zero => cases ω <;> norm_num [projRademacherNoise]
      | succ _ => norm_num [projRademacherNoise]
    filter_upwards [condExp_mono Integrable.of_finite Integrable.of_finite (ae_of_all _ hpt)]
      with ω hω
    rw [condExp_const (projFairCoinFiltration.le k) (2 : ℝ)] at hω
    have h1 : 1 ≤ 1 + ‖x k ω‖ ^ 2 + ‖y k ω‖ ^ 2 := by
      linarith [sq_nonneg ‖x k ω‖, sq_nonneg ‖y k ω‖]
    linarith
  have hK₁_ge : max ((2 * (1 / 2 + (2 / 3) * (1 / 8 : ℝ)) / ((1 - 1 / 2) * (1 / 2))) ^
        (1 / (1 - (1 / 2 + (2 / 3) * (1 / 8 : ℝ)))))
      ((2 * (3 / 4 + (1 / 8 : ℝ)) / (1 / 8)) ^ (1 / (1 - (3 / 4 + (1 / 8 : ℝ))))) ≤ K₁ := by
    refine max_le ?_ ?_
    · have hexp1 : (1 : ℝ) / (1 - (1 / 2 + (2 / 3) * (1 / 8 : ℝ))) = (12 / 5 : ℝ) := by norm_num
      have hbase1 : 2 * (1 / 2 + (2 / 3) * (1 / 8 : ℝ)) / ((1 - 1 / 2) * (1 / 2)) = 14 / 3 := by
        norm_num
      rw [hbase1, hexp1]
      have hle : (14 / 3 : ℝ) ^ (12 / 5 : ℝ) ≤ (14 / 3 : ℝ) ^ (3 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      have hpow : (14 / 3 : ℝ) ^ (3 : ℝ) = (14 / 3 : ℝ) ^ (3 : ℕ) := by
        simpa only [Nat.cast_ofNat] using Real.rpow_natCast (14 / 3 : ℝ) 3
      dsimp only [K₁]
      linarith [show (14 / 3 : ℝ) ^ (3 : ℕ) ≤ (14 : ℝ) ^ 8 by norm_num]
    · have hexp2 : (1 : ℝ) / (1 - (3 / 4 + (1 / 8 : ℝ))) = ((8 : ℕ) : ℝ) := by norm_num
      have hbase2 : 2 * (3 / 4 + (1 / 8 : ℝ)) / (1 / 8) = 14 := by norm_num
      rw [hbase2, hexp2, Real.rpow_natCast]
  have ha_eq : (1 / 2 : ℝ) + (2 / 3) * (1 / 8) = 7 / 12 := by norm_num
  have hb_eq : (3 / 4 : ℝ) + (1 / 8 : ℝ) = 7 / 8 := by norm_num
  have h14_eq : (1 / 4 : ℝ) - (1 / 8 : ℝ) = 1 / 8 := by norm_num
  obtain ⟨⟨C₁', C₂', hC₁', hC₂', hbd⟩, hfast_ae, hy_ae, _⟩ :=
    theorem_main_projected_optimal (Ω := Bool) (E₁ := ℝ) (E₂ := ℝ) (P := projFairCoinMeasure)
      (ℱ := projFairCoinFiltration) hX_ne hX_closed hX_conv (hμ0 := by norm_num)
      (hμ1 := by norm_num)
      hμ hL hc₁ hh hY_ne (x := x) (y := y) (M := projRademacherNoise) (M' := projRademacherNoise)
      (ε := 1 / 8) (α := 1 / 2) (β := 1 / 8) (K₁ := K₁)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by dsimp [K₁]; norm_num) (by norm_num) hK₁_ge
      (stronglyMeasurable_const : StronglyMeasurable[projFairCoinFiltration 0] (x 0))
      (memLp_const 2)
      (stronglyMeasurable_const : StronglyMeasurable[projFairCoinFiltration 0] (y 0))
      (memLp_const 1)
      (fun k ω ↦ by simp only [x, y, seq, projWitnessSeq, ha_eq]; rfl)
      (fun k ω ↦ by simp only [x, y, seq, projWitnessSeq, hb_eq]; rfl)
      hM_md hM_md (fun _ ↦ MemLp.of_discrete) (fun _ ↦ MemLp.of_discrete) hM_var
  rw [h14_eq] at hbd
  refine ⟨projFairCoinMeasure, projFairCoinFiltration, X, xHat, g, projRademacherNoise,
    projRademacherNoise, x, y, C₁', C₂', isProbabilityMeasure_projFairCoinMeasure, hX_closed,
    hX_conv, hX_bdd, hM_md, hM_md,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [projRademacherNoise] at h,
    fun h0 ↦ by have h := congr_fun (congr_fun h0 0) true; simp [projRademacherNoise] at h,
    fun hx0 ↦ by simp [x, seq, projWitnessSeq, X] at hx0; norm_num at hx0,
    rfl, hC₁', hC₂', hbd, hfast_ae, ?_⟩
  filter_upwards [hy_ae] with ω ⟨yStar, _, hlim⟩
  exact ⟨yStar, hlim⟩

end Witness

end Papers.arxiv_2501_10806
