module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriel Barretto, Zachary Lubberts,
   "Limiting distributions of ratios of Binomial random variables", arXiv:2506.13071,
   https://arxiv.org/abs/2506.13071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2506_13071.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_13071.MatrixConcentration

/-!
# Directional Taylor Expansion and Hessian Remainder Bounds for Binomial Ratios

Second-order directional Taylor expansion with Lagrange remainder along line segments in the
positive orthant, Euclidean operator-norm bound for the Hessian matrix via Gershgorin's disk
theorem, and deterministic quadratic remainder bounds on high-probability concentration boxes for
`binomialRatioFun`, following Barretto and Lubberts (*Limiting distributions of ratios of Binomial
random variables*, `arXiv:2506.13071`).

## Main declarations

- `Papers.arxiv_2506_13071.contDiffOn_binomialRatioFun_segment`: `C²` regularity of
  `binomialRatioFun s r` along line segments connecting points in `(0, ∞) × [0, ∞)`.
- `Papers.arxiv_2506_13071.exists_taylor_approx_binomialRatioFun`: second-order Taylor
  expansion with Lagrange remainder at an intermediate point `(ξ, η)`.
- `Papers.arxiv_2506_13071.exists_taylor_approx_binomialRatioFun_mean`: specialization of the
  second-order Lagrange remainder representation around `(n * p, m * p)`.
- `Papers.arxiv_2506_13071.opNorm_binomialRatioHessian_le`: Euclidean operator-norm bound for
  `binomialRatioHessian s r x y`.
- `Papers.arxiv_2506_13071.abs_binomialRatioRemainder_le_hessian`: Rayleigh-quotient bound on
  `|binomialRatioRemainder s r n m p x y|` in terms of the Hessian operator norm.
- `Papers.arxiv_2506_13071.abs_binomialRatioRemainder_le`: deterministic
  `O(n ^ (s - 2) * log (n + m) / (n + m) ^ (r - 1))` remainder bound on the concentration box.

## Source correspondence

- `main.tex`:
  - Section 2: `contDiffOn_binomialRatioFun_segment`,
    `exists_taylor_approx_binomialRatioFun`, `exists_taylor_approx_binomialRatioFun_mean`.
  - Section 2: `opNorm_binomialRatioHessian_le`,
    `abs_binomialRatioRemainder_le_hessian`.
  - Section 2: `abs_binomialRatioRemainder_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix
open scoped Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2506_13071

/-! ### Directional Smoothness and Second-Order Taylor Expansion -/

private lemma pos_of_segment_nbhd {a₀ a₁ m M δ t : ℝ} (hm : 0 < m)
    (ha₀ : m ≤ a₀) (ha₁ : m ≤ a₀ + a₁) (hM : |a₁| ≤ M) (hδ : δ = m / (2 * M))
    (hM_pos : 0 < M) (ht0 : -δ < t) (ht1 : t < 1 + δ) :
    0 < a₀ + t * a₁ := by
  let s : ℝ := max 0 (min 1 t)
  have hs0 : 0 ≤ s := le_max_left 0 _
  have hs1 : s ≤ 1 := max_le zero_le_one (min_le_left 1 t)
  have hts : |t - s| ≤ δ := by
    rw [abs_sub_le_iff]
    constructor
    · by_cases ht_le : t ≤ 1
      · have hle : t ≤ s := le_max_of_le_right (le_min ht_le le_rfl)
        linarith [div_pos hm (mul_pos zero_lt_two hM_pos)]
      · have hs_eq : s = 1 := by
          have hmin : min 1 t = 1 := min_eq_left (le_of_not_ge ht_le)
          simp [s, hmin]
        linarith
    · by_cases ht_ge : 0 ≤ t
      · have hle : s ≤ t := max_le ht_ge (min_le_right 1 t)
        linarith [div_pos hm (mul_pos zero_lt_two hM_pos)]
      · have hs_eq : s = 0 := by
          have hmin : min 1 t ≤ 0 := (min_le_right 1 t).trans (le_of_not_ge ht_ge)
          exact max_eq_left hmin
        linarith
  have hseg : m ≤ a₀ + s * a₁ := by
    have h1 : (1 - s) * m ≤ (1 - s) * a₀ := mul_le_mul_of_nonneg_left ha₀ (sub_nonneg.mpr hs1)
    have h2 : s * m ≤ s * (a₀ + a₁) := mul_le_mul_of_nonneg_left ha₁ hs0
    linarith
  have hdiff : |(a₀ + t * a₁) - (a₀ + s * a₁)| ≤ m / 2 := by
    have heq : (a₀ + t * a₁) - (a₀ + s * a₁) = (t - s) * a₁ := by ring
    have hδ_nn : 0 ≤ δ := hδ ▸ div_nonneg hm.le (mul_pos zero_lt_two hM_pos).le
    rw [heq, abs_mul]
    calc |t - s| * |a₁|
        ≤ δ * M := mul_le_mul hts hM (abs_nonneg a₁) hδ_nn
      _ = m / 2 := by rw [hδ]; field_simp [hM_pos.ne']
  have hlow : (a₀ + s * a₁) - (a₀ + t * a₁) ≤ m / 2 := (abs_sub_le_iff.mp hdiff).2
  linarith

private lemma exists_pos_segment_nbhd {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hx : 0 < x) (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) :
    ∃ δ > 0, ∀ t ∈ Set.Ioo (-δ) (1 + δ),
      0 < x₀ + t * (x - x₀) ∧ 0 < (x₀ + y₀) + t * ((x - x₀) + (y - y₀)) := by
  let dx : ℝ := x - x₀
  let dy : ℝ := y - y₀
  let m : ℝ := min (min x₀ x) (min (x₀ + y₀) (x + y))
  have hm : 0 < m := lt_min (lt_min hx₀ hx) (lt_min (by linarith) (by linarith))
  let M : ℝ := |dx| + |dx + dy| + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := m / (2 * M)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  have hx₀_ge : m ≤ x₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hx_ge : m ≤ x₀ + dx := by
    have hle : m ≤ x := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hxy₀_ge : m ≤ x₀ + y₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hxy_ge : m ≤ (x₀ + y₀) + (dx + dy) := by
    have hle : m ≤ x + y := (min_le_right _ _).trans (min_le_right _ _)
    linarith
  have hdx_le : |dx| ≤ M := by linarith [abs_nonneg (dx + dy)]
  have hdxy_le : |dx + dy| ≤ M := by linarith [abs_nonneg dx]
  exact ⟨pos_of_segment_nbhd hm hx₀_ge hx_ge hdx_le rfl hM ht.1 ht.2,
    pos_of_segment_nbhd hm hxy₀_ge hxy_ge hdxy_le rfl hM ht.1 ht.2⟩

private lemma contDiffOn_binomialRatioFun_Ioo (s r : ℝ) {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hx : 0 < x) (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) :
    ∃ δ > 0,
      (∀ t ∈ Set.Ioo (-δ) (1 + δ),
        0 < x₀ + t * (x - x₀) ∧ 0 < (x₀ + y₀) + t * ((x - x₀) + (y - y₀))) ∧
      ContDiffOn ℝ 2
        (fun t ↦ binomialRatioFun s r (x₀ + t * (x - x₀)) (y₀ + t * (y - y₀)))
        (Set.Ioo (-δ) (1 + δ)) := by
  obtain ⟨δ, hδ, hpos⟩ := exists_pos_segment_nbhd hx₀ hx hy₀ hy
  refine ⟨δ, hδ, hpos, ?_⟩
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hu : ContDiffOn ℝ 2 (fun t : ℝ ↦ x₀ + t * (x - x₀)) U :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
  have hw : ContDiffOn ℝ 2 (fun t : ℝ ↦ (x₀ + y₀) + t * ((x - x₀) + (y - y₀))) U :=
    (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn
  have hprod : ContDiffOn ℝ 2
      (fun t : ℝ ↦
        (x₀ + t * (x - x₀)) ^ s * ((x₀ + y₀) + t * ((x - x₀) + (y - y₀))) ^ (-r)) U :=
    (hu.rpow_const_of_ne fun t ht ↦ (hpos t ht).1.ne').mul
      (hw.rpow_const_of_ne fun t ht ↦ (hpos t ht).2.ne')
  refine hprod.congr fun t ht ↦ ?_
  have hsum_pos : 0 < (x₀ + t * (x - x₀)) + (y₀ + t * (y - y₀)) := by
    have heq : (x₀ + t * (x - x₀)) + (y₀ + t * (y - y₀)) =
        (x₀ + y₀) + t * ((x - x₀) + (y - y₀)) := by
      ring
    rw [heq]
    exact (hpos t ht).2
  rw [binomialRatioFun_eq_rpow_mul_rpow hsum_pos]
  ring_nf

/-- Along any line segment connecting `(x₀, y₀)` and `(x, y)` with `0 < x₀`, `0 < x`, `0 ≤ y₀`,
and `0 ≤ y`, the map `t ↦ binomialRatioFun s r (x₀ + t * (x - x₀)) (y₀ + t * (y - y₀))` is `C²`
on `Set.uIcc 0 1`. -/
theorem contDiffOn_binomialRatioFun_segment (s r : ℝ) {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hx : 0 < x) (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) :
    ContDiffOn ℝ 2
      (fun t ↦ binomialRatioFun s r (x₀ + t * (x - x₀)) (y₀ + t * (y - y₀)))
      (Set.uIcc 0 1) := by
  obtain ⟨δ, hδ, _, hcont⟩ := contDiffOn_binomialRatioFun_Ioo s r hx₀ hx hy₀ hy
  refine hcont.mono fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  exact ⟨by linarith [ht.1], by linarith [ht.2]⟩

private lemma hasDerivAt_affine_rpow_mul (a₀ a₁ b₀ b₁ α β t : ℝ)
    (ha : a₀ + t * a₁ ≠ 0) (hb : b₀ + t * b₁ ≠ 0) :
    HasDerivAt (fun τ ↦ (a₀ + τ * a₁) ^ α * (b₀ + τ * b₁) ^ β)
      ((α * a₁) * ((a₀ + t * a₁) ^ (α - 1) * (b₀ + t * b₁) ^ β) +
        (β * b₁) * ((a₀ + t * a₁) ^ α * (b₀ + t * b₁) ^ (β - 1))) t := by
  have hu : HasDerivAt (fun τ ↦ a₀ + τ * a₁) a₁ t := by
    simpa using (hasDerivAt_id t |>.mul_const a₁).const_add a₀
  have hw : HasDerivAt (fun τ ↦ b₀ + τ * b₁) b₁ t := by
    simpa using (hasDerivAt_id t |>.mul_const b₁).const_add b₀
  convert (hu.rpow_const (Or.inl ha)).mul (hw.rpow_const (Or.inl hb)) using 1
  ring

/-- Second-order directional Taylor expansion with Lagrange remainder for `binomialRatioFun`:
for `0 < x₀`, `0 < x`, `0 ≤ y₀`, `0 ≤ y`, there exists `θ ∈ Set.Ioo (0 : ℝ) 1` such that
`binomialRatioFun s r x y` equals its first-order Taylor expansion at `(x₀, y₀)` plus the
quadratic Hessian form evaluated at `((1 - θ) * x₀ + θ * x, (1 - θ) * y₀ + θ * y)`. -/
theorem exists_taylor_approx_binomialRatioFun (s r : ℝ) {x₀ y₀ x y : ℝ}
    (hx₀ : 0 < x₀) (hx : 0 < x) (hy₀ : 0 ≤ y₀) (hy : 0 ≤ y) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      binomialRatioFun s r x y =
        binomialRatioFun s r x₀ y₀ +
          inner ℝ (binomialRatioGrad s r x₀ y₀) (WithLp.toLp 2 ![x - x₀, y - y₀]) +
          (1 / 2 : ℝ) * dotProduct ![x - x₀, y - y₀]
            (binomialRatioHessian s r ((1 - θ) * x₀ + θ * x) ((1 - θ) * y₀ + θ * y) *ᵥ
              ![x - x₀, y - y₀]) := by
  obtain ⟨δ, hδ, hpos, _⟩ := contDiffOn_binomialRatioFun_Ioo s r hx₀ hx hy₀ hy
  let dx : ℝ := x - x₀
  let dy : ℝ := y - y₀
  let u : ℝ → ℝ := fun t ↦ x₀ + t * dx
  let w : ℝ → ℝ := fun t ↦ (x₀ + y₀) + t * (dx + dy)
  let g : ℝ → ℝ := fun t ↦ binomialRatioFun s r (u t) (y₀ + t * dy)
  let g₁ : ℝ → ℝ := fun t ↦
    (s * dx) * (u t ^ (s - 1) * w t ^ (-r)) +
      (-r * (dx + dy)) * (u t ^ s * w t ^ (-r - 1))
  let g₂ : ℝ → ℝ := fun t ↦
    (s * dx) *
      (((s - 1) * dx) * (u t ^ (s - 2) * w t ^ (-r)) +
        (-r * (dx + dy)) * (u t ^ (s - 1) * w t ^ (-r - 1))) +
    (-r * (dx + dy)) *
      ((s * dx) * (u t ^ (s - 1) * w t ^ (-r - 1)) +
        ((-r - 1) * (dx + dy)) * (u t ^ s * w t ^ (-r - 2)))
  let U : Set ℝ := Set.Ioo (-δ) (1 + δ)
  have hg_eq : ∀ t ∈ U, g t = u t ^ s * w t ^ (-r) := by
    intro t ht
    have hsum : u t + (y₀ + t * dy) = w t := by dsimp [u, w, dx, dy]; ring
    have hpos_sum : 0 < u t + (y₀ + t * dy) := by rw [hsum]; exact (hpos t ht).2
    change binomialRatioFun s r (u t) (y₀ + t * dy) = u t ^ s * w t ^ (-r)
    rw [binomialRatioFun_eq_rpow_mul_rpow hpos_sum, hsum]
  have hg₁ : ∀ t ∈ U, HasDerivAt g (g₁ t) t := by
    intro t ht
    have hd := hasDerivAt_affine_rpow_mul x₀ dx (x₀ + y₀) (dx + dy) s (-r) t
      (hpos t ht).1.ne' (hpos t ht).2.ne'
    exact hd.congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) hg_eq)
  have hg₂ : ∀ t ∈ U, HasDerivAt g₁ (g₂ t) t := by
    intro t ht
    have hd1 := (hasDerivAt_affine_rpow_mul x₀ dx (x₀ + y₀) (dx + dy) (s - 1) (-r) t
      (hpos t ht).1.ne' (hpos t ht).2.ne').const_mul (s * dx)
    have hd2 := (hasDerivAt_affine_rpow_mul x₀ dx (x₀ + y₀) (dx + dy) s (-r - 1) t
      (hpos t ht).1.ne' (hpos t ht).2.ne').const_mul (-r * (dx + dy))
    refine (hd1.fun_add hd2).congr_deriv ?_
    dsimp [g₂, u, w]
    ring_nf
  have hcont : ContDiffOn ℝ 2 g (Set.uIcc 0 1) :=
    contDiffOn_binomialRatioFun_segment s r hx₀ hx hy₀ hy
  obtain ⟨θ, hθ_uIoo, hlag⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x₀ := 0) (x := 1)
      zero_ne_one hcont
  rw [Set.uIoo_of_le zero_le_one] at hθ_uIoo
  refine ⟨θ, hθ_uIoo, ?_⟩
  have h0U : (0 : ℝ) ∈ U := ⟨by linarith, by linarith⟩
  have hθU : θ ∈ U := ⟨by linarith [hθ_uIoo.1], by linarith [hθ_uIoo.2]⟩
  have hg0 : g 0 = binomialRatioFun s r x₀ y₀ := by
    simp [g, u]
  have hg1 : g 1 = binomialRatioFun s r x y := by
    have hx_eq : u 1 = x := by dsimp [u, dx]; ring
    have hy_eq : y₀ + 1 * dy = y := by dsimp [dy]; ring
    change binomialRatioFun s r (u 1) (y₀ + 1 * dy) = binomialRatioFun s r x y
    rw [hx_eq, hy_eq]
  have hd0 : derivWithin g (Set.uIcc 0 1) 0 = g₁ 0 :=
    (hg₁ 0 h0U).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_uIcc zero_ne_one) 0 Set.left_mem_uIcc)
  have htay_eval : taylorWithinEval g 1 (Set.uIcc 0 1) 0 1 =
      binomialRatioFun s r x₀ y₀ +
        inner ℝ (binomialRatioGrad s r x₀ y₀) (WithLp.toLp 2 ![dx, dy]) := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one, hg0, hd0]
    have hgrad : g₁ 0 = inner ℝ (binomialRatioGrad s r x₀ y₀) (WithLp.toLp 2 ![dx, dy]) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        RCLike.inner_apply, starRingEnd_apply, star_trivial,
        binomialRatioGrad_apply_zero, binomialRatioGrad_apply_one]
      have hu0 : u 0 = x₀ := by simp [u]
      have hw0 : w 0 = x₀ + y₀ := by simp [w]
      have hxy₀ : 0 ≤ x₀ + y₀ := by linarith
      dsimp [g₁]
      rw [hu0, hw0, show (-r - 1 : ℝ) = -(r + 1) by ring, Real.rpow_neg hxy₀ r,
        Real.rpow_neg hxy₀ (r + 1)]
      ring
    rw [← hgrad]
    simp [Nat.factorial]
  have hiter2 : iteratedDeriv (1 + 1) g θ = g₂ θ := by
    change iteratedDeriv 2 g θ = g₂ θ
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv g =ᶠ[𝓝 θ] g₁ :=
      Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hθU) fun t ht ↦ (hg₁ t ht).deriv
    rw [hev.deriv_eq, (hg₂ θ hθU).deriv]
  have hhess : g₂ θ = dotProduct ![dx, dy]
      (binomialRatioHessian s r ((1 - θ) * x₀ + θ * x) ((1 - θ) * y₀ + θ * y) *ᵥ ![dx, dy]) := by
    let ξ : ℝ := (1 - θ) * x₀ + θ * x
    let η : ℝ := (1 - θ) * y₀ + θ * y
    have hξ_eq : u θ = ξ := by dsimp [u, ξ, dx]; ring
    have hξη_eq : w θ = ξ + η := by dsimp [w, ξ, η, dx, dy]; ring
    have hξ_pos : 0 < ξ := by rw [← hξ_eq]; exact (hpos θ hθU).1
    have hξη_pos : 0 < ξ + η := by rw [← hξη_eq]; exact (hpos θ hθU).2
    have hus1 : u θ ^ (s - 1) = ξ ^ (s - 2) * ξ := by
      conv_lhs => rw [hξ_eq, show (s - 1 : ℝ) = (s - 2) + 1 by ring]
      rw [Real.rpow_add hξ_pos, Real.rpow_one]
    have hus : u θ ^ s = ξ ^ (s - 2) * ξ ^ 2 := by
      conv_lhs => rw [hξ_eq, show (s : ℝ) = (s - 2) + 2 by ring]
      rw [Real.rpow_add hξ_pos, Real.rpow_two]
    have hwr : w θ ^ (-r) = ((ξ + η) ^ (r + 2))⁻¹ * (ξ + η) ^ 2 := by
      conv_lhs => rw [hξη_eq, show (-r : ℝ) = -(r + 2) + 2 by ring]
      rw [Real.rpow_add hξη_pos, Real.rpow_neg hξη_pos.le (r + 2), Real.rpow_two]
    have hwr1 : w θ ^ (-r - 1) = ((ξ + η) ^ (r + 2))⁻¹ * (ξ + η) := by
      conv_lhs => rw [hξη_eq, show (-r - 1 : ℝ) = -(r + 2) + 1 by ring]
      rw [Real.rpow_add hξη_pos, Real.rpow_neg hξη_pos.le (r + 2), Real.rpow_one]
    have hwr2 : w θ ^ (-r - 2) = ((ξ + η) ^ (r + 2))⁻¹ := by
      conv_lhs => rw [hξη_eq, show (-r - 2 : ℝ) = -(r + 2) by ring]
      rw [Real.rpow_neg hξη_pos.le (r + 2)]
    rw [dotProduct, Fin.sum_univ_two]
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, binomialRatioHessian_zero_zero, binomialRatioHessian_zero_one,
      binomialRatioHessian_one_zero, binomialRatioHessian_one_one]
    change g₂ θ = _
    dsimp [g₂]
    rw [hus1, hus, hwr, hwr1, hwr2, hξ_eq]
    ring
  rw [hg1, htay_eval, hiter2, hhess] at hlag
  have hfact : (1 - 0 : ℝ) ^ (1 + 1) / ((Nat.factorial (1 + 1) : ℕ) : ℝ) = 1 / 2 := by
    norm_num [Nat.factorial]
  rw [mul_div_assoc, hfact, mul_comm] at hlag
  linarith

/-- Specialization of the second-order Taylor remainder representation around `(n * p, m * p)`:
for `1 ≤ n`, `1 ≤ m`, `0 < p`, `0 < x`, and `0 ≤ y`, there exists `θ ∈ Set.Ioo (0 : ℝ) 1` such
that `binomialRatioRemainder s r n m p x y` equals the quadratic Hessian form at
`((1 - θ) * (n * p) + θ * x, (1 - θ) * (m * p) + θ * y)`. -/
theorem exists_taylor_approx_binomialRatioFun_mean (s r : ℝ) {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) {p x y : ℝ} (hp : 0 < p) (hx : 0 < x) (hy : 0 ≤ y) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      binomialRatioRemainder s r n m p x y =
        (1 / 2 : ℝ) * dotProduct ![x - (n : ℝ) * p, y - (m : ℝ) * p]
          (binomialRatioHessian s r ((1 - θ) * ((n : ℝ) * p) + θ * x)
            ((1 - θ) * ((m : ℝ) * p) + θ * y) *ᵥ ![x - (n : ℝ) * p, y - (m : ℝ) * p]) := by
  have hx₀ : 0 < (n : ℝ) * p := mul_pos (Nat.cast_pos.mpr hn) hp
  have hy₀ : 0 ≤ (m : ℝ) * p := mul_nonneg (Nat.cast_pos.mpr hm).le hp.le
  obtain ⟨θ, hθ, htay⟩ := exists_taylor_approx_binomialRatioFun s r hx₀ hx hy₀ hy
  refine ⟨θ, hθ, ?_⟩
  rw [binomialRatioRemainder_def, binomialRatioLinear_def, htay]
  ring

/-! ### Hessian Operator Norm and Remainder Bounds -/

/-- Euclidean operator-norm bound for `binomialRatioHessian s r x y` via Gershgorin's disk
theorem when `0 < r`, `0 < x`, and `0 ≤ y`. -/
theorem opNorm_binomialRatioHessian_le (s : ℝ) {r x y : ℝ}
    (hr : 0 < r) (hx : 0 < x) (hy : 0 ≤ y) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (binomialRatioHessian s r x y)‖ ≤
      x ^ (s - 2) / (x + y) ^ (r + 2) *
        (|s * (s - 1) * (x + y) ^ 2 - 2 * r * s * x * (x + y) + r * (r + 1) * x ^ 2| +
          2 * |r * (r + 1) * x ^ 2 - r * s * x * (x + y)| + r * (r + 1) * x ^ 2) := by
  refine (opNorm_toEuclideanCLM_le_sum_abs (isSymm_binomialRatioHessian s r x y)).trans_eq ?_
  rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [binomialRatioHessian_zero_zero, binomialRatioHessian_zero_one,
    binomialRatioHessian_one_zero, binomialRatioHessian_one_one]
  have hc_nonneg : 0 ≤ x ^ (s - 2) / (x + y) ^ (r + 2) :=
    div_nonneg (Real.rpow_pos_of_pos hx _).le (Real.rpow_pos_of_pos (by linarith) _).le
  have h11_nonneg : 0 ≤ r * (r + 1) * x ^ 2 := by positivity
  simp only [abs_mul, abs_of_nonneg hc_nonneg, abs_of_nonneg h11_nonneg]
  ring

/-- Quadratic-form bound on `|binomialRatioRemainder s r n m p x y|` in terms of the Euclidean
operator norm of `binomialRatioHessian` at an intermediate point `(ξ, η)`. -/
theorem abs_binomialRatioRemainder_le_hessian (s r : ℝ)
    {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {p x y : ℝ}
    (hp : 0 < p) (hx : 0 < x) (hy : 0 ≤ y) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      |binomialRatioRemainder s r n m p x y| ≤
        (1 / 2 : ℝ) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
            (binomialRatioHessian s r ((1 - θ) * ((n : ℝ) * p) + θ * x)
              ((1 - θ) * ((m : ℝ) * p) + θ * y))‖ *
          ((x - (n : ℝ) * p) ^ 2 + (y - (m : ℝ) * p) ^ 2) := by
  obtain ⟨θ, hθ, hrem⟩ := exists_taylor_approx_binomialRatioFun_mean s r hn hm hp hx hy
  refine ⟨θ, hθ, ?_⟩
  let v : Fin 2 → ℝ := ![x - (n : ℝ) * p, y - (m : ℝ) * p]
  let H : Matrix (Fin 2) (Fin 2) ℝ :=
    binomialRatioHessian s r ((1 - θ) * ((n : ℝ) * p) + θ * x)
      ((1 - θ) * ((m : ℝ) * p) + θ * y)
  have hquad : |dotProduct v (H *ᵥ v)| ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) H‖ * ((x - (n : ℝ) * p) ^ 2 + (y - (m : ℝ) * p) ^ 2) := by
    have hsum : ∑ j : Fin 2, v j ^ 2 = (x - (n : ℝ) * p) ^ 2 + (y - (m : ℝ) * p) ^ 2 := by
      rw [Fin.sum_univ_two]
      rfl
    simpa [hsum] using abs_dotProduct_mulVec_le_opNorm H v
  rw [hrem, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left hquad (by norm_num)

/-- Deterministic quadratic Taylor remainder bound on the concentration box
`|x - n * p| ≤ C * √(n * log n)` and `|y - m * p| ≤ C * √(m * log m)`:
when `C * √(n * log n) ≤ n * p / 2` and `C * √(m * log m) ≤ m * p / 2` with `n ≥ 2` and `m ≥ 2`,
`|binomialRatioRemainder s r n m p x y| ≤ K * n ^ (s - 2) * log (n + m) / (n + m) ^ (r - 1)`. -/
theorem abs_binomialRatioRemainder_le {s r p C : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hp₀ : 0 < p) (hp₁ : p < 1) (hC : 0 < C) :
    ∃ K > 0, ∀ {n m : ℕ}, 2 ≤ n → 2 ≤ m →
      C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) * p / 2 →
      C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) ≤ (m : ℝ) * p / 2 →
      ∀ {x y : ℝ},
        |x - (n : ℝ) * p| ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) →
        |y - (m : ℝ) * p| ≤ C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) →
        |binomialRatioRemainder s r n m p x y| ≤
          K * (n : ℝ) ^ (s - 2) * Real.log ((n : ℝ) + m) / ((n : ℝ) + m) ^ (r - 1) := by
  let Ms : ℝ := max ((p / 2) ^ (s - 2)) ((3 / 2 * p) ^ (s - 2))
  have hMs : 0 < Ms := lt_max_of_lt_left (Real.rpow_pos_of_pos (by positivity) _)
  let Mr : ℝ := (p / 2) ^ (-(r + 2))
  have hMr : 0 < Mr := Real.rpow_pos_of_pos (by positivity) _
  let MH : ℝ := 4 * (|s * (s - 1)| + 4 * r * s + 4 * r * (r + 1))
  have hMH : 0 < MH := by positivity
  let K : ℝ := (1 / 2) * Ms * Mr * MH * C ^ 2
  have hK : 0 < K := by positivity
  refine ⟨K, hK, fun {n m} hn2 hm2 hdn hdm {x y} hx_box hy_box ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have hx_low : (n : ℝ) * p / 2 ≤ x := by linarith [(abs_sub_le_iff.mp hx_box).2]
  have hx_high : x ≤ 3 / 2 * ((n : ℝ) * p) := by linarith [(abs_sub_le_iff.mp hx_box).1]
  have hy_low : (m : ℝ) * p / 2 ≤ y := by linarith [(abs_sub_le_iff.mp hy_box).2]
  have hy_high : y ≤ 3 / 2 * ((m : ℝ) * p) := by linarith [(abs_sub_le_iff.mp hy_box).1]
  have hx_pos : 0 < x := by linarith [mul_pos hn_pos hp₀]
  have hy_nonneg : 0 ≤ y := by linarith [mul_pos hm_pos hp₀]
  obtain ⟨θ, hθ, hrem⟩ := abs_binomialRatioRemainder_le_hessian s r hn1 hm1 hp₀ hx_pos hy_nonneg
  let ξ : ℝ := (1 - θ) * ((n : ℝ) * p) + θ * x
  let η : ℝ := (1 - θ) * ((m : ℝ) * p) + θ * y
  have hθ0 : 0 ≤ θ := hθ.1.le
  have hθ1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2.le
  have hξ_low : (n : ℝ) * (p / 2) ≤ ξ := by
    have h1 : (1 - θ) * ((n : ℝ) * (p / 2)) ≤ (1 - θ) * ((n : ℝ) * p) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hn_pos hp₀]) hθ1
    have h2 : θ * ((n : ℝ) * (p / 2)) ≤ θ * x :=
      mul_le_mul_of_nonneg_left (by linarith) hθ0
    dsimp [ξ]
    linarith
  have hξ_high : ξ ≤ (n : ℝ) * (3 / 2 * p) := by
    have h1 : (1 - θ) * ((n : ℝ) * p) ≤ (1 - θ) * ((n : ℝ) * (3 / 2 * p)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hn_pos hp₀]) hθ1
    have h2 : θ * x ≤ θ * ((n : ℝ) * (3 / 2 * p)) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ0
    dsimp [ξ]
    linarith
  have hη_low : (m : ℝ) * (p / 2) ≤ η := by
    have h1 : (1 - θ) * ((m : ℝ) * (p / 2)) ≤ (1 - θ) * ((m : ℝ) * p) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hm_pos hp₀]) hθ1
    have h2 : θ * ((m : ℝ) * (p / 2)) ≤ θ * y :=
      mul_le_mul_of_nonneg_left (by linarith) hθ0
    dsimp [η]
    linarith
  have hη_high : η ≤ (m : ℝ) * (3 / 2 * p) := by
    have h1 : (1 - θ) * ((m : ℝ) * p) ≤ (1 - θ) * ((m : ℝ) * (3 / 2 * p)) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_pos hm_pos hp₀]) hθ1
    have h2 : θ * y ≤ θ * ((m : ℝ) * (3 / 2 * p)) :=
      mul_le_mul_of_nonneg_left (by linarith) hθ0
    dsimp [η]
    linarith
  have hξ_pos : 0 < ξ := by linarith [mul_pos hn_pos (half_pos hp₀)]
  have hη_pos : 0 < η := by linarith [mul_pos hm_pos (half_pos hp₀)]
  have hhess := opNorm_binomialRatioHessian_le s hr hξ_pos hη_pos.le
  have hξ_pow : ξ ^ (s - 2) ≤ Ms * (n : ℝ) ^ (s - 2) := by
    rcases le_total 0 (s - 2) with hs2 | hs2
    · calc ξ ^ (s - 2)
          ≤ ((n : ℝ) * (3 / 2 * p)) ^ (s - 2) := Real.rpow_le_rpow hξ_pos.le hξ_high hs2
        _ = (n : ℝ) ^ (s - 2) * (3 / 2 * p) ^ (s - 2) :=
            Real.mul_rpow hn_pos.le (by positivity)
        _ ≤ (n : ℝ) ^ (s - 2) * Ms :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_pos_of_pos hn_pos _).le
        _ = Ms * (n : ℝ) ^ (s - 2) := mul_comm _ _
    · calc ξ ^ (s - 2)
          ≤ ((n : ℝ) * (p / 2)) ^ (s - 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hξ_low hs2
        _ = (n : ℝ) ^ (s - 2) * (p / 2) ^ (s - 2) :=
            Real.mul_rpow hn_pos.le (by positivity)
        _ ≤ (n : ℝ) ^ (s - 2) * Ms :=
            mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_pos_of_pos hn_pos _).le
        _ = Ms * (n : ℝ) ^ (s - 2) := mul_comm _ _
  let nm : ℝ := (n : ℝ) + m
  have hnm_pos : 0 < nm := by positivity
  have hξη_low : nm * (p / 2) ≤ ξ + η := by dsimp [nm]; linarith
  have hξη_inv : ((ξ + η) ^ (r + 2))⁻¹ ≤ Mr * nm ^ (-(r + 2)) := by
    rw [← Real.rpow_neg (by positivity) (r + 2)]
    calc (ξ + η) ^ (-(r + 2))
        ≤ (nm * (p / 2)) ^ (-(r + 2)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hξη_low (by linarith)
      _ = nm ^ (-(r + 2)) * (p / 2) ^ (-(r + 2)) :=
          Real.mul_rpow hnm_pos.le (by positivity)
      _ = Mr * nm ^ (-(r + 2)) := mul_comm _ _
  have hbracket :
      |s * (s - 1) * (ξ + η) ^ 2 - 2 * r * s * ξ * (ξ + η) + r * (r + 1) * ξ ^ 2| +
        2 * |r * (r + 1) * ξ ^ 2 - r * s * ξ * (ξ + η)| + r * (r + 1) * ξ ^ 2 ≤
      MH * nm ^ 2 := by
    let w : ℝ := ξ + η
    have hw_pos : 0 < w := by positivity
    have hξ_le_w : ξ ≤ w := by dsimp [w]; linarith
    have hξw_le : ξ * w ≤ w ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hξ_le_w hw_pos.le
    have hξ2_le : ξ ^ 2 ≤ w ^ 2 :=
      pow_le_pow_left₀ hξ_pos.le hξ_le_w 2
    have h_t1 : |s * (s - 1) * w ^ 2| = |s * (s - 1)| * w ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg w)]
    have h_t2 : |2 * r * s * ξ * w| = (2 * r * s) * (ξ * w) := by
      rw [mul_assoc (2 * r * s) ξ w, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 2 * r * s),
        abs_of_nonneg (mul_pos hξ_pos hw_pos).le]
    have h_t3 : |r * (r + 1) * ξ ^ 2| = (r * (r + 1)) * ξ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ r * (r + 1)),
        abs_of_nonneg (sq_nonneg ξ)]
    have h1 : |s * (s - 1) * w ^ 2 - 2 * r * s * ξ * w + r * (r + 1) * ξ ^ 2| ≤
        (|s * (s - 1)| + 2 * r * s + r * (r + 1)) * w ^ 2 := by
      calc |s * (s - 1) * w ^ 2 - 2 * r * s * ξ * w + r * (r + 1) * ξ ^ 2|
          ≤ |s * (s - 1) * w ^ 2 - 2 * r * s * ξ * w| + |r * (r + 1) * ξ ^ 2| :=
            abs_add_le _ _
        _ ≤ (|s * (s - 1) * w ^ 2| + |2 * r * s * ξ * w|) + |r * (r + 1) * ξ ^ 2| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = |s * (s - 1)| * w ^ 2 + (2 * r * s) * (ξ * w) + (r * (r + 1)) * ξ ^ 2 := by
            rw [h_t1, h_t2, h_t3]
        _ ≤ |s * (s - 1)| * w ^ 2 + (2 * r * s) * w ^ 2 + (r * (r + 1)) * w ^ 2 := by
            gcongr
        _ = (|s * (s - 1)| + 2 * r * s + r * (r + 1)) * w ^ 2 := by ring
    have h_s2 : |r * s * ξ * w| = (r * s) * (ξ * w) := by
      rw [mul_assoc (r * s) ξ w, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ r * s),
        abs_of_nonneg (mul_pos hξ_pos hw_pos).le]
    have h2 : 2 * |r * (r + 1) * ξ ^ 2 - r * s * ξ * w| ≤
        2 * (r * (r + 1) + r * s) * w ^ 2 := by
      have habs : |r * (r + 1) * ξ ^ 2 - r * s * ξ * w| ≤
          (r * (r + 1) + r * s) * w ^ 2 := by
        calc |r * (r + 1) * ξ ^ 2 - r * s * ξ * w|
            ≤ |r * (r + 1) * ξ ^ 2| + |r * s * ξ * w| := abs_sub _ _
          _ = (r * (r + 1)) * ξ ^ 2 + (r * s) * (ξ * w) := by rw [h_t3, h_s2]
          _ ≤ (r * (r + 1)) * w ^ 2 + (r * s) * w ^ 2 := by gcongr
          _ = (r * (r + 1) + r * s) * w ^ 2 := by ring
      linarith
    have h3 : r * (r + 1) * ξ ^ 2 ≤ r * (r + 1) * w ^ 2 := by gcongr
    have hw_le_nm : w ≤ 2 * nm := by
      have hp_le : 3 / 2 * p ≤ 2 := by linarith
      have h1' : (n : ℝ) * (3 / 2 * p) ≤ (n : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hp_le hn_pos.le
      have h2' : (m : ℝ) * (3 / 2 * p) ≤ (m : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hp_le hm_pos.le
      dsimp [w, nm]
      linarith
    have hw2_le : w ^ 2 ≤ 4 * nm ^ 2 := by
      have hsq : w ^ 2 ≤ (2 * nm) ^ 2 := pow_le_pow_left₀ hw_pos.le hw_le_nm 2
      linarith
    have hcoef : 0 ≤ |s * (s - 1)| + 4 * r * s + 4 * r * (r + 1) := by positivity
    calc |s * (s - 1) * w ^ 2 - 2 * r * s * ξ * w + r * (r + 1) * ξ ^ 2| +
          2 * |r * (r + 1) * ξ ^ 2 - r * s * ξ * w| + r * (r + 1) * ξ ^ 2
        ≤ (|s * (s - 1)| + 4 * r * s + 4 * r * (r + 1)) * w ^ 2 := by linarith
      _ ≤ (|s * (s - 1)| + 4 * r * s + 4 * r * (r + 1)) * (4 * nm ^ 2) :=
          mul_le_mul_of_nonneg_left hw2_le hcoef
      _ = MH * nm ^ 2 := by dsimp [MH]; ring
  have hquad_diff : (x - (n : ℝ) * p) ^ 2 + (y - (m : ℝ) * p) ^ 2 ≤
      C ^ 2 * nm * Real.log nm := by
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hm_ge1 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
    have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn_ge1
    have hlog_m_nn : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
    have hx_sq : (x - (n : ℝ) * p) ^ 2 ≤ C ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) := by
      have hsq : |x - (n : ℝ) * p| ^ 2 ≤ (C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hx_box 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hn_pos.le hlog_n_nn)] at hsq
      exact hsq
    have hy_sq : (y - (m : ℝ) * p) ^ 2 ≤ C ^ 2 * ((m : ℝ) * Real.log (m : ℝ)) := by
      have hsq : |y - (m : ℝ) * p| ^ 2 ≤ (C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) hy_box 2
      rw [sq_abs, mul_pow, Real.sq_sqrt (mul_nonneg hm_pos.le hlog_m_nn)] at hsq
      exact hsq
    have hlog_n_le : Real.log (n : ℝ) ≤ Real.log nm :=
      Real.log_le_log hn_pos (by dsimp [nm]; linarith)
    have hlog_m_le : Real.log (m : ℝ) ≤ Real.log nm :=
      Real.log_le_log hm_pos (by dsimp [nm]; linarith)
    have hnlog : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) * Real.log nm :=
      mul_le_mul_of_nonneg_left hlog_n_le hn_pos.le
    have hmlog : (m : ℝ) * Real.log (m : ℝ) ≤ (m : ℝ) * Real.log nm :=
      mul_le_mul_of_nonneg_left hlog_m_le hm_pos.le
    have hsum_log : (n : ℝ) * Real.log (n : ℝ) + (m : ℝ) * Real.log (m : ℝ) ≤
        nm * Real.log nm := by
      dsimp [nm]
      linarith
    have hC2 : 0 ≤ C ^ 2 := sq_nonneg C
    calc (x - (n : ℝ) * p) ^ 2 + (y - (m : ℝ) * p) ^ 2
        ≤ C ^ 2 * ((n : ℝ) * Real.log (n : ℝ)) + C ^ 2 * ((m : ℝ) * Real.log (m : ℝ)) :=
          add_le_add hx_sq hy_sq
      _ = C ^ 2 * ((n : ℝ) * Real.log (n : ℝ) + (m : ℝ) * Real.log (m : ℝ)) := by ring
      _ ≤ C ^ 2 * (nm * Real.log nm) := mul_le_mul_of_nonneg_left hsum_log hC2
      _ = C ^ 2 * nm * Real.log nm := by ring
  have h12 : ξ ^ (s - 2) * ((ξ + η) ^ (r + 2))⁻¹ ≤
      (Ms * (n : ℝ) ^ (s - 2)) * (Mr * nm ^ (-(r + 2))) :=
    mul_le_mul hξ_pow hξη_inv (inv_nonneg.mpr (Real.rpow_pos_of_pos (by positivity) _).le)
      (mul_nonneg hMs.le (Real.rpow_pos_of_pos hn_pos _).le)
  have hhess_bound :
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (binomialRatioHessian s r ξ η)‖ ≤
        (Ms * (n : ℝ) ^ (s - 2)) * (Mr * nm ^ (-(r + 2))) * (MH * nm ^ 2) := by
    refine hhess.trans ?_
    rw [div_eq_mul_inv]
    exact mul_le_mul h12 hbracket (by positivity)
      (mul_nonneg (mul_nonneg hMs.le (Real.rpow_pos_of_pos hn_pos _).le)
        (mul_nonneg hMr.le (Real.rpow_pos_of_pos hnm_pos _).le))
  have hrem_bound :
      |binomialRatioRemainder s r n m p x y| ≤
        (1 / 2 : ℝ) * ((Ms * (n : ℝ) ^ (s - 2)) * (Mr * nm ^ (-(r + 2))) * (MH * nm ^ 2)) *
          (C ^ 2 * nm * Real.log nm) := by
    refine hrem.trans ?_
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left hhess_bound (by norm_num))
      hquad_diff
      (by positivity)
      (by positivity)
  refine hrem_bound.trans_eq ?_
  have hnm_pow : nm ^ (-(r + 2)) * nm ^ 2 * nm = (nm ^ (r - 1))⁻¹ := by
    calc nm ^ (-(r + 2)) * nm ^ 2 * nm
        = nm ^ (-(r + 2)) * nm ^ (2 : ℝ) * nm ^ (1 : ℝ) := by
          rw [Real.rpow_two, Real.rpow_one]
      _ = nm ^ (-(r + 2) + 2 + 1) := by
          rw [← Real.rpow_add hnm_pos, ← Real.rpow_add hnm_pos]
      _ = (nm ^ (r - 1))⁻¹ := by
          rw [show -(r + 2) + 2 + 1 = -(r - 1) by ring, Real.rpow_neg hnm_pos.le]
  calc (1 / 2 : ℝ) * ((Ms * (n : ℝ) ^ (s - 2)) * (Mr * nm ^ (-(r + 2))) * (MH * nm ^ 2)) *
        (C ^ 2 * nm * Real.log nm)
      = K * (n : ℝ) ^ (s - 2) * Real.log nm * (nm ^ (-(r + 2)) * nm ^ 2 * nm) := by
          dsimp [K]
          ring
    _ = K * (n : ℝ) ^ (s - 2) * Real.log nm * (nm ^ (r - 1))⁻¹ := by rw [hnm_pow]
    _ = K * (n : ℝ) ^ (s - 2) * Real.log ((n : ℝ) + m) / ((n : ℝ) + m) ^ (r - 1) := by
          rw [div_eq_mul_inv]

end Papers.arxiv_2506_13071

