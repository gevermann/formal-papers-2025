module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Bonomi, Francesco Banelli, Antonio
   Terpin, "Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control",
   arXiv:2512.11695 (v3), https://arxiv.org/abs/2512.11695. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Sign
public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.SilverStepsize
public import PaperLib.Optimization.VariationalAnalysis.InfimalConvolution
public import PaperLib.Statistics.HighDimensional.SoftThresholding

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Scalar Losses, Huber Smoothness, and Closed-Form Scalar Proximal Updates

Self-contained scalar loss functions (`sqLoss`, `abs`, and bridges for `Optimization.huber`),
shifted scalar subproblem reduction, closed-form inner-weighted scalar proximal updates
(`l1ProxScalar`, `l2ProxScalar`, `huberProxScalar`), and bridges to `TauCeti.proximalMap` from
*Particle Image Velocimetry Refinement via Consensus ADMM for Active Fluid Control*
(`arXiv:2512.11695v3`).

## Main declarations

- **Scalar losses & Huber bridges**: `Papers.arxiv_2512_11695.sqLoss`,
  `Papers.arxiv_2512_11695.convexOn_sqLoss`, `Papers.arxiv_2512_11695.continuous_sqLoss`,
  `Papers.arxiv_2512_11695.convexOn_abs`, `Papers.arxiv_2512_11695.huber_eq_piecewise`,
  `Papers.arxiv_2512_11695.huber_eq_mul_variationalHuberLoss`.
- **Scalar proximal updates & `TauCeti.proximalMap` bridges**:
  `Papers.arxiv_2512_11695.isMin_localScalar_iff_shifted`,
  `Papers.arxiv_2512_11695.l1ProxScalar`, `Papers.arxiv_2512_11695.l1ProxScalar_eq_sign_max`,
  `Papers.arxiv_2512_11695.isMin_l1ProxScalar_iff`,
  `Papers.arxiv_2512_11695.proximalMap_abs_eq_softThreshold`,
  `Papers.arxiv_2512_11695.l1ProxScalar_eq_add_proximalMap`,
  `Papers.arxiv_2512_11695.l2ProxScalar`, `Papers.arxiv_2512_11695.isMin_l2ProxScalar_iff`,
  `Papers.arxiv_2512_11695.proximalMap_sqLoss_eq`,
  `Papers.arxiv_2512_11695.l2ProxScalar_eq_add_proximalMap`,
  `Papers.arxiv_2512_11695.huberProxScalar`,
  `Papers.arxiv_2512_11695.isMin_huberProxScalar_iff`,
  `Papers.arxiv_2512_11695.proximalMap_huber_eq`,
  `Papers.arxiv_2512_11695.huberProxScalar_eq_add_div_proximalMap`.

## Source correspondence

Anchored to `sections/method.tex` and
`sections/appendix.tex` (`arXiv:2512.11695v3`):

- `sections/method.tex` (`\label{eq:local-via-proximal}`, L118--126):
  `isMin_localScalar_iff_shifted`.
- `sections/appendix.tex` (`\label{appendix:other-losses}`, L1--36): `l1ProxScalar`,
  `l1ProxScalar_eq_sign_max`, `l2ProxScalar`, `huber_eq_piecewise`, `huberProxScalar`.

## Formalization notes

In `arXiv:2512.11695v3`, `sections/method.tex` (L104, `eq:distributed_data_term`) uses the
inner-weighted data loss `φ (w_{i,ℓ} * (t - a))`. Under this inner weighting, the exact
squared-`ℓ₂` and Huber scalar proximal updates carry weight `w ^ 2`:

1. `l2ProxScalar` uses `(2 * w ^ 2 * a + ρ * c) / (2 * w ^ 2 + ρ)` (repairing the linear `2 * w`
   weight in `sections/appendix.tex`, L18) and handles `w = 0` without division by `w`.
2. `huberProxScalar` uses threshold `(1 + w ^ 2 / ρ) * δ` and quadratic-regime weight `w ^ 2`
   (repairing `v = w * r` with `λ = 1 / ρ` and no `1 / w` rescaling in `sections/appendix.tex`,
   L24--36), handling all `w ≥ 0`, `ρ > 0`, and `δ ≥ 0` uniformly.
-/

public section

open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2512_11695

/-! ### Scalar losses and Huber bridges -/

section ScalarLosses

/-- Squared scalar residual loss `t ↦ t ^ 2`. -/
def sqLoss (t : ℝ) : ℝ := t ^ 2

/-- Definitional unfolding of `sqLoss`. -/
theorem sqLoss_def (t : ℝ) : sqLoss t = t ^ 2 := by rfl

/-- Nonnegativity of `sqLoss`. -/
theorem sqLoss_nonneg (t : ℝ) : 0 ≤ sqLoss t := sq_nonneg t

/-- Evaluation of `sqLoss` at `0`. -/
@[simp, grind =]
theorem sqLoss_zero : sqLoss 0 = 0 := by simp [sqLoss_def]

/-- Evenness of `sqLoss`. -/
@[simp]
theorem sqLoss_neg (t : ℝ) : sqLoss (-t) = sqLoss t := by simp [sqLoss_def]

/-- Global convexity of `sqLoss` on `ℝ`. -/
theorem convexOn_sqLoss : ConvexOn ℝ Set.univ sqLoss := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [sqLoss_def, smul_eq_mul]
  nlinarith [sq_nonneg (x - y), mul_nonneg ha hb]

/-- Continuity of `sqLoss`. -/
@[continuity, fun_prop]
theorem continuous_sqLoss : Continuous sqLoss := by
  rw [show sqLoss = fun t : ℝ ↦ t ^ 2 from funext sqLoss_def]
  fun_prop

/-- Everywhere derivative of `sqLoss`: `(sqLoss)'(t) = 2 * t`. -/
theorem hasDerivAt_sqLoss (t : ℝ) : HasDerivAt sqLoss (2 * t) t := by
  convert hasDerivAt_pow 2 t using 1
  · rfl
  · rw [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_ofNat]

/-- Global convexity of scalar `abs` on `ℝ`. -/
theorem convexOn_abs : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  simpa only [smul_eq_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] using
    abs_add_le (a * x) (b * y)

/-- Piecewise quadratic-linear characterization of `Optimization.huber δ t` matching the factored
expression `δ * (|t| - (1 / 2) * δ)` in `sections/appendix.tex` (L23). -/
theorem huber_eq_piecewise (δ t : ℝ) :
    Optimization.huber δ t =
      if |t| ≤ δ then (1 / 2 : ℝ) * t ^ 2 else δ * (|t| - (1 / 2 : ℝ) * δ) := by
  rw [Optimization.huber_def]
  split_ifs <;> ring

/-- Bridge between `Optimization.huber` and `VariationalAnalysis.huberLoss`: for `0 < δ`,
`Optimization.huber δ t = δ * VariationalAnalysis.huberLoss δ t`. -/
theorem huber_eq_mul_variationalHuberLoss {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    Optimization.huber δ t = δ * VariationalAnalysis.huberLoss δ t := by
  rw [Optimization.huber_def, VariationalAnalysis.huberLoss_def]
  split_ifs
  · have h : δ * (t ^ 2 / (2 * δ)) = (1 / 2 : ℝ) * t ^ 2 := by
      rw [← mul_div_assoc, mul_comm 2 δ, mul_div_mul_left _ _ hδ.ne']
      ring
    exact h.symm
  · ring

end ScalarLosses

/-! ### Scalar proximal closed forms and `TauCeti.proximalMap` bridges -/

section ScalarProximal

private lemma convex_epigraph_coe_of_convexOn {f : ℝ → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : ℝ × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  have hp' : f p.1 ≤ p.2 := EReal.coe_le_coe_iff.mp hp
  have hq' : f q.1 ≤ q.2 := EReal.coe_le_coe_iff.mp hq
  have hconv := hf.2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hconv
  change (f (a * p.1 + b * q.1) : EReal) ≤ ((a * p.2 + b * q.2 : ℝ) : EReal)
  rw [EReal.coe_le_coe_iff]
  nlinarith

private lemma eq_proximalMap_coe_of_forall_add_le {f : ℝ → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hcont : Continuous f) {τ : ℝ≥0} (hτ : 0 < τ) {x p : ℝ}
    (hsub : ∀ y : ℝ, f p + (τ : ℝ)⁻¹ * (x - p) * (y - p) ≤ f y) :
    TauCeti.proximalMap (fun s : ℝ ↦ (f s : EReal)) τ x = p := by
  symm
  rw [TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent (TauCeti.isProper_coe f)
    (convex_epigraph_coe_of_convexOn hconv)
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous hτ,
    TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential (TauCeti.isProper_coe f)
      (convex_epigraph_coe_of_convexOn hconv) hτ,
    TauCeti.mem_subdifferential_coe_iff (innerₗ ℝ) f]
  intro y
  simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  exact hsub y

/-- Shifted proximal reformulation of the scalar local subproblem (`0 < ρ`): `t` minimizes
`u ↦ φ (w * (u - a)) + (ρ / 2) * (u - c) ^ 2` iff `t - a` minimizes
`s ↦ (1 / ρ) * φ (w * s) + (1 / 2) * (s - (c - a)) ^ 2`. -/
theorem isMin_localScalar_iff_shifted (φ : ℝ → ℝ) (w : ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (a c t : ℝ) :
    (∀ u : ℝ, φ (w * (t - a)) + (ρ / 2) * (t - c) ^ 2 ≤
        φ (w * (u - a)) + (ρ / 2) * (u - c) ^ 2) ↔
      ∀ s : ℝ, (1 / ρ) * φ (w * (t - a)) + (1 / 2) * ((t - a) - (c - a)) ^ 2 ≤
        (1 / ρ) * φ (w * s) + (1 / 2) * (s - (c - a)) ^ 2 := by
  have hρinv : 0 < (1 / ρ : ℝ) := one_div_pos.mpr hρ
  have hscale : ∀ x : ℝ,
      (1 / ρ) * (φ (w * (x - a)) + (ρ / 2) * (x - c) ^ 2) =
        (1 / ρ) * φ (w * (x - a)) + (1 / 2) * ((x - a) - (c - a)) ^ 2 := fun x ↦ by
    have hdiff : (x - a) - (c - a) = x - c := by ring
    rw [hdiff, mul_add]
    congr 1
    have hinv : (1 / ρ) * (ρ / 2) = 1 / 2 := by
      rw [one_div, ← mul_div_assoc, inv_mul_cancel₀ hρ.ne', one_div]
    rw [← mul_assoc, hinv]
  constructor
  · intro h s
    have hu := h (a + s)
    have hmul := mul_le_mul_of_nonneg_left hu hρinv.le
    rw [hscale t, hscale (a + s), add_sub_cancel_left] at hmul
    exact hmul
  · intro h u
    have hs := h (u - a)
    rw [← hscale t, ← hscale u] at hs
    exact le_of_mul_le_mul_left hs hρinv

/-- Scalar `ℓ₁` proximal update minimizing `t ↦ |w * (t - a)| + (ρ / 2) * (t - c) ^ 2` for all
`w ≥ 0` and `ρ > 0` (including `w = 0`). -/
noncomputable def l1ProxScalar (w ρ a c : ℝ) : ℝ :=
  a + Real.softThreshold (w / ρ) (c - a)

/-- Definitional unfolding of `l1ProxScalar`. -/
theorem l1ProxScalar_def (w ρ a c : ℝ) :
    l1ProxScalar w ρ a c = a + Real.softThreshold (w / ρ) (c - a) := by rfl

/-- At zero confidence weight `w = 0`, `l1ProxScalar` reduces directly to `c`. -/
@[simp, grind =]
theorem l1ProxScalar_zero_weight (ρ a c : ℝ) : l1ProxScalar 0 ρ a c = c := by
  simp [l1ProxScalar_def]

/-- Closed-form `ℓ₁` proximal expression using `Real.sign` and `max` (`0 ≤ w`, `0 < ρ`). -/
theorem l1ProxScalar_eq_sign_max {w ρ : ℝ} (hw : 0 ≤ w) (hρ : 0 < ρ) (a c : ℝ) :
    l1ProxScalar w ρ a c = a + Real.sign (c - a) * max (|c - a| - w * ρ⁻¹) 0 := by
  rw [l1ProxScalar_def, div_eq_mul_inv]
  congr 1
  set r : ℝ := c - a
  set τ : ℝ := w * ρ⁻¹
  have hτ : 0 ≤ τ := mul_nonneg hw (inv_nonneg.mpr hρ.le)
  rcases lt_trichotomy r 0 with hr | hr | hr
  · rw [Real.softThreshold_def, Real.sign_of_neg hr, abs_of_neg hr,
      max_eq_right (by linarith : r - τ ≤ 0)]
    ring
  · rw [hr, Real.softThreshold_zero_right_of_nonneg hτ, Real.sign_zero, zero_mul]
  · rw [Real.softThreshold_def, Real.sign_of_pos hr, abs_of_pos hr,
      max_eq_right (by linarith : -r - τ ≤ 0)]
    ring

/-- Strong-convexity quadratic gap for `l1ProxScalar` when `0 ≤ w` and `0 < ρ`. -/
theorem l1ProxScalar_gap {w ρ : ℝ} (hw : 0 ≤ w) (hρ : 0 < ρ) (a c s : ℝ) :
    |w * (l1ProxScalar w ρ a c - a)| + (ρ / 2) * (l1ProxScalar w ρ a c - c) ^ 2 +
        (ρ / 2) * (s - l1ProxScalar w ρ a c) ^ 2 ≤
      |w * (s - a)| + (ρ / 2) * (s - c) ^ 2 := by
  simp only [abs_mul, abs_of_nonneg hw]
  have hgap := Real.proximal_gap_softThreshold (div_nonneg hw hρ.le) (c - a) (s - a)
  have hmul := mul_le_mul_of_nonneg_left hgap hρ.le
  have hlhs : ρ * ((1 / 2 : ℝ) * (c - a - Real.softThreshold (w / ρ) (c - a)) ^ 2 +
        (w / ρ) * |Real.softThreshold (w / ρ) (c - a)| +
        (1 / 2 : ℝ) * (s - a - Real.softThreshold (w / ρ) (c - a)) ^ 2) =
      w * |l1ProxScalar w ρ a c - a| + (ρ / 2) * (l1ProxScalar w ρ a c - c) ^ 2 +
        (ρ / 2) * (s - l1ProxScalar w ρ a c) ^ 2 := by
    rw [l1ProxScalar_def, add_sub_cancel_left]
    have hwr : ρ * (w / ρ) = w := mul_div_cancel₀ w hρ.ne'
    have h1 : (c - a - Real.softThreshold (w / ρ) (c - a)) ^ 2 =
        (a + Real.softThreshold (w / ρ) (c - a) - c) ^ 2 := by ring
    have h2 : (s - a - Real.softThreshold (w / ρ) (c - a)) ^ 2 =
        (s - (a + Real.softThreshold (w / ρ) (c - a))) ^ 2 := by ring
    rw [h1, h2]
    linear_combination |Real.softThreshold (w / ρ) (c - a)| * hwr
  have hrhs : ρ * ((1 / 2 : ℝ) * (c - a - (s - a)) ^ 2 + (w / ρ) * |s - a|) =
      w * |s - a| + (ρ / 2) * (s - c) ^ 2 := by
    have hwr : ρ * (w / ρ) = w := mul_div_cancel₀ w hρ.ne'
    have h1 : (c - a - (s - a)) ^ 2 = (s - c) ^ 2 := by ring
    rw [h1]
    linear_combination |s - a| * hwr
  linarith

/-- Unique global optimality of `l1ProxScalar` for the scalar `ℓ₁` proximal objective (`0 ≤ w`,
`0 < ρ`). -/
theorem isMin_l1ProxScalar_iff {w ρ : ℝ} (hw : 0 ≤ w) (hρ : 0 < ρ) (a c t : ℝ) :
    (∀ s : ℝ, |w * (t - a)| + (ρ / 2) * (t - c) ^ 2 ≤
        |w * (s - a)| + (ρ / 2) * (s - c) ^ 2) ↔
      t = l1ProxScalar w ρ a c := by
  constructor
  · intro hmin
    have hgap := l1ProxScalar_gap hw hρ a c t
    have hle := hmin (l1ProxScalar w ρ a c)
    have hsq_nonpos : (ρ / 2) * (t - l1ProxScalar w ρ a c) ^ 2 ≤ 0 := by linarith
    have hsq_le : (t - l1ProxScalar w ρ a c) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq_nonpos (half_pos hρ)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  · rintro rfl s
    have hgap := l1ProxScalar_gap hw hρ a c s
    have hnonneg : 0 ≤ (ρ / 2) * (s - l1ProxScalar w ρ a c) ^ 2 := by positivity
    linarith

/-- Bridge between `TauCeti.proximalMap` for `|·|` and `Real.softThreshold` (`τ > 0`). -/
theorem proximalMap_abs_eq_softThreshold {τ : ℝ≥0} (hτ : 0 < τ) (x : ℝ) :
    TauCeti.proximalMap (fun s : ℝ ↦ ((|s| : ℝ) : EReal)) τ x =
      Real.softThreshold (τ : ℝ) x := by
  refine eq_proximalMap_coe_of_forall_add_le convexOn_abs continuous_abs hτ fun y ↦ ?_
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  rcases le_or_gt |x| (τ : ℝ) with hle | hlt
  · rw [Real.softThreshold_of_abs_le hle, abs_zero, zero_add, sub_zero, sub_zero]
    have h1 : (τ : ℝ)⁻¹ * |x| ≤ 1 := by
      rw [inv_mul_le_iff₀ hτ_pos, mul_one]
      exact hle
    calc (τ : ℝ)⁻¹ * x * y ≤ |(τ : ℝ)⁻¹ * x * y| := le_abs_self _
      _ = ((τ : ℝ)⁻¹ * |x|) * |y| := by
          rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hτ_pos)]
      _ ≤ 1 * |y| := mul_le_mul_of_nonneg_right h1 (abs_nonneg y)
      _ = |y| := one_mul _
  · rcases lt_abs.mp hlt with hx | hx
    · rw [Real.softThreshold_of_ge (NNReal.coe_nonneg τ) hx.le,
        abs_of_pos (sub_pos.mpr hx), sub_sub_cancel, inv_mul_cancel₀ hτ_pos.ne', one_mul]
      linarith [le_abs_self y]
    · rw [Real.softThreshold_of_le_neg (NNReal.coe_nonneg τ) (by linarith),
        abs_of_neg (by linarith : x + (τ : ℝ) < 0),
        show x - (x + (τ : ℝ)) = -(τ : ℝ) by ring,
        mul_neg, inv_mul_cancel₀ hτ_pos.ne']
      linarith [neg_le_abs y]

/-- Characterization of `l1ProxScalar` via `TauCeti.proximalMap` for `0 < w` and `0 < ρ`. -/
theorem l1ProxScalar_eq_add_proximalMap {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (a c : ℝ) :
    l1ProxScalar w ρ a c =
      a + TauCeti.proximalMap (fun s : ℝ ↦ ((|s| : ℝ) : EReal))
        ⟨w / ρ, by positivity⟩ (c - a) := by
  have hτ : (0 : ℝ≥0) < ⟨w / ρ, by positivity⟩ := by
    change (0 : ℝ) < w / ρ; positivity
  rw [proximalMap_abs_eq_softThreshold hτ (c - a), l1ProxScalar_def]
  rfl

/-- Repaired scalar squared-`ℓ₂` proximal update minimizing
`t ↦ (w * (t - a)) ^ 2 + (ρ / 2) * (t - c) ^ 2` for all `w ≥ 0` and `ρ > 0` (including `w = 0`).
-/
noncomputable def l2ProxScalar (w ρ a c : ℝ) : ℝ :=
  (2 * w ^ 2 * a + ρ * c) / (2 * w ^ 2 + ρ)

/-- Definitional unfolding of `l2ProxScalar`. -/
theorem l2ProxScalar_def (w ρ a c : ℝ) :
    l2ProxScalar w ρ a c = (2 * w ^ 2 * a + ρ * c) / (2 * w ^ 2 + ρ) := by rfl

/-- At zero confidence weight `w = 0` (`ρ ≠ 0`), `l2ProxScalar` reduces directly to `c`. -/
theorem l2ProxScalar_zero_weight {ρ : ℝ} (hρ : ρ ≠ 0) (a c : ℝ) :
    l2ProxScalar 0 ρ a c = c := by
  rw [l2ProxScalar_def]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    zero_add]
  exact mul_div_cancel_left₀ c hρ

/-- Equivalence with the rescaled positive-weight formula for `0 < w` and `0 < ρ`. -/
theorem l2ProxScalar_pos_weight_eq {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (a c : ℝ) :
    l2ProxScalar w ρ a c = (a + (ρ / (2 * w ^ 2)) * c) / (1 + ρ / (2 * w ^ 2)) := by
  rw [l2ProxScalar_def]
  have h2w : 2 * w ^ 2 ≠ 0 := by positivity
  have hden : 2 * w ^ 2 + ρ ≠ 0 := by positivity
  have hden2 : 1 + ρ / (2 * w ^ 2) ≠ 0 := by positivity
  rw [div_eq_div_iff hden hden2]
  have hmul : (2 * w ^ 2 * a + ρ * c) * (1 + ρ / (2 * w ^ 2)) * (2 * w ^ 2) =
      (a + ρ / (2 * w ^ 2) * c) * (2 * w ^ 2 + ρ) * (2 * w ^ 2) := by
    have hc : ρ / (2 * w ^ 2) * (2 * w ^ 2) = ρ := div_mul_cancel₀ ρ h2w
    linear_combination ((2 * w ^ 2 * a + ρ * c) - c * (2 * w ^ 2 + ρ)) * hc
  exact mul_right_cancel₀ h2w hmul

/-- Exact quadratic completion-of-squares identity for `l2ProxScalar` (`0 < ρ`). -/
theorem l2ProxScalar_gap (w : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (a c s : ℝ) :
    sqLoss (w * (s - a)) + (ρ / 2) * (s - c) ^ 2 =
      sqLoss (w * (l2ProxScalar w ρ a c - a)) + (ρ / 2) * (l2ProxScalar w ρ a c - c) ^ 2 +
        (w ^ 2 + ρ / 2) * (s - l2ProxScalar w ρ a c) ^ 2 := by
  have hden : 2 * w ^ 2 + ρ ≠ 0 := by positivity
  rw [sqLoss_def, sqLoss_def, l2ProxScalar_def]
  field_simp
  ring

/-- Unique global optimality of `l2ProxScalar` for the scalar `ℓ₂` proximal objective (`0 ≤ w`,
`0 < ρ`). -/
theorem isMin_l2ProxScalar_iff {w ρ : ℝ} (_hw : 0 ≤ w) (hρ : 0 < ρ) (a c t : ℝ) :
    (∀ s : ℝ, sqLoss (w * (t - a)) + (ρ / 2) * (t - c) ^ 2 ≤
        sqLoss (w * (s - a)) + (ρ / 2) * (s - c) ^ 2) ↔
      t = l2ProxScalar w ρ a c := by
  have hpos : 0 < w ^ 2 + ρ / 2 := by positivity
  constructor
  · intro hmin
    have hgap := l2ProxScalar_gap w hρ a c t
    have hle := hmin (l2ProxScalar w ρ a c)
    have hsq_nonpos : (w ^ 2 + ρ / 2) * (t - l2ProxScalar w ρ a c) ^ 2 ≤ 0 := by linarith
    have hsq_le : (t - l2ProxScalar w ρ a c) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq_nonpos hpos
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  · rintro rfl s
    rw [l2ProxScalar_gap w hρ a c s]
    have hnonneg : 0 ≤ (w ^ 2 + ρ / 2) * (s - l2ProxScalar w ρ a c) ^ 2 := by positivity
    linarith

/-- Closed-form `TauCeti.proximalMap` for `sqLoss` (`τ > 0`). -/
theorem proximalMap_sqLoss_eq {τ : ℝ≥0} (hτ : 0 < τ) (x : ℝ) :
    TauCeti.proximalMap (fun s : ℝ ↦ (sqLoss s : EReal)) τ x =
      x / (1 + 2 * (τ : ℝ)) := by
  refine eq_proximalMap_coe_of_forall_add_le convexOn_sqLoss continuous_sqLoss hτ fun y ↦ ?_
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hden : 1 + 2 * (τ : ℝ) ≠ 0 := by positivity
  set p : ℝ := x / (1 + 2 * (τ : ℝ))
  have hid : (τ : ℝ)⁻¹ * (x - p) = 2 * p := by
    have hmul : x - p = 2 * (τ : ℝ) * p := by
      dsimp only [p]
      field_simp
      ring
    rw [hmul]
    have hc : (τ : ℝ)⁻¹ * (τ : ℝ) = 1 := inv_mul_cancel₀ hτ_pos.ne'
    linear_combination 2 * p * hc
  rw [hid, sqLoss_def, sqLoss_def]
  nlinarith [sq_nonneg (y - p)]

/-- Characterization of `l2ProxScalar` via `TauCeti.proximalMap` for `0 < w` and `0 < ρ`. -/
theorem l2ProxScalar_eq_add_proximalMap {w ρ : ℝ} (hw : 0 < w) (hρ : 0 < ρ) (a c : ℝ) :
    l2ProxScalar w ρ a c =
      a + TauCeti.proximalMap (fun s : ℝ ↦ (sqLoss s : EReal))
        ⟨w ^ 2 / ρ, by positivity⟩ (c - a) := by
  have hτ : (0 : ℝ≥0) < ⟨w ^ 2 / ρ, by positivity⟩ := by
    change (0 : ℝ) < w ^ 2 / ρ; positivity
  rw [proximalMap_sqLoss_eq hτ (c - a), l2ProxScalar_def]
  have hden1 : 2 * w ^ 2 + ρ ≠ 0 := by positivity
  have hden2 : 1 + 2 * (w ^ 2 / ρ) ≠ 0 := by positivity
  change (2 * w ^ 2 * a + ρ * c) / (2 * w ^ 2 + ρ) = a + (c - a) / (1 + 2 * (w ^ 2 / ρ))
  field_simp [hρ.ne', hden1, hden2]
  ring

/-- Repaired scalar Huber proximal update minimizing
`t ↦ huber δ (w * (t - a)) + (ρ / 2) * (t - c) ^ 2` for all `w ≥ 0`, `ρ > 0`, and `δ ≥ 0`
(including `w = 0`). -/
noncomputable def huberProxScalar (w ρ δ a c : ℝ) : ℝ :=
  if w * |c - a| ≤ (1 + w ^ 2 / ρ) * δ then (w ^ 2 * a + ρ * c) / (w ^ 2 + ρ)
  else if (1 + w ^ 2 / ρ) * δ < w * (c - a) then c - (w / ρ) * δ
  else c + (w / ρ) * δ

/-- Definitional unfolding of `huberProxScalar`. -/
theorem huberProxScalar_def (w ρ δ a c : ℝ) :
    huberProxScalar w ρ δ a c =
      if w * |c - a| ≤ (1 + w ^ 2 / ρ) * δ then (w ^ 2 * a + ρ * c) / (w ^ 2 + ρ)
      else if (1 + w ^ 2 / ρ) * δ < w * (c - a) then c - (w / ρ) * δ
      else c + (w / ρ) * δ := by rfl

/-- At zero confidence weight `w = 0` (`0 < ρ`), `huberProxScalar` reduces directly to `c`. -/
theorem huberProxScalar_zero_weight {ρ : ℝ} (hρ : 0 < ρ) (δ a c : ℝ) :
    huberProxScalar 0 ρ δ a c = c := by
  rw [huberProxScalar_def]
  split_ifs <;> simp [hρ.ne']

private lemma huberProxScalar_stationarity {w ρ δ : ℝ} (hw : 0 ≤ w) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (a c : ℝ) :
    w * Optimization.huberDeriv δ (w * (huberProxScalar w ρ δ a c - a)) +
      ρ * (huberProxScalar w ρ δ a c - c) = 0 := by
  have hwr_pos : 0 < 1 + w ^ 2 / ρ := by positivity
  have hwp_pos : 0 < w ^ 2 + ρ := by positivity
  rw [huberProxScalar_def]
  split_ifs with h1 h2
  · have harg : w * ((w ^ 2 * a + ρ * c) / (w ^ 2 + ρ) - a) =
        w * (c - a) / (1 + w ^ 2 / ρ) := by
      field_simp [hρ.ne', hwr_pos.ne', hwp_pos.ne']
      ring
    have habs : |w * ((w ^ 2 * a + ρ * c) / (w ^ 2 + ρ) - a)| ≤ δ := by
      rw [harg, abs_div, abs_mul, abs_of_nonneg hw, abs_of_pos hwr_pos, div_le_iff₀ hwr_pos,
        mul_comm δ]
      exact h1
    rw [Optimization.huberDeriv_of_abs_le habs]
    field_simp [hwp_pos.ne']
    ring
  · have hge : δ ≤ w * (c - (w / ρ) * δ - a) := by
      have hrew : w * (c - (w / ρ) * δ - a) = w * (c - a) - (w ^ 2 / ρ) * δ := by ring
      linarith
    rw [Optimization.huberDeriv_of_le hδ hge]
    field_simp [hρ.ne']
    ring
  · have hgt : (1 + w ^ 2 / ρ) * δ < |w * (c - a)| := by
      rw [abs_mul, abs_of_nonneg hw]
      exact not_le.mp h1
    have hneg : w * (c - a) < -((1 + w ^ 2 / ρ) * δ) := by
      rcases lt_abs.mp hgt with hp | hn
      · exact absurd hp h2
      · linarith
    have hle : w * (c + (w / ρ) * δ - a) ≤ -δ := by
      have hrew : w * (c + (w / ρ) * δ - a) = w * (c - a) + (w ^ 2 / ρ) * δ := by ring
      linarith
    rw [Optimization.huberDeriv_of_le_neg hδ hle]
    field_simp [hρ.ne']
    ring

/-- Strong-convexity quadratic gap for `huberProxScalar` when `0 ≤ w`, `0 < ρ`, and `0 ≤ δ`. -/
theorem huberProxScalar_gap {w ρ δ : ℝ} (hw : 0 ≤ w) (hρ : 0 < ρ) (hδ : 0 ≤ δ) (a c s : ℝ) :
    Optimization.huber δ (w * (huberProxScalar w ρ δ a c - a)) +
        (ρ / 2) * (huberProxScalar w ρ δ a c - c) ^ 2 +
        (ρ / 2) * (s - huberProxScalar w ρ δ a c) ^ 2 ≤
      Optimization.huber δ (w * (s - a)) + (ρ / 2) * (s - c) ^ 2 := by
  set tStar := huberProxScalar w ρ δ a c
  have htan := (Optimization.convexOn_huber hδ).add_inner_le_of_hasFDerivAt
    ((Optimization.hasLipschitzGrad_huber hδ).hasFDerivAt (w * (tStar - a))) (w * (s - a))
  simp only [RCLike.inner_apply, conj_trivial] at htan
  have hconv : 0 ≤ Optimization.huber δ (w * (s - a)) -
      Optimization.huber δ (w * (tStar - a)) -
      w * Optimization.huberDeriv δ (w * (tStar - a)) * (s - tStar) := by
    have hdiff : w * (s - a) - w * (tStar - a) = w * (s - tStar) := by ring
    rw [hdiff] at htan
    have hmul : w * (s - tStar) * Optimization.huberDeriv δ (w * (tStar - a)) =
        w * Optimization.huberDeriv δ (w * (tStar - a)) * (s - tStar) := by ring
    linarith
  have hstat := huberProxScalar_stationarity hw hρ hδ a c
  have hstat' :
      (w * Optimization.huberDeriv δ (w * (tStar - a)) + ρ * (tStar - c)) * (s - tStar) = 0 := by
    rw [show tStar = huberProxScalar w ρ δ a c from rfl, hstat, zero_mul]
  have hid : Optimization.huber δ (w * (s - a)) + (ρ / 2) * (s - c) ^ 2 -
      (Optimization.huber δ (w * (tStar - a)) + (ρ / 2) * (tStar - c) ^ 2 +
        (ρ / 2) * (s - tStar) ^ 2) =
      (Optimization.huber δ (w * (s - a)) - Optimization.huber δ (w * (tStar - a)) -
        w * Optimization.huberDeriv δ (w * (tStar - a)) * (s - tStar)) +
      (w * Optimization.huberDeriv δ (w * (tStar - a)) + ρ * (tStar - c)) * (s - tStar) := by
    ring
  change _ ≤ _
  linarith [hid, hconv, hstat']

/-- Unique global optimality of `huberProxScalar` for the scalar Huber proximal objective
(`0 ≤ w`, `0 < ρ`, `0 ≤ δ`). -/
theorem isMin_huberProxScalar_iff {w ρ δ : ℝ} (hw : 0 ≤ w) (hρ : 0 < ρ) (hδ : 0 ≤ δ)
    (a c t : ℝ) :
    (∀ s : ℝ, Optimization.huber δ (w * (t - a)) + (ρ / 2) * (t - c) ^ 2 ≤
        Optimization.huber δ (w * (s - a)) + (ρ / 2) * (s - c) ^ 2) ↔
      t = huberProxScalar w ρ δ a c := by
  constructor
  · intro hmin
    have hgap := huberProxScalar_gap hw hρ hδ a c t
    have hle := hmin (huberProxScalar w ρ δ a c)
    have hsq_nonpos : (ρ / 2) * (t - huberProxScalar w ρ δ a c) ^ 2 ≤ 0 := by linarith
    have hsq_le : (t - huberProxScalar w ρ δ a c) ^ 2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq_nonpos (half_pos hρ)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _)))
  · rintro rfl s
    have hgap := huberProxScalar_gap hw hρ hδ a c s
    have hnonneg : 0 ≤ (ρ / 2) * (s - huberProxScalar w ρ δ a c) ^ 2 := by positivity
    linarith

/-- Closed-form `TauCeti.proximalMap` for `Optimization.huber δ` (`0 ≤ δ`, `0 < τ`). -/
theorem proximalMap_huber_eq {δ : ℝ} (hδ : 0 ≤ δ) {τ : ℝ≥0} (hτ : 0 < τ) (x : ℝ) :
    TauCeti.proximalMap (fun s : ℝ ↦ (Optimization.huber δ s : EReal)) τ x =
      if |x| ≤ (1 + (τ : ℝ)) * δ then x / (1 + (τ : ℝ))
      else if (1 + (τ : ℝ)) * δ < x then x - (τ : ℝ) * δ
      else x + (τ : ℝ) * δ := by
  have hτ_pos : (0 : ℝ) < τ := NNReal.coe_pos.2 hτ
  have hcont : Continuous (Optimization.huber δ) :=
    continuous_iff_continuousAt.mpr fun s ↦ (Optimization.hasDerivAt_huber hδ s).continuousAt
  refine eq_proximalMap_coe_of_forall_add_le (Optimization.convexOn_huber hδ) hcont hτ fun y ↦ ?_
  set p : ℝ :=
    if |x| ≤ (1 + (τ : ℝ)) * δ then x / (1 + (τ : ℝ))
    else if (1 + (τ : ℝ)) * δ < x then x - (τ : ℝ) * δ
    else x + (τ : ℝ) * δ
  have hp_eq : p = huberProxScalar 1 (τ : ℝ)⁻¹ δ 0 x := by
    simp only [p, huberProxScalar_def, one_pow, div_inv_eq_mul, one_mul, sub_zero, mul_zero,
      zero_add]
    split_ifs
    · have hden1 : 1 + (τ : ℝ) ≠ 0 := by positivity
      have hden2 : 1 + (τ : ℝ)⁻¹ ≠ 0 := by positivity
      rw [div_eq_div_iff hden1 hden2]
      have hc : (τ : ℝ) * (τ : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hτ_pos.ne'
      have hmul : x * (1 + (τ : ℝ)⁻¹) * (τ : ℝ) = (τ : ℝ)⁻¹ * x * (1 + (τ : ℝ)) * (τ : ℝ) := by
        linear_combination -x * (τ : ℝ) * hc
      exact mul_right_cancel₀ hτ_pos.ne' hmul
    · rfl
    · rfl
  have hstat := huberProxScalar_stationarity zero_le_one (inv_pos.mpr hτ_pos) hδ 0 x
  rw [← hp_eq, sub_zero, one_mul, one_mul] at hstat
  have hinv : (τ : ℝ)⁻¹ * (x - p) = Optimization.huberDeriv δ p := by linarith
  have htan := (Optimization.convexOn_huber hδ).add_inner_le_of_hasFDerivAt
    ((Optimization.hasLipschitzGrad_huber hδ).hasFDerivAt p) y
  simp only [RCLike.inner_apply, conj_trivial] at htan
  rw [hinv, mul_comm (Optimization.huberDeriv δ p)]
  exact htan

/-- Characterization of `huberProxScalar` via `TauCeti.proximalMap` for `0 < w`, `0 < ρ`, and
`0 ≤ δ`: `a + w⁻¹ * prox_{(w^2/ρ) φ_δ}(w * (c - a))`. -/
theorem huberProxScalar_eq_add_div_proximalMap {w ρ δ : ℝ} (hw : 0 < w) (hρ : 0 < ρ)
    (hδ : 0 ≤ δ) (a c : ℝ) :
    huberProxScalar w ρ δ a c =
      a + w⁻¹ * TauCeti.proximalMap (fun s : ℝ ↦ (Optimization.huber δ s : EReal))
        ⟨w ^ 2 / ρ, by positivity⟩ (w * (c - a)) := by
  have hτ : (0 : ℝ≥0) < ⟨w ^ 2 / ρ, by positivity⟩ := by
    change (0 : ℝ) < w ^ 2 / ρ; positivity
  rw [proximalMap_huber_eq hδ hτ (w * (c - a)), huberProxScalar_def]
  have habs_eq : |w * (c - a)| = w * |c - a| := by rw [abs_mul, abs_of_pos hw]
  change (if w * |c - a| ≤ (1 + w ^ 2 / ρ) * δ then (w ^ 2 * a + ρ * c) / (w ^ 2 + ρ)
      else if (1 + w ^ 2 / ρ) * δ < w * (c - a) then c - (w / ρ) * δ else c + (w / ρ) * δ) =
    a + w⁻¹ * (if |w * (c - a)| ≤ (1 + w ^ 2 / ρ) * δ then w * (c - a) / (1 + w ^ 2 / ρ)
      else if (1 + w ^ 2 / ρ) * δ < w * (c - a) then w * (c - a) - (w ^ 2 / ρ) * δ
      else w * (c - a) + (w ^ 2 / ρ) * δ)
  rw [habs_eq]
  split_ifs with h1 h2
  · have hden1 : w ^ 2 + ρ ≠ 0 := by positivity
    have hden2 : 1 + w ^ 2 / ρ ≠ 0 := by positivity
    field_simp [hw.ne', hρ.ne', hden1, hden2]
    ring
  · field_simp [hw.ne', hρ.ne']
    ring
  · field_simp [hw.ne', hρ.ne']
    ring

end ScalarProximal

end Papers.arxiv_2512_11695
