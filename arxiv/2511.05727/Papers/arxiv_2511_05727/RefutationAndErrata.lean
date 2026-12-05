module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kirone Mallick, Gabriel Téllez, Frédéric
   van Wijland, "Weakly universal dynamical correlations between eigenvalues of large random
   matrices", arXiv:2511.05727 (v1), https://arxiv.org/abs/2511.05727. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2511_05727.Defs
public import Papers.arxiv_2511_05727.EquilibriumContour
public import Papers.arxiv_2511_05727.StaticsAndBurgers

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Refutations of Counterterm Neglect and Eq. (3)/(55) (`arXiv:2511.05727v1`)

Formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of:

1. **Standing-hypothesis non-vacuity** (`quartic_standing_hypotheses_inhabited`) for the even
   quartic potential `V(λ) = λ^4 / 4`.
2. **Counterterm non-vanishing & moment conservation** (`Eqs. (44), (52)`, `mainNPB.tex:405,
   446–450, 495`), including continuous-time impossibility of `δm₁(t) = 0` on `(0, ε)`.
3. **Refutations of the central dynamical resolvent claim (`Eqs. (3), (55)`, `mainNPB.tex:184,
   485`) for `n = 4`** at both `t = 0` and `t > 0` (PDE residual in `Eq. (44)`, dual `z'`-variable
   PDE residual, and `z ↔ z'` symmetry breaking). See `QuarticFlowRefutation.lean` for
   finite-time blowup poles and an explicit local analytic quartic characteristic flow witness.

## Source correspondence

`mainNPB.tex` (v1, compiled lines 1–784).
-/

public section

namespace Papers.arxiv_2511_05727

open Asymptotics Bornology Complex Filter MeasureTheory Polynomial Set
open scoped BigOperators Real Topology

private lemma ev_norm_gt (R : ℝ) : ∀ᶠ z : ℂ in cobounded ℂ, R < ‖z‖ :=
  tendsto_norm_cobounded_atTop.eventually_gt_atTop R

private lemma ofReal_ne0 {r : ℝ} (hr : r ≠ 0) : (r : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hr

private lemma ofReal_mul_notMem_Icc_of_gt {a c : ℝ} (ha : 0 < a) (hc : 1 < c) :
    ((c * a : ℝ) : ℂ) ∉ Complex.ofReal '' Set.Icc (-a) a := by
  rintro ⟨x, hx, hx_eq⟩
  have hre := congrArg Complex.re hx_eq
  simp only [Complex.ofReal_re] at hre
  nlinarith [hx.1, hx.2]

private lemma ofReal_gt_notMem_Icc {a x : ℝ} (hx : a < x) :
    (x : ℂ) ∉ Complex.ofReal '' Set.Icc (-a) a := by
  rintro ⟨y, hy, hy_eq⟩
  have hre := congrArg Complex.re hy_eq
  simp only [Complex.ofReal_re] at hre
  linarith [hy.2]

private lemma notMem_Icc_of_norm_gt {a : ℝ} {z : ℂ} (hz : a < ‖z‖) :
    z ∉ Complex.ofReal '' Set.Icc (-a) a := by
  rintro ⟨x, hx, rfl⟩
  rw [Complex.norm_real, Real.norm_eq_abs] at hz
  linarith [abs_le.mpr hx]

private lemma eval_quarticQ_complex (a : ℝ) (w : ℂ) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval w = w ^ 2 + (a : ℂ) ^ 2 / 2 := by
  rw [quarticQ_def]
  simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C]

private lemma hasDerivAt_quarticQ_complex (a : ℝ) (w : ℂ) :
    HasDerivAt (fun z : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval z) (2 * w) w := by
  have hd : HasDerivAt (fun z : ℂ ↦ z ^ 2 + (a : ℂ) ^ 2 / 2) (2 * w) w := by
    simpa using (hasDerivAt_pow 2 w).add_const ((a : ℂ) ^ 2 / 2)
  exact hd.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ eval_quarticQ_complex a z)

private lemma quarticQ_ne_zero_of_gt {a x : ℝ} (ha : 0 < a) :
    ((quarticQ a).map (algebraMap ℝ ℂ)).eval (x : ℂ) ≠ 0 := by
  rw [eval_quarticQ_complex]
  have hpos : 0 < x ^ 2 + a ^ 2 / 2 := by positivity
  exact_mod_cast hpos.ne'

/-- Physical-sheet branch normalization `cutSqrt a Z / Z → 1` as `Z → ∞` along `cobounded ℂ`. -/
theorem tendsto_cutSqrt_div_id_cobounded {a : ℝ} (ha : 0 < a) :
    Tendsto (fun Z : ℂ ↦ cutSqrt a Z / Z) (cobounded ℂ) (𝓝 1) := by
  have hinv : Tendsto (fun Z : ℂ ↦ (joukowskyOuter (Z / (a : ℂ)))⁻¹) (cobounded ℂ) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.mono (ev_norm_gt a) fun Z hZ ↦ ?_)
      (tendsto_inv_atTop_zero.comp (by
        simpa [sub_eq_add_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
          (Tendsto.const_mul_atTop (div_pos two_pos ha)
            (tendsto_norm_cobounded_atTop (E := ℂ))).atTop_add tendsto_const_nhds :
          Tendsto (fun Z : ℂ ↦ 2 * ‖Z‖ / a - 1) (cobounded ℂ) atTop))
    set u := joukowskyOuter (Z / (a : ℂ))
    have hj : 2 * (Z / (a : ℂ)) = u + u⁻¹ := by
      have hju := joukowsky_joukowskyOuter (Z / (a : ℂ))
      rw [Complex.joukowsky_def] at hju
      dsimp [u]
      linear_combination -2 * hju
    have hnorm := (norm_add_le u u⁻¹).trans (add_le_add_right ((norm_inv u).symm ▸
      inv_le_one_of_one_le₀ (one_le_norm_joukowskyOuter _)) ‖u‖)
    rw [← hj, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg ha.le,
      norm_ofNat, ← mul_div_assoc] at hnorm
    exact (norm_inv u).symm ▸ inv_anti₀ (by rw [sub_pos, lt_div_iff₀ ha]; linarith) (by linarith)
  have hrat : Tendsto (fun Z : ℂ ↦ (1 - (joukowskyOuter (Z / (a : ℂ)))⁻¹ ^ 2) /
      (1 + (joukowskyOuter (Z / (a : ℂ)))⁻¹ ^ 2)) (cobounded ℂ) (𝓝 1) := by
    convert ((tendsto_const_nhds (x := (1 : ℂ))).sub (hinv.pow 2)).div
      ((tendsto_const_nhds (x := (1 : ℂ))).add (hinv.pow 2)) (by norm_num) using 2
    norm_num
  refine hrat.congr' (Eventually.mono (ev_norm_gt a) fun Z hZ ↦ ?_)
  dsimp only
  set u := joukowskyOuter (Z / (a : ℂ))
  have hu0 : u ≠ 0 := joukowskyOuter_ne_zero _
  have hjZ : Z = (a : ℂ) * ((u + u⁻¹) / 2) := by
    have hju := joukowsky_joukowskyOuter (Z / (a : ℂ))
    rw [Complex.joukowsky_def] at hju
    rw [hju, mul_div_cancel₀ _ (ofReal_ne0 ha.ne')]
  have hu_sq : u + u⁻¹ ≠ 0 := fun h0 ↦ (norm_pos_iff.mp (ha.trans hZ)) (by
    rw [hjZ, h0, zero_div, mul_zero])
  have hu2 : u ^ 2 + 1 ≠ 0 := fun h0 ↦ hu_sq (by
    rw [show u + u⁻¹ = u⁻¹ * (u ^ 2 + 1) by field_simp [hu0], h0, mul_zero])
  rw [show (1 - u⁻¹ ^ 2) / (1 + u⁻¹ ^ 2) =
      ((a : ℂ) * (u - u⁻¹) / 2) / ((a : ℂ) * ((u + u⁻¹) / 2)) from by
    rw [inv_pow]; field_simp [ofReal_ne0 ha.ne', hu0, hu_sq, hu2], ← hjZ, cutSqrt_def]

/-! ### Part A: Standing-Hypothesis Non-Vacuity Witness -/

/-- Non-vacuity witness for all §1–§2 standing and local hypotheses of `mainNPB.tex` using
the even quartic potential `V(λ) = λ^4 / 4` (`Vp = X^3`, `Q = quarticQ quarticEdge`),
`β = 2` (GUE), `N = 2`, `t = 1`, `z = 2 * a`, `z' = 3 * a`. -/
theorem quartic_standing_hypotheses_inhabited :
    ∃ (β : ℝ) (N : ℕ) (t : ℝ) (z z' : ℂ),
      IsOneCutEquilibrium (Polynomial.X ^ 3) (quarticQ quarticEdge)
        (Polynomial.X ^ 2 + Polynomial.C (Real.sqrt (8 / 27))) quarticEdge ∧
      (∀ x : ℝ, ((-x) ^ 4 / 4 : ℝ) = x ^ 4 / 4 ∧
        HasDerivAt (fun y : ℝ ↦ y ^ 4 / 4) ((Polynomial.X ^ 3 : ℝ[X]).eval x) x) ∧
      0 < β ∧ 0 < N ∧ 0 < t ∧
      z ∉ Complex.ofReal '' Set.Icc (-quarticEdge) quarticEdge ∧
      z' ∉ Complex.ofReal '' Set.Icc (-quarticEdge) quarticEdge ∧
      z ≠ z' ∧ z ≠ -z' ∧
      ((quarticQ quarticEdge).map (algebraMap ℝ ℂ)).eval z ≠ 0 ∧
      ((quarticQ quarticEdge).map (algebraMap ℝ ℂ)).eval z' ≠ 0 := by
  refine ⟨2, 2, 1, ((2 * quarticEdge : ℝ) : ℂ), ((3 * quarticEdge : ℝ) : ℂ),
    isOneCutEquilibrium_quartic, fun x ↦ ⟨by ring, ?_⟩, by norm_num, by norm_num, by norm_num,
    ofReal_mul_notMem_Icc_of_gt quarticEdge_pos (by norm_num),
    ofReal_mul_notMem_Icc_of_gt quarticEdge_pos (by norm_num), ?_, ?_,
    quarticQ_ne_zero_of_gt quarticEdge_pos,
    quarticQ_ne_zero_of_gt quarticEdge_pos⟩
  · simpa using ((hasDerivAt_pow 4 x).div_const 4).congr_deriv (by ring)
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.ofReal_re] at hre
    linarith [quarticEdge_pos]
  · intro h
    have hre := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    linarith [quarticEdge_pos]

/-! ### Part B.1: Non-Vanishing of Counterterm `P_Γ` and Moment Conservation -/

/-- Exact asymptotic first-moment limit of `Γ_eq(Z, z')` along `cobounded ℂ`:
`Z^2 Γ_eq(Z, z') → (β N^2)⁻¹ * (z' / √(z'^2 - a^2) - 1)`. -/
theorem tendsto_sq_mul_eqResolventCorr_cobounded (β N : ℝ) {a : ℝ} (ha : 0 < a) {z' : ℂ}
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) :
    Tendsto (fun Z : ℂ ↦ Z ^ 2 * eqResolventCorr β N a Z z') (cobounded ℂ)
      (𝓝 (((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1))) := by
  have hcz' : cutSqrt a z' ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz'
  have hcs := tendsto_cutSqrt_div_id_cobounded ha
  have h1 : Tendsto (fun Z : ℂ ↦ (a : ℂ) ^ 2 / Z) (cobounded ℂ) (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv₀_cobounded.const_mul ((a : ℂ) ^ 2))
  have hnum : Tendsto (fun Z : ℂ ↦
      ((a : ℂ) ^ 2 / Z - z' + (cutSqrt a Z / Z) * cutSqrt a z')) (cobounded ℂ)
      (𝓝 (0 - z' + 1 * cutSqrt a z')) :=
    (h1.sub tendsto_const_nhds).add (hcs.mul_const (cutSqrt a z'))
  have hsub : Tendsto (fun Z : ℂ ↦ 1 - z' / Z) (cobounded ℂ) (𝓝 (1 - 0)) := by
    have hz1 : Tendsto (fun Z : ℂ ↦ z' / Z) (cobounded ℂ) (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv₀_cobounded.const_mul z')
    exact tendsto_const_nhds.sub hz1
  have hden : Tendsto (fun Z : ℂ ↦ (cutSqrt a Z / Z) * cutSqrt a z' * (1 - z' / Z) ^ 2)
      (cobounded ℂ) (𝓝 (1 * cutSqrt a z' * (1 - 0) ^ 2)) :=
    ((hcs.mul_const (cutSqrt a z')).mul (hsub.pow 2))
  have hquot : Tendsto (fun Z : ℂ ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
      (((a : ℂ) ^ 2 / Z - z' + (cutSqrt a Z / Z) * cutSqrt a z') /
        ((cutSqrt a Z / Z) * cutSqrt a z' * (1 - z' / Z) ^ 2))) (cobounded ℂ)
      (𝓝 (-((β * N ^ 2 : ℝ) : ℂ)⁻¹ * ((0 - z' + 1 * cutSqrt a z') /
        (1 * cutSqrt a z' * (1 - 0) ^ 2)))) :=
    tendsto_const_nhds.mul (hnum.div hden (by simpa using hcz'))
  have heq : -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * ((0 - z' + 1 * cutSqrt a z') /
      (1 * cutSqrt a z' * (1 - 0) ^ 2)) =
      ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) := by
    field_simp [hcz']; ring
  rw [heq] at hquot
  refine hquot.congr' (Eventually.mono ((ev_norm_gt 0).and (ev_norm_gt ‖z'‖))
    fun Z ⟨hZ0, hZz'⟩ ↦ ?_)
  dsimp only
  have hZne : Z ≠ 0 := norm_pos_iff.mp hZ0
  have hZsub : Z - z' ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [h] at hZz'; exact hZz'.false
  rw [eqResolventCorr_def]
  by_cases hcz : cutSqrt a Z = 0
  · simp [hcz]
  · field_simp [hZne, hZsub, hcz, hcz']

/-- The equal-time first-moment limit `lim_{Z→∞} Z^2 Γ_eq(Z, z')` is strictly nonzero for every
`0 < β`, `0 < N`, `0 < a`, and `z' ∈ ℂ \ [-a, a]`, refuting `P_Γ(z) = const` at `t = 0^+`. -/
theorem eqResolventCorr_firstMoment_ne_zero {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a)
    {z' : ℂ} (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) :
    ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) ≠ 0 := by
  have hc0 : ((β * N ^ 2 : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (ofReal_ne0 (mul_pos hβ (pow_pos hN 2)).ne')
  refine mul_ne_zero hc0 ?_
  have hcz' : cutSqrt a z' ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz'
  intro hsub
  have hdiv : z' / cutSqrt a z' = 1 := sub_eq_zero.mp hsub
  have hzeq : z' = cutSqrt a z' := (div_eq_one_iff_eq hcz').mp hdiv
  have hsq : z' ^ 2 = z' ^ 2 - (a : ℂ) ^ 2 := by
    calc z' ^ 2 = cutSqrt a z' ^ 2 := by rw [← hzeq]
      _ = z' ^ 2 - (a : ℂ) ^ 2 := cutSqrt_sq ha.ne' z'
  have ha0 : (a : ℂ) ^ 2 = 0 := by linear_combination hsq
  exact (ofReal_ne0 ha.ne') (sq_eq_zero_iff.mp ha0)

/-- Concrete evaluation at `β = 2, N = 2, a = quarticEdge, z' = 2 * a`:
`lim_{Z→∞} Z^2 Γ_eq(Z, 2a) = 8⁻¹ * (2 / √3 - 1) ≠ 0`. -/
theorem eqResolventCorr_firstMoment_quartic_concrete :
    ((2 * (2 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ *
        (((2 * quarticEdge : ℝ) : ℂ) / cutSqrt quarticEdge ((2 * quarticEdge : ℝ) : ℂ) - 1) =
      (8 : ℂ)⁻¹ * ((2 / Real.sqrt 3 - 1 : ℝ) : ℂ) ∧
    (8 : ℂ)⁻¹ * ((2 / Real.sqrt 3 - 1 : ℝ) : ℂ) ≠ 0 := by
  have ha := quarticEdge_pos
  have hcs : cutSqrt quarticEdge ((2 * quarticEdge : ℝ) : ℂ) =
      ((Real.sqrt 3 * quarticEdge : ℝ) : ℂ) := by
    rw [cutSqrt_ofReal_gt ha (by linarith)]
    congr 1
    rw [show (2 * quarticEdge) ^ 2 - quarticEdge ^ 2 = 3 * quarticEdge ^ 2 by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq ha.le]
  rw [hcs]
  refine ⟨?_, ?_⟩
  · push_cast
    field_simp [ofReal_ne0 ha.ne', ofReal_ne0 (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
    ring
  · have hpos : (0 : ℝ) < 2 / Real.sqrt 3 - 1 := by
      rw [sub_pos, one_lt_div (Real.sqrt_pos.mpr (by norm_num))]
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    exact mul_ne_zero (inv_ne_zero (by norm_num)) (ofReal_ne0 hpos.ne')

private lemma tendsto_inv_nhdsNE_cobounded :
    Tendsto (Inv.inv : ℂ → ℂ) (𝓝[≠] 0) (cobounded ℂ) := by
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).tendsto_right_iff]
  intro r _
  have hpos : 0 < (max r 0 + 1)⁻¹ := by positivity
  filter_upwards [inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hpos))
    self_mem_nhdsWithin] with w ⟨hw_ball, hw0⟩
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  simp only [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_inv, not_le]
  rw [Metric.mem_ball, dist_zero_right] at hw_ball
  exact (le_max_left r 0).trans_lt (by
    linarith [(lt_inv_comm₀ hwn (by positivity : 0 < max r 0 + 1)).mp hw_ball])

private lemma eventually_nhds_of_eventually_cobounded {P : ℂ → Prop}
    (hP : ∀ᶠ Z : ℂ in cobounded ℂ, P Z) :
    ∀ᶠ Z : ℂ in cobounded ℂ, ∀ᶠ w : ℂ in 𝓝 Z, P w := by
  rw [(Metric.hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff] at hP ⊢
  rcases hP with ⟨r, _, hr⟩
  refine ⟨r, trivial, fun Z hZ ↦ ?_⟩
  exact Filter.mem_of_superset (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hZ)
    fun _ hw ↦ hr hw

/-- Exact moment conservation law `deriv δm₁ t₀ = -δm₃ t₀` for any quartic PDE solution `Γ`
(`Eq. (44)`, `mainNPB.tex:405`) whose inverse-coordinate profile `w ↦ w⁻² Γ(t₀, w⁻¹)` is analytic
at `w = 0` with Taylor expansion `δm₁ t₀ + δm₂ t₀ * w + δm₃ t₀ * w^2 + O(w^3)`. -/
theorem quartic_moment_conservation_eq44 {a t₀ : ℝ} (ha : 0 < a)
    {Γ : ℝ → ℂ → ℂ} {δm₁ δm₂ δm₃ : ℝ → ℂ} {Φ : ℂ → ℂ}
    (hΦ_an : AnalyticAt ℂ Φ 0)
    (hΦ_eq : ∀ᶠ w : ℂ in 𝓝[≠] 0, Φ w = (w⁻¹) ^ 2 * Γ t₀ w⁻¹)
    (hΦ0 : Φ 0 = δm₁ t₀)
    (hΦ1 : deriv Φ 0 = δm₂ t₀)
    (hΦ2 : deriv (deriv Φ) 0 = 2 * δm₃ t₀)
    (hpde : ∀ᶠ Z : ℂ in cobounded ℂ,
      linearizedResolventPdeResidual (quarticQ a) a
        (fun t w ↦ w * δm₁ t + δm₂ t) Γ t₀ Z = 0)
    (hdt : Tendsto (fun Z : ℂ ↦ Z ^ 2 * deriv (fun s ↦ Γ s Z) t₀)
      (cobounded ℂ) (𝓝 (deriv δm₁ t₀))) :
    deriv δm₁ t₀ = -δm₃ t₀ := by
  let S₀ : ℂ → ℂ := fun w ↦ if w = 0 then 1 else w * cutSqrt a w⁻¹
  have hS₀_cont : ContinuousAt S₀ 0 := by
    have hlim : Tendsto (fun w : ℂ ↦ cutSqrt a w⁻¹ / w⁻¹) (𝓝[≠] 0) (𝓝 1) :=
      (tendsto_cutSqrt_div_id_cobounded ha).comp tendsto_inv_nhdsNE_cobounded
    have hlim' : Tendsto S₀ (𝓝[≠] 0) (𝓝 1) := by
      refine hlim.congr' (Eventually.mono self_mem_nhdsWithin fun w hw ↦ ?_)
      simp only [S₀, Set.mem_singleton_iff] at hw ⊢
      simp only [hw, ↓reduceIte, div_inv_eq_mul, mul_comm]
    rw [ContinuousAt, show S₀ 0 = 1 by simp [S₀], Metric.tendsto_nhds]
    intro ε hε
    have hlim'' := (Metric.tendsto_nhds.mp hlim') ε hε
    rw [eventually_nhdsWithin_iff] at hlim''
    filter_upwards [hlim''] with w hw
    by_cases hw0 : w = 0
    · subst hw0; simp [S₀, hε]
    · exact hw hw0
  have hS₀_diff : ∀ᶠ w : ℂ in 𝓝[≠] 0, DifferentiableAt ℂ S₀ w := by
    have hmem : Metric.ball (0 : ℂ) a⁻¹ \ {0} ∈ 𝓝[≠] (0 : ℂ) :=
      inter_mem (nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr ha)))
        self_mem_nhdsWithin
    filter_upwards [hmem] with w ⟨hw_ball, hw0⟩
    have hw_ne : w ≠ 0 := hw0
    have hinv_norm : a < ‖w⁻¹‖ := by
      rw [norm_inv]
      rw [Metric.mem_ball, dist_zero_right] at hw_ball
      exact (lt_inv_comm₀ ha (norm_pos_iff.mpr hw_ne)).mpr hw_ball
    have hcut := (analyticAt_cutSqrt ha (notMem_Icc_of_norm_gt hinv_norm)).differentiableAt
    have hd_cut : DifferentiableAt ℂ (fun y : ℂ ↦ y * cutSqrt a y⁻¹) w :=
      differentiableAt_id.mul (hcut.comp w (differentiableAt_inv hw_ne))
    refine hd_cut.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hw_ne] with y hy
    simp [S₀, hy]
  have hS₀_an : AnalyticAt ℂ S₀ 0 :=
    Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hS₀_diff hS₀_cont
  have hS₀_sq : ∀ w : ℂ, S₀ w ^ 2 = 1 - (a : ℂ) ^ 2 * w ^ 2 := by
    intro w
    by_cases hw : w = 0
    · simp [S₀, hw]
    · simp only [S₀, hw, ↓reduceIte, mul_pow, cutSqrt_sq ha.ne']
      field_simp [hw]
  have hS₀_0 : S₀ 0 = 1 := by simp [S₀]
  have hS₀_1 : deriv S₀ 0 = 0 := by
    have hd : HasDerivAt (fun w : ℂ ↦ S₀ w ^ 2) (2 * S₀ 0 * deriv S₀ 0) 0 := by
      simpa using (hS₀_an.differentiableAt.hasDerivAt.fun_pow 2)
    have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - (a : ℂ) ^ 2 * w ^ 2) 0 0 := by
      simpa using (hasDerivAt_const (0 : ℂ) (1 : ℂ)).fun_sub
        ((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((a : ℂ) ^ 2))
    have heq := (hd.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ (hS₀_sq w).symm)).unique hd2
    rw [hS₀_0] at heq
    linear_combination heq / 2
  have hS₀_2 : deriv (deriv S₀) 0 = -((a : ℂ) ^ 2) := by
    have hd1_eq : deriv (fun w : ℂ ↦ S₀ w ^ 2) =ᶠ[𝓝 0] fun w : ℂ ↦ 2 * S₀ w * deriv S₀ w := by
      filter_upwards [hS₀_an.eventually_analyticAt] with w hw
      exact (hw.differentiableAt.hasDerivAt.fun_pow 2).deriv.trans (by ring)
    have hd1_rhs : deriv (fun w : ℂ ↦ 1 - (a : ℂ) ^ 2 * w ^ 2) =
        fun w : ℂ ↦ -2 * (a : ℂ) ^ 2 * w := funext fun w ↦ by
      rw [((hasDerivAt_const w (1 : ℂ)).fun_sub
        ((hasDerivAt_pow 2 w).const_mul ((a : ℂ) ^ 2))).deriv]
      ring
    have h2S : ∀ᶠ w : ℂ in 𝓝 0, -2 * (a : ℂ) ^ 2 * w = 2 * S₀ w * deriv S₀ w := by
      filter_upwards [hd1_eq] with w hw
      rw [← hw, funext hS₀_sq, hd1_rhs]
    have hdL : HasDerivAt (fun w : ℂ ↦ 2 * S₀ w * deriv S₀ w)
        (2 * S₀ 0 * deriv (deriv S₀) 0) 0 := by
      have ha1 := (hS₀_an.differentiableAt.hasDerivAt.const_mul 2).fun_mul
        hS₀_an.deriv.differentiableAt.hasDerivAt
      simpa [hS₀_1] using ha1
    have hdR : HasDerivAt (fun w : ℂ ↦ -2 * (a : ℂ) ^ 2 * w) (-2 * (a : ℂ) ^ 2) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_mul (-2 * (a : ℂ) ^ 2)).congr_deriv (by ring)
    have heq := (hdL.congr_of_eventuallyEq h2S).unique hdR
    rw [hS₀_0] at heq
    linear_combination heq / 2
  let Q₀ : ℂ → ℂ := fun w ↦ (1 + (a : ℂ) ^ 2 / 2 * w ^ 2) * S₀ w
  have hQ₀_an : AnalyticAt ℂ Q₀ 0 :=
    (analyticAt_const.add (analyticAt_const.mul (analyticAt_id.pow 2))).mul hS₀_an
  have hQ₀_0 : Q₀ 0 = 1 := by simp [Q₀, hS₀_0]
  have hQ₀_1 : deriv Q₀ 0 = 0 := by
    have hd := (((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((a : ℂ) ^ 2 / 2)).const_add 1).fun_mul
      hS₀_an.differentiableAt.hasDerivAt
    simpa [Q₀, hS₀_0, hS₀_1] using hd.deriv
  have hQ₀_2 : deriv (deriv Q₀) 0 = 0 := by
    have h1 : deriv Q₀ =ᶠ[𝓝 0] fun w ↦ (a : ℂ) ^ 2 * w * S₀ w +
        (1 + (a : ℂ) ^ 2 / 2 * w ^ 2) * deriv S₀ w := by
      filter_upwards [hS₀_an.eventually_analyticAt] with w hw
      exact ((((hasDerivAt_pow 2 w).const_mul ((a : ℂ) ^ 2 / 2)).const_add 1).fun_mul
        hw.differentiableAt.hasDerivAt).deriv |>.trans (by ring)
    have hd2 : HasDerivAt (fun w ↦ (a : ℂ) ^ 2 * w * S₀ w +
        (1 + (a : ℂ) ^ 2 / 2 * w ^ 2) * deriv S₀ w) 0 0 := by
      have ha_d := ((hasDerivAt_id' (0 : ℂ)).const_mul ((a : ℂ) ^ 2)).fun_mul
        hS₀_an.differentiableAt.hasDerivAt
      have hb_d := (((hasDerivAt_pow 2 (0 : ℂ)).const_mul ((a : ℂ) ^ 2 / 2)).const_add 1).fun_mul
        hS₀_an.deriv.differentiableAt.hasDerivAt
      convert ha_d.fun_add hb_d using 1
      simp [hS₀_0, hS₀_1, hS₀_2]
    exact (hd2.congr_of_eventuallyEq h1).deriv
  let G : ℂ → ℂ := fun w ↦ Q₀ w * Φ w - (δm₁ t₀ + δm₂ t₀ * w)
  have hG_an : AnalyticAt ℂ G 0 :=
    (hQ₀_an.mul hΦ_an).sub (analyticAt_const.add (analyticAt_const.mul analyticAt_id))
  have hG0 : G 0 = 0 := by simp [G, hQ₀_0, hΦ0]
  have hG1 : deriv G 0 = 0 := by
    have hd := (hQ₀_an.differentiableAt.hasDerivAt.fun_mul
        hΦ_an.differentiableAt.hasDerivAt).fun_sub
      (((hasDerivAt_id' (0 : ℂ)).const_mul (δm₂ t₀)).const_add (δm₁ t₀))
    simpa [G, hQ₀_0, hQ₀_1, hΦ0, hΦ1] using hd.deriv
  have hG2 : deriv (deriv G) 0 = 2 * δm₃ t₀ := by
    have h1 : deriv G =ᶠ[𝓝 0] fun w ↦ deriv Q₀ w * Φ w + Q₀ w * deriv Φ w - δm₂ t₀ := by
      filter_upwards [hQ₀_an.eventually_analyticAt, hΦ_an.eventually_analyticAt] with w hwQ hwΦ
      exact ((hwQ.differentiableAt.hasDerivAt.fun_mul hwΦ.differentiableAt.hasDerivAt).fun_sub
        (((hasDerivAt_id' w).const_mul (δm₂ t₀)).const_add (δm₁ t₀))).deriv.trans (by ring)
    have hd2 : HasDerivAt (fun w ↦ deriv Q₀ w * Φ w + Q₀ w * deriv Φ w - δm₂ t₀)
        (2 * δm₃ t₀) 0 := by
      have ha_d :=
        hQ₀_an.deriv.differentiableAt.hasDerivAt.fun_mul hΦ_an.differentiableAt.hasDerivAt
      have hb_d :=
        hQ₀_an.differentiableAt.hasDerivAt.fun_mul hΦ_an.deriv.differentiableAt.hasDerivAt
      convert (ha_d.fun_add hb_d).sub_const (δm₂ t₀) using 1
      simp [hQ₀_0, hQ₀_1, hQ₀_2, hΦ0, hΦ1, hΦ2]
    exact (hd2.congr_of_eventuallyEq h1).deriv
  let H : ℂ → ℂ := dslope G 0
  have hH_an : AnalyticAt ℂ H 0 := hG_an.dslope 0
  have hH0 : H 0 = 0 := by dsimp only [H]; rw [dslope_same, hG1]
  have hG_eq_H : ∀ w : ℂ, G w = w * H w := fun w ↦ by
    by_cases hw : w = 0
    · simp [hw, hG0]
    · simp only [H, dslope_of_ne _ hw, slope_def_field, hG0, sub_zero]
      field_simp [hw]
  have hH1 : deriv H 0 = δm₃ t₀ := by
    have h1 : deriv G =ᶠ[𝓝 0] fun w ↦ H w + w * deriv H w := by
      filter_upwards [hH_an.eventually_analyticAt] with w hw
      have hd := ((hasDerivAt_id' w).fun_mul hw.differentiableAt.hasDerivAt).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ hG_eq_H y)
      simpa using hd.deriv
    have hd2 : HasDerivAt (fun w ↦ H w + w * deriv H w) (2 * deriv H 0) 0 := by
      have ha_d := hH_an.differentiableAt.hasDerivAt
      have hb_d := (hasDerivAt_id' (0 : ℂ)).fun_mul hH_an.deriv.differentiableAt.hasDerivAt
      convert ha_d.fun_add hb_d using 1
      simp only [one_mul, zero_mul, add_zero]; ring
    have heq := (hd2.congr_of_eventuallyEq h1).deriv
    rw [hG2] at heq
    linear_combination -heq / 2
  have hZ_eq : ∀ᶠ Z : ℂ in cobounded ℂ,
      H Z⁻¹ = ((quarticQ a).map (algebraMap ℝ ℂ)).eval Z * cutSqrt a Z * Γ t₀ Z -
        (Z * δm₁ t₀ + δm₂ t₀) := by
    have hinv_ne : Tendsto (Inv.inv : ℂ → ℂ) (cobounded ℂ) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv₀_cobounded
        (Eventually.mono (ev_norm_gt 0) fun _ h ↦ inv_ne_zero (norm_pos_iff.mp h))
    have hinv_Φ : ∀ᶠ Z : ℂ in cobounded ℂ, Φ Z⁻¹ = Z ^ 2 * Γ t₀ Z := by
      filter_upwards [hinv_ne.eventually hΦ_eq, ev_norm_gt 0] with Z hZ hZ0
      have hZne : Z ≠ 0 := norm_pos_iff.mp hZ0
      simpa [inv_inv, hZne] using hZ
    filter_upwards [hinv_Φ, ev_norm_gt 0] with Z hΦZ hZ0
    have hZne : Z ≠ 0 := norm_pos_iff.mp hZ0
    have hZinv : Z⁻¹ ≠ 0 := inv_ne_zero hZne
    have hH_val : H Z⁻¹ = Z * G Z⁻¹ := by
      have := hG_eq_H Z⁻¹
      rw [eq_comm] at this
      field_simp [hZne] at this ⊢
      linear_combination this
    rw [hH_val]
    dsimp only [G, Q₀, S₀]
    simp only [hZinv, ↓reduceIte, inv_inv, eval_quarticQ_complex, hΦZ]
    field_simp [hZne]
  have hZ_deriv : ∀ᶠ Z : ℂ in cobounded ℂ,
      Z ^ 2 * deriv (fun w ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γ t₀ w -
        (w * δm₁ t₀ + δm₂ t₀)) Z = -deriv H Z⁻¹ := by
    have hH_inv_an : ∀ᶠ Z : ℂ in cobounded ℂ, AnalyticAt ℂ H Z⁻¹ :=
      tendsto_inv₀_cobounded.eventually hH_an.eventually_analyticAt
    filter_upwards [eventually_nhds_of_eventually_cobounded hZ_eq, hH_inv_an,
      ev_norm_gt 0] with Z hZ_nhds hHZ hZ0
    have hZne : Z ≠ 0 := norm_pos_iff.mp hZ0
    have hd_comp : HasDerivAt (fun w : ℂ ↦ H w⁻¹) (-(Z ^ 2)⁻¹ * deriv H Z⁻¹) Z :=
      (hHZ.differentiableAt.hasDerivAt.comp Z (hasDerivAt_inv hZne)).congr_deriv (by ring)
    have hd_lhs := hd_comp.congr_of_eventuallyEq (hZ_nhds.mono fun _ h ↦ h.symm)
    rw [hd_lhs.deriv]
    field_simp [hZne]
  have hlim_neg : Tendsto (fun Z : ℂ ↦ Z ^ 2 * deriv (fun w ↦
      ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γ t₀ w -
        (w * δm₁ t₀ + δm₂ t₀)) Z) (cobounded ℂ) (𝓝 (-δm₃ t₀)) := by
    have hcont : Tendsto (fun Z : ℂ ↦ -deriv H Z⁻¹) (cobounded ℂ) (𝓝 (-δm₃ t₀)) := by
      rw [← hH1]
      exact hH_an.deriv.continuousAt.tendsto.neg.comp tendsto_inv₀_cobounded
    exact hcont.congr' (hZ_deriv.mono fun _ h ↦ h.symm)
  have hlim_pos : Tendsto (fun Z : ℂ ↦ Z ^ 2 * deriv (fun w ↦
      ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γ t₀ w -
        (w * δm₁ t₀ + δm₂ t₀)) Z) (cobounded ℂ) (𝓝 (deriv δm₁ t₀)) := by
    refine hdt.congr' (hpde.mono fun Z hZ ↦ ?_)
    rw [linearizedResolventPdeResidual_def, sub_eq_zero] at hZ
    rw [hZ]
  exact tendsto_nhds_unique hlim_pos hlim_neg

private lemma firstMoment_eq_of_laurent {β N a : ℝ} (ha : 0 < a) {z' : ℂ}
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) {Γ0 : ℂ → ℂ} {δm₁0 : ℂ} {Φ : ℂ → ℂ}
    (hΓ0 : ∀ᶠ Z : ℂ in cobounded ℂ, Γ0 Z = eqResolventCorr β N a Z z')
    (hΦ_an : AnalyticAt ℂ Φ 0)
    (hΦ_eq : ∀ᶠ w : ℂ in 𝓝[≠] 0, Φ w = (w⁻¹) ^ 2 * Γ0 w⁻¹)
    (hΦ0 : Φ 0 = δm₁0) :
    δm₁0 = ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) := by
  have hinv_ne : Tendsto (Inv.inv : ℂ → ℂ) (cobounded ℂ) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_inv₀_cobounded
      (Eventually.mono (ev_norm_gt 0) fun _ h ↦ inv_ne_zero (norm_pos_iff.mp h))
  have hlim1 : Tendsto (fun Z : ℂ ↦ Φ Z⁻¹) (cobounded ℂ) (𝓝 δm₁0) := by
    rw [← hΦ0]
    exact hΦ_an.continuousAt.tendsto.comp tendsto_inv₀_cobounded
  have hlim2 : Tendsto (fun Z : ℂ ↦ Φ Z⁻¹) (cobounded ℂ)
      (𝓝 (((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1))) := by
    refine (tendsto_sq_mul_eqResolventCorr_cobounded β N ha hz').congr' ?_
    filter_upwards [hΓ0, hinv_ne.eventually hΦ_eq, ev_norm_gt 0] with Z hGZ hΦZ hZ0
    have hZne : Z ≠ 0 := norm_pos_iff.mp hZ0
    rw [hΦZ, inv_inv, hGZ]
  exact tendsto_nhds_unique hlim1 hlim2

/-- Combining initial `Γ(0, Z) = Γ_eq(Z, z')` (`Eq. (53)`), regular Laurent expansion at `∞`,
and `Eq. (44)` moment conservation proves:
(1) `δm₁(0) = (β N^2)⁻¹ (z' / √(z'^2 - a^2) - 1) ≠ 0`;
(2) `deriv δm₁ 0 = -δm₃ 0`;
(3) if `δm₁` is right-continuous at `0` (`ContinuousWithinAt δm₁ (Set.Ici 0) 0`), then
`∀ᶠ t in 𝓝[>] 0, δm₁ t ≠ 0` (so `δm₁` cannot vanish on `(0, ε)`). -/
theorem eq44_moment_conservation_and_nonvanishing_pos {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z' : ℂ} (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a)
    {Γ : ℝ → ℂ → ℂ} {δm₁ δm₂ δm₃ : ℝ → ℂ} {Φ : ℂ → ℂ}
    (hΓ0 : ∀ᶠ Z : ℂ in cobounded ℂ, Γ 0 Z = eqResolventCorr β N a Z z')
    (hΦ_an : AnalyticAt ℂ Φ 0)
    (hΦ_eq : ∀ᶠ w : ℂ in 𝓝[≠] 0, Φ w = (w⁻¹) ^ 2 * Γ 0 w⁻¹)
    (hΦ0 : Φ 0 = δm₁ 0)
    (hΦ1 : deriv Φ 0 = δm₂ 0)
    (hΦ2 : deriv (deriv Φ) 0 = 2 * δm₃ 0)
    (hpde0 : ∀ᶠ Z : ℂ in cobounded ℂ,
      linearizedResolventPdeResidual (quarticQ a) a
        (fun t w ↦ w * δm₁ t + δm₂ t) Γ 0 Z = 0)
    (hdt0 : Tendsto (fun Z : ℂ ↦ Z ^ 2 * deriv (fun s ↦ Γ s Z) 0)
      (cobounded ℂ) (𝓝 (deriv δm₁ 0)))
    (hδm₁_cont : ContinuousWithinAt δm₁ (Set.Ici 0) 0) :
    δm₁ 0 = ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) ∧
    δm₁ 0 ≠ 0 ∧
    deriv δm₁ 0 = -δm₃ 0 ∧
    ∀ᶠ t : ℝ in 𝓝[>] 0, δm₁ t ≠ 0 := by
  have hδ0 := firstMoment_eq_of_laurent ha hz' hΓ0 hΦ_an hΦ_eq hΦ0
  have hne0 : δm₁ 0 ≠ 0 := hδ0 ▸ eqResolventCorr_firstMoment_ne_zero hβ hN ha hz'
  have hcons := quartic_moment_conservation_eq44 ha hΦ_an hΦ_eq hΦ0 hΦ1 hΦ2 hpde0 hdt0
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, δm₁ t ≠ 0 :=
    (hδm₁_cont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).eventually_ne hne0
  exact ⟨hδ0, hne0, hcons, hev⟩

/-- No solution starting at `Γ(0, Z) = Γ_eq(Z, z')` with regular `Z⁻²` asymptotics and
right-continuous first moment `δm₁` at `t = 0⁺` can satisfy the `Eq. (52)` counterterm-vanishing
condition `δm₁(t) = 0` on any positive interval `(0, ε)`. -/
theorem eq44_no_vanishing_counterterm_solution {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z' : ℂ} (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a)
    {Γ : ℝ → ℂ → ℂ} {δm₁ : ℝ → ℂ} {Φ : ℂ → ℂ}
    (hΓ0 : ∀ᶠ Z : ℂ in cobounded ℂ, Γ 0 Z = eqResolventCorr β N a Z z')
    (hΦ_an : AnalyticAt ℂ Φ 0)
    (hΦ_eq : ∀ᶠ w : ℂ in 𝓝[≠] 0, Φ w = (w⁻¹) ^ 2 * Γ 0 w⁻¹)
    (hΦ0 : Φ 0 = δm₁ 0)
    (hδm₁_cont : ContinuousWithinAt δm₁ (Set.Ici 0) 0) :
    ¬ ∃ ε : ℝ, 0 < ε ∧ ∀ t ∈ Set.Ioo 0 ε, δm₁ t = 0 := by
  have hδ0 := firstMoment_eq_of_laurent ha hz' hΓ0 hΦ_an hΦ_eq hΦ0
  have hne0 : δm₁ 0 ≠ 0 := hδ0 ▸ eqResolventCorr_firstMoment_ne_zero hβ hN ha hz'
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, δm₁ t ≠ 0 :=
    (hδm₁_cont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).eventually_ne hne0
  rintro ⟨ε, hε, hvan⟩
  have hmem : Set.Ioo 0 ε ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hε
  obtain ⟨t, ht_ne, ht_mem⟩ := (hev.and hmem).exists
  exact ht_ne (hvan t ht_mem)

/-! ### Part B.2: Failure of `claimedDynResolventCorr` on Quartic PDE `Eq. (44)` -/

/-- Factoring out `charVectorField Q a z` removes all explicit `z`-dependence from
`claimedDynResolventCorr Q β N a ζ z z'`, leaving a function of `(ζ, z')` alone. -/
theorem claimedDynResolventCorr_mul_charVectorField (Q : ℝ[X]) (β N a : ℝ) {ζ z z' : ℂ}
    (hQz : (Q.map (algebraMap ℝ ℂ)).eval z ≠ 0) (hcz : cutSqrt a z ≠ 0) :
    charVectorField Q a z * claimedDynResolventCorr Q β N a ζ z z' =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
        ((Q.map (algebraMap ℝ ℂ)).eval ζ *
          ((a : ℂ) ^ 2 - ζ * z' + cutSqrt a ζ * cutSqrt a z') /
          (cutSqrt a z' * (ζ - z') ^ 2)) := by
  rw [charVectorField_def, claimedDynResolventCorr_def]
  by_cases hcz' : cutSqrt a z' = 0
  · simp [hcz']
  · by_cases hzz' : ζ - z' = 0
    · simp [hzz']
    · field_simp [hQz, hcz, hcz', hzz']

private lemma analyticAt_claimedF (Q : ℝ[X]) (β N : ℝ) {a : ℝ} (ha : 0 < a) {z z' : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a) (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hzz' : z ≠ z') :
    AnalyticAt ℂ (fun u : ℂ ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
      ((Q.map (algebraMap ℝ ℂ)).eval u * ((a : ℂ) ^ 2 - u * z' + cutSqrt a u * cutSqrt a z') /
        (cutSqrt a z' * (u - z') ^ 2))) z := by
  have hQ : AnalyticAt ℂ (fun u ↦ (Q.map (algebraMap ℝ ℂ)).eval u) z :=
    Complex.analyticAt_iff_eventually_differentiableAt.mpr
      (Eventually.of_forall fun u ↦ (Q.map (algebraMap ℝ ℂ)).differentiable u)
  have hcut : AnalyticAt ℂ (cutSqrt a) z := analyticAt_cutSqrt ha hz
  have hden : cutSqrt a z' * (z - z') ^ 2 ≠ 0 :=
    mul_ne_zero (cutSqrt_ne_zero_of_notMem_Icc ha hz') (pow_ne_zero 2 (sub_ne_zero.mpr hzz'))
  exact analyticAt_const.mul ((hQ.mul ((analyticAt_const.sub
    (analyticAt_id.mul analyticAt_const)).add (hcut.mul analyticAt_const))).div
    (analyticAt_const.mul ((analyticAt_id.sub analyticAt_const).pow 2)) hden)

/-- Without the counterterm (`PΓ = 0`), `claimedDynResolventCorr` solves the local homogeneous
transport equation at `t = 0` along any `C^1` characteristic `ζ` with `ζ 0 w = w` near `z`
and `∂_t ζ(0, z) = charVectorField Q a z`. -/
theorem claimedDynResolventCorr_pdeResidual_zero_counterterm_eq (Q : ℝ[X]) (β N : ℝ) {a : ℝ}
    (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z')
    (hQz : (Q.map (algebraMap ℝ ℂ)).eval z ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζ_init : ∀ᶠ w : ℂ in 𝓝 z, ζ 0 w = w)
    (hζ_deriv : HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField Q a z) 0) :
    linearizedResolventPdeResidual Q a (fun _ _ ↦ 0)
      (fun s w ↦ claimedDynResolventCorr Q β N a (ζ s w) w z') 0 z = 0 := by
  let F : ℂ → ℂ := fun u ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
    ((Q.map (algebraMap ℝ ℂ)).eval u * ((a : ℂ) ^ 2 - u * z' + cutSqrt a u * cutSqrt a z') /
      (cutSqrt a z' * (u - z') ^ 2))
  have hcz : cutSqrt a z ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hF_deriv := (analyticAt_claimedF Q β N ha hz hz' hzz').differentiableAt.hasDerivAt
  have hv0 : charVectorField Q a z ≠ 0 := by rw [charVectorField_def]; exact mul_ne_zero hQz hcz
  have hdt : HasDerivAt (fun s : ℝ ↦ claimedDynResolventCorr Q β N a (ζ s z) z z')
      (deriv F z) 0 := by
    have hcomp := (hF_deriv.scomp_of_eq (0 : ℝ) hζ_deriv
      hζ_init.self_of_nhds.symm).congr_deriv (smul_eq_mul _ _)
    dsimp only [Function.comp_def] at hcomp
    have hdiv := hcomp.div_const (charVectorField Q a z)
    have heq_t : (fun s : ℝ ↦ F (ζ s z) / charVectorField Q a z) =
        fun s : ℝ ↦ claimedDynResolventCorr Q β N a (ζ s z) z z' := funext fun s ↦ by
      dsimp only [F]
      rw [← claimedDynResolventCorr_mul_charVectorField Q β N a hQz hcz, mul_div_cancel_left₀ _ hv0]
    rw [heq_t] at hdiv
    exact hdiv.congr_deriv (mul_div_cancel_left₀ _ hv0)
  have hdz_eq : ∀ᶠ w : ℂ in 𝓝 z,
      (Q.map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        claimedDynResolventCorr Q β N a (ζ 0 w) w z' - 0 = F w := by
    have hQcont : ContinuousAt (fun w : ℂ ↦ (Q.map (algebraMap ℝ ℂ)).eval w) z :=
      (Q.map (algebraMap ℝ ℂ)).continuous.continuousAt
    have hcut_cont : ContinuousAt (cutSqrt a) z := (analyticAt_cutSqrt ha hz).continuousAt
    filter_upwards [hζ_init, hQcont.eventually_ne hQz, hcut_cont.eventually_ne hcz] with
      w hwζ hwQ hwcut
    rw [hwζ, sub_zero, ← charVectorField_def,
      claimedDynResolventCorr_mul_charVectorField Q β N a hwQ hwcut]
  rw [linearizedResolventPdeResidual_def, hdt.deriv,
    (hF_deriv.congr_of_eventuallyEq hdz_eq).deriv, sub_self]

/-- With the actual `Eq. (44)` (`mainNPB.tex:405`) quartic counterterm
`P_Γ(t, w) = w * δm₁(t) + δm₂(t)` (`δm₁(0) = lim_{Z→∞} Z^2 Γ_eq(Z, z')`),
`claimedDynResolventCorr` has strictly nonzero PDE residual
`δm₁(0) = (β N^2)⁻¹ * (z' / √(z'^2 - a^2) - 1) ≠ 0` at `t = 0`. -/
theorem claimedDynResolventCorr_eq44_pdeResidual_ne_zero {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z')
    (hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζ_init : ∀ᶠ w : ℂ in 𝓝 z, ζ 0 w = w)
    (hζ_deriv : HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a z) 0)
    (δm₁ δm₂ : ℝ → ℂ)
    (hδm₁ : δm₁ 0 = ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1)) :
    linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') 0 z =
      ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1) ∧
    linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') 0 z ≠ 0 := by
  let Γc : ℝ → ℂ → ℂ := fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z'
  have h0 := claimedDynResolventCorr_pdeResidual_zero_counterterm_eq (quarticQ a) β N ha hz hz'
    hzz' hQz hζ_init hζ_deriv
  have hcz : cutSqrt a z ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hdz_base : DifferentiableAt ℂ
      (fun w ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γc 0 w) z := by
    have hQcont : ContinuousAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w) z :=
      ((quarticQ a).map (algebraMap ℝ ℂ)).continuous.continuousAt
    have hcut_cont : ContinuousAt (cutSqrt a) z := (analyticAt_cutSqrt ha hz).continuousAt
    refine (analyticAt_claimedF (quarticQ a) β N ha hz hz'
      hzz').differentiableAt.congr_of_eventuallyEq ?_
    filter_upwards [hζ_init, hQcont.eventually_ne hQz, hcut_cont.eventually_ne hcz] with
      w hwζ hwQ hwcut
    dsimp only [Γc]
    rw [hwζ, ← charVectorField_def,
      claimedDynResolventCorr_mul_charVectorField (quarticQ a) β N a hwQ hwcut]
  have hdp : HasDerivAt (fun w : ℂ ↦ w * δm₁ 0 + δm₂ 0) (δm₁ 0) z := by
    simpa using (((hasDerivAt_id' z).mul_const (δm₁ 0)).add_const (δm₂ 0))
  have hsub : deriv (fun w ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γc 0 w -
      (w * δm₁ 0 + δm₂ 0)) z =
      deriv (fun w ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w * Γc 0 w - 0) z -
        δm₁ 0 := by
    simpa [sub_zero] using (hdz_base.hasDerivAt.fun_sub hdp).deriv
  have hres : linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
      Γc 0 z = δm₁ 0 := by
    rw [linearizedResolventPdeResidual_def, hsub]
    rw [linearizedResolventPdeResidual_def] at h0
    linear_combination h0
  rw [hres, hδm₁]
  exact ⟨rfl, eqResolventCorr_firstMoment_ne_zero hβ hN ha hz'⟩

/-! ### Part B.4: Equilibrium Symmetry Violation -/

private lemma hasDerivAt_eqResolventCorr_mul_char {β N a : ℝ} (ha : 0 < a) :
    let F : ℂ → ℂ → ℂ := fun w w' ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
      (((quarticQ a).map (algebraMap ℝ ℂ)).eval w *
        ((a : ℂ) ^ 2 - w * w' + cutSqrt a w * cutSqrt a w') /
        (cutSqrt a w' * (w - w') ^ 2))
    ∃ dF : ℂ → ℂ → ℂ,
      (∀ u v, u ∉ Complex.ofReal '' Set.Icc (-a) a → v ∉ Complex.ofReal '' Set.Icc (-a) a →
        u ≠ v → HasDerivAt (fun w ↦ F w v) (dF u v) u) ∧
      (∀ u v, u ∉ Complex.ofReal '' Set.Icc (-a) a → v ∉ Complex.ofReal '' Set.Icc (-a) a →
        u ≠ v → dF u v - dF v u =
          -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (u / cutSqrt a u - v / cutSqrt a v)) := by
  intro F
  let num : ℂ → ℂ → ℂ := fun w w' ↦
    (w ^ 2 + (a : ℂ) ^ 2 / 2) * ((a : ℂ) ^ 2 - w * w' + cutSqrt a w * cutSqrt a w')
  let num' : ℂ → ℂ → ℂ := fun w w' ↦
    2 * w * ((a : ℂ) ^ 2 - w * w' + cutSqrt a w * cutSqrt a w') +
      (w ^ 2 + (a : ℂ) ^ 2 / 2) * (-w' + (w / cutSqrt a w) * cutSqrt a w')
  let den : ℂ → ℂ → ℂ := fun w w' ↦ cutSqrt a w' * (w - w') ^ 2
  let den' : ℂ → ℂ → ℂ := fun w w' ↦ cutSqrt a w' * (2 * (w - w'))
  let dF : ℂ → ℂ → ℂ := fun u v ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
    ((num' u v * den u v - num u v * den' u v) / den u v ^ 2)
  refine ⟨dF, fun u v hu hv huv ↦ ?_, fun u v hu hv huv ↦ ?_⟩
  · have hcu := cutSqrt_ne_zero_of_notMem_Icc ha hu
    have hcv := cutSqrt_ne_zero_of_notMem_Icc ha hv
    have hden0 : den u v ≠ 0 := mul_ne_zero hcv (pow_ne_zero 2 (sub_ne_zero.mpr huv))
    have hd_num : HasDerivAt (fun w ↦ num w v) (num' u v) u := by
      have hq : HasDerivAt (fun w : ℂ ↦ w ^ 2 + (a : ℂ) ^ 2 / 2) (2 * u) u := by
        simpa using (hasDerivAt_pow 2 u).add_const ((a : ℂ) ^ 2 / 2)
      have h1 : HasDerivAt (fun w : ℂ ↦ (a : ℂ) ^ 2 - w * v) (-v) u := by
        simpa using (hasDerivAt_const u ((a : ℂ) ^ 2)).fun_sub ((hasDerivAt_id' u).mul_const v)
      have hl : HasDerivAt (fun w : ℂ ↦ (a : ℂ) ^ 2 - w * v + cutSqrt a w * cutSqrt a v)
          (-v + (u / cutSqrt a u) * cutSqrt a v) u :=
        h1.fun_add ((hasDerivAt_cutSqrt_complex ha hu).mul_const (cutSqrt a v))
      exact (hq.fun_mul hl).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hd_den : HasDerivAt (fun w ↦ den w v) (den' u v) u := by
      have hsq : HasDerivAt (fun w : ℂ ↦ (w - v) ^ 2) (2 * (u - v)) u := by
        simpa [mul_one] using ((hasDerivAt_id' u).sub_const v).fun_pow 2
      simpa [den, den'] using hsq.const_mul (cutSqrt a v)
    refine ((hd_num.div hd_den hden0).const_mul (-((β * N ^ 2 : ℝ) : ℂ)⁻¹)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ ?_)
    dsimp only [F, num, den]; simp only [Pi.div_apply]; rw [eval_quarticQ_complex]
  · have hcu := cutSqrt_ne_zero_of_notMem_Icc ha hu
    have hcv := cutSqrt_ne_zero_of_notMem_Icc ha hv
    have huv0 : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hvu0 : v - u ≠ 0 := sub_ne_zero.mpr huv.symm
    have hsu := cutSqrt_sq ha.ne' u
    have hsv := cutSqrt_sq ha.ne' v
    have hsimp (x y : ℂ) (hx : cutSqrt a x ≠ 0) (hy : cutSqrt a y ≠ 0) (hxy : x - y ≠ 0)
        (hsx : cutSqrt a x ^ 2 = x ^ 2 - (a : ℂ) ^ 2) :
        (num' x y * den x y - num x y * den' x y) / den x y ^ 2 =
          ((-2 * (a : ℂ) ^ 4 * cutSqrt a x + 2 * (a : ℂ) ^ 4 * cutSqrt a y -
            3 * (a : ℂ) ^ 2 * cutSqrt a x * x * y + (a : ℂ) ^ 2 * cutSqrt a x * y ^ 2 -
            (a : ℂ) ^ 2 * cutSqrt a y * x ^ 2 + 3 * (a : ℂ) ^ 2 * cutSqrt a y * x * y -
            2 * cutSqrt a x * x ^ 3 * y + 6 * cutSqrt a x * x ^ 2 * y ^ 2 +
            2 * cutSqrt a y * x ^ 4 - 6 * cutSqrt a y * x ^ 3 * y) / 2) /
          (cutSqrt a x * cutSqrt a y * (x - y) ^ 3) := by
      dsimp only [num, num', den, den']
      field_simp [hx, hy, hxy]
      ring_nf
      rw [hsx]
      ring
    dsimp only [dF]
    rw [← mul_sub]
    congr 1
    rw [hsimp u v hcu hcv huv0 hsu, hsimp v u hcv hcu hvu0 hsv]
    field_simp [hcu, hcv, huv0, hvu0]
    rw [show v - u = -(u - v) by ring]
    ring

private lemma quartic_symm_diff_ne_zero {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N) (ha : 0 < a)
    {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z') (hznz' : z ≠ -z') :
    -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z') ≠ 0 := by
  refine mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero (ofReal_ne0
    (mul_pos hβ (pow_pos hN 2)).ne'))) ?_
  intro h0
  have hcz := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hcz' := cutSqrt_ne_zero_of_notMem_Icc ha hz'
  have hsq : z ^ 2 / (z ^ 2 - (a : ℂ) ^ 2) = z' ^ 2 / (z' ^ 2 - (a : ℂ) ^ 2) := by
    rw [← cutSqrt_sq ha.ne' z, ← cutSqrt_sq ha.ne' z', ← div_pow, ← div_pow, sub_eq_zero.mp h0]
  have hcz2 : z ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by rw [← cutSqrt_sq ha.ne' z]; exact pow_ne_zero 2 hcz
  have hcz'2 : z' ^ 2 - (a : ℂ) ^ 2 ≠ 0 := by rw [← cutSqrt_sq ha.ne' z']; exact pow_ne_zero 2 hcz'
  rw [div_eq_div_iff hcz2 hcz'2] at hsq
  have hzz_sq : (a : ℂ) ^ 2 * (z ^ 2 - z' ^ 2) = 0 := by linear_combination -hsq
  rcases mul_eq_zero.mp hzz_sq with ha0 | hsq0
  · exact ofReal_ne0 ha.ne' (sq_eq_zero_iff.mp ha0)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sub_eq_zero.mp hsq0) with h | h
    · exact hzz' h
    · exact hznz' h

private lemma hasDerivAt_claimed_time_eval {β N a : ℝ} (ha : 0 < a) {u v : ℂ}
    (hu : u ∉ Complex.ofReal '' Set.Icc (-a) a) (hv : v ∉ Complex.ofReal '' Set.Icc (-a) a)
    (huv : u ≠ v) (hQu : ((quarticQ a).map (algebraMap ℝ ℂ)).eval u ≠ 0) {γ : ℝ → ℂ} (hγ0 : γ 0 = u)
    (hγd : HasDerivAt γ (charVectorField (quarticQ a) a u) 0) {dF : ℂ → ℂ → ℂ}
    (hdF : ∀ w w', w ∉ Complex.ofReal '' Set.Icc (-a) a → w' ∉ Complex.ofReal '' Set.Icc (-a) a →
      w ≠ w' → HasDerivAt (fun y ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
        (((quarticQ a).map (algebraMap ℝ ℂ)).eval y *
          ((a : ℂ) ^ 2 - y * w' + cutSqrt a y * cutSqrt a w') /
          (cutSqrt a w' * (y - w') ^ 2))) (dF w w') w) :
    HasDerivAt (fun s : ℝ ↦ claimedDynResolventCorr (quarticQ a) β N a (γ s) u v) (dF u v) 0 := by
  have hcu := cutSqrt_ne_zero_of_notMem_Icc ha hu
  have hvu : charVectorField (quarticQ a) a u ≠ 0 := by
    rw [charVectorField_def]; exact mul_ne_zero hQu hcu
  have hdiv := ((hdF u v hu hv huv).scomp_of_eq (0 : ℝ) hγd hγ0.symm).div_const
    (charVectorField (quarticQ a) a u)
  have heq : (fun s : ℝ ↦ ((fun y ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
      (((quarticQ a).map (algebraMap ℝ ℂ)).eval y *
        ((a : ℂ) ^ 2 - y * v + cutSqrt a y * cutSqrt a v) /
        (cutSqrt a v * (y - v) ^ 2))) ∘ γ) s / charVectorField (quarticQ a) a u) =
      fun s : ℝ ↦ claimedDynResolventCorr (quarticQ a) β N a (γ s) u v := funext fun s ↦ by
    simp only [Function.comp_apply]
    rw [← claimedDynResolventCorr_mul_charVectorField (quarticQ a) β N a hQu hcu,
      mul_div_cancel_left₀ _ hvu]
  rw [heq] at hdiv
  refine hdiv.congr_deriv ?_
  simp only [smul_eq_mul]; rw [mul_div_cancel_left₀ _ hvu]

/-- Symmetry breaking of `claimedDynResolventCorr` at `t = 0^+`:
`∂_t|_{t=0} (Γ_claimed(z, z'; t) - Γ_claimed(z', z; t)) =
  -(β N^2)⁻¹ * (z/√(z^2-a^2) - z'/√(z'^2-a^2)) ≠ 0`
whenever `z, z' ∈ ℂ \ [-a, a]` with `z ≠ z'` and `z ≠ -z'`. -/
theorem claimedDynResolventCorr_symm_deriv_ne_zero {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z') (hznz' : z ≠ -z')
    (hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hQz' : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z' ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζz0 : ζ 0 z = z) (hζz'0 : ζ 0 z' = z')
    (hζz_d : HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a z) 0)
    (hζz'_d : HasDerivAt (fun s : ℝ ↦ ζ s z') (charVectorField (quarticQ a) a z') 0) :
    deriv (fun s : ℝ ↦
        claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z' -
          claimedDynResolventCorr (quarticQ a) β N a (ζ s z') z' z) 0 =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z') ∧
    deriv (fun s : ℝ ↦
        claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z' -
          claimedDynResolventCorr (quarticQ a) β N a (ζ s z') z' z) 0 ≠ 0 := by
  obtain ⟨dF, hdF, hdF_sub⟩ := hasDerivAt_eqResolventCorr_mul_char (β := β) (N := N) ha
  have hdt1 := hasDerivAt_claimed_time_eval ha hz hz' hzz' hQz hζz0 hζz_d hdF
  have hdt2 := hasDerivAt_claimed_time_eval ha hz' hz hzz'.symm hQz' hζz'0 hζz'_d hdF
  have hdiff : deriv (fun s : ℝ ↦
      claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z' -
        claimedDynResolventCorr (quarticQ a) β N a (ζ s z') z' z) 0 =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z') := by
    rw [(hdt1.fun_sub hdt2).deriv, hdF_sub z z' hz hz' hzz']
  exact ⟨hdiff, hdiff ▸ quartic_symm_diff_ne_zero hβ hN ha hz hz' hzz' hznz'⟩

/-- Dual (`z'`-variable) PDE failure: even when `PΓ = 0`, `claimedDynResolventCorr` fails the
counterterm-free quartic PDE in the second variable `z'` at `t = 0`. -/
theorem claimedDynResolventCorr_pdeResidual_dual_ne_zero {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z') (hznz' : z ≠ -z')
    (hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hQz' : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z' ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζz0 : ζ 0 z = z)
    (hζz_d : HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a z) 0) :
    linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) 0 z' =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z') ∧
    linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) 0 z' ≠ 0 := by
  obtain ⟨dF, hdF, hdF_sub⟩ := hasDerivAt_eqResolventCorr_mul_char (β := β) (N := N) ha
  have hcz := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hcz' := cutSqrt_ne_zero_of_notMem_Icc ha hz'
  have hdt := hasDerivAt_claimed_time_eval ha hz hz' hzz' hQz hζz0 hζz_d hdF
  have hdw_eq : ∀ᶠ w : ℂ in 𝓝 z',
      ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
        claimedDynResolventCorr (quarticQ a) β N a (ζ 0 z) z w - 0 =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (((quarticQ a).map (algebraMap ℝ ℂ)).eval w *
        ((a : ℂ) ^ 2 - w * z + cutSqrt a w * cutSqrt a z) /
        (cutSqrt a z * (w - z) ^ 2)) := by
    have hQcont : ContinuousAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w) z' :=
      ((quarticQ a).map (algebraMap ℝ ℂ)).continuous.continuousAt
    have hcut_cont : ContinuousAt (cutSqrt a) z' := (analyticAt_cutSqrt ha hz').continuousAt
    filter_upwards [hQcont.eventually_ne hQz', hcut_cont.eventually_ne hcz'] with w hwQ hwcut
    rw [hζz0, sub_zero, claimedDynResolventCorr_def]
    by_cases hwz : z - w = 0
    · have hzw : w - z = 0 := by linear_combination -hwz
      simp [hwz, hzw]
    · have hzw : w - z ≠ 0 := fun h ↦ hwz (by linear_combination -h)
      field_simp [hQz, hcz, hwcut, hwz, hzw]
      rw [show (z - w) ^ 2 = (w - z) ^ 2 by ring]
  have hdw : HasDerivAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
      claimedDynResolventCorr (quarticQ a) β N a (ζ 0 z) z w - 0) (dF z' z) z' :=
    (hdF z' z hz' hz hzz'.symm).congr_of_eventuallyEq hdw_eq
  have hres : linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
      (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) 0 z' =
      -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z') := by
    rw [linearizedResolventPdeResidual_def, hdt.deriv, hdw.deriv, hdF_sub z z' hz hz' hzz']
  exact ⟨hres, hres ▸ quartic_symm_diff_ne_zero hβ hN ha hz hz' hzz' hznz'⟩

private lemma claimedDynResolventCorr_self_eq (Q : ℝ[X]) (β N a : ℝ) {z z' : ℂ}
    (hQz : (Q.map (algebraMap ℝ ℂ)).eval z ≠ 0) :
    claimedDynResolventCorr Q β N a z z z' = eqResolventCorr β N a z z' := by
  rw [claimedDynResolventCorr_def, eqResolventCorr_def, div_self hQz, mul_one]

/-- For any `C¹` characteristic curves `ζ(t, z), ζ(t, z')` satisfying `Eq. (4)`/`(45)` at
`t = 0`, `claimedDynResolventCorr` breaks two-point exchange symmetry for small positive times
`t > 0` (`∀ᶠ t in 𝓝[>] 0` and `∃ t > 0`). -/
theorem claimedDynResolventCorr_symm_ne_eventually_pos {β N a : ℝ} (hβ : 0 < β) (hN : 0 < N)
    (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z') (hznz' : z ≠ -z')
    (hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z ≠ 0)
    (hQz' : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z' ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζz0 : ζ 0 z = z) (hζz'0 : ζ 0 z' = z')
    (hζz_d : HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a z) 0)
    (hζz'_d : HasDerivAt (fun s : ℝ ↦ ζ s z') (charVectorField (quarticQ a) a z') 0) :
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      claimedDynResolventCorr (quarticQ a) β N a (ζ t z) z z' ≠
        claimedDynResolventCorr (quarticQ a) β N a (ζ t z') z' z) ∧
    ∃ t : ℝ, 0 < t ∧
      claimedDynResolventCorr (quarticQ a) β N a (ζ t z) z z' ≠
        claimedDynResolventCorr (quarticQ a) β N a (ζ t z') z' z := by
  let g : ℝ → ℂ := fun s ↦
    claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z' -
      claimedDynResolventCorr (quarticQ a) β N a (ζ s z') z' z
  obtain ⟨dF, hdF, hdF_sub⟩ := hasDerivAt_eqResolventCorr_mul_char (β := β) (N := N) ha
  have hdt1 := hasDerivAt_claimed_time_eval ha hz hz' hzz' hQz hζz0 hζz_d hdF
  have hdt2 := hasDerivAt_claimed_time_eval ha hz' hz hzz'.symm hQz' hζz'0 hζz'_d hdF
  have hgd : HasDerivAt g
      (-((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z')) 0 := by
    simpa [g, hdF_sub z z' hz hz' hzz'] using hdt1.fun_sub hdt2
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    rw [hζz0, hζz'0, claimedDynResolventCorr_self_eq (quarticQ a) β N a hQz,
      claimedDynResolventCorr_self_eq (quarticQ a) β N a hQz', eqResolventCorr_symm, sub_self]
  have hL0 : -((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z / cutSqrt a z - z' / cutSqrt a z') ≠ 0 :=
    quartic_symm_diff_ne_zero hβ hN ha hz hz' hzz' hznz'
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hgd).eventually_ne hL0
  have hev_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≠ 0 := by
    refine (hslope.filter_mono (nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht)).mono fun t ht h0 ↦
      ht ?_
    simp [slope, hg0, h0]
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      claimedDynResolventCorr (quarticQ a) β N a (ζ t z) z z' ≠
        claimedDynResolventCorr (quarticQ a) β N a (ζ t z') z' z :=
    hev_ne.mono fun _ ht ↦ sub_ne_zero.mp ht
  obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨hev, t, ht2, ht1⟩

/-- For any local `C¹` characteristic `s ↦ ζ s z` solving `Eq. (4)`/`(45)` in a neighborhood
of `t = 0` with `ζ 0 z = z`, `claimedDynResolventCorr` fails the dual (`z'`-variable) transport
PDE (`P_Γ = 0`) for small positive times `t > 0` (`∀ᶠ t in 𝓝[>] 0` and `∃ t > 0`). -/
theorem claimedDynResolventCorr_pdeResidual_dual_ne_eventually_pos {β N a : ℝ} (hβ : 0 < β)
    (hN : 0 < N) (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z') (hznz' : z ≠ -z')
    (hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζz0 : ζ 0 z = z)
    (hζz_ode : ∀ᶠ t : ℝ in 𝓝 0,
      HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a (ζ t z)) t) :
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) t z' ≠ 0) ∧
    ∃ t : ℝ, 0 < t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) t z' ≠ 0 := by
  obtain ⟨dF, hdF, hdF_sub⟩ := hasDerivAt_eqResolventCorr_mul_char (β := β) (N := N) ha
  let F : ℂ → ℂ → ℂ := fun w w' ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
    (((quarticQ a).map (algebraMap ℝ ℂ)).eval w *
      ((a : ℂ) ^ 2 - w * w' + cutSqrt a w * cutSqrt a w') /
      (cutSqrt a w' * (w - w') ^ 2))
  have hcz : cutSqrt a z ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hcz' : cutSqrt a z' ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz'
  have hvz0 : charVectorField (quarticQ a) a z ≠ 0 := by
    rw [charVectorField_def]; exact mul_ne_zero hQz hcz
  have hζz_cont : ContinuousAt (fun s : ℝ ↦ ζ s z) 0 := hζz_ode.self_of_nhds.continuousAt
  have hQcont : Continuous (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w) :=
    ((quarticQ a).map (algebraMap ℝ ℂ)).continuous
  have hcut_open : IsOpen (Complex.ofReal '' Set.Icc (-a) a)ᶜ :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have h_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      ζ t z ∉ Complex.ofReal '' Set.Icc (-a) a ∧ ζ t z ≠ z' ∧ ζ t z ≠ -z' ∧
      ((quarticQ a).map (algebraMap ℝ ℂ)).eval (ζ t z) ≠ 0 ∧
      HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a (ζ t z)) t := by
    refine (hζz_cont.eventually_mem (hcut_open.mem_nhds (by simpa [hζz0] using hz))).and
      ((hζz_cont.eventually_ne (by simpa [hζz0] using hzz')).and
      ((hζz_cont.eventually_ne (by simpa [hζz0] using hznz')).and
      (((hQcont.continuousAt.comp hζz_cont).eventually_ne
        (by simpa [hζz0] using hQz)).and hζz_ode)))
  have hev0 : ∀ᶠ t : ℝ in 𝓝 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) t z' ≠ 0 := by
    refine h_nhds.mono fun t ⟨hu, huzz', huz_neg, hQu, hζ_d⟩ ↦ ?_
    set u := ζ t z
    have hcu : cutSqrt a u ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hu
    have hvu0 : charVectorField (quarticQ a) a u ≠ 0 := by
      rw [charVectorField_def]; exact mul_ne_zero hQu hcu
    have heq_t : (fun s : ℝ ↦ F (ζ s z) z' / charVectorField (quarticQ a) a z) =
        fun s : ℝ ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z' := funext fun s ↦ by
      dsimp only [F]
      rw [← claimedDynResolventCorr_mul_charVectorField (quarticQ a) β N a hQz hcz,
        mul_div_cancel_left₀ _ hvz0]
    have hdt : HasDerivAt (fun s : ℝ ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z')
        ((dF u z' * charVectorField (quarticQ a) a u) / charVectorField (quarticQ a) a z) t := by
      have hd := ((hdF u z' hu hz' huzz').scomp t hζ_d).div_const
        (charVectorField (quarticQ a) a z)
      dsimp only [Function.comp_def] at hd
      rw [heq_t] at hd
      exact hd.congr_deriv (by simp only [smul_eq_mul, mul_comm])
    have heq_w : ∀ᶠ w : ℂ in 𝓝 z',
        ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          claimedDynResolventCorr (quarticQ a) β N a u z w - 0 =
        (charVectorField (quarticQ a) a u / charVectorField (quarticQ a) a z) * F w u := by
      have hcut_cont : ContinuousAt (cutSqrt a) z' := (analyticAt_cutSqrt ha hz').continuousAt
      filter_upwards [hcut_cont.eventually_ne hcz', isOpen_ne.mem_nhds huzz'.symm] with
        w hwcut hw_ne
      dsimp only [F]
      rw [sub_zero, charVectorField_def, charVectorField_def, claimedDynResolventCorr_def]
      have hwz : u - w ≠ 0 := sub_ne_zero.mpr hw_ne.symm
      have hzw : w - u ≠ 0 := sub_ne_zero.mpr hw_ne
      field_simp [hQz, hcz, hQu, hcu, hwcut, hwz, hzw]
      ring
    have hdw : HasDerivAt (fun w : ℂ ↦
        ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          claimedDynResolventCorr (quarticQ a) β N a u z w - 0)
        ((charVectorField (quarticQ a) a u / charVectorField (quarticQ a) a z) * dF z' u) z' :=
      ((hdF z' u hz' hu huzz'.symm).const_mul
        (charVectorField (quarticQ a) a u / charVectorField (quarticQ a) a z)).congr_of_eventuallyEq
          heq_w
    have hres : linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) t z' =
        (charVectorField (quarticQ a) a u / charVectorField (quarticQ a) a z) *
          (-((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (u / cutSqrt a u - z' / cutSqrt a z')) := by
      rw [linearizedResolventPdeResidual_def, hdt.deriv, hdw.deriv]
      dsimp only [u]
      rw [← hdF_sub (ζ t z) z' hu hz' huzz']
      ring
    rw [hres]
    exact mul_ne_zero (div_ne_zero hvu0 hvz0)
      (quartic_symm_diff_ne_zero hβ hN ha hu hz' huzz' huz_neg)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun _ _ ↦ 0)
        (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z w) t z' ≠ 0 :=
    hev0.filter_mono nhdsWithin_le_nhds
  obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨hev, t, ht2, ht1⟩

/-- For any local characteristic flow `ζ` satisfying `ζ 0 z = z` and the autonomous transport
identity `∂_t ζ(t, z) = charVectorField (quarticQ a) a z * ∂_w ζ(t, z)` near `t = 0`, and any
`δm₁` right-continuous at `0⁺` with `δm₁(0) = (β N^2)⁻¹ (z' / √(z'^2 - a^2) - 1)`, the
`Eq. (44)` PDE residual of `claimedDynResolventCorr` at `(t, z)` equals `δm₁(t)` and is
strictly nonzero for small `t > 0` (`∀ᶠ t in 𝓝[>] 0` and `∃ t > 0`). -/
theorem claimedDynResolventCorr_eq44_pdeResidual_ne_eventually_pos {β N a : ℝ} (hβ : 0 < β)
    (hN : 0 < N) (ha : 0 < a) {z z' : ℂ} (hz : z ∉ Complex.ofReal '' Set.Icc (-a) a)
    (hz' : z' ∉ Complex.ofReal '' Set.Icc (-a) a) (hzz' : z ≠ z')
    (hQz : ((quarticQ a).map (algebraMap ℝ ℂ)).eval z ≠ 0) {ζ : ℝ → ℂ → ℂ}
    (hζz0 : ζ 0 z = z)
    (hζ_transport : ∀ᶠ t : ℝ in 𝓝 0, ∃ dζw : ℂ,
      HasDerivAt (fun w : ℂ ↦ ζ t w) dζw z ∧
      HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a z * dζw) t)
    {δm₁ δm₂ : ℝ → ℂ}
    (hδm₁_0 : δm₁ 0 = ((β * N ^ 2 : ℝ) : ℂ)⁻¹ * (z' / cutSqrt a z' - 1))
    (hδm₁_cont : ContinuousWithinAt δm₁ (Set.Ici 0) 0) :
    (∀ᶠ t : ℝ in 𝓝[>] 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z = δm₁ t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z ≠ 0) ∧
    ∃ t : ℝ, 0 < t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z = δm₁ t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z ≠ 0 := by
  obtain ⟨dF, hdF, _⟩ := hasDerivAt_eqResolventCorr_mul_char (β := β) (N := N) ha
  let F : ℂ → ℂ → ℂ := fun w w' ↦ -((β * N ^ 2 : ℝ) : ℂ)⁻¹ *
    (((quarticQ a).map (algebraMap ℝ ℂ)).eval w *
      ((a : ℂ) ^ 2 - w * w' + cutSqrt a w * cutSqrt a w') /
      (cutSqrt a w' * (w - w') ^ 2))
  have hcz : cutSqrt a z ≠ 0 := cutSqrt_ne_zero_of_notMem_Icc ha hz
  have hvz0 : charVectorField (quarticQ a) a z ≠ 0 := by
    rw [charVectorField_def]; exact mul_ne_zero hQz hcz
  have hζz_cont : ContinuousAt (fun s : ℝ ↦ ζ s z) 0 := by
    obtain ⟨_, _, h0⟩ := hζ_transport.self_of_nhds
    exact h0.continuousAt
  have hcut_open : IsOpen (Complex.ofReal '' Set.Icc (-a) a)ᶜ :=
    (isCompact_Icc.image Complex.continuous_ofReal).isClosed.isOpen_compl
  have h_nhds : ∀ᶠ t : ℝ in 𝓝 0,
      ζ t z ∉ Complex.ofReal '' Set.Icc (-a) a ∧ ζ t z ≠ z' ∧
      ∃ dζw : ℂ, HasDerivAt (fun w : ℂ ↦ ζ t w) dζw z ∧
        HasDerivAt (fun s : ℝ ↦ ζ s z) (charVectorField (quarticQ a) a z * dζw) t :=
    (hζz_cont.eventually_mem (hcut_open.mem_nhds (by simpa [hζz0] using hz))).and
      ((hζz_cont.eventually_ne (by simpa [hζz0] using hzz')).and hζ_transport)
  have heq0 : ∀ᶠ t : ℝ in 𝓝 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z = δm₁ t := by
    refine h_nhds.mono fun t ⟨hu, huzz', dζw, hζw_d, hζs_d⟩ ↦ ?_
    have heq_t : (fun s : ℝ ↦ F (ζ s z) z' / charVectorField (quarticQ a) a z) =
        fun s : ℝ ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z' := funext fun s ↦ by
      dsimp only [F]
      rw [← claimedDynResolventCorr_mul_charVectorField (quarticQ a) β N a hQz hcz,
        mul_div_cancel_left₀ _ hvz0]
    have hdt : HasDerivAt (fun s : ℝ ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s z) z z')
        (dF (ζ t z) z' * dζw) t := by
      have hd := ((hdF (ζ t z) z' hu hz' huzz').scomp t hζs_d).div_const
        (charVectorField (quarticQ a) a z)
      dsimp only [Function.comp_def] at hd
      rw [heq_t] at hd
      refine hd.congr_deriv ?_
      simp only [smul_eq_mul]
      rw [mul_assoc, mul_div_cancel_left₀ _ hvz0, mul_comm]
    have hdz_base : HasDerivAt (fun w : ℂ ↦
        ((quarticQ a).map (algebraMap ℝ ℂ)).eval w * cutSqrt a w *
          claimedDynResolventCorr (quarticQ a) β N a (ζ t w) w z')
        (dF (ζ t z) z' * dζw) z := by
      have hQcont : ContinuousAt (fun w : ℂ ↦ ((quarticQ a).map (algebraMap ℝ ℂ)).eval w) z :=
        ((quarticQ a).map (algebraMap ℝ ℂ)).continuous.continuousAt
      have hcut_cont : ContinuousAt (cutSqrt a) z := (analyticAt_cutSqrt ha hz).continuousAt
      refine ((hdF (ζ t z) z' hu hz' huzz').comp z hζw_d).congr_of_eventuallyEq ?_
      filter_upwards [hQcont.eventually_ne hQz, hcut_cont.eventually_ne hcz] with w hwQ hwcut
      dsimp only [Function.comp_apply, F]
      rw [← charVectorField_def,
        claimedDynResolventCorr_mul_charVectorField (quarticQ a) β N a hwQ hwcut]
    have hdp : HasDerivAt (fun w : ℂ ↦ w * δm₁ t + δm₂ t) (δm₁ t) z := by
      simpa using (((hasDerivAt_id' z).mul_const (δm₁ t)).add_const (δm₂ t))
    rw [linearizedResolventPdeResidual_def, hdt.deriv, (hdz_base.fun_sub hdp).deriv]
    ring
  have hδm₁_ne : ∀ᶠ t : ℝ in 𝓝[>] 0, δm₁ t ≠ 0 :=
    (hδm₁_cont.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)).eventually_ne
      (hδm₁_0 ▸ eqResolventCorr_firstMoment_ne_zero hβ hN ha hz')
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z = δm₁ t ∧
      linearizedResolventPdeResidual (quarticQ a) a (fun t w ↦ w * δm₁ t + δm₂ t)
          (fun s w ↦ claimedDynResolventCorr (quarticQ a) β N a (ζ s w) w z') t z ≠ 0 :=
    ((heq0.filter_mono nhdsWithin_le_nhds).and hδm₁_ne).mono fun _ ⟨h1, h2⟩ ↦ ⟨h1, h1 ▸ h2⟩
  obtain ⟨t, ht1, ht2⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨hev, t, ht2, ht1⟩

end Papers.arxiv_2511_05727
