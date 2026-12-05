module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R.S. Khasyanov, "Area functional and
   majorant series estimates in the class of bounded functions in the disk", arXiv:2503.16313,
   https://arxiv.org/abs/2503.16313, DOI: https://doi.org/10.1016/j.jmaa.2024.129049. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.UnivalentFunctions.Convexity
public import Papers.arxiv_2503_16313.AreaFunctional

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Operator-Pair Bohr Framework and Hadamard Shift Operators (`arXiv:2503.16313`)

Formalizes the foundational Section 4 definitions, operator-pair Bohr framework, and Hadamard
shift realizations of R. S. Khasyanov, *Area functional and majorant series estimates in the class
of bounded functions in the disk* (`arXiv:2503.16313v1`).

We define the vanishing-order holomorphic spaces `IsAnalyticOrderOnDisc m t f`
($\mathcal{H}_m(t\mathbb{D})$), the holomorphic majorant function `majorantFun f`
($M f(z) = \sum_{n \ge 0} |a_n| z^n$), the operator-pair Bohr radius `bohrRadius`
($R_{T_1 \to T_2}$) and Bohr--Bombieri function `bohrBombieriFun` ($m_{T_1 \to T_2}(r)$), their
initial-coefficient counterparts `bohrRadiusInit` ($R_{T_1 \to T_2}(a)$) and `bohrBombieriInit`
($m_{T_1 \to T_2}(r, a)$) (normalized by $\|T_1 f\|_\infty$ alongside the literal unnormalized
variants `bohrRadiusInitUnnorm` / `bohrBombieriInitUnnorm`), and the Hadamard shift operators
`shiftOp` ($S_{m,l}$) and `hadamardShiftOp` ($A_h^{m,l}$). We verify the differentiation and
integration realizations $\partial^m$ and $\int_0^z$.
Theorem D, Lemma 1, and Theorem 3 are
formalized downstream in `HadamardMajorization`, while the Section 4 errata counterexamples are
formalized in `HadamardErrata`.

## Main declarations

- `IsAnalyticOrderOnDisc`, `isAnalyticOrderOnDisc_def`, `isAnalyticOrderOnDisc_iff`,
  `isAnalyticOrderOnDisc_zero`, `isAnalyticOrderOnDisc_one_iff_isLacunarySeries`,
  `hasSum_taylorCoeffZero_mul_pow_ball`, `summable_norm_taylorCoeffZero_mul_pow_ball`,
  `majorantFun`, `majorantFun_def`, `majorantFun_apply`, `majorantFun_zero`,
  `majorantFun_ofReal_eq`, `norm_majorantFun_ofReal_eq`, `majorantFun_const_mul`,
  `hasFPowerSeriesOnBall_majorantFun`, `hasSum_majorantFun`, `differentiableOn_majorantFun`,
  `taylorCoeffZero_majorantFun`, `IsAnalyticOrderOnDisc.majorantFun`.
- `bohrRadius`, `bohrRadius_def`, `bohrBombieriFun`, `bohrBombieriFun_def`, `bohrRadiusInit`,
  `bohrRadiusInit_def`, `bohrBombieriInit`, `bohrBombieriInit_def`, `bohrRadiusInitUnnorm`,
  `bohrBombieriInitUnnorm`, `bohr_unit_iff_homogeneous`, `bohrBombieriInit_eq_sSup_unit`,
  `bohrRadius_id_zero_eq`, `bohrBombieriFun_id_zero_eq_one`.
- `shiftOp`, `shiftOp_def`, `shiftOp_of_nonneg`, `shiftOp_neg_zero`, `shiftOp_neg_of_ne_zero`,
  `shiftOp_const_mul`, `hasSum_shiftOp`, `differentiableOn_shiftOp`, `taylorCoeffZero_shiftOp`,
  `hadamardShiftOp`, `hadamardShiftOp_def`, `hadamardShiftOp_apply`, `hadamardShiftOp_const_mul`,
  `differentiableOn_hadamardProd_ball`, `taylorCoeffZero_hadamardProd_ball`,
  `isAnalyticOrderOnDisc_hadamardProd_ball`, `differentiableOn_hadamardShiftOp`,
  `hasSum_hadamardShiftOp`, `norm_hadamardShiftOp_majorantFun_ofReal_eq`,
  `iteratedDeriv_eq_factorial_smul_hadamardShiftOp`,
  `integral_eq_hadamardShiftOp_negLogOneSubDivZ`.

## Source correspondence

In `main.tex` (`arXiv:2503.16313v1`): Section 4,
Definitions 2–5, and the classical `id_0`
evaluations `R_{id_0} = 1/3` and `m_{id_0}(r) = 1` (`0 ≤ r ≤ 1/3`).

## Formalization Notes

- Definition 4 omits normalization by `\|T_1 f\|_\infty` (`|a_m| = a` vs
  `|a_m| = a \|T_1 f\|_\infty`), which breaks scale invariance of `m_{T_1 → T_2}(r, a)`. Both the
  normalized `bohrRadiusInit` / `bohrBombieriInit` and the literal unnormalized
  `bohrRadiusInitUnnorm` / `bohrBombieriInitUnnorm` are defined here (Theorem D and Theorem 3 are
  formalized downstream in `HadamardMajorization`, and the corresponding counterexamples in
  `HadamardErrata`).
-/

public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2503_16313

/-! ### 1. Vanishing-Order Holomorphic Spaces and Holomorphic Majorants -/

section AnalyticOrderAndMajorant

/-- Space `H_m(t D)` of functions complex differentiable on `Metric.ball (0 : ℂ) t` whose first
`m` Taylor coefficients at `0` vanish (`taylorCoeffZero f k = 0` for `k < m`). -/
def IsAnalyticOrderOnDisc (m : ℕ) (t : ℝ) (f : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t) ∧ ∀ k < m, taylorCoeffZero f k = 0

/-- Definitional expansion of `IsAnalyticOrderOnDisc`. -/
theorem isAnalyticOrderOnDisc_def (m : ℕ) (t : ℝ) (f : ℂ → ℂ) :
    IsAnalyticOrderOnDisc m t f =
      (DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t) ∧ ∀ k < m, taylorCoeffZero f k = 0) := by
  rw [IsAnalyticOrderOnDisc]

/-- Equivalence expansion of `IsAnalyticOrderOnDisc`. -/
@[simp, grind =]
theorem isAnalyticOrderOnDisc_iff {m : ℕ} {t : ℝ} {f : ℂ → ℂ} :
    IsAnalyticOrderOnDisc m t f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t) ∧ ∀ k < m, taylorCoeffZero f k = 0 := by
  rw [IsAnalyticOrderOnDisc]

/-- At order `m = 0`, `IsAnalyticOrderOnDisc 0 t f` reduces to
`DifferentiableOn ℂ f (Metric.ball 0 t)`. -/
theorem isAnalyticOrderOnDisc_zero {t : ℝ} {f : ℂ → ℂ} :
    IsAnalyticOrderOnDisc 0 t f ↔ DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t) := by
  simp [isAnalyticOrderOnDisc_iff]

/-- Extraction of complex differentiability from `IsAnalyticOrderOnDisc`. -/
theorem IsAnalyticOrderOnDisc.differentiableOn {m : ℕ} {t : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t f) : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t) := hf.1

/-- Extraction of vanishing Taylor coefficients below `m` from `IsAnalyticOrderOnDisc`. -/
theorem IsAnalyticOrderOnDisc.taylorCoeffZero_eq_zero {m : ℕ} {t : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t f) {k : ℕ} (hk : k < m) : taylorCoeffZero f k = 0 := hf.2 k hk

/-- Scalar multiplication preserves `IsAnalyticOrderOnDisc`. -/
theorem IsAnalyticOrderOnDisc.const_mul {m : ℕ} {t : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t f) (c : ℂ) :
    IsAnalyticOrderOnDisc m t (fun z ↦ c * f z) :=
  ⟨hf.1.const_mul c, fun k hk ↦ by rw [taylorCoeffZero_const_mul, hf.2 k hk, mul_zero]⟩

/-- Scalar action `c • f` preserves `IsAnalyticOrderOnDisc`. -/
theorem IsAnalyticOrderOnDisc.smul {m : ℕ} {t : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t f) (c : ℂ) : IsAnalyticOrderOnDisc m t (c • f) :=
  hf.const_mul c

/-- Congruence on `Metric.ball (0 : ℂ) t` (`0 < t`) preserves `IsAnalyticOrderOnDisc`. -/
theorem IsAnalyticOrderOnDisc.congr {m : ℕ} {t : ℝ} (ht : 0 < t) {f g : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t f) (heq : Set.EqOn f g (Metric.ball (0 : ℂ) t)) :
    IsAnalyticOrderOnDisc m t g := by
  refine ⟨hf.1.congr heq.symm, fun k hk ↦ ?_⟩
  rw [taylorCoeffZero_def, ← (heq.eventuallyEq_of_mem
    (isOpen_ball.mem_nhds (mem_ball_self ht))).iteratedDeriv_eq, ← taylorCoeffZero_def]
  exact hf.2 k hk

/-- Monotonicity of `IsAnalyticOrderOnDisc` in the vanishing order (`m₁ ≤ m₂`). -/
theorem IsAnalyticOrderOnDisc.mono_order {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {t : ℝ} {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m₂ t f) : IsAnalyticOrderOnDisc m₁ t f :=
  ⟨hf.1, fun k hk ↦ hf.2 k (hk.trans_le hm)⟩

/-- Monotonicity of `IsAnalyticOrderOnDisc` in the radius (`t₁ ≤ t₂`, `0 < t₁`). -/
theorem IsAnalyticOrderOnDisc.mono_radius {m : ℕ} {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t₂ f) : IsAnalyticOrderOnDisc m t₁ f :=
  ⟨hf.1.mono (ball_subset_ball ht), hf.2⟩

/-- On `Metric.ball (0 : ℂ) 1`, `IsAnalyticOrderOnDisc m 1 f` matches `(1, m)`-lacunary series. -/
theorem isAnalyticOrderOnDisc_one_iff_isLacunarySeries {m : ℕ} {f : ℂ → ℂ} :
    IsAnalyticOrderOnDisc m 1 f ↔
      DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1) ∧ IsLacunarySeries 1 m f := by
  rw [isAnalyticOrderOnDisc_iff, isLacunarySeries_iff]
  refine ⟨fun ⟨hd, hz⟩ ↦ ⟨hd, fun k hk ↦ hz k ?_⟩, fun ⟨hd, hl⟩ ↦ ⟨hd, fun k hk ↦ hl k ?_⟩⟩
  · by_contra hge
    exact hk (k - m) (by omega)
  · intro n hn; omega

private lemma taylorCoeffZero_comp_ofReal_mul {f : ℂ → ℂ} (t : ℝ) (n : ℕ) :
    taylorCoeffZero (fun w : ℂ ↦ f ((t : ℂ) * w)) n = (t : ℂ) ^ n * taylorCoeffZero f n := by
  have hf_rec : ∀ k : ℕ, ∀ w : ℂ,
      iteratedDeriv k (fun z : ℂ ↦ f ((t : ℂ) * z)) w =
        (t : ℂ) ^ k * iteratedDeriv k f ((t : ℂ) * w) := by
    intro k; induction k with
    | zero => intro w; simp
    | succ k ih =>
      intro w
      rw [iteratedDeriv_succ, show iteratedDeriv k (fun z : ℂ ↦ f ((t : ℂ) * z)) =
          fun z : ℂ ↦ (t : ℂ) ^ k * iteratedDeriv k f ((t : ℂ) * z) from funext (ih),
        deriv_const_mul_field, deriv_comp_mul_left, iteratedDeriv_succ]
      ring
  rw [taylorCoeffZero_def, taylorCoeffZero_def, hf_rec n 0, mul_zero, mul_div_assoc]

/-- Power-series summability on `Metric.ball (0 : ℂ) t` for `f` holomorphic on `ball 0 t`. -/
theorem hasSum_taylorCoeffZero_mul_pow_ball {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) t) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f n * z ^ n) (f z) := by
  let g : ℂ → ℂ := fun w ↦ f ((t : ℂ) * w)
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
  have hw_mem : (t : ℂ)⁻¹ * z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht, mul_one]
    exact hz
  have hsum := hasSum_taylorCoeffZero_mul_pow hg hw_mem
  have htz : g ((t : ℂ)⁻¹ * z) = f z := by
    dsimp only [g]; rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ht.ne'), one_mul]
  rw [htz] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  dsimp only [g]
  rw [taylorCoeffZero_comp_ofReal_mul t n, mul_pow, inv_pow]
  have htn : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr ht.ne')
  field_simp [htn]

/-- Absolute summability of `∑' n, ‖taylorCoeffZero f n‖ * r ^ n` for `0 ≤ r < t`. -/
theorem summable_norm_taylorCoeffZero_mul_pow_ball {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) {r : ℝ} (hr0 : 0 ≤ r) (hrt : r < t) :
    Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * r ^ n) := by
  let g : ℂ → ℂ := fun w ↦ f ((t : ℂ) * w)
  have hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) :=
    hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
  have hs := summable_norm_taylorCoeffZero_mul_pow_of_nonneg hg (div_nonneg hr0 ht.le)
    ((div_lt_one ht).mpr hrt)
  refine hs.congr fun n ↦ ?_
  dsimp only [g]
  rw [taylorCoeffZero_comp_ofReal_mul t n, norm_mul, norm_pow, norm_real,
    Real.norm_of_nonneg ht.le, div_pow]
  field_simp [pow_ne_zero n ht.ne']

/-- Holomorphic majorant function `M f (z) = ∑_{n ≥ 0} ‖taylorCoeffZero f n‖ * z ^ n`. -/
noncomputable def majorantFun (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, (‖taylorCoeffZero f n‖ : ℂ) * z ^ n

/-- Definitional expansion of `majorantFun`. -/
theorem majorantFun_def (f : ℂ → ℂ) :
    majorantFun f = fun z ↦ ∑' n : ℕ, (‖taylorCoeffZero f n‖ : ℂ) * z ^ n := by
  funext z; rw [majorantFun]

/-- Pointwise evaluation of `majorantFun`. -/
@[simp, grind =]
theorem majorantFun_apply (f : ℂ → ℂ) (z : ℂ) :
    majorantFun f z = ∑' n : ℕ, (‖taylorCoeffZero f n‖ : ℂ) * z ^ n := by
  rw [majorantFun]

/-- At `z = 0`, `majorantFun f 0 = ‖f 0‖`. -/
theorem majorantFun_zero (f : ℂ → ℂ) : majorantFun f 0 = (‖f 0‖ : ℂ) := by
  rw [majorantFun_apply, tsum_eq_single 0 fun n hn ↦ by simp [zero_pow hn]]; simp

/-- For real nonnegative `r`, `majorantFun f r = (majorantSeries r f : ℂ)`. -/
theorem majorantFun_ofReal_eq (f : ℂ → ℂ) (r : ℝ) :
    majorantFun f (r : ℂ) = (majorantSeries r f : ℂ) := by
  rw [majorantFun_apply, majorantSeries_def]
  simp only [← ofReal_pow, ← ofReal_mul, Complex.ofReal_tsum]

/-- For real nonnegative `r` (`Summable`), `‖majorantFun f r‖ = majorantSeries r f`. -/
theorem norm_majorantFun_ofReal_eq (f : ℂ → ℂ) {r : ℝ} (hr0 : 0 ≤ r) :
    ‖majorantFun f (r : ℂ)‖ = majorantSeries r f := by
  rw [majorantFun_ofReal_eq, norm_real, Real.norm_of_nonneg]
  rw [majorantSeries_def]; exact tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0 _)

/-- Scalar scaling `majorantFun (fun z ↦ c * f z) z = ‖c‖ * majorantFun f z`. -/
theorem majorantFun_const_mul (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    majorantFun (fun w ↦ c * f w) z = (‖c‖ : ℂ) * majorantFun f z := by
  simp only [majorantFun_apply, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [taylorCoeffZero_const_mul, norm_mul, ofReal_mul, mul_assoc]

/-- Power-series convergence and formal-power-series expansion of `majorantFun f` on
`Metric.ball (0 : ℂ) t` (`0 < t`). -/
theorem hasFPowerSeriesOnBall_majorantFun {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) :
    HasFPowerSeriesOnBall (majorantFun f)
      (FormalMultilinearSeries.ofScalars ℂ (fun n ↦ (‖taylorCoeffZero f n‖ : ℂ)))
      0 (ENNReal.ofReal t) := by
  let a : ℕ → ℂ := fun n ↦ (‖taylorCoeffZero f n‖ : ℂ)
  have hrad : ENNReal.ofReal t ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hρt : (ρ : ℝ) < t := ENNReal.coe_lt_ofReal.mp hρ
    have hs := summable_norm_taylorCoeffZero_mul_pow_ball ht hf ρ.coe_nonneg hρt
    have hlim : Tendsto (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * (ρ : ℝ) ^ n) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using hs.tendsto_cofinite_zero
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    refine FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ ?_
    simpa [a, FormalMultilinearSeries.ofScalars_norm, Real.norm_of_nonneg ρ.coe_nonneg,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg ρ.coe_nonneg n))] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal t := ENNReal.ofReal_pos.mpr ht
  refine ((FormalMultilinearSeries.ofScalars ℂ a).hasFPowerSeriesOnBall
    (hpos.trans_le hrad) |>.mono hpos hrad).congr fun z _ ↦ ?_
  change FormalMultilinearSeries.ofScalarsSum (E := ℂ) a z = majorantFun f z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, majorantFun_apply]; rfl

/-- Series identity for `majorantFun f` on `Metric.ball (0 : ℂ) t` (`0 < t`). -/
theorem hasSum_majorantFun {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) t) :
    HasSum (fun n : ℕ ↦ (‖taylorCoeffZero f n‖ : ℂ) * z ^ n) (majorantFun f z) := by
  have hez : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal t) := by
    simpa [Metric.eball_ofReal] using hz
  have hs := (hasFPowerSeriesOnBall_majorantFun ht hf).hasSum hez; rw [zero_add] at hs
  exact hs.congr_fun fun _ ↦ by rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- `majorantFun f` is complex differentiable on `Metric.ball (0 : ℂ) t` (`0 < t`). -/
theorem differentiableOn_majorantFun {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) :
    DifferentiableOn ℂ (majorantFun f) (Metric.ball (0 : ℂ) t) := by
  have h := (hasFPowerSeriesOnBall_majorantFun ht hf).analyticOnNhd.differentiableOn
  simpa [Metric.eball_ofReal] using h

/-- Taylor coefficients of `majorantFun f` equal `‖taylorCoeffZero f n‖`. -/
theorem taylorCoeffZero_majorantFun {f : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) (n : ℕ) :
    taylorCoeffZero (majorantFun f) n = (‖taylorCoeffZero f n‖ : ℂ) := by
  have hsum_g : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((t : ℂ) ^ k * (‖taylorCoeffZero f k‖ : ℂ)) * w ^ k)
        (majorantFun f ((t : ℂ) * w)) := fun w hw ↦ by
    have htz : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
    exact (hasSum_majorantFun ht hf htz).congr_fun fun k ↦ by rw [mul_pow]; ring
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball hsum_g n
  rw [taylorCoeffZero_comp_ofReal_mul t n] at hcoeff
  exact mul_left_cancel₀ (pow_ne_zero n (ofReal_ne_zero.mpr ht.ne')) hcoeff

/-- `majorantFun` preserves `IsAnalyticOrderOnDisc m t` (`0 < t`). -/
theorem IsAnalyticOrderOnDisc.majorantFun {m : ℕ} {t : ℝ} (ht : 0 < t) {f : ℂ → ℂ}
    (hf : IsAnalyticOrderOnDisc m t f) : IsAnalyticOrderOnDisc m t (majorantFun f) :=
  ⟨differentiableOn_majorantFun ht hf.1, fun k hk ↦ by
    rw [taylorCoeffZero_majorantFun ht hf.1 k, hf.2 k hk, norm_zero, ofReal_zero]⟩

end AnalyticOrderAndMajorant

/-! ### 2. Operator-Pair Bohr Radius and Bohr--Bombieri Function Definitions -/

section BohrOperatorDefs

/-- Bohr radius `R_{T₁ → T₂}` of operators `(T₁, T₂)` on `H_m(t D)` evaluated over `[0, s₂)`. -/
noncomputable def bohrRadius (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t s₂ : ℝ) : ℝ :=
  sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
    IsAnalyticOrderOnDisc m t f →
    (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖T₁ f z‖ ≤ 1) →
    ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ 1 }

/-- Definitional expansion of `bohrRadius`. -/
theorem bohrRadius_def (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t s₂ : ℝ) :
    bohrRadius T₁ T₂ m t s₂ =
      sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
        IsAnalyticOrderOnDisc m t f →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖T₁ f z‖ ≤ 1) →
        ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ 1 } := by
  rw [bohrRadius]

/-- Bohr--Bombieri function `m_{T₁ → T₂}(r)` of operators `(T₁, T₂)` on `H_m(t D)`. -/
noncomputable def bohrBombieriFun (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t r : ℝ) : ℝ :=
  sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
    BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
    q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) }

/-- Definitional expansion of `bohrBombieriFun`. -/
theorem bohrBombieriFun_def (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t r : ℝ) :
    bohrBombieriFun T₁ T₂ m t r =
      sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
        BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
        q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) } := by
  rw [bohrBombieriFun]

/-- Initial-coefficient Bohr radius `R_{T₁ → T₂}(a)` normalized by `‖taylorCoeffZero f m‖ =
a * discSupNorm (T₁ f)` (so scaling `f` by `c > 0` leaves the constraint invariant). -/
noncomputable def bohrRadiusInit (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t s₂ a : ℝ) : ℝ :=
  sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
    IsAnalyticOrderOnDisc m t f →
    BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) → 0 < discSupNorm (T₁ f) →
    ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) →
    ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ discSupNorm (T₁ f) }

/-- Definitional expansion of `bohrRadiusInit`. -/
theorem bohrRadiusInit_def (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t s₂ a : ℝ) :
    bohrRadiusInit T₁ T₂ m t s₂ a =
      sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
        IsAnalyticOrderOnDisc m t f →
        BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) → 0 < discSupNorm (T₁ f) →
        ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) →
        ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ discSupNorm (T₁ f) } := by
  rw [bohrRadiusInit]

/-- Initial-coefficient Bohr--Bombieri function `m_{T₁ → T₂}(r, a)` normalized by
`‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f)`. -/
noncomputable def bohrBombieriInit (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t r a : ℝ) : ℝ :=
  sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
    BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
    ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) ∧
    q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) }

/-- Definitional expansion of `bohrBombieriInit`. -/
theorem bohrBombieriInit_def (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t r a : ℝ) :
    bohrBombieriInit T₁ T₂ m t r a =
      sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
        BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
        ‖taylorCoeffZero f m‖ = a * discSupNorm (T₁ f) ∧
        q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) } := by
  rw [bohrBombieriInit]

/-- Literal unnormalized initial-coefficient Bohr radius from Definition 4 (`‖taylorCoeffZero f m‖
= a` without `discSupNorm (T₁ f)` normalization). -/
noncomputable def bohrRadiusInitUnnorm (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t s₂ a : ℝ) : ℝ :=
  sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
    IsAnalyticOrderOnDisc m t f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖T₁ f z‖ ≤ 1) →
    ‖taylorCoeffZero f m‖ = a → ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ 1 }

/-- Definitional expansion of `bohrRadiusInitUnnorm`. -/
theorem bohrRadiusInitUnnorm_def (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t s₂ a : ℝ) :
    bohrRadiusInitUnnorm T₁ T₂ m t s₂ a =
      sSup { R : ℝ | R ∈ Set.Ico (0 : ℝ) s₂ ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
        IsAnalyticOrderOnDisc m t f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖T₁ f z‖ ≤ 1) →
        ‖taylorCoeffZero f m‖ = a → ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ 1 } := by
  rw [bohrRadiusInitUnnorm]

/-- Literal unnormalized initial-coefficient Bohr--Bombieri function from Definition 4
(`‖taylorCoeffZero f m‖ = a` without `discSupNorm (T₁ f)` normalization). -/
noncomputable def bohrBombieriInitUnnorm (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t r a : ℝ) : ℝ :=
  sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
    BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
    ‖taylorCoeffZero f m‖ = a ∧
    q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) }

/-- Definitional expansion of `bohrBombieriInitUnnorm`. -/
theorem bohrBombieriInitUnnorm_def (T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)) (m : ℕ) (t r a : ℝ) :
    bohrBombieriInitUnnorm T₁ T₂ m t r a =
      sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
        BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm (T₁ f) ∧
        ‖taylorCoeffZero f m‖ = a ∧
        q = ‖T₂ (majorantFun f) (r : ℂ)‖ / discSupNorm (T₁ f) } := by
  rw [bohrBombieriInitUnnorm]

/-- Positive homogeneity equivalence between the unit-contraction Bohr condition and the
homogeneous `discSupNorm` inequality (`main.tex` line 558). -/
theorem bohr_unit_iff_homogeneous {T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)}
    (hT₁ : ∀ (c : ℝ), 0 < c → ∀ f z, T₁ (fun w ↦ (c : ℂ) * f w) z = (c : ℂ) * T₁ f z)
    (hT₂ : ∀ (c : ℝ), 0 < c → ∀ g z, T₂ (fun w ↦ (c : ℂ) * g w) z = (c : ℂ) * T₂ g z)
    (hT₂_zero : ∀ f : ℂ → ℂ, (∀ z ∈ Metric.ball (0 : ℂ) 1, T₁ f z = 0) →
      ∀ r : ℝ, ‖T₂ (majorantFun f) (r : ℂ)‖ = 0)
    {m : ℕ} {t r : ℝ} :
    (∀ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f →
        (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖T₁ f z‖ ≤ 1) → ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ 1) ↔
      (∀ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f →
        BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) →
        ‖T₂ (majorantFun f) (r : ℂ)‖ ≤ discSupNorm (T₁ f)) := by
  refine ⟨fun hunit f hf hbdd ↦ ?_, fun hhom f hf hle ↦ ?_⟩
  · rcases eq_or_lt_of_le (discSupNorm_nonneg (T₁ f)) with hM0 | hM_pos
    · have h0 : ∀ z ∈ Metric.ball (0 : ℂ) 1, T₁ f z = 0 := fun z hz ↦
        norm_eq_zero.mp (le_antisymm ((norm_le_discSupNorm hbdd hz).trans hM0.symm.le)
          (norm_nonneg _))
      rw [hT₂_zero f h0 r, ← hM0]
    · set M : ℝ := discSupNorm (T₁ f)
      have hscale : ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖T₁ (fun w ↦ ((M⁻¹ : ℝ) : ℂ) * f w) z‖ ≤ 1 := by
        intro z hz
        rw [hT₁ M⁻¹ (inv_pos.mpr hM_pos), norm_mul, norm_real,
          Real.norm_of_nonneg (inv_pos.mpr hM_pos).le, inv_mul_le_iff₀ hM_pos, mul_one]
        exact norm_le_discSupNorm hbdd hz
      have hbound := hunit (fun w ↦ ((M⁻¹ : ℝ) : ℂ) * f w)
        (hf.const_mul ((M⁻¹ : ℝ) : ℂ)) hscale
      have hmaj : majorantFun (fun w ↦ ((M⁻¹ : ℝ) : ℂ) * f w) =
          fun w ↦ ((M⁻¹ : ℝ) : ℂ) * majorantFun f w := by
        ext w; rw [majorantFun_const_mul, norm_real, Real.norm_of_nonneg (inv_pos.mpr hM_pos).le]
      rw [hmaj, hT₂ M⁻¹ (inv_pos.mpr hM_pos), norm_mul, norm_real,
        Real.norm_of_nonneg (inv_pos.mpr hM_pos).le, inv_mul_le_iff₀ hM_pos, mul_one] at hbound
      exact hbound
  · exact (hhom f hf (bddAbove_norm_image_ball_of_forall_norm_le hle)).trans (discSupNorm_le hle)

/-- Equivalence between `bohrBombieriInit` and the unit-norm sphere `discSupNorm (T₁ f) = 1`
supremum when `T₁` and `T₂` are positively homogeneous. -/
theorem bohrBombieriInit_eq_sSup_unit {T₁ T₂ : (ℂ → ℂ) → (ℂ → ℂ)}
    (hT₁ : ∀ (c : ℝ), 0 < c → ∀ f z, T₁ (fun w ↦ (c : ℂ) * f w) z = (c : ℂ) * T₁ f z)
    (hT₂ : ∀ (c : ℝ), 0 < c → ∀ g z, T₂ (fun w ↦ (c : ℂ) * g w) z = (c : ℂ) * T₂ g z)
    (m : ℕ) (t r a : ℝ) :
    bohrBombieriInit T₁ T₂ m t r a =
      sSup { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc m t f ∧
        BddAbove (norm '' (T₁ f '' Metric.ball (0 : ℂ) 1)) ∧ discSupNorm (T₁ f) = 1 ∧
        ‖taylorCoeffZero f m‖ = a ∧ q = ‖T₂ (majorantFun f) (r : ℂ)‖ } := by
  rw [bohrBombieriInit_def]
  congr 1; ext q
  refine ⟨?_, ?_⟩
  · rintro ⟨f, hf, hbdd, hM_pos, ha, rfl⟩
    set M : ℝ := discSupNorm (T₁ f)
    let g : ℂ → ℂ := fun w ↦ ((M⁻¹ : ℝ) : ℂ) * f w
    have hM_inv : 0 < M⁻¹ := inv_pos.mpr hM_pos
    have hT₁_g : T₁ g = fun z ↦ ((M⁻¹ : ℝ) : ℂ) * T₁ f z := funext (hT₁ M⁻¹ hM_inv f)
    have hbdd_g : BddAbove (norm '' (T₁ g '' Metric.ball (0 : ℂ) 1)) := by
      rw [hT₁_g]
      refine bddAbove_norm_image_ball_of_forall_norm_le (M := 1) fun z hz ↦ ?_
      rw [norm_mul, norm_real, Real.norm_of_nonneg hM_inv.le, inv_mul_le_iff₀ hM_pos, mul_one]
      exact norm_le_discSupNorm hbdd hz
    have hsup_g : discSupNorm (T₁ g) = 1 := by
      rw [hT₁_g, discSupNorm_const_mul, norm_real, Real.norm_of_nonneg hM_inv.le,
        inv_mul_cancel₀ hM_pos.ne']
    have ha_g : ‖taylorCoeffZero g m‖ = a := by
      dsimp only [g]
      rw [taylorCoeffZero_const_mul, norm_mul, norm_real, Real.norm_of_nonneg hM_inv.le, ha,
        mul_comm a M, inv_mul_cancel_left₀ hM_pos.ne']
    have hmaj_g : majorantFun g = fun w ↦ ((M⁻¹ : ℝ) : ℂ) * majorantFun f w := by
      ext w; dsimp only [g]
      rw [majorantFun_const_mul, norm_real, Real.norm_of_nonneg hM_inv.le]
    have hq_g : ‖T₂ (majorantFun f) (r : ℂ)‖ / M = ‖T₂ (majorantFun g) (r : ℂ)‖ := by
      rw [hmaj_g, hT₂ M⁻¹ hM_inv, norm_mul, norm_real, Real.norm_of_nonneg hM_inv.le,
        inv_mul_eq_div]
    exact ⟨g, hf.const_mul _, hbdd_g, hsup_g, ha_g, hq_g⟩
  · rintro ⟨g, hg, hbdd, hsup, ha, rfl⟩
    exact ⟨g, hg, hbdd, by linarith, ha.trans (by simp [hsup]), by simp [hsup]⟩

/-- Classical Bohr radius evaluation `bohrRadius id id 0 1 1 = 1 / 3`. -/
theorem bohrRadius_id_zero_eq : bohrRadius id id 0 1 1 = 1 / 3 := by
  rw [bohrRadius_def]
  set S : Set ℝ := { R : ℝ | R ∈ Set.Ico (0 : ℝ) 1 ∧ ∀ r ∈ Set.Icc (0 : ℝ) R, ∀ f : ℂ → ℂ,
    IsAnalyticOrderOnDisc 0 1 f → (∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ ≤ 1) →
    ‖majorantFun f (r : ℂ)‖ ≤ 1 }
  have hmem : (1 / 3 : ℝ) ∈ S := by
    refine ⟨⟨by norm_num, by norm_num⟩, fun r hr f hf hb ↦ ?_⟩
    rw [norm_majorantFun_ofReal_eq f hr.1]
    exact majorantSeries_le_one (isAnalyticOrderOnDisc_zero.mp hf) hb ⟨hr.1, hr.2.trans le_rfl⟩
  have hub : ∀ R ∈ S, R ≤ 1 / 3 := fun R ⟨⟨hR0, hR1⟩, hcond⟩ ↦ by
    by_contra hgt; push Not at hgt
    obtain ⟨f, hf, hb, hmaj⟩ := exists_gt_one_majorantSeries_of_lt ⟨hgt, hR1⟩
    have hle := hcond R ⟨hR0, le_rfl⟩ f (isAnalyticOrderOnDisc_zero.mpr hf) hb
    rw [norm_majorantFun_ofReal_eq f hR0] at hle
    linarith
  exact le_antisymm (csSup_le ⟨1 / 3, hmem⟩ hub) (le_csSup ⟨1 / 3, hub⟩ hmem)

/-- Classical Bohr--Bombieri value `bohrBombieriFun id id 0 1 r = 1` on `r ∈ [0, 1 / 3]`. -/
theorem bohrBombieriFun_id_zero_eq_one {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    bohrBombieriFun id id 0 1 r = 1 := by
  rw [bohrBombieriFun_def]
  set S : Set ℝ := { q : ℝ | ∃ f : ℂ → ℂ, IsAnalyticOrderOnDisc 0 1 f ∧
    BddAbove (norm '' (f '' Metric.ball (0 : ℂ) 1)) ∧ 0 < discSupNorm f ∧
    q = ‖majorantFun f (r : ℂ)‖ / discSupNorm f }
  have hmem : (1 : ℝ) ∈ S := by
    refine ⟨fun _ ↦ 1, isAnalyticOrderOnDisc_zero.mpr (differentiableOn_const (1 : ℂ)),
      ?_, ?_, ?_⟩
    · exact bddAbove_norm_image_ball_of_forall_norm_le (M := 1) fun _ _ ↦ by norm_num
    · rw [discSupNorm_const]; norm_num
    · rw [discSupNorm_const, norm_one, div_one, norm_majorantFun_ofReal_eq _ hr.1]
      rw [majorantSeries_def, tsum_eq_single 0 fun n hn ↦ by
        simp [taylorCoeffZero_def, iteratedDeriv_const, hn]]
      simp
  have hub : ∀ q ∈ S, q ≤ 1 := by
    rintro _ ⟨f, hf, hbdd, hpos, rfl⟩
    rw [div_le_one hpos, norm_majorantFun_ofReal_eq f hr.1]
    exact majorantSeries_le_discSupNorm (isAnalyticOrderOnDisc_zero.mp hf) hbdd hr
  exact le_antisymm (csSup_le ⟨1, hmem⟩ hub) (le_csSup ⟨1, hub⟩ hmem)

end BohrOperatorDefs

/-! ### 3. Shift Operators, Hadamard Convolution Operators, and Calculus Realizations -/

section HadamardShiftOperators

/-- Shift operator `(S_{m,l} f)(z) = z^l f(z)` on `H_m(t D)` (`0 ≤ m + l`), extending smoothly
across `z = 0` via `taylorCoeffZero f (-l).toNat` when `l < 0`. -/
noncomputable def shiftOp (_m : ℕ) (l : ℤ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ l then z ^ l.toNat * f z
  else if z = 0 then taylorCoeffZero f (-l).toNat else z ^ l * f z

/-- Definitional expansion of `shiftOp`. -/
theorem shiftOp_def (m : ℕ) (l : ℤ) (f : ℂ → ℂ) :
    shiftOp m l f = fun z ↦
      if 0 ≤ l then z ^ l.toNat * f z
      else if z = 0 then taylorCoeffZero f (-l).toNat else z ^ l * f z := by
  funext z; rw [shiftOp]

/-- Evaluation of `shiftOp` for `0 ≤ l`. -/
theorem shiftOp_of_nonneg (m : ℕ) {l : ℤ} (hl : 0 ≤ l) (f : ℂ → ℂ) (z : ℂ) :
    shiftOp m l f z = z ^ l.toNat * f z := by simp [shiftOp_def, hl]

/-- Evaluation of `shiftOp` at `z = 0` for `l < 0`. -/
theorem shiftOp_neg_zero (m : ℕ) {l : ℤ} (hl : l < 0) (f : ℂ → ℂ) :
    shiftOp m l f 0 = taylorCoeffZero f (-l).toNat := by simp [shiftOp_def, hl.not_ge]

/-- Evaluation of `shiftOp` at `z ≠ 0` for `l < 0`. -/
theorem shiftOp_neg_of_ne_zero (m : ℕ) {l : ℤ} (hl : l < 0) (f : ℂ → ℂ) {z : ℂ} (hz : z ≠ 0) :
    shiftOp m l f z = z ^ l * f z := by simp [shiftOp_def, hl.not_ge, hz]

/-- Positive real scaling homogeneity of `shiftOp`. -/
theorem shiftOp_const_mul (m : ℕ) (l : ℤ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    shiftOp m l (fun w ↦ c * f w) z = c * shiftOp m l f z := by
  dsimp only [shiftOp]
  split_ifs
  · ring
  · rw [taylorCoeffZero_const_mul]
  · ring

/-- Power-series convergence and value of `shiftOp m l f` on `Metric.ball (0 : ℂ) t` when `0 < t`,
`IsAnalyticOrderOnDisc m t f`, and `0 ≤ (m : ℤ) + l`. -/
theorem hasSum_shiftOp {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {t : ℝ} (ht : 0 < t)
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m t f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) t) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + m) * z ^ ((n + m : ℤ) + l).toNat)
      (shiftOp m l f z) := by
  have hf_sum := hasSum_taylorCoeffZero_mul_pow_ball ht hf.1 hz
  rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun k hk ↦ by
    rw [hf.2 k (Finset.mem_range.mp hk), zero_mul], sub_zero] at hf_sum
  rcases le_or_gt 0 l with hl | hl
  · have hm_le : ∀ n : ℕ, ((n + m : ℤ) + l).toNat = (n + m) + l.toNat := fun n ↦ by omega
    rw [shiftOp_of_nonneg m hl]
    refine (hf_sum.mul_left (z ^ l.toNat)).congr_fun fun n ↦ ?_
    rw [hm_le n, pow_add]; ring
  · set d : ℕ := (-l).toNat
    have hdm : d ≤ m := by omega
    have hshift : ∀ n : ℕ, ((n + m : ℤ) + l).toNat = n + (m - d) := fun n ↦ by omega
    by_cases hz0 : z = 0
    · subst hz0
      rw [shiftOp_neg_zero m hl]
      rcases eq_or_lt_of_le hdm with hdm_eq | hd_lt
      · have htarget : taylorCoeffZero f d = taylorCoeffZero f m := by rw [hdm_eq]
        rw [htarget]
        refine (hasSum_ite_eq 0 (taylorCoeffZero f m)).congr_fun fun n ↦ ?_
        rw [hshift n, hdm_eq, Nat.sub_self, add_zero]
        cases n <;> simp
      · have hd_lt' : d < m := hd_lt
        rw [hf.2 d hd_lt']
        refine hasSum_zero.congr_fun fun n ↦ ?_
        have hpos : 0 < n + (m - d) := by omega
        simp [hshift n, zero_pow hpos.ne']
    · rw [shiftOp_neg_of_ne_zero m hl f hz0]
      have hzd : z ^ l = (z ^ d)⁻¹ := by
        have hld : l = -(d : ℤ) := by omega
        rw [hld, zpow_neg, zpow_natCast]
      rw [hzd]
      refine (hf_sum.mul_left (z ^ d)⁻¹).congr_fun fun n ↦ ?_
      rw [hshift n, show n + m = (n + (m - d)) + d by omega, pow_add z (n + (m - d)) d]
      have hzd_ne : z ^ d ≠ 0 := pow_ne_zero d hz0
      field_simp [hzd_ne]

private lemma le_radius_ofScalars_of_forall_summable {a : ℕ → ℂ}
    (ha : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ a n * z ^ n)) :
    (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ a).radius := by
  refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
  have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
  have hlim : Tendsto (fun n : ℕ ↦ ‖a n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa [Nat.cofinite_eq_atTop] using (ha _ hmem).tendsto_cofinite_zero.norm
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
  exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
    simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
      Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
      mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)

private lemma hasFPowerSeriesOnBall_ofScalars_of_hasSum {f : ℂ → ℂ} {a : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 where
  r_le := le_radius_ofScalars_of_forall_summable fun _ hz ↦ (hsum _ hz).summable
  r_pos := zero_lt_one
  hasSum {y} hy := by
    have hmem : y ∈ Metric.ball (0 : ℂ) 1 := by
      simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using hy
    rw [zero_add]
    exact (hsum y hmem).congr_fun fun n ↦ by
      rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- `shiftOp m l f` is complex differentiable on `Metric.ball (0 : ℂ) t` whenever `0 < t`,
`IsAnalyticOrderOnDisc m t f`, and `0 ≤ (m : ℤ) + l`. -/
theorem differentiableOn_shiftOp {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {t : ℝ} (ht : 0 < t)
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m t f) :
    DifferentiableOn ℂ (shiftOp m l f) (Metric.ball (0 : ℂ) t) := by
  let a : ℕ → ℂ := fun k ↦
    if ((m : ℤ) + l).toNat ≤ k then taylorCoeffZero f (k - l).toNat else 0
  have ha_ball : ∀ z ∈ Metric.ball (0 : ℂ) t,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (shiftOp m l f z) := by
    intro z hz
    have hs := hasSum_shiftOp hml ht hf hz
    have hshift : (fun n : ℕ ↦ a (n + ((m : ℤ) + l).toNat) * z ^ (n + ((m : ℤ) + l).toNat)) =
        fun n : ℕ ↦ taylorCoeffZero f (n + m) * z ^ ((n + m : ℤ) + l).toNat := by
      ext n
      have hk : ((m : ℤ) + l).toNat ≤ n + ((m : ℤ) + l).toNat := Nat.le_add_left _ _
      have he2 : ((n + m : ℤ) + l).toNat = n + ((m : ℤ) + l).toNat := by omega
      dsimp only [a]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, he2,
        show (↑(n + ((m : ℤ) + l).toNat) - l).toNat = n + m by omega]
    rw [← hasSum_nat_add_iff' ((m : ℤ) + l).toNat]
    have h0 : ∑ i ∈ Finset.range ((m : ℤ) + l).toNat, a i * z ^ i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        have hlt : ¬ ((m : ℤ) + l).toNat ≤ i := by
          have := Finset.mem_range.mp hi; omega
        dsimp only [a]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul]
    rw [h0, sub_zero, hshift]; exact hs
  let g : ℂ → ℂ := fun w ↦ shiftOp m l f ((t : ℂ) * w)
  have hg_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ (a k * (t : ℂ) ^ k) * w ^ k) (g w) := fun w hw ↦ by
    have htz : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
    exact (ha_ball _ htz).congr_fun fun k ↦ by rw [mul_pow]; ring
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) := by
    have hps := hasFPowerSeriesOnBall_ofScalars_of_hasSum hg_sum
    simpa [← ENNReal.ofReal_one, Metric.eball_ofReal] using hps.analyticOnNhd.differentiableOn
  refine (hg_diff.comp ((differentiableOn_const (t : ℂ)⁻¹).mul differentiableOn_id)
    fun z hz ↦ ?_).congr fun z _ ↦ ?_
  · dsimp only [Pi.mul_apply, id_eq]
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg ht.le, inv_mul_lt_iff₀ ht, mul_one]
    exact hz
  · dsimp only [g, Function.comp_apply, Pi.mul_apply, id_eq]
    rw [← mul_assoc, mul_inv_cancel₀ (ofReal_ne_zero.mpr ht.ne'), one_mul]

/-- Taylor coefficients of `shiftOp m l f` (`0 < t`, `IsAnalyticOrderOnDisc m t f`,
`0 ≤ m + l`). -/
theorem taylorCoeffZero_shiftOp {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {t : ℝ} (ht : 0 < t)
    {f : ℂ → ℂ} (hf : IsAnalyticOrderOnDisc m t f) (k : ℕ) :
    taylorCoeffZero (shiftOp m l f) k =
      if ((m : ℤ) + l).toNat ≤ k then taylorCoeffZero f (k - l).toNat else 0 := by
  let a : ℕ → ℂ := fun j ↦
    if ((m : ℤ) + l).toNat ≤ j then taylorCoeffZero f (j - l).toNat else 0
  have ha_ball : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun j : ℕ ↦ (a j * (t : ℂ) ^ j) * w ^ j) (shiftOp m l f ((t : ℂ) * w)) := by
    intro w hw
    have htz : (t : ℂ) * w ∈ Metric.ball (0 : ℂ) t := by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
    have hs := hasSum_shiftOp hml ht hf htz
    rw [← hasSum_nat_add_iff' ((m : ℤ) + l).toNat, Finset.sum_eq_zero fun i hi ↦ by
      have hlt : ¬ ((m : ℤ) + l).toNat ≤ i := by have := Finset.mem_range.mp hi; omega
      dsimp only [a]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt, zero_mul, zero_mul], sub_zero]
    refine hs.congr_fun fun n ↦ ?_
    have hk : ((m : ℤ) + l).toNat ≤ n + ((m : ℤ) + l).toNat := Nat.le_add_left _ _
    have he2 : ((n + m : ℤ) + l).toNat = n + ((m : ℤ) + l).toNat := by omega
    dsimp only [a]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, he2, mul_pow,
      show (↑(n + ((m : ℤ) + l).toNat) - l).toNat = n + m by omega]
    ring
  have hcoeff := taylorCoeffZero_eq_of_hasSum_on_ball ha_ball k
  rw [taylorCoeffZero_comp_ofReal_mul t k, mul_comm (a k)] at hcoeff
  have hmul := mul_left_cancel₀ (pow_ne_zero k (ofReal_ne_zero.mpr ht.ne')) hcoeff
  simpa [a] using hmul

/-- Shifted Hadamard convolution operator `A_h^{m,l} f = S_{m,l}(h * f)`. -/
noncomputable def hadamardShiftOp (h : ℂ → ℂ) (m : ℕ) (l : ℤ) (f : ℂ → ℂ) : ℂ → ℂ :=
  shiftOp m l (hadamardProd h f)

/-- Definitional expansion of `hadamardShiftOp`. -/
theorem hadamardShiftOp_def (h : ℂ → ℂ) (m : ℕ) (l : ℤ) (f : ℂ → ℂ) :
    hadamardShiftOp h m l f = shiftOp m l (hadamardProd h f) := by
  rw [hadamardShiftOp]

/-- Pointwise evaluation of `hadamardShiftOp`. -/
@[simp, grind =]
theorem hadamardShiftOp_apply (h : ℂ → ℂ) (m : ℕ) (l : ℤ) (f : ℂ → ℂ) (z : ℂ) :
    hadamardShiftOp h m l f z = shiftOp m l (hadamardProd h f) z := by
  rw [hadamardShiftOp]

/-- Positive homogeneity of `hadamardShiftOp` in `f`. -/
theorem hadamardShiftOp_const_mul (h : ℂ → ℂ) (m : ℕ) (l : ℤ) (c : ℂ) (f : ℂ → ℂ) (z : ℂ) :
    hadamardShiftOp h m l (fun w ↦ c * f w) z = c * hadamardShiftOp h m l f z := by
  have hprod : hadamardProd h (fun w ↦ c * f w) = fun w ↦ c * hadamardProd h f w := by
    ext w; simp only [hadamardProd_apply, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_; rw [taylorCoeffZero_const_mul]; ring
  rw [hadamardShiftOp_apply, hprod, shiftOp_const_mul, hadamardShiftOp_apply]

/-- Generalized Hadamard product differentiability on `Metric.ball (0 : ℂ) (s * t)` for `h`
holomorphic on `ball 0 s` and `f` holomorphic on `ball 0 t` (`0 < s`, `0 < t`). -/
theorem differentiableOn_hadamardProd_ball {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {h f : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s))
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) :
    DifferentiableOn ℂ (hadamardProd h f) (Metric.ball (0 : ℂ) (s * t)) := by
  let h₁ : ℂ → ℂ := fun w ↦ h ((s : ℂ) * w)
  let f₁ : ℂ → ℂ := fun w ↦ f ((t : ℂ) * w)
  have hh₁ : DifferentiableOn ℂ h₁ (Metric.ball (0 : ℂ) 1) :=
    hh.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
      simpa using mul_lt_mul_of_pos_left hw hs
  have hf₁ : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) 1) :=
    hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
  have hprod := differentiableOn_hadamardProd hh₁ hf₁
  have heq : Set.EqOn (fun z : ℂ ↦ hadamardProd h₁ f₁ (((s * t : ℝ) : ℂ)⁻¹ * z))
      (hadamardProd h f) (Metric.ball (0 : ℂ) (s * t)) := fun z _ ↦ by
    simp only [hadamardProd_apply, h₁, f₁]
    refine tsum_congr fun n ↦ ?_
    rw [taylorCoeffZero_comp_ofReal_mul s n, taylorCoeffZero_comp_ofReal_mul t n,
      mul_pow, inv_pow, ofReal_mul, mul_pow]
    have hsn : (s : ℂ) ^ n ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr hs.ne')
    have htn : (t : ℂ) ^ n ≠ 0 := pow_ne_zero n (ofReal_ne_zero.mpr ht.ne')
    field_simp [hsn, htn]
  refine (hprod.comp ((differentiableOn_const (((s * t : ℝ) : ℂ)⁻¹)).mul differentiableOn_id)
    fun z hz ↦ ?_).congr fun z hz ↦ ?_
  · dsimp only [Pi.mul_apply, id_eq]
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, norm_inv, norm_real, Real.norm_of_nonneg (mul_pos hs ht).le,
      inv_mul_lt_iff₀ (mul_pos hs ht), mul_one]
    exact hz
  · dsimp only [Function.comp_apply, Pi.mul_apply, id_eq]
    exact (heq hz).symm

/-- Coefficient multiplicativity of `hadamardProd` on general balls `ball 0 s` and `ball 0 t`. -/
theorem taylorCoeffZero_hadamardProd_ball {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {h f : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s))
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) t)) (n : ℕ) :
    taylorCoeffZero (hadamardProd h f) n = taylorCoeffZero h n * taylorCoeffZero f n := by
  let h₁ : ℂ → ℂ := fun w ↦ h ((s : ℂ) * w)
  let f₁ : ℂ → ℂ := fun w ↦ f ((t : ℂ) * w)
  have hh₁ : DifferentiableOn ℂ h₁ (Metric.ball (0 : ℂ) 1) :=
    hh.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg hs.le]
      simpa using mul_lt_mul_of_pos_left hw hs
  have hf₁ : DifferentiableOn ℂ f₁ (Metric.ball (0 : ℂ) 1) :=
    hf.comp ((differentiableOn_const _).mul differentiableOn_id) fun w hw ↦ by
      rw [mem_ball_zero_iff] at hw ⊢
      rw [norm_mul, norm_real, Real.norm_of_nonneg ht.le]
      simpa using mul_lt_mul_of_pos_left hw ht
  have hsum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((s * t : ℂ) ^ k * (taylorCoeffZero h k * taylorCoeffZero f k)) * w ^ k)
        (hadamardProd h f (((s * t : ℝ) : ℂ) * w)) := fun w hw ↦ by
    have hs1 := hasSum_hadamardProd hh₁ hf₁ hw
    have hprod_eq : hadamardProd h₁ f₁ w = hadamardProd h f (((s * t : ℝ) : ℂ) * w) := by
      simp only [hadamardProd_apply, h₁, f₁]
      refine tsum_congr fun k ↦ ?_
      rw [taylorCoeffZero_comp_ofReal_mul s k, taylorCoeffZero_comp_ofReal_mul t k,
        ofReal_mul, mul_pow]; ring
    rw [hprod_eq] at hs1
    refine hs1.congr_fun fun k ↦ ?_
    rw [taylorCoeffZero_comp_ofReal_mul s k, taylorCoeffZero_comp_ofReal_mul t k]; ring
  have hc := taylorCoeffZero_eq_of_hasSum_on_ball hsum n
  rw [taylorCoeffZero_comp_ofReal_mul (s * t) n, ← ofReal_mul] at hc
  exact mul_left_cancel₀ (pow_ne_zero n (ofReal_ne_zero.mpr (mul_pos hs ht).ne')) hc

/-- `hadamardProd h f` inherits `IsAnalyticOrderOnDisc m (s * t)` from `f` (or `h`). -/
theorem isAnalyticOrderOnDisc_hadamardProd_ball {m : ℕ} {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {h f : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s))
    (hf : IsAnalyticOrderOnDisc m t f) :
    IsAnalyticOrderOnDisc m (s * t) (hadamardProd h f) :=
  ⟨differentiableOn_hadamardProd_ball hs ht hh hf.1, fun k hk ↦ by
    rw [taylorCoeffZero_hadamardProd_ball hs ht hh hf.1 k, hf.2 k hk, mul_zero]⟩

/-- `hadamardShiftOp h m l f` is holomorphic on `Metric.ball (0 : ℂ) (s * t)`. -/
theorem differentiableOn_hadamardShiftOp {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {h f : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s))
    (hf : IsAnalyticOrderOnDisc m t f) :
    DifferentiableOn ℂ (hadamardShiftOp h m l f) (Metric.ball (0 : ℂ) (s * t)) :=
  differentiableOn_shiftOp hml (mul_pos hs ht)
    (isAnalyticOrderOnDisc_hadamardProd_ball hs ht hh hf)

/-- Power-series expansion of `hadamardShiftOp h m l f` on `Metric.ball (0 : ℂ) (s * t)`. -/
theorem hasSum_hadamardShiftOp {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l) {s t : ℝ}
    (hs : 0 < s) (ht : 0 < t) {h f : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s))
    (hf : IsAnalyticOrderOnDisc m t f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) (s * t)) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero h (n + m) * taylorCoeffZero f (n + m) *
      z ^ ((n + m : ℤ) + l).toNat) (hadamardShiftOp h m l f z) := by
  have hs1 := hasSum_shiftOp hml (mul_pos hs ht)
    (isAnalyticOrderOnDisc_hadamardProd_ball hs ht hh hf) hz
  refine hs1.congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_hadamardProd_ball hs ht hh hf.1 (n + m)]

/-- Exact real evaluation of `‖hadamardShiftOp h m l (majorantFun f) r‖` when `h` has real
nonnegative Taylor coefficients `c n` for `n ≥ m`. -/
theorem norm_hadamardShiftOp_majorantFun_ofReal_eq {m : ℕ} {l : ℤ} (hml : 0 ≤ (m : ℤ) + l)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) {h f : ℂ → ℂ} {c : ℕ → ℝ}
    (hh : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) s)) (hc_nn : ∀ n, m ≤ n → 0 ≤ c n)
    (hh_c : ∀ n, m ≤ n → taylorCoeffZero h n = (c n : ℂ)) (hf : IsAnalyticOrderOnDisc m t f)
    {r : ℝ} (hr0 : 0 ≤ r) (hrst : r < s * t) :
    ‖hadamardShiftOp h m l (majorantFun f) (r : ℂ)‖ =
      ∑' n : ℕ, c (n + m) * ‖taylorCoeffZero f (n + m)‖ * r ^ ((n + m : ℤ) + l).toNat := by
  have hmem : (r : ℂ) ∈ Metric.ball (0 : ℂ) (s * t) := by
    rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg hr0]; exact hrst
  have hs_maj := hasSum_hadamardShiftOp hml hs ht hh (hf.majorantFun ht) hmem
  have hreal_sum : HasSum (fun n : ℕ ↦ ((c (n + m) * ‖taylorCoeffZero f (n + m)‖ *
      r ^ ((n + m : ℤ) + l).toNat : ℝ) : ℂ)) (hadamardShiftOp h m l (majorantFun f) (r : ℂ)) := by
    refine hs_maj.congr_fun fun n ↦ ?_
    rw [hh_c (n + m) (Nat.le_add_left m n), taylorCoeffZero_majorantFun ht hf.1 (n + m)]
    push_cast; rfl
  have hsum_r : HasSum (fun n : ℕ ↦ c (n + m) * ‖taylorCoeffZero f (n + m)‖ *
      r ^ ((n + m : ℤ) + l).toNat)
      (∑' n : ℕ, c (n + m) * ‖taylorCoeffZero f (n + m)‖ * r ^ ((n + m : ℤ) + l).toNat) := by
    have hnorm : Summable (fun n : ℕ ↦ ‖((c (n + m) * ‖taylorCoeffZero f (n + m)‖ *
        r ^ ((n + m : ℤ) + l).toNat : ℝ) : ℂ)‖) := hreal_sum.summable.norm
    refine (Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hnorm).hasSum
    · exact mul_nonneg (mul_nonneg (hc_nn _ (Nat.le_add_left _ _)) (norm_nonneg _))
        (pow_nonneg hr0 _)
    · rw [norm_real, Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hc_nn _ (Nat.le_add_left _ _))
        (norm_nonneg _)) (pow_nonneg hr0 _))]
  have huniq := hreal_sum.unique (Complex.hasSum_ofReal.mpr hsum_r)
  rw [huniq, norm_real, Real.norm_of_nonneg (tsum_nonneg fun n ↦
    mul_nonneg (mul_nonneg (hc_nn _ (Nat.le_add_left _ _)) (norm_nonneg _)) (pow_nonneg hr0 _))]

private lemma ascPochhammer_succ_div_factorial_eq_choose (m k : ℕ) :
    (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) / (k.factorial : ℝ) =
      ((Nat.choose (m + k) m : ℕ) : ℝ) := by
  have hpoch : (ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, mul_right_comm, ih, show m + (k + 1) = m + k + 1 by omega,
        Nat.factorial_succ (m + k)]
      push_cast; ring
  have hm_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right m k)
  rw [show m + k - m = k by omega] at hch
  have hch_r : ((Nat.choose (m + k) m : ℕ) : ℝ) * (m.factorial : ℝ) * (k.factorial : ℝ) =
      ((m + k).factorial : ℝ) := by exact_mod_cast hch
  rw [div_eq_iff hk_ne]
  exact mul_right_cancel₀ hm_ne (by linarith)

/-- Differentiation operator realization `\label{defderiv}`: on `Metric.ball (0 : ℂ) 1`,
`iteratedDeriv m f z = m ! * hadamardShiftOp (fun w ↦ w ^ m / (1 - w) ^ (m + 1)) m (-m) f z`. -/
theorem iteratedDeriv_eq_factorial_smul_hadamardShiftOp (m : ℕ) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    iteratedDeriv m f z =
      (m.factorial : ℂ) *
        hadamardShiftOp (fun w : ℂ ↦ w ^ m / (1 - w) ^ (m + 1)) m (-(m : ℤ)) f z := by
  let h : ℂ → ℂ := fun w ↦ w ^ m / (1 - w) ^ (m + 1)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball (0 : ℂ) 1) := by
    refine (differentiableOn_id.pow m).div ((differentiableOn_const 1 |>.sub
      differentiableOn_id).pow (m + 1)) fun w hw ↦ pow_ne_zero _ ?_
    rw [mem_ball_zero_iff] at hw
    intro heq
    have hnorm := congrArg norm (sub_eq_zero.mp heq)
    rw [norm_one] at hnorm; linarith
  have hh_sum : ∀ w ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun n : ℕ ↦ (if m ≤ n then (Nat.choose n m : ℂ) else 0) * w ^ n) (h w) := by
    intro w hw
    have h1w : 1 - w ≠ 0 := by
      rw [mem_ball_zero_iff] at hw; intro heq
      have hnorm := congrArg norm (sub_eq_zero.mp heq)
      rw [norm_one] at hnorm; linarith
    have hbin := hasSum_one_sub_cpow_neg ((m + 1 : ℕ) : ℝ) hw
    have hpow : (1 - w) ^ (-(((m + 1 : ℕ) : ℝ) : ℂ)) = ((1 - w) ^ (m + 1))⁻¹ := by
      rw [cpow_neg, ofReal_natCast, cpow_natCast]
    rw [hpow] at hbin
    have hmul := hbin.mul_left (w ^ m)
    rw [show w ^ m * ((1 - w) ^ (m + 1))⁻¹ = h w by simp [h, div_eq_mul_inv]] at hmul
    rw [← hasSum_nat_add_iff' m, Finset.sum_eq_zero fun k hk ↦ by
      have hlt : ¬ m ≤ k := by have := Finset.mem_range.mp hk; omega
      simp [hlt], sub_zero]
    refine hmul.congr_fun fun k ↦ ?_
    have hle : m ≤ k + m := Nat.le_add_left m k
    have hch := ascPochhammer_succ_div_factorial_eq_choose m k
    rw [show m + k = k + m by omega] at hch
    simp only [hle, ite_true, pow_add]
    rw [show (((ascPochhammer ℝ k).eval ((m + 1 : ℕ) : ℝ) / (k.factorial : ℝ) : ℝ) : ℂ) =
      ((Nat.choose (k + m) m : ℕ) : ℂ) by exact_mod_cast hch]
    ring
  have hh_coeff : ∀ n : ℕ, m ≤ n → taylorCoeffZero h n = (Nat.choose n m : ℂ) := fun n hn ↦ by
    rw [taylorCoeffZero_eq_of_hasSum_on_ball hh_sum n]; simp [hn]
  have hshift_sum : HasSum (fun k : ℕ ↦ ((m.factorial : ℂ) * (Nat.choose (k + m) m : ℂ) *
      taylorCoeffZero f (k + m)) * z ^ k)
      ((m.factorial : ℂ) * hadamardShiftOp h m (-(m : ℤ)) f z) := by
    have hprod_sum : HasSum (fun k : ℕ ↦ (taylorCoeffZero h (k + m) * taylorCoeffZero f (k + m)) *
        z ^ k) (hadamardShiftOp h m (-(m : ℤ)) f z) := by
      have hprod_zero : ∀ k < m, taylorCoeffZero (hadamardProd h f) k = 0 := fun k hk ↦ by
        rw [taylorCoeffZero_hadamardProd hh_diff hf,
          taylorCoeffZero_eq_of_hasSum_on_ball hh_sum k]
        simp [hk.not_ge]
      have hs := hasSum_shiftOp (m := m) (l := -(m : ℤ)) (by omega) one_pos
        ⟨differentiableOn_hadamardProd hh_diff hf, hprod_zero⟩ hz
      refine hs.congr_fun fun k ↦ ?_
      rw [taylorCoeffZero_hadamardProd hh_diff hf,
        show ((k + m : ℤ) + -(m : ℤ)).toNat = k by omega]
    refine (hprod_sum.mul_left (m.factorial : ℂ)).congr_fun fun k ↦ ?_
    rw [hh_coeff (k + m) (Nat.le_add_left m k)]; ring
  have hd_diff : DifferentiableOn ℂ (iteratedDeriv m f) (Metric.ball (0 : ℂ) 1) := by
    have key : ∀ (n : ℕ) (g : ℂ → ℂ), DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1) →
        DifferentiableOn ℂ (iteratedDeriv n g) (Metric.ball (0 : ℂ) 1) := by
      intro n
      induction n with
      | zero => intro g hg; simpa using hg
      | succ n ih => intro g hg; rw [iteratedDeriv_succ']; exact ih _ (hg.deriv isOpen_ball)
    exact key m f hf
  have hd_sum : HasSum (fun k : ℕ ↦ taylorCoeffZero (iteratedDeriv m f) k * z ^ k)
      (iteratedDeriv m f z) :=
    hasSum_taylorCoeffZero_mul_pow hd_diff hz
  refine hd_sum.unique (hshift_sum.congr_fun fun k ↦ ?_)
  have hid : iteratedDeriv k (iteratedDeriv m f) 0 = iteratedDeriv (k + m) f 0 := by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]
  rw [taylorCoeffZero_def, hid]
  have hfac : ((k + m).factorial : ℂ) =
      (m.factorial : ℂ) * (k.factorial : ℂ) * (Nat.choose (k + m) m : ℂ) := by
    have hc := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m k)
    rw [show k + m - m = k by omega] at hc
    have hcr : ((Nat.choose (k + m) m : ℕ) : ℂ) * (m.factorial : ℂ) * (k.factorial : ℂ) =
        ((k + m).factorial : ℂ) := by exact_mod_cast hc
    linear_combination -hcr
  have hk_ne : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf_fac : ((k + m).factorial : ℂ) * taylorCoeffZero f (k + m) =
      iteratedDeriv (k + m) f 0 := by
    rw [taylorCoeffZero_def,
      mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m)))]
  congr 1
  calc iteratedDeriv (k + m) f 0 / (k.factorial : ℂ)
      = ((k + m).factorial : ℂ) * taylorCoeffZero f (k + m) / (k.factorial : ℂ) := by
          rw [hf_fac]
    _ = ((m.factorial : ℂ) * (k.factorial : ℂ) * (Nat.choose (k + m) m : ℂ) *
          taylorCoeffZero f (k + m)) / (k.factorial : ℂ) := by rw [hfac]
    _ = (m.factorial : ℂ) * (Nat.choose (k + m) m : ℂ) * taylorCoeffZero f (k + m) := by
          field_simp [hk_ne]

/-- Integration operator realization `\label{int}`: on `Metric.ball (0 : ℂ) 1`,
`z * ∫ t in (0 : ℝ)..1, f (t * z) = hadamardShiftOp Complex.negLogOneSubDivZ 0 1 f z`. -/
theorem integral_eq_hadamardShiftOp_negLogOneSubDivZ {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    z * (∫ t in (0 : ℝ)..1, f ((t : ℂ) * z)) =
      hadamardShiftOp Complex.negLogOneSubDivZ 0 1 f z := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hs_bound : Summable (fun n : ℕ ↦ ‖taylorCoeffZero f n‖ * ‖z‖ ^ n) :=
    summable_norm_taylorCoeffZero_mul_pow_of_nonneg hf (norm_nonneg z) hz_norm
  have hser_f : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasSum (fun n : ℕ ↦ taylorCoeffZero f n * ((t : ℂ) * z) ^ n) (f ((t : ℂ) * z)) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have htz : (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, norm_real, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt hz_norm
    exact hasSum_taylorCoeffZero_mul_pow hf htz
  have hnorm_bound : ∀ (n : ℕ) (t : ℝ), t ∈ Set.uIcc (0 : ℝ) 1 →
      ‖taylorCoeffZero f n * ((t : ℂ) * z) ^ n‖ ≤ ‖taylorCoeffZero f n‖ * ‖z‖ ^ n := by
    intro n t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    rw [norm_mul, norm_pow, norm_mul, norm_real, Real.norm_of_nonneg ht.1, mul_pow]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (pow_nonneg (norm_nonneg z) n) (pow_le_one₀ ht.1 ht.2))
      (norm_nonneg _)
  have hint_tsum : (∫ t in (0 : ℝ)..1, f ((t : ℂ) * z)) =
      ∑' n : ℕ, ∫ t in (0 : ℝ)..1, taylorCoeffZero f n * ((t : ℂ) * z) ^ n := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    have htsum_int : Summable (fun n : ℕ ↦
        ∫ t in Set.Ioc (0 : ℝ) 1, ‖taylorCoeffZero f n * ((t : ℂ) * z) ^ n‖ ∂volume) := by
      refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) hs_bound
      have hint_norm : Integrable (fun t : ℝ ↦ ‖taylorCoeffZero f n * ((t : ℂ) * z) ^ n‖)
          (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
        ((by fun_prop : Continuous fun t : ℝ ↦
          ‖taylorCoeffZero f n * ((t : ℂ) * z) ^ n‖).continuousOn.integrableOn_Icc).mono_set
            Ioc_subset_Icc_self
      calc ∫ t in Set.Ioc (0 : ℝ) 1, ‖taylorCoeffZero f n * ((t : ℂ) * z) ^ n‖ ∂volume
          ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (‖taylorCoeffZero f n‖ * ‖z‖ ^ n) ∂volume := by
            refine setIntegral_mono_on hint_norm
              (continuousOn_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              measurableSet_Ioc fun t ht ↦ hnorm_bound n t ?_
            rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
            exact Ioc_subset_Icc_self ht
        _ = ‖taylorCoeffZero f n‖ * ‖z‖ ^ n := by simp
    have hF_int : ∀ n : ℕ, Integrable (fun t : ℝ ↦ taylorCoeffZero f n * ((t : ℂ) * z) ^ n)
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) := fun n ↦
      ((by fun_prop : Continuous fun t : ℝ ↦
        taylorCoeffZero f n * ((t : ℂ) * z) ^ n).continuousOn.integrableOn_Icc).mono_set
          Ioc_subset_Icc_self
    have htsum_eq := (MeasureTheory.integral_tsum_of_summable_integral_norm hF_int htsum_int).symm
    have hcongr : ∫ t in Set.Ioc (0 : ℝ) 1, f ((t : ℂ) * z) ∂volume =
        ∫ t in Set.Ioc (0 : ℝ) 1, ∑' n : ℕ, taylorCoeffZero f n * ((t : ℂ) * z) ^ n ∂volume :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦
        (hser_f t (by
          rw [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
          exact Ioc_subset_Icc_self ht)).tsum_eq.symm
    exact hcongr.trans htsum_eq
  have hint_term : ∀ n : ℕ, (∫ t in (0 : ℝ)..1, taylorCoeffZero f n * ((t : ℂ) * z) ^ n) =
      taylorCoeffZero f n * z ^ n / ((n + 1 : ℕ) : ℂ) := fun n ↦ by
    have hpow_int : (∫ t in (0 : ℝ)..1, (t : ℝ) ^ n) = 1 / ((n + 1 : ℕ) : ℝ) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ u ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) (t ^ n) t := fun t _ ↦ by
        have h := (hasDerivAt_pow (n + 1) t).div_const ((n + 1 : ℕ) : ℝ)
        refine h.congr_deriv ?_
        have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        simp only [Nat.add_sub_cancel]; field_simp [hne]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun t : ℝ ↦ t ^ n).intervalIntegrable 0 1)]
      simp [one_pow, zero_pow (Nat.succ_ne_zero n)]
    have hrew : (fun t : ℝ ↦ taylorCoeffZero f n * ((t : ℂ) * z) ^ n) =
        fun t : ℝ ↦ (taylorCoeffZero f n * z ^ n) * ((t : ℝ) : ℂ) ^ n := by
      ext t; rw [mul_pow]; ring
    rw [hrew, intervalIntegral.integral_const_mul]
    have hof : (∫ t in (0 : ℝ)..1, ((t : ℝ) : ℂ) ^ n) =
        ((∫ t in (0 : ℝ)..1, t ^ n : ℝ) : ℂ) := by
      simpa only [ofReal_pow] using (intervalIntegral.integral_ofReal (f := fun t : ℝ ↦ t ^ n))
    rw [hof, hpow_int]; push_cast; ring
  have hhas_int : HasSum (fun n : ℕ ↦ taylorCoeffZero f n * z ^ n / ((n + 1 : ℕ) : ℂ))
      (∫ t in (0 : ℝ)..1, f ((t : ℂ) * z)) := by
    have hsum_fn : HasSum (fun n : ℕ ↦ ∫ t in (0 : ℝ)..1, taylorCoeffZero f n * ((t : ℂ) * z) ^ n)
        (∫ t in (0 : ℝ)..1, f ((t : ℂ) * z)) := by
      rw [hint_tsum]
      refine (Summable.of_norm ?_).hasSum
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hs_bound
      rw [hint_term n, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
      have hge1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
      exact div_le_self (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg z) n)) hge1
    exact hsum_fn.congr_fun fun n ↦ (hint_term n).symm
  have hlog_coeff : ∀ n : ℕ,
      taylorCoeffZero Complex.negLogOneSubDivZ n = 1 / ((n + 1 : ℕ) : ℂ) :=
    fun n ↦ taylorCoeffZero_eq_of_hasSum_on_ball
      (a := fun k : ℕ ↦ 1 / ((k + 1 : ℕ) : ℂ)) (fun _ hw ↦
        (Complex.hasSum_negLogOneSubDivZ hw).congr_fun fun k ↦ by push_cast; ring) n
  have hprod_sum := hasSum_hadamardShiftOp (m := 0) (l := 1) (by omega) one_pos one_pos
    Complex.differentiableOn_negLogOneSubDivZ_ball (isAnalyticOrderOnDisc_zero.mpr hf)
    (by simpa only [mul_one] using hz)
  have hmul_sum := hhas_int.mul_left z
  refine hmul_sum.unique (hprod_sum.congr_fun fun n ↦ ?_)
  have hpow : ((n : ℤ) + ((0 : ℕ) : ℤ) + 1).toNat = n + 1 := by omega
  simp only [Nat.add_zero, hpow, hlog_coeff n, pow_succ]
  ring

end HadamardShiftOperators

end Papers.arxiv_2503_16313
