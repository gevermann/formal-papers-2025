module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Di Yu, Shane G. Henderson, Raghu Pasupathy,
   "Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces",
   arXiv:2507.09808 (v1), https://arxiv.org/abs/2507.09808. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09808.Preliminaries
public import Papers.arxiv_2507_09808.FrankWolfe
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Counterexamples for Statement Discrepancies in Section 3.2 and Appendix B

Constructive Lean 4 counterexamples demonstrating statement discrepancies in Section 3.2 and
general `L`-smooth quadratic upper bounds of Di Yu, Shane G. Henderson, and Raghu Pasupathy,
"Frank-Wolfe Recursions for the Emergency Response Problem on Measure Spaces"
(`arXiv:2507.09808v1`, `CC BY 4.0`).

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `not_dFW_bound_unscaled`: counterexample to the dFW complexity bound without the `1 / b`
  mass-scaling factor (`b = 1 / 16`, `k = 1`).
- `not_smoothFunctional_half_of_isLSmooth`: counterexample to the `(L / (2 * b)) * tvDist ^ 2`
  smooth functional inequality for arbitrary `L`-smooth functionals under `tvDist = sup_A`.
- `not_fcFW_decrease_of_empty_init`: counterexample to fc-FW sufficient decrease at `k = 0` when
  `A₀ = ∅` and `μ₀ ∉ conv(A₀)`.

## Source correspondence

- Section 3.2 and
  Appendix B: `not_dFW_bound_unscaled`,
  `not_smoothFunctional_half_of_isLSmooth`, `not_fcFW_decrease_of_empty_init`.

## Formalization Notes

Documents statement discrepancies in `\label{thm:dFWcomp}`, `\label{lemma:decrease}` at `k = 0`,
and general `L`-smooth quadratic upper bounds under `\label{totvar}`; see
`README.md#formalization-notes`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace Papers.arxiv_2507_09808

/-! ### Common Half-Plane / Strip Functional Helpers -/

private noncomputable def errHalfPlane : Set Plane2 :=
  {x : Plane2 | x 0 ≤ 0}

private theorem measurableSet_errHalfPlane : MeasurableSet errHalfPlane := by
  have hcont : Continuous (fun x : Plane2 ↦ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).continuous.comp
      (PiLp.continuous_ofLp 2 _)
  exact measurableSet_Iic.preimage hcont.measurable

private theorem convex_indicator_errHalfPlane_sq (X : Set Plane2) (b c : ℝ) :
    IsConvexOnMeasures X b (fun μ ↦ (μ.real errHalfPlane - c) ^ 2) := by
  intro μ₁ h₁ μ₂ h₂ t ht
  have : IsFiniteMeasure μ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
  have : IsFiniteMeasure μ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
  dsimp only
  rw [convexCombMeasure_real_apply ht]
  nlinarith [sq_nonneg ((μ₁.real errHalfPlane) - (μ₂.real errHalfPlane)),
    mul_nonneg ht.1 (sub_nonneg.mpr ht.2)]

private theorem hasVonMisesDeriv_eval_set {X : Set Plane2} {b : ℝ}
    {S : Set Plane2} (hSm : MeasurableSet S) {f f' : ℝ → ℝ}
    (hf : ∀ p : ℝ, HasDerivAt f (f' p) p) :
    HasVonMisesDeriv X b (fun μ ↦ f (μ.real S)) := by
  classical
  intro μ hμ
  have : IsFiniteMeasure μ := isFiniteMeasure_of_mem_fixedMassMeasures hμ
  let φ : Plane2 → ℝ := S.indicator (fun _ ↦ f' (μ.real S))
  refine ⟨φ, (measurable_const.indicator hSm), ?_, ?_⟩
  · intro ν hν
    have : IsFiniteMeasure ν := isFiniteMeasure_of_mem_fixedMassMeasures hν
    exact (integrable_const _).indicator hSm
  · intro ν hν
    have : IsFiniteMeasure ν := isFiniteMeasure_of_mem_fixedMassMeasures hν
    have hint_eq : ∀ (σ : Measure Plane2), IsFiniteMeasure σ →
        ∫ x, φ x ∂σ = f' (μ.real S) * σ.real S := by
      intro σ hfin
      rw [integral_indicator hSm, MeasureTheory.setIntegral_const, smul_eq_mul,
        mul_comm, Measure.real]
    rw [hint_eq ν ‹_›, hint_eq μ ‹_›]
    have hdiff_at : HasDerivAt (fun t : ℝ ↦ f ((1 - t) * μ.real S + t * ν.real S))
        (f' (μ.real S) * (ν.real S - μ.real S)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * μ.real S + t * ν.real S)
          (ν.real S - μ.real S) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ μ.real S + t * (ν.real S - μ.real S))
            (ν.real S - μ.real S) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (ν.real S - μ.real S)).const_add
            (μ.real S)).congr_deriv (by ring)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
      exact (((hf ((1 - (0 : ℝ)) * μ.real S + 0 * ν.real S)).comp (0 : ℝ) hlin).congr_deriv
        (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ rfl)
    have htend : Tendsto (fun t : ℝ ↦ (f ((1 - t) * μ.real S + t * ν.real S) - f (μ.real S)) / t)
        (𝓝[>] 0) (𝓝 (f' (μ.real S) * ν.real S - f' (μ.real S) * μ.real S)) := by
      have hslope : Tendsto (slope (fun t : ℝ ↦ f ((1 - t) * μ.real S + t * ν.real S)) 0)
          (𝓝[≠] 0) (𝓝 (f' (μ.real S) * (ν.real S - μ.real S))) :=
        hasDerivAt_iff_tendsto_slope.mp hdiff_at
      have hsub := hslope.mono_left
        (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 (fun _ ht ↦ ne_of_gt ht))
      refine (hsub.congr fun t ↦ ?_).trans_eq (congrArg 𝓝 (by ring))
      simp [slope, div_eq_inv_mul]
    refine htend.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [convexCombMeasure_real_apply ⟨ht.1.le, ht.2.le⟩]

private theorem influenceFunction_eval_set {X : Set Plane2} {b : ℝ} (hb : 0 ≤ b)
    {S : Set Plane2} {f f' : ℝ → ℝ}
    (hf : ∀ p : ℝ, HasDerivAt f (f' p) p)
    {μ : Measure Plane2} (hμ : μ ∈ fixedMassMeasures X b) {x : Plane2} (hx : x ∈ X) :
    influenceFunction (fun σ ↦ f (σ.real S)) b μ x =
      f' (μ.real S) * (S.indicator (fun _ ↦ b) x - μ.real S) := by
  have : IsFiniteMeasure μ := isFiniteMeasure_of_mem_fixedMassMeasures hμ
  have hν := scaledDirac_mem_fixedMassMeasures hb hx
  have : IsFiniteMeasure (scaledDirac b x) := isFiniteMeasure_of_mem_fixedMassMeasures hν
  classical
  have hd : HasDirectionalDeriv (fun σ ↦ f (σ.real S)) μ (scaledDirac b x)
      (f' (μ.real S) * (S.indicator (fun _ ↦ b) x - μ.real S)) := by
    have hdiff_at : HasDerivAt (fun t : ℝ ↦ f ((1 - t) * μ.real S + t * (scaledDirac b x).real S))
        (f' (μ.real S) * ((scaledDirac b x).real S - μ.real S)) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * μ.real S + t * (scaledDirac b x).real S)
          ((scaledDirac b x).real S - μ.real S) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ μ.real S + t * ((scaledDirac b x).real S - μ.real S))
            ((scaledDirac b x).real S - μ.real S) 0 := by
          simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
            ((scaledDirac b x).real S - μ.real S)).const_add (μ.real S)).congr_deriv (by ring)
        exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
      exact (((hf ((1 - (0 : ℝ)) * μ.real S + 0 * (scaledDirac b x).real S)).comp
        (0 : ℝ) hlin).congr_deriv (by simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun t ↦ rfl)
    have hslope : Tendsto
        (slope (fun t : ℝ ↦ f ((1 - t) * μ.real S + t * (scaledDirac b x).real S)) 0)
        (𝓝[≠] 0) (𝓝 (f' (μ.real S) * ((scaledDirac b x).real S - μ.real S))) :=
      hasDerivAt_iff_tendsto_slope.mp hdiff_at
    have hsub := hslope.mono_left
      (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 (fun _ ht ↦ ne_of_gt ht))
    have hs1 : (scaledDirac b x).real S = S.indicator (fun _ ↦ b) x := by
      rw [scaledDirac_real_apply b hb]
      by_cases hxS : x ∈ S <;> simp [hxS]
    rw [hs1] at hsub
    refine (Tendsto.congr (f₂ := fun t : ℝ ↦
        (f ((1 - t) * μ.real S + t * S.indicator (fun _ ↦ b) x) - f (μ.real S)) / t)
        (fun t ↦ by simp [slope, div_eq_inv_mul]) hsub).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [convexCombMeasure_real_apply ⟨ht.1.le, ht.2.le⟩, hs1]
  rw [influenceFunction_def]
  exact hd.vonMisesDeriv_eq

private theorem isLSmooth_sq_errHalfPlane (X : Set Plane2) {b : ℝ} (hb : 0 ≤ b) :
    IsLSmooth X b (3 * b) (fun σ ↦ (σ.real errHalfPlane - b / 2) ^ 2) := by
  have hf_deriv : ∀ p : ℝ, HasDerivAt (fun r : ℝ ↦ (r - b / 2) ^ 2) (2 * (p - b / 2)) p := by
    intro p
    have hd : HasDerivAt (fun r : ℝ ↦ r - b / 2) 1 p := (hasDerivAt_id p).sub_const (b / 2)
    have hmul : HasDerivAt (fun r : ℝ ↦ (r - b / 2) * (r - b / 2))
        (1 * (p - b / 2) + (p - b / 2) * 1) p := hd.mul hd
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ sq (r - b / 2))
    ring
  have hvm : HasVonMisesDeriv X b (fun σ ↦ (σ.real errHalfPlane - b / 2) ^ 2) :=
    hasVonMisesDeriv_eval_set measurableSet_errHalfPlane hf_deriv
  refine ⟨by positivity, hvm, fun σ₁ h₁ σ₂ h₂ x hx ↦ ?_⟩
  have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
  have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
  rw [influenceFunction_eval_set hb hf_deriv h₁ hx,
    influenceFunction_eval_set hb hf_deriv h₂ hx]
  let u1 := σ₁.real errHalfPlane
  let u2 := σ₂.real errHalfPlane
  have hu1 : u1 ∈ Icc 0 b := ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans_eq (real_univ_of_mem_fixedMassMeasures h₁)⟩
  have hu2 : u2 ∈ Icc 0 b := ⟨measureReal_nonneg,
    (measureReal_mono (subset_univ _)).trans_eq (real_univ_of_mem_fixedMassMeasures h₂)⟩
  have htv : |u1 - u2| ≤ tvDist X σ₁ σ₂ :=
    abs_measureReal_sub_le_tvDist_of_compl_zero
      (compl_eq_zero_of_mem_fixedMassMeasures h₁)
      (compl_eq_zero_of_mem_fixedMassMeasures h₂) measurableSet_errHalfPlane
  by_cases hxA : x ∈ errHalfPlane
  · simp only [Set.indicator_of_mem hxA]
    have hdiff : 2 * (u1 - b / 2) * (b - u1) - 2 * (u2 - b / 2) * (b - u2) =
        (3 * b - 2 * (u1 + u2)) * (u1 - u2) := by ring
    rw [hdiff, abs_mul]
    have hcoef : |3 * b - 2 * (u1 + u2)| ≤ 3 * b := by
      rw [abs_le]; constructor <;> linarith [hu1.1, hu1.2, hu2.1, hu2.2]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left htv (by positivity))
  · simp only [Set.indicator_of_notMem hxA]
    have hdiff : 2 * (u1 - b / 2) * (0 - u1) - 2 * (u2 - b / 2) * (0 - u2) =
        (b - 2 * (u1 + u2)) * (u1 - u2) := by ring
    rw [hdiff, abs_mul]
    have hcoef : |b - 2 * (u1 + u2)| ≤ 3 * b := by
      rw [abs_le]; constructor <;> linarith [hu1.1, hu1.2, hu2.1, hu2.2]
    exact (mul_le_mul_of_nonneg_right hcoef (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left htv (by positivity))

/-! ### Counterexample 1: Missing `1 / b` Scaling in dFW Complexity -/

private noncomputable def errataPt0 : Plane2 := WithLp.toLp 2 ![0, 0]
private noncomputable def errataPt1 : Plane2 := WithLp.toLp 2 ![1, 0]

private theorem errataPt0_mem_closedBall : errataPt0 ∈ Metric.closedBall (0 : Plane2) 1 := by
  simp only [errataPt0, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem errataPt1_mem_closedBall : errataPt1 ∈ Metric.closedBall (0 : Plane2) 1 := by
  simp only [errataPt1, Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

private theorem errataPt0_mem_halfPlane : errataPt0 ∈ errHalfPlane := by
  simp [errHalfPlane, errataPt0]

private theorem errataPt1_notMem_halfPlane : errataPt1 ∉ errHalfPlane := by
  simp [errHalfPlane, errataPt1]

/-- Unscaled deterministic Frank-Wolfe counterexample without the `1 / b` mass factor:
with `X` the closed unit disk, `b = 1 / 16`, and `J(μ) = (μ.real {x | x 0 ≤ 0} - 1 / 32)^2`
(`L = 3 / 16`, `R = 1 / 16`), starting from `μ 0 = (1/16) δ_0`, dFW produces
`μ 1 = (1/16) δ_{(1,0)}`, giving `J(μ 1) - J* = 1 / 1024 > 1 / 2048 = 2 * L * R^2 / (1 + 2)`. -/
theorem not_dFW_bound_unscaled :
    ∃ (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ)
      (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2) (μ_opt : Measure Plane2),
      0 < b ∧ 0 ≤ L ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      IsLSmooth X b L J ∧ IsSmoothFunctional X b L J ∧ IsConvexOnMeasures X b J ∧
      IsDFWSequence X b J μ x_star ∧ μ_opt ∈ fixedMassMeasures X b ∧
      2 * L * (tvDiam X b) ^ 2 / ((1 : ℝ) + 2) < J (μ 1) - J μ_opt := by
  let X : Set Plane2 := Metric.closedBall 0 1
  let b : ℝ := 1 / 16
  let L : ℝ := 3 / 16
  let A : Set Plane2 := errHalfPlane
  let J : Measure Plane2 → ℝ := fun σ ↦ (σ.real A - b / 2) ^ 2
  let p0 : Plane2 := errataPt0
  let p1 : Plane2 := errataPt1
  have hp0X : p0 ∈ X := errataPt0_mem_closedBall
  have hp1X : p1 ∈ X := errataPt1_mem_closedBall
  have hp0A : p0 ∈ A := errataPt0_mem_halfPlane
  have hp1A : p1 ∉ A := errataPt1_notMem_halfPlane
  have hp01 : p0 ≠ p1 := fun h ↦ hp1A (h ▸ hp0A)
  have hb_pos : 0 < b := by norm_num [b]
  let seq : ℕ → Measure Plane2 × Plane2 := Nat.rec
    (scaledDirac b p0, p1)
    (fun k prev ↦
      let μk := convexCombMeasure (2 / ((k : ℝ) + 2)) prev.1 (scaledDirac b prev.2)
      (μk, if μk.real A ≤ b / 2 then p0 else p1))
  let μ : ℕ → Measure Plane2 := fun k ↦ (seq k).1
  let x_star : ℕ → Plane2 := fun k ↦ (seq k).2
  have hμ0 : μ 0 = scaledDirac b p0 := rfl
  have hx0 : x_star 0 = p1 := rfl
  have hμ1 : μ 1 = scaledDirac b p1 := by
    have h2 : (2 : ℝ) / ((0 : ℝ) + 2) = 1 := by norm_num
    change convexCombMeasure (2 / ((0 : ℕ) + 2)) (scaledDirac b p0) (scaledDirac b p1) =
      scaledDirac b p1
    rw [Nat.cast_zero, h2, convexCombMeasure_one]
  let μ_opt : Measure Plane2 := convexCombMeasure (1 / 2) (scaledDirac b p0) (scaledDirac b p1)
  have hopt_mem : μ_opt ∈ fixedMassMeasures X b :=
    convexCombMeasure_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures hb_pos.le hp0X)
      (scaledDirac_mem_fixedMassMeasures hb_pos.le hp1X) ⟨by norm_num, by norm_num⟩
  have hJ_opt : J μ_opt = 0 := by
    classical
    have h1 : (scaledDirac b p0).real A = b := by
      rw [scaledDirac_real_apply b hb_pos.le]; simp [hp0A]
    have h2 : (scaledDirac b p1).real A = 0 := by
      rw [scaledDirac_real_apply b hb_pos.le]; simp [hp1A]
    have : IsFiniteMeasure (scaledDirac b p0) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures hb_pos.le hp0X)
    have : IsFiniteMeasure (scaledDirac b p1) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures hb_pos.le hp1X)
    have hm : μ_opt.real A = b / 2 := by
      dsimp [μ_opt]
      rw [convexCombMeasure_real_apply ⟨by norm_num, by norm_num⟩, h1, h2]
      ring
    simp [J, hm]
  have hJ_μ1 : J (μ 1) = (b / 2) ^ 2 := by
    classical
    have h1 : (μ 1).real A = 0 := by
      rw [hμ1, scaledDirac_real_apply b hb_pos.le]; simp [hp1A]
    simp [J, h1]
  have hf_deriv : ∀ p : ℝ, HasDerivAt (fun r : ℝ ↦ (r - b / 2) ^ 2) (2 * (p - b / 2)) p := by
    intro p
    have hd : HasDerivAt (fun r : ℝ ↦ r - b / 2) 1 p := (hasDerivAt_id p).sub_const (b / 2)
    have hmul : HasDerivAt (fun r : ℝ ↦ (r - b / 2) * (r - b / 2))
        (1 * (p - b / 2) + (p - b / 2) * 1) p := hd.mul hd
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun r ↦ sq (r - b / 2))
    ring
  have hvm : HasVonMisesDeriv X b J :=
    hasVonMisesDeriv_eval_set measurableSet_errHalfPlane hf_deriv
  have hinf : ∀ {σ : Measure Plane2}, σ ∈ fixedMassMeasures X b → ∀ {x : Plane2}, x ∈ X →
      influenceFunction J b σ x =
        2 * (σ.real A - b / 2) * (A.indicator (fun _ ↦ b) x - σ.real A) :=
    fun {_} hσ {_} hx ↦ influenceFunction_eval_set (S := A) hb_pos.le hf_deriv hσ hx
  have hLsm : IsLSmooth X b L J := by
    convert isLSmooth_sq_errHalfPlane X hb_pos.le using 1
    norm_num [L, b]
  have hsf : IsSmoothFunctional X b L J := by
    intro σ₁ h₁ σ₂ h₂
    have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
    have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
    have hvm_val : vonMisesDeriv J σ₁ σ₂ =
        2 * (σ₁.real A - b / 2) * (σ₂.real A - σ₁.real A) := by
      have hd : HasDirectionalDeriv J σ₁ σ₂
          (2 * (σ₁.real A - b / 2) * (σ₂.real A - σ₁.real A)) := by
        have hdiff_at : HasDerivAt (fun t : ℝ ↦ ((1 - t) * σ₁.real A + t * σ₂.real A - b / 2) ^ 2)
            (2 * (σ₁.real A - b / 2) * (σ₂.real A - σ₁.real A)) 0 := by
          have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) * σ₁.real A + t * σ₂.real A - b / 2)
              (σ₂.real A - σ₁.real A) 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ (σ₁.real A - b / 2) + t * (σ₂.real A - σ₁.real A))
                (σ₂.real A - σ₁.real A) 0 := by
              simpa using (((hasDerivAt_id (0 : ℝ)).mul_const
                (σ₂.real A - σ₁.real A)).const_add (σ₁.real A - b / 2)).congr_deriv (by ring)
            exact h1.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by ring)
          exact (((hasDerivAt_pow 2 ((1 - (0 : ℝ)) * σ₁.real A + 0 * σ₂.real A - b / 2)).comp
            (0 : ℝ) hlin).congr_deriv (by simp)).congr_of_eventuallyEq
            (Eventually.of_forall fun t ↦ rfl)
        have hslope : Tendsto
            (slope (fun t : ℝ ↦ ((1 - t) * σ₁.real A + t * σ₂.real A - b / 2) ^ 2) 0)
            (𝓝[≠] 0) (𝓝 (2 * (σ₁.real A - b / 2) * (σ₂.real A - σ₁.real A))) :=
          hasDerivAt_iff_tendsto_slope.mp hdiff_at
        have hsub := hslope.mono_left
          (nhdsWithin_mono (s := Ioi (0 : ℝ)) 0 (fun _ ht ↦ ne_of_gt ht))
        refine (Tendsto.congr (f₂ := fun t : ℝ ↦
            (((1 - t) * σ₁.real A + t * σ₂.real A - b / 2) ^ 2 - (σ₁.real A - b / 2) ^ 2) / t)
            (fun t ↦ by simp [slope, div_eq_inv_mul]) hsub).congr' ?_
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        dsimp only [J]
        rw [convexCombMeasure_real_apply ⟨ht.1.le, ht.2.le⟩]
      exact hd.vonMisesDeriv_eq
    rw [hvm_val]
    have hdiff_sq : J σ₂ - J σ₁ - 2 * (σ₁.real A - b / 2) * (σ₂.real A - σ₁.real A) =
        (σ₂.real A - σ₁.real A) ^ 2 := by
      dsimp [J]; ring
    rw [hdiff_sq]
    have htv : |σ₂.real A - σ₁.real A| ≤ tvDist X σ₁ σ₂ := by
      rw [abs_sub_comm]
      exact abs_measureReal_sub_le_tvDist_of_compl_zero
        (compl_eq_zero_of_mem_fixedMassMeasures h₁)
        (compl_eq_zero_of_mem_fixedMassMeasures h₂) measurableSet_errHalfPlane
    have hsq_tv : (σ₂.real A - σ₁.real A) ^ 2 ≤ (tvDist X σ₁ σ₂) ^ 2 := by
      calc (σ₂.real A - σ₁.real A) ^ 2 = |σ₂.real A - σ₁.real A| ^ 2 := (sq_abs _).symm
        _ ≤ (tvDist X σ₁ σ₂) ^ 2 :=
            sq_le_sq' (by linarith [abs_nonneg (σ₂.real A - σ₁.real A), tvDist_nonneg X σ₁ σ₂]) htv
    have hcoef : (1 : ℝ) ≤ L / (2 * b) := by norm_num [L, b]
    calc (σ₂.real A - σ₁.real A) ^ 2 ≤ 1 * (tvDist X σ₁ σ₂) ^ 2 := by simpa using hsq_tv
      _ ≤ (L / (2 * b)) * (tvDist X σ₁ σ₂) ^ 2 :=
          mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hcvx : IsConvexOnMeasures X b J := convex_indicator_errHalfPlane_sq X b (b / 2)
  have hdfw : IsDFWSequence X b J μ x_star := by
    classical
    have hμ_mem : ∀ k : ℕ, μ k ∈ fixedMassMeasures X b := by
      intro k
      induction k with
      | zero => exact scaledDirac_mem_fixedMassMeasures hb_pos.le hp0X
      | succ k ih =>
        have hstep : μ (k + 1) =
            convexCombMeasure (2 / ((k : ℝ) + 2)) (μ k) (scaledDirac b (x_star k)) := rfl
        have hxk : x_star k ∈ X := by
          rcases k with _ | k
          · exact hp1X
          · dsimp [x_star, seq]
            split_ifs <;> assumption
        have hη0 : 0 ≤ (2 : ℝ) / ((k : ℝ) + 2) := by positivity
        have hη1 : (2 : ℝ) / ((k : ℝ) + 2) ≤ 1 := by
          rw [div_le_one (by positivity)]
          linarith [Nat.cast_nonneg (α := ℝ) k]
        exact hstep ▸ convexCombMeasure_mem_fixedMassMeasures ih
          (scaledDirac_mem_fixedMassMeasures hb_pos.le hxk) ⟨hη0, hη1⟩
    refine ⟨hμ_mem 0, fun k ↦ ?_⟩
    have hμk := hμ_mem k
    have : IsFiniteMeasure (μ k) := isFiniteMeasure_of_mem_fixedMassMeasures hμk
    have hμk_le : (μ k).real A ≤ b :=
      (real_univ_of_mem_fixedMassMeasures hμk) ▸ measureReal_mono (subset_univ A)
    have hμk_nn : 0 ≤ (μ k).real A := measureReal_nonneg
    rcases k with _ | k
    · have hμ0_A : (μ 0).real A = b := by
        rw [hμ0, scaledDirac_real_apply b hb_pos.le]; simp [hp0A]
      refine ⟨hp1X, fun x hx ↦ ?_, rfl⟩
      rw [hx0, hinf hμk hp1X, hinf hμk hx, hμ0_A]
      simp only [Set.indicator_of_notMem hp1A]
      by_cases hxA : x ∈ A
      · simp only [Set.indicator_of_mem hxA]; nlinarith
      · simp only [Set.indicator_of_notMem hxA]; nlinarith
    · have hxk_eq : x_star (k + 1) = if (μ (k + 1)).real A ≤ b / 2 then p0 else p1 := rfl
      have hxkX : x_star (k + 1) ∈ X := by rw [hxk_eq]; split_ifs <;> assumption
      refine ⟨hxkX, fun x hx ↦ ?_, rfl⟩
      rw [hinf hμk hxkX, hinf hμk hx, hxk_eq]
      split_ifs with hle
      · by_cases hxA : x ∈ A
        · simp [hp0A, hxA]
        · simp only [Set.indicator_of_mem hp0A, Set.indicator_of_notMem hxA]
          nlinarith
      · by_cases hxA : x ∈ A
        · simp only [Set.indicator_of_notMem hp1A, Set.indicator_of_mem hxA]
          nlinarith
        · simp [hp1A, hxA]
  have hR : tvDiam X b = b := tvDiam_eq_of_nontrivial hb_pos.le hp0X hp1X hp01
  refine ⟨X, b, L, J, μ, x_star, μ_opt, hb_pos, by norm_num [L], ⟨p0, hp0X⟩,
    isCompact_closedBall 0 1, convex_closedBall 0 1, hLsm, hsf, hcvx, hdfw, hopt_mem, ?_⟩
  rw [hR, hJ_μ1, hJ_opt, sub_zero]
  norm_num [b, L]

/-! ### Counterexample 2: Factor-of-2 in the General Smooth Functional Inequality -/

/-- Counterexample to the `(L / (2 * b)) * tvDist ^ 2` bound for arbitrary `L`-smooth functionals
under `tvDist = sup_A`: on the closed unit disk with `b = 1` and
`J(μ) = Real.log (1 + 16 * (μ.real {x | x 0 ≤ 0} - 1 / 2)^2) / 32`, `J` is `(7 / 10)`-smooth,
yet `μ = (1/2) δ₀ + (1/2) δ_{(1,0)}` and `ν = (2/5) δ₀ + (3/5) δ_{(1,0)}` satisfy
`J ν - J μ - vonMisesDeriv J μ ν ≥ 4 / (29 * 32) > 7 / 2000 = (L / (2 * b)) * (tvDist X μ ν)^2`. -/
theorem not_smoothFunctional_half_of_isLSmooth :
    ∃ (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ) (μ ν : Measure Plane2),
      0 < b ∧ 0 ≤ L ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      IsLSmooth X b L J ∧ μ ∈ fixedMassMeasures X b ∧ ν ∈ fixedMassMeasures X b ∧
      (L / (2 * b)) * (tvDist X μ ν) ^ 2 < J ν - J μ - vonMisesDeriv J μ ν := by
  let X : Set Plane2 := Metric.closedBall 0 1
  let b : ℝ := 1
  let L : ℝ := 7 / 10
  let A : Set Plane2 := errHalfPlane
  let f : ℝ → ℝ := fun p ↦ Real.log (1 + 16 * (p - 1 / 2) ^ 2) / 32
  let f' : ℝ → ℝ := fun p ↦ (p - 1 / 2) / (1 + 16 * (p - 1 / 2) ^ 2)
  let J : Measure Plane2 → ℝ := fun σ ↦ f (σ.real A)
  let p0 : Plane2 := errataPt0
  let p1 : Plane2 := errataPt1
  have hp0X : p0 ∈ X := errataPt0_mem_closedBall
  have hp1X : p1 ∈ X := errataPt1_mem_closedBall
  have hp0A : p0 ∈ A := errataPt0_mem_halfPlane
  have hp1A : p1 ∉ A := errataPt1_notMem_halfPlane
  have hf_deriv : ∀ p : ℝ, HasDerivAt f (f' p) p := by
    intro p
    have hpos : 0 < 1 + 16 * (p - 1 / 2) ^ 2 := by positivity
    have hinner : HasDerivAt (fun r : ℝ ↦ 1 + 16 * (r - 1 / 2) ^ 2) (32 * (p - 1 / 2)) p := by
      have hd := (hasDerivAt_id p).sub_const (1 / 2)
      have hsq : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 2) (2 * (p - 1 / 2)) p :=
        (((hasDerivAt_pow 2 (p - 1 / 2)).comp p hd).congr_deriv (by simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
      exact ((hsq.const_mul 16).const_add 1).congr_deriv (by ring)
    have hlog := ((Real.hasDerivAt_log hpos.ne').comp p hinner).div_const 32
    refine hlog.congr_deriv ?_
    dsimp [f']
    field_simp [hpos.ne']
  have hvm : HasVonMisesDeriv X b J :=
    hasVonMisesDeriv_eval_set measurableSet_errHalfPlane hf_deriv
  have hinf : ∀ {σ : Measure Plane2}, σ ∈ fixedMassMeasures X b → ∀ {x : Plane2}, x ∈ X →
      influenceFunction J b σ x = f' (σ.real A) * (A.indicator (fun _ ↦ 1) x - σ.real A) :=
    fun {_} hσ {_} hx ↦ influenceFunction_eval_set (S := A) zero_le_one hf_deriv hσ hx
  have hLsm : IsLSmooth X b L J := by
    refine ⟨by norm_num [L], hvm, fun σ₁ h₁ σ₂ h₂ x hx ↦ ?_⟩
    have : IsFiniteMeasure σ₁ := isFiniteMeasure_of_mem_fixedMassMeasures h₁
    have : IsFiniteMeasure σ₂ := isFiniteMeasure_of_mem_fixedMassMeasures h₂
    rw [hinf h₁ hx, hinf h₂ hx]
    let c : ℝ := A.indicator (fun _ ↦ 1) x
    let g : ℝ → ℝ := fun p ↦ f' p * (c - p)
    have hg_deriv : ∀ p : ℝ,
        HasDerivAt g (((c - p) * (1 - 16 * (p - 1 / 2) ^ 2) -
          (p - 1 / 2) * (1 + 16 * (p - 1 / 2) ^ 2)) / (1 + 16 * (p - 1 / 2) ^ 2) ^ 2) p := by
      intro p
      have hpos : 0 < 1 + 16 * (p - 1 / 2) ^ 2 := by positivity
      have hdf' : HasDerivAt f'
          ((1 - 16 * (p - 1 / 2) ^ 2) / (1 + 16 * (p - 1 / 2) ^ 2) ^ 2) p := by
        have hnum : HasDerivAt (fun r : ℝ ↦ r - 1 / 2) 1 p := (hasDerivAt_id p).sub_const (1 / 2)
        have hden : HasDerivAt (fun r : ℝ ↦ 1 + 16 * (r - 1 / 2) ^ 2) (32 * (p - 1 / 2)) p := by
          have hd := (hasDerivAt_id p).sub_const (1 / 2)
          have hsq : HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 2) (2 * (p - 1 / 2)) p :=
            (((hasDerivAt_pow 2 (p - 1 / 2)).comp p hd).congr_deriv
              (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
          exact ((hsq.const_mul 16).const_add 1).congr_deriv (by ring)
        exact (hnum.div hden hpos.ne').congr_deriv (by field_simp [hpos.ne']; ring)
      have hc : HasDerivAt (fun r : ℝ ↦ c - r) (-1) p :=
        ((hasDerivAt_id p).const_sub c).congr_deriv (by ring)
      refine (hdf'.mul hc).congr_deriv ?_
      dsimp [f']
      field_simp [hpos.ne']
      ring
    have hg_bound : ∀ p : ℝ,
        ‖((c - p) * (1 - 16 * (p - 1 / 2) ^ 2) -
          (p - 1 / 2) * (1 + 16 * (p - 1 / 2) ^ 2)) / (1 + 16 * (p - 1 / 2) ^ 2) ^ 2‖ ≤ L := by
      intro p
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (sq_pos_of_pos (by positivity :
        0 < 1 + 16 * (p - 1 / 2) ^ 2))]
      rw [div_le_iff₀ (sq_pos_of_pos (by positivity : 0 < 1 + 16 * (p - 1 / 2) ^ 2)), abs_le]
      let q : ℝ := p - 1 / 2
      have hden_ge : 1 + 32 * q ^ 2 ≤ (1 + 16 * q ^ 2) ^ 2 := by
        nlinarith [sq_nonneg (16 * q ^ 2)]
      by_cases hxA : x ∈ A
      · have hc1 : c = 1 := Set.indicator_of_mem hxA _
        have hnum : (c - p) * (1 - 16 * (p - 1 / 2) ^ 2) -
            (p - 1 / 2) * (1 + 16 * (p - 1 / 2) ^ 2) = 1 / 2 - 2 * q - 8 * q ^ 2 := by
          rw [hc1]; dsimp [q]; ring
        rw [hnum]
        change -(L * (1 + 16 * q ^ 2) ^ 2) ≤ 1 / 2 - 2 * q - 8 * q ^ 2 ∧
          1 / 2 - 2 * q - 8 * q ^ 2 ≤ L * (1 + 16 * q ^ 2) ^ 2
        constructor
        · nlinarith [hden_ge, sq_nonneg (q - 5 / 36)]
        · nlinarith [hden_ge, sq_nonneg (q + 1 / 4)]
      · have hc0 : c = 0 := Set.indicator_of_notMem hxA _
        have hnum : (c - p) * (1 - 16 * (p - 1 / 2) ^ 2) -
            (p - 1 / 2) * (1 + 16 * (p - 1 / 2) ^ 2) = -(1 / 2) - 2 * q + 8 * q ^ 2 := by
          rw [hc0]; dsimp [q]; ring
        rw [hnum]
        change -(L * (1 + 16 * q ^ 2) ^ 2) ≤ -(1 / 2) - 2 * q + 8 * q ^ 2 ∧
          -(1 / 2) - 2 * q + 8 * q ^ 2 ≤ L * (1 + 16 * q ^ 2) ^ 2
        constructor
        · nlinarith [hden_ge, sq_nonneg (q - 1 / 4)]
        · nlinarith [hden_ge, sq_nonneg (q + 5 / 36)]
    have hlip := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun p _ ↦ (hg_deriv p).differentiableAt)
      (fun p _ ↦ by rw [(hg_deriv p).deriv]; exact hg_bound p)
      (mem_univ (σ₁.real A)) (mem_univ (σ₂.real A))
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm (σ₂.real A) (σ₁.real A),
      abs_sub_comm (g (σ₂.real A)) (g (σ₁.real A))] at hlip
    have htv : |σ₁.real A - σ₂.real A| ≤ tvDist X σ₁ σ₂ :=
      abs_measureReal_sub_le_tvDist_of_compl_zero
        (compl_eq_zero_of_mem_fixedMassMeasures h₁)
        (compl_eq_zero_of_mem_fixedMassMeasures h₂) measurableSet_errHalfPlane
    exact hlip.trans (mul_le_mul_of_nonneg_left htv (by norm_num [L]))
  let μ : Measure Plane2 := convexCombMeasure (1 / 2) (scaledDirac 1 p0) (scaledDirac 1 p1)
  let ν : Measure Plane2 := convexCombMeasure (3 / 5) (scaledDirac 1 p0) (scaledDirac 1 p1)
  have hμ_mem : μ ∈ fixedMassMeasures X b :=
    convexCombMeasure_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
      (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X) ⟨by norm_num, by norm_num⟩
  have hν_mem : ν ∈ fixedMassMeasures X b :=
    convexCombMeasure_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
      (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X) ⟨by norm_num, by norm_num⟩
  have : IsFiniteMeasure μ := isFiniteMeasure_of_mem_fixedMassMeasures hμ_mem
  have : IsFiniteMeasure ν := isFiniteMeasure_of_mem_fixedMassMeasures hν_mem
  have hμA : μ.real A = 1 / 2 := by
    classical
    have h1 : (scaledDirac 1 p0).real A = 1 := by
      rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp0A]
    have h2 : (scaledDirac 1 p1).real A = 0 := by
      rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp1A]
    have : IsFiniteMeasure (scaledDirac 1 p0) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
    have : IsFiniteMeasure (scaledDirac 1 p1) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X)
    dsimp [μ]
    rw [convexCombMeasure_real_apply ⟨by norm_num, by norm_num⟩, h1, h2]
    ring
  have hνA : ν.real A = 2 / 5 := by
    classical
    have h1 : (scaledDirac 1 p0).real A = 1 := by
      rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp0A]
    have h2 : (scaledDirac 1 p1).real A = 0 := by
      rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp1A]
    have : IsFiniteMeasure (scaledDirac 1 p0) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
    have : IsFiniteMeasure (scaledDirac 1 p1) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X)
    dsimp [ν]
    rw [convexCombMeasure_real_apply ⟨by norm_num, by norm_num⟩, h1, h2]
    ring
  have hvm_0 : vonMisesDeriv J μ ν = 0 := by
    have hf'_0 : f' (μ.real A) = 0 := by rw [hμA]; norm_num [f']
    have h_ae_ν : ∀ᵐ x ∂ν, influenceFunction J b μ x = 0 := by
      filter_upwards [ae_iff.mpr (compl_eq_zero_of_mem_fixedMassMeasures hν_mem)] with x hx
      rw [hinf hμ_mem hx, hf'_0, zero_mul]
    rw [vonMisesDeriv_eq_inv_mul_integral_influenceFunction zero_lt_one hvm hμ_mem hν_mem,
      integral_congr_ae h_ae_ν, integral_zero, mul_zero]
  have htv_eq : tvDist X μ ν = 1 / 10 := by
    have : IsFiniteMeasure (scaledDirac 1 p0) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
    have : IsFiniteMeasure (scaledDirac 1 p1) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X)
    dsimp [μ, ν]
    rw [tvDist_convexCombMeasure_convexCombMeasure ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩]
    have htv01 : tvDist X (scaledDirac 1 p0) (scaledDirac 1 p1) = 1 := by
      refine le_antisymm (tvDist_le_of_mem_fixedMassMeasures
        (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
        (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X)) ?_
      have hle := abs_measureReal_sub_le_tvDist_of_compl_zero
        (compl_eq_zero_of_mem_fixedMassMeasures
          (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X))
        (compl_eq_zero_of_mem_fixedMassMeasures
          (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X))
        measurableSet_errHalfPlane
      classical
      have h1 : (scaledDirac 1 p0).real A = 1 := by
        rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp0A]
      have h2 : (scaledDirac 1 p1).real A = 0 := by
        rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp1A]
      rw [h1, h2] at hle
      simpa using hle
    rw [htv01]
    norm_num
  have hJ_mu : J μ = 0 := by simp [J, f, hμA]
  have hJ_nu : (4 : ℝ) / 29 / 32 ≤ J ν := by
    have hval : 1 + 16 * (ν.real A - 1 / 2) ^ 2 = (29 : ℝ) / 25 := by rw [hνA]; norm_num
    have hlog_ge : (4 : ℝ) / 29 ≤ Real.log (29 / 25) := by
      have hinv : Real.log ((25 : ℝ) / 29) ≤ (25 : ℝ) / 29 - 1 :=
        Real.log_le_sub_one_of_pos (by norm_num)
      have hlog_inv : Real.log ((25 : ℝ) / 29) = -Real.log ((29 : ℝ) / 25) := by
        rw [← Real.log_inv]
        norm_num
      linarith
    dsimp [J, f]
    rw [hval]
    linarith
  refine ⟨X, b, L, J, μ, ν, zero_lt_one, by norm_num [L], ⟨p0, hp0X⟩,
    isCompact_closedBall 0 1, convex_closedBall 0 1, hLsm, hμ_mem, hν_mem, ?_⟩
  rw [htv_eq, hvm_0, hJ_mu, sub_zero, sub_zero]
  have hnum : (L / (2 * b)) * (1 / 10 : ℝ) ^ 2 < 4 / 29 / 32 := by norm_num [L, b]
  exact hnum.trans_le hJ_nu

/-! ### Counterexample 3: Missing Initialization `μ₀ ∈ conv(A₀)` in fc-FW Sufficient Decrease -/

/-- Counterexample to fc-FW sufficient decrease at `k = 0` when `A 0 = ∅`:
with `X` the closed unit disk, `b = 1`, `J(μ) = (μ.real {x | x 0 ≤ 0} - 1 / 2)^2`, `A 0 = ∅`,
and `μ 0 = (1/2) δ_0 + (1/2) δ_{(1,0)}` (`J(μ 0) = 0`, `h_{μ 0} ≡ 0`), choosing `x_star 0 = 0`
yields `A 1 = {δ_0}`, forcing `μ 1 = δ_0` and `J(μ 1) - J(μ 0) = 1 / 4 > 0`. -/
theorem not_fcFW_decrease_of_empty_init :
    ∃ (X : Set Plane2) (b L : ℝ) (J : Measure Plane2 → ℝ)
      (A : ℕ → Set (Measure Plane2)) (μ : ℕ → Measure Plane2) (x_star : ℕ → Plane2),
      0 < b ∧ 0 < tvDiam X b ∧ X.Nonempty ∧ IsCompact X ∧ Convex ℝ X ∧
      IsLSmooth X b L J ∧ IsConvexOnMeasures X b J ∧
      A 0 = ∅ ∧ IsFcFWSequence X b J A μ x_star ∧
      influenceFunction J b (μ 0) (x_star 0) ≤ 0 ∧
      (∀ k x, x ∈ X → influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x) ∧
      0 < J (μ 1) - J (μ 0) := by
  let X : Set Plane2 := Metric.closedBall 0 1
  let b : ℝ := 1
  let L : ℝ := 3
  let S : Set Plane2 := errHalfPlane
  let J : Measure Plane2 → ℝ := fun σ ↦ (σ.real S - 1 / 2) ^ 2
  let p0 : Plane2 := errataPt0
  let p1 : Plane2 := errataPt1
  have hp0X : p0 ∈ X := errataPt0_mem_closedBall
  have hp1X : p1 ∈ X := errataPt1_mem_closedBall
  have hp0S : p0 ∈ S := errataPt0_mem_halfPlane
  have hp1S : p1 ∉ S := errataPt1_notMem_halfPlane
  have hp01 : p0 ≠ p1 := fun h ↦ hp1S (h ▸ hp0S)
  have hf_deriv : ∀ p : ℝ, HasDerivAt (fun r : ℝ ↦ (r - 1 / 2) ^ 2) (2 * (p - 1 / 2)) p := by
    intro p
    have hd := (hasDerivAt_id p).sub_const (1 / 2)
    exact (((hasDerivAt_pow 2 (p - 1 / 2)).comp p hd).congr_deriv
      (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
  have hvm : HasVonMisesDeriv X b J :=
    hasVonMisesDeriv_eval_set measurableSet_errHalfPlane hf_deriv
  have hinf : ∀ {σ : Measure Plane2}, σ ∈ fixedMassMeasures X b → ∀ {x : Plane2}, x ∈ X →
      influenceFunction J b σ x =
        2 * (σ.real S - 1 / 2) * (S.indicator (fun _ ↦ 1) x - σ.real S) :=
    fun {_} hσ {_} hx ↦ influenceFunction_eval_set (S := S) zero_le_one hf_deriv hσ hx
  have hLsm : IsLSmooth X b L J := by
    convert isLSmooth_sq_errHalfPlane X zero_le_one using 1
    norm_num [L, b]
  have hcvx : IsConvexOnMeasures X b J := convex_indicator_errHalfPlane_sq X b (1 / 2)
  let A : ℕ → Set (Measure Plane2)
    | 0 => ∅
    | 1 => {scaledDirac 1 p0}
    | _ + 2 => {scaledDirac 1 p0, scaledDirac 1 p1}
  let x_star : ℕ → Plane2
    | 0 => p0
    | _ + 1 => p1
  let μ_opt : Measure Plane2 := convexCombMeasure (1 / 2) (scaledDirac 1 p0) (scaledDirac 1 p1)
  let μ : ℕ → Measure Plane2
    | 0 => μ_opt
    | 1 => scaledDirac 1 p0
    | _ + 2 => μ_opt
  have hμ0_mem : μ 0 ∈ fixedMassMeasures X b :=
    convexCombMeasure_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
      (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X) ⟨by norm_num, by norm_num⟩
  have hμ1_mem : μ 1 ∈ fixedMassMeasures X b := scaledDirac_mem_fixedMassMeasures zero_le_one hp0X
  have hJ_nonneg : ∀ ν : Measure Plane2, 0 ≤ J ν := fun ν ↦ sq_nonneg _
  have hm0 : (μ 0).real S = 1 / 2 := by
    classical
    have h1 : (scaledDirac 1 p0).real S = 1 := by
      rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp0S]
    have h2 : (scaledDirac 1 p1).real S = 0 := by
      rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp1S]
    have : IsFiniteMeasure (scaledDirac 1 p0) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp0X)
    have : IsFiniteMeasure (scaledDirac 1 p1) :=
      isFiniteMeasure_of_mem_fixedMassMeasures (scaledDirac_mem_fixedMassMeasures zero_le_one hp1X)
    change μ_opt.real S = 1 / 2; dsimp [μ_opt]
    rw [convexCombMeasure_real_apply ⟨by norm_num, by norm_num⟩, h1, h2]; norm_num
  have hJ_μ0 : J (μ 0) = 0 := by simp [J, hm0]
  have hm1 : (μ 1).real S = 1 := by
    classical
    change (scaledDirac 1 p0).real S = 1
    rw [scaledDirac_real_apply 1 zero_le_one]; simp [hp0S]
  have hJ_μ1 : J (μ 1) = 1 / 4 := by simp [J, hm1]; norm_num
  have hmin_all : ∀ k x, x ∈ X →
      influenceFunction J b (μ k) (x_star k) ≤ influenceFunction J b (μ k) x := by
    classical
    intro k x hx
    rcases k with _ | _ | k
    · rw [hinf hμ0_mem hp0X, hinf hμ0_mem hx, hm0]; norm_num
    · rw [hinf hμ1_mem hp1X, hinf hμ1_mem hx, hm1, Set.indicator_of_notMem hp1S]
      have hind_nn : (0 : ℝ) ≤ S.indicator (fun _ ↦ 1) x :=
        Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
      linarith
    · change influenceFunction J b (μ 0) p1 ≤ influenceFunction J b (μ 0) x
      rw [hinf hμ0_mem hp1X, hinf hμ0_mem hx, hm0]; norm_num
  have hfc : IsFcFWSequence X b J A μ x_star := by
    refine ⟨hμ0_mem, empty_subset _, fun k ↦ ?_⟩
    rcases k with _ | _ | k
    · refine ⟨hp0X, ?_, by simp [A, x_star, b], subset_measureConvexHull _ (mem_singleton _),
        fun ν hν ↦ ?_⟩
      · rw [hinf hμ0_mem hp0X, hm0]; norm_num
      · rcases hν with ⟨n, w, σ, hw0, hsum, hmem, rfl⟩
        have hσeq : ∀ i : Fin n, σ i = scaledDirac 1 p0 := fun i ↦ mem_singleton_iff.mp (hmem i)
        simp_rw [hσeq]
        have hsum_eq : ∑ i : Fin n, ENNReal.ofReal (w i) • scaledDirac 1 p0 = scaledDirac 1 p0 := by
          ext s hs
          have hcoe : ∀ (t : Finset (Fin n)),
              (∑ i ∈ t, ENNReal.ofReal (w i) • scaledDirac 1 p0) s =
                ∑ i ∈ t, ENNReal.ofReal (w i) * scaledDirac 1 p0 s := by
            intro t
            induction t using Finset.induction with
            | empty => simp
            | insert a t ha ih =>
              rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih,
                smul_apply, smul_eq_mul]
          rw [hcoe Finset.univ, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ hw0 i),
            hsum, ENNReal.ofReal_one, one_mul]
        rw [hsum_eq]
    · refine ⟨hp1X, ?_, ?_, ?_, fun ν _ ↦ ?_⟩
      · classical
        rw [hinf hμ1_mem hp1X, hm1, Set.indicator_of_notMem hp1S]; norm_num
      · ext σ; simp [A, x_star, b, or_comm]
      · refine ⟨2, ![1 / 2, 1 / 2], ![scaledDirac 1 p0, scaledDirac 1 p1], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> norm_num
        · norm_num [Fin.sum_univ_two]
        · intro i; fin_cases i <;> simp [A]
        · rw [Fin.sum_univ_two]
          change μ_opt = ENNReal.ofReal (1 / 2) • scaledDirac 1 p0 +
            ENNReal.ofReal (1 / 2) • scaledDirac 1 p1
          rw [show μ_opt = convexCombMeasure (1 / 2) (scaledDirac 1 p0) (scaledDirac 1 p1) from rfl,
            convexCombMeasure_def]
          norm_num
      · change J μ_opt ≤ J ν
        rw [show J μ_opt = 0 from hJ_μ0]
        exact hJ_nonneg ν
    · refine ⟨hp1X, ?_, ?_, ?_, fun ν _ ↦ ?_⟩
      · change influenceFunction J b (μ 0) p1 ≤ 0
        rw [hinf hμ0_mem hp1X, hm0]; norm_num
      · ext σ; simp [A, x_star, b]
      · refine ⟨2, ![1 / 2, 1 / 2], ![scaledDirac 1 p0, scaledDirac 1 p1], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> norm_num
        · norm_num [Fin.sum_univ_two]
        · intro i; fin_cases i <;> simp [A]
        · rw [Fin.sum_univ_two]
          change μ_opt = ENNReal.ofReal (1 / 2) • scaledDirac 1 p0 +
            ENNReal.ofReal (1 / 2) • scaledDirac 1 p1
          rw [show μ_opt = convexCombMeasure (1 / 2) (scaledDirac 1 p0) (scaledDirac 1 p1) from rfl,
            convexCombMeasure_def]
          norm_num
      · change J μ_opt ≤ J ν
        rw [show J μ_opt = 0 from hJ_μ0]
        exact hJ_nonneg ν
  have hR_pos : 0 < tvDiam X b := by
    rw [tvDiam_eq_of_nontrivial zero_le_one hp0X hp1X hp01]
    exact zero_lt_one
  refine ⟨X, b, L, J, A, μ, x_star, zero_lt_one, hR_pos, ⟨p0, hp0X⟩, isCompact_closedBall 0 1,
    convex_closedBall 0 1, hLsm, hcvx, rfl, hfc, (hfc.2.2 0).2.1, hmin_all, ?_⟩
  rw [hJ_μ1, hJ_μ0]
  norm_num

end Papers.arxiv_2507_09808
