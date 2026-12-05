module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seung Park, Dongkeun Lee, Jeongho Bang,
   Hoon Ryu, Kyunghyun Baek, "Subspace Variational Quantum Simulation: Fidelity Lower Bounds as
   Measures of Training Success", arXiv:2509.06360, https://arxiv.org/abs/2509.06360. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Hypercube Measures and Trigonometric Variance Bounds

This module establishes the probability-theoretic and analytic foundations for Section 4 and
Appendix B (`sec:ws_statement`) of `arXiv:2509.06360`:

* `uniformIcc` and `hypercubeUniform`: the uniform probability measures on `[a, b]` and on the
  parameter hypercube `𝒱(φ̄, r) = ∏_{i=1}^M [φ̄_i - r, φ̄_i + r]`, with translation invariance
  (`variance_hypercubeUniform_translate`) and sequential variance contraction
  (`variance_hypercubeUniform_succ_ge`).
* `cPlus`, `cMinus`, `cZero`, `kPlus`, `kMinus`: the trigonometric moments of `cos² α` and
  `sin² α` on `[-r, r]`, their exact closed forms (`kPlus_eq`, `cPlus_eq`,
  `cPlus_sub_kPlus_sq_eq`), algebraic variance identities, and global analytic lower bounds
  `kPlus_ge` (`1 - r² / 3 ≤ k₊(r)`) and `cPlus_sub_kPlus_sq_ge`
  (`(4 r⁴ / 45)(1 - 4 r² / 7) ≤ c₊(r) - k₊(r)²`).
* `variance_trig_combo_ge`: the one-dimensional trigonometric variance lower bound used at the
  base step of Proposition 2 (`eq:final_reduction`).
-/

public section

namespace Papers.arxiv_2509_06360

open MeasureTheory ProbabilityTheory

/-! ### Uniform probability measure on intervals and hypercubes -/

/-- The uniform probability measure on the closed interval `[a, b]` (`a < b`). -/
noncomputable def uniformIcc (a b : ℝ) : Measure ℝ :=
  (ENNReal.ofReal (b - a))⁻¹ • (volume.restrict (Set.Icc a b))

/-- The uniform probability distribution `𝒟(φ̄, r)` on the `M`-dimensional hypercube
`𝒱(φ̄, r) = { θ | ∀ i, θ_i ∈ [φ̄_i - r, φ̄_i + r] }` (Appendix B). -/
noncomputable def hypercubeUniform {M : ℕ} (φbar : Fin M → ℝ) (r : ℝ) : Measure (Fin M → ℝ) :=
  Measure.pi fun i ↦ uniformIcc (φbar i - r) (φbar i + r)

/-- `uniformIcc a b` is a probability measure whenever `a < b`. -/
theorem isProbabilityMeasure_uniformIcc {a b : ℝ} (hab : a < b) :
    IsProbabilityMeasure (uniformIcc a b) := by
  constructor
  rw [uniformIcc, smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Icc]
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hne0 : ENNReal.ofReal (b - a) ≠ 0 := (ENNReal.ofReal_pos.mpr hpos).ne'
  exact ENNReal.inv_mul_cancel hne0 ENNReal.ofReal_ne_top

/-- `hypercubeUniform φbar r` is a probability measure whenever `0 < r`. -/
theorem isProbabilityMeasure_hypercubeUniform {M : ℕ} (φbar : Fin M → ℝ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (hypercubeUniform φbar r) := by
  have : ∀ i : Fin M, IsProbabilityMeasure (uniformIcc (φbar i - r) (φbar i + r)) := fun i ↦
    isProbabilityMeasure_uniformIcc (by linarith)
  exact Measure.pi.instIsProbabilityMeasure _

/-- Expectation under `uniformIcc a b` equals the normalized interval integral. -/
theorem integral_uniformIcc {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformIcc a b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
  rw [uniformIcc, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul,
    intervalIntegral.integral_of_le hab.le, MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Expectation under `uniformIcc (-r) r` equals `(2r)⁻¹ * ∫_{-r}^r f(α) dα`. -/
theorem integral_uniformIcc_symm {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ x, f x ∂(uniformIcc (-r) r) = (2 * r)⁻¹ * ∫ x in (-r)..r, f x := by
  rw [integral_uniformIcc (by linarith)]
  congr 2
  ring

/-- Translation `x ↦ c + x` is measure-preserving from `uniformIcc (-r) r` to
`uniformIcc (c - r) (c + r)`. -/
theorem measurePreserving_add_uniformIcc (c r : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ c + x) (uniformIcc (-r) r) (uniformIcc (c - r) (c + r)) := by
  refine ⟨measurable_const_add c, ?_⟩
  have hlen : (c + r) - (c - r) = r - (-r) := by ring
  have hpre : (fun x : ℝ ↦ c + x) ⁻¹' Set.Icc (c - r) (c + r) = Set.Icc (-r) r := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  ext s hs
  rw [Measure.map_apply (measurable_const_add c) hs, uniformIcc, uniformIcc, hlen,
    smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  congr 1
  rw [Measure.restrict_apply (hs.preimage (measurable_const_add c)), Measure.restrict_apply hs]
  have hpre_inter :
      (fun x : ℝ ↦ c + x) ⁻¹' s ∩ Set.Icc (-r) r =
        (fun x : ℝ ↦ c + x) ⁻¹' (s ∩ Set.Icc (c - r) (c + r)) := by
    rw [Set.preimage_inter, hpre]
  rw [hpre_inter, ← Measure.map_apply (measurable_const_add c) (hs.inter measurableSet_Icc),
    (MeasureTheory.measurePreserving_add_left volume c).map_eq]

/-- Translation `α ↦ φbar + α` is measure-preserving from `hypercubeUniform 0 r` to
`hypercubeUniform φbar r`. -/
theorem measurePreserving_add_hypercubeUniform {M : ℕ} (φbar : Fin M → ℝ) {r : ℝ} (hr : 0 < r) :
    MeasurePreserving (fun α : Fin M → ℝ ↦ φbar + α)
      (hypercubeUniform (0 : Fin M → ℝ) r) (hypercubeUniform φbar r) := by
  have : ∀ i : Fin M,
      IsProbabilityMeasure (uniformIcc ((0 : Fin M → ℝ) i - r) ((0 : Fin M → ℝ) i + r)) :=
    fun i ↦ isProbabilityMeasure_uniformIcc (by simp [hr])
  have : ∀ i : Fin M, IsProbabilityMeasure (uniformIcc (φbar i - r) (φbar i + r)) :=
    fun i ↦ isProbabilityMeasure_uniformIcc (by linarith)
  have hcoord : ∀ i : Fin M, MeasurePreserving (fun x : ℝ ↦ φbar i + x)
      (uniformIcc ((0 : Fin M → ℝ) i - r) ((0 : Fin M → ℝ) i + r))
      (uniformIcc (φbar i - r) (φbar i + r)) := fun i ↦ by
    simpa only [Pi.zero_apply, zero_sub, zero_add] using
      measurePreserving_add_uniformIcc (φbar i) r
  have hmeas : Measurable (fun α : Fin M → ℝ ↦ φbar + α) := measurable_const_add φbar
  refine ⟨hmeas, ?_⟩
  have hpi := Measure.pi_map_pi
    (μ := fun i : Fin M ↦ uniformIcc ((0 : Fin M → ℝ) i - r) ((0 : Fin M → ℝ) i + r))
    (fun i : Fin M ↦ (hcoord i).measurable.aemeasurable)
  have hfun : (fun (α : Fin M → ℝ) (i : Fin M) ↦ φbar i + α i) = fun α ↦ φbar + α := rfl
  rw [hypercubeUniform, hypercubeUniform, ← hfun, hpi]
  congr 1
  funext i
  exact (hcoord i).map_eq

/-- Variance over `𝒱(φ̄, r)` equals variance over the centered hypercube `𝒱(0, r)` via
`φ = φ̄ + α`. -/
theorem variance_hypercubeUniform_translate {M : ℕ} (φbar : Fin M → ℝ) {r : ℝ} (hr : 0 < r)
    {f : (Fin M → ℝ) → ℝ} (hf : Continuous f) :
    variance f (hypercubeUniform φbar r) =
      variance (fun α ↦ f (φbar + α)) (hypercubeUniform (0 : Fin M → ℝ) r) := by
  have hmp := measurePreserving_add_hypercubeUniform φbar hr
  rw [← hmp.map_eq, variance_map hf.aemeasurable hmp.measurable.aemeasurable]
  rfl

/-- Any continuous function is bounded and square-integrable (`MemLp · 2`) on `uniformIcc a b`. -/
theorem memLp_uniformIcc_of_continuous {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp f 2 (uniformIcc a b) := by
  have := isProbabilityMeasure_uniformIcc hab
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  have hsupp : ∀ᵐ x ∂(uniformIcc a b), x ∈ Set.Icc a b := by
    rw [ae_iff, uniformIcc, smul_apply, smul_eq_mul]
    change (ENNReal.ofReal (b - a))⁻¹ * (volume.restrict (Set.Icc a b)) (Set.Icc a b)ᶜ = 0
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty,
      mul_zero]
  filter_upwards [hsupp] with x hx
  exact hC x hx

/-- Any continuous function is square-integrable (`MemLp · 2`) on `hypercubeUniform φbar r`. -/
theorem memLp_hypercubeUniform_of_continuous {M : ℕ} (φbar : Fin M → ℝ) {r : ℝ} (hr : 0 < r)
    {f : (Fin M → ℝ) → ℝ} (hf : Continuous f) :
    MemLp f 2 (hypercubeUniform φbar r) := by
  have : ∀ i : Fin M, IsProbabilityMeasure (uniformIcc (φbar i - r) (φbar i + r)) := fun i ↦
    isProbabilityMeasure_uniformIcc (by linarith)
  have := isProbabilityMeasure_hypercubeUniform φbar hr
  let box : Set (Fin M → ℝ) := Set.pi Set.univ fun i ↦ Set.Icc (φbar i - r) (φbar i + r)
  have hbox_compact : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hbox_compact.exists_bound_of_continuousOn hf.continuousOn
  refine MemLp.of_bound hf.aestronglyMeasurable C ?_
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hbox_one : hypercubeUniform φbar r box = 1 := by
    rw [hypercubeUniform, Measure.pi_pi]
    have h1 : ∀ i : Fin M,
        uniformIcc (φbar i - r) (φbar i + r) (Set.Icc (φbar i - r) (φbar i + r)) = 1 := by
      intro i
      rw [uniformIcc, smul_apply, smul_eq_mul, Measure.restrict_apply measurableSet_Icc,
        Set.inter_self, Real.volume_Icc]
      have hpos : 0 < (φbar i + r) - (φbar i - r) := by linarith
      exact ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
    simp [h1]
  have hsupp : ∀ᵐ α ∂(hypercubeUniform φbar r), α ∈ box := by
    rw [ae_iff]
    have hcompl : hypercubeUniform φbar r boxᶜ = 0 := by
      rw [measure_compl hbox_meas (measure_ne_top _ _), measure_univ, hbox_one, tsub_self]
    exact hcompl
  filter_upwards [hsupp] with α hα
  exact hC α hα

/-- **Law of Total Variance inequality**: for probability measures `ν` and `μ` and a
square-integrable measurable function `F` on the product space, averaging out the first coordinate
never increases the variance: `Var_μ[y ↦ ∫ x, F(x, y) dν] ≤ Var_{ν × μ}[F]`. -/
theorem variance_prod_ge_variance_integral {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (ν : Measure Ω₁) (μ : Measure Ω₂) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {F : Ω₁ × Ω₂ → ℝ} (hF_meas : Measurable F)
    (hF_int : Integrable F (ν.prod μ))
    (hF_sq_int : Integrable (fun p ↦ F p ^ 2) (ν.prod μ)) :
    variance (fun y ↦ ∫ x, F (x, y) ∂ν) μ ≤ variance F (ν.prod μ) := by
  let g : Ω₂ → ℝ := fun y ↦ ∫ x, F (x, y) ∂ν
  let m : ℝ := ∫ p, F p ∂(ν.prod μ)
  have hg_smeas : StronglyMeasurable g := hF_meas.stronglyMeasurable.integral_prod_left'
  have hm_eq : ∫ y, g y ∂μ = m := (MeasureTheory.integral_prod_symm F hF_int).symm
  have hF_sub_sq_int : Integrable (fun p ↦ (F p - m) ^ 2) (ν.prod μ) := by
    have heq : (fun p ↦ (F p - m) ^ 2) = fun p ↦ F p ^ 2 - (2 * m) * F p + m ^ 2 := by
      ext p; ring
    rw [heq]
    exact (hF_sq_int.sub (hF_int.const_mul (2 * m))).add (integrable_const _)
  have hg_sq_le : ∀ᵐ y ∂μ, (g y - m) ^ 2 ≤ ∫ x, (F (x, y) - m) ^ 2 ∂ν := by
    have hae1 : ∀ᵐ y ∂μ, Integrable (fun x ↦ F (x, y)) ν := hF_int.prod_left_ae
    have hae2 : ∀ᵐ y ∂μ, Integrable (fun x ↦ (F (x, y) - m) ^ 2) ν := hF_sub_sq_int.prod_left_ae
    filter_upwards [hae1, hae2] with y hy1 hy2
    have hdiff_nonneg : 0 ≤ ∫ x, (F (x, y) - g y) ^ 2 ∂ν :=
      integral_nonneg fun x ↦ sq_nonneg _
    have hexpand : ∀ x, (F (x, y) - m) ^ 2 =
        (F (x, y) - g y) ^ 2 + (2 * (g y - m)) * (F (x, y) - g y) + (g y - m) ^ 2 := by
      intro x; ring
    have hcross_int : Integrable (fun x ↦ (2 * (g y - m)) * (F (x, y) - g y)) ν :=
      (hy1.sub (integrable_const _)).const_mul _
    have hsq_diff_int : Integrable (fun x ↦ (F (x, y) - g y) ^ 2) ν := by
      have heq2 : (fun x ↦ (F (x, y) - g y) ^ 2) =
          fun x ↦ (F (x, y) - m) ^ 2 - (2 * (g y - m)) * (F (x, y) - g y) - (g y - m) ^ 2 := by
        ext x; ring
      rw [heq2]
      exact (hy2.sub hcross_int).sub (integrable_const _)
    have hsum_int : Integrable
        (fun x ↦ (F (x, y) - g y) ^ 2 + (2 * (g y - m)) * (F (x, y) - g y)) ν :=
      hsq_diff_int.add hcross_int
    have hcross_zero : ∫ x, (2 * (g y - m)) * (F (x, y) - g y) ∂ν = 0 := by
      rw [integral_const_mul, integral_sub hy1 (integrable_const _), integral_const,
        probReal_univ, one_smul]
      simp [g]
    have hsplit : ∫ x, (F (x, y) - m) ^ 2 ∂ν =
        (∫ x, (F (x, y) - g y) ^ 2 ∂ν) + (g y - m) ^ 2 := by
      simp_rw [hexpand]
      rw [integral_add hsum_int (integrable_const _),
        integral_add hsq_diff_int hcross_int, hcross_zero, add_zero,
        integral_const, probReal_univ, one_smul]
    linarith
  have hg_sub_sq_int : Integrable (fun y ↦ (g y - m) ^ 2) μ := by
    refine Integrable.mono' hF_sub_sq_int.integral_prod_right
      ((hg_smeas.measurable.sub measurable_const).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hg_sq_le] with y hy
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hy
  rw [variance_eq_integral hg_smeas.measurable.aemeasurable,
    variance_eq_integral hF_meas.aemeasurable,
    hm_eq, MeasureTheory.integral_prod_symm _ hF_sub_sq_int]
  exact integral_mono_ae hg_sub_sq_int hF_sub_sq_int.integral_prod_right hg_sq_le

/-- Sequential variance contraction on `Fin (m + 1) → ℝ`: integrating out the last coordinate
`α_{m+1}` over `[-r, r]` does not increase variance. -/
theorem variance_hypercubeUniform_succ_ge {m : ℕ} {r : ℝ} (hr : 0 < r)
    {f : (Fin (m + 1) → ℝ) → ℝ} (hf : Continuous f) :
    variance (fun β : Fin m → ℝ ↦ ∫ t, f (Fin.snoc β t) ∂(uniformIcc (-r) r))
        (hypercubeUniform (0 : Fin m → ℝ) r) ≤
      variance f (hypercubeUniform (0 : Fin (m + 1) → ℝ) r) := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have := isProbabilityMeasure_hypercubeUniform (0 : Fin m → ℝ) hr
  have := isProbabilityMeasure_hypercubeUniform (0 : Fin (m + 1) → ℝ) hr
  let e : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) (Fin.last m)
  have hmp : MeasurePreserving e (hypercubeUniform (0 : Fin (m + 1) → ℝ) r)
      ((uniformIcc (-r) r).prod (hypercubeUniform (0 : Fin m → ℝ) r)) := by
    have h0 := MeasureTheory.measurePreserving_piFinSuccAbove
      (fun _ : Fin (m + 1) ↦ uniformIcc (-r) r) (Fin.last m)
    have hμ1 : hypercubeUniform (0 : Fin (m + 1) → ℝ) r =
        Measure.pi (fun _ : Fin (m + 1) ↦ uniformIcc (-r) r) := by
      simp [hypercubeUniform]
    have hμ2 : hypercubeUniform (0 : Fin m → ℝ) r =
        Measure.pi (fun _ : Fin m ↦ uniformIcc (-r) r) := by
      simp [hypercubeUniform]
    rw [hμ1, hμ2]
    exact h0
  let F : ℝ × (Fin m → ℝ) → ℝ := fun p ↦ f (e.symm p)
  have he_symm_eq : ∀ (t : ℝ) (β : Fin m → ℝ), e.symm (t, β) = Fin.snoc β t := by
    intro t β
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · change (Fin.last m).insertNth (α := fun _ ↦ ℝ) t β (Fin.last m) =
        Fin.snoc (α := fun _ ↦ ℝ) β t (Fin.last m)
      rw [Fin.insertNth_apply_same, Fin.snoc_last]
    · change (Fin.last m).insertNth (α := fun _ ↦ ℝ) t β (Fin.castSucc j) =
        Fin.snoc (α := fun _ ↦ ℝ) β t (Fin.castSucc j)
      rw [Fin.snoc_castSucc, ← Fin.succAbove_last, Fin.insertNth_apply_succAbove]
  have hF_cont : Continuous F := by
    have hsnoc_cont :
        Continuous (fun p : ℝ × (Fin m → ℝ) ↦ (Fin.snoc p.2 p.1 : Fin (m + 1) → ℝ)) := by
      refine continuous_pi fun i ↦ ?_
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]; exact continuous_fst
      · simp only [Fin.snoc_castSucc]; exact (continuous_apply j).comp continuous_snd
    have hFeq : F = fun p ↦ f (Fin.snoc p.2 p.1) := by
      ext ⟨t, β⟩; simp [F, he_symm_eq]
    rw [hFeq]
    exact hf.comp hsnoc_cont
  have hF_var : variance F ((uniformIcc (-r) r).prod (hypercubeUniform (0 : Fin m → ℝ) r)) =
      variance f (hypercubeUniform (0 : Fin (m + 1) → ℝ) r) := by
    rw [← hmp.map_eq, variance_map hF_cont.measurable.aemeasurable hmp.measurable.aemeasurable]
    congr 1
    ext α
    simp [F]
  have hf_memLp : MemLp f 2 (hypercubeUniform (0 : Fin (m + 1) → ℝ) r) :=
    memLp_hypercubeUniform_of_continuous 0 hr hf
  have hF_memLp : MemLp F 2 ((uniformIcc (-r) r).prod (hypercubeUniform (0 : Fin m → ℝ) r)) := by
    rw [← hmp.map_eq]
    have hcomp : MemLp (F ∘ e) 2 (hypercubeUniform (0 : Fin (m + 1) → ℝ) r) := by
      have : F ∘ e = f := by ext α; simp [F]
      rw [this]
      exact hf_memLp
    exact (memLp_map_measure_iff hF_cont.aestronglyMeasurable hmp.measurable.aemeasurable).mpr hcomp
  have hF_int : Integrable F ((uniformIcc (-r) r).prod (hypercubeUniform (0 : Fin m → ℝ) r)) :=
    hF_memLp.integrable one_le_two
  have hF_sq_int :
      Integrable (fun p ↦ F p ^ 2)
        ((uniformIcc (-r) r).prod (hypercubeUniform (0 : Fin m → ℝ) r)) :=
    hF_memLp.integrable_sq
  have hbound :=
    variance_prod_ge_variance_integral (uniformIcc (-r) r) (hypercubeUniform (0 : Fin m → ℝ) r)
      hF_cont.measurable hF_int hF_sq_int
  rw [hF_var] at hbound
  have hg_eq : (fun β : Fin m → ℝ ↦ ∫ t, F (t, β) ∂(uniformIcc (-r) r)) =
      fun β ↦ ∫ t, f (Fin.snoc β t) ∂(uniformIcc (-r) r) := by
    ext β; simp [F, he_symm_eq]
  rw [hg_eq] at hbound
  exact hbound

/-- On a 1-parameter centered hypercube `Fin 1 → ℝ`, the variance of `α ↦ g (α 0)` equals the
1D variance of `g` under `uniformIcc (-r) r`. -/
theorem variance_hypercubeUniform_fin_one {r : ℝ} (hr : 0 < r) {g : ℝ → ℝ} (hg : Continuous g) :
    variance (fun α : Fin 1 → ℝ ↦ g (α 0)) (hypercubeUniform (0 : Fin 1 → ℝ) r) =
      variance g (uniformIcc (-r) r) := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have hmp : MeasurePreserving (Function.eval (0 : Fin 1))
      (hypercubeUniform (0 : Fin 1 → ℝ) r) (uniformIcc (-r) r) := by
    have hμ : hypercubeUniform (0 : Fin 1 → ℝ) r =
        Measure.pi (fun _ : Fin 1 ↦ uniformIcc (-r) r) := by
      simp [hypercubeUniform]
    rw [hμ]
    exact MeasureTheory.measurePreserving_eval (fun _ : Fin 1 ↦ uniformIcc (-r) r) 0
  rw [← hmp.map_eq, variance_map hg.measurable.aemeasurable hmp.measurable.aemeasurable]
  rfl

/-! ### Trigonometric moments and exact closed-form identities -/

/-- Fourth cosine moment `c₊(r) = 𝔼_{α ~ Unif[-r, r]}[cos⁴ α]` (Appendix B, Eq. (19)). -/
noncomputable def cPlus (r : ℝ) : ℝ :=
  ∫ α, (Real.cos α) ^ 4 ∂(uniformIcc (-r) r)

/-- Fourth sine moment `c₋(r) = 𝔼_{α ~ Unif[-r, r]}[sin⁴ α]`. -/
noncomputable def cMinus (r : ℝ) : ℝ :=
  ∫ α, (Real.sin α) ^ 4 ∂(uniformIcc (-r) r)

/-- Cross moment `c₀(r) = 𝔼_{α ~ Unif[-r, r]}[cos² α sin² α]`. -/
noncomputable def cZero (r : ℝ) : ℝ :=
  ∫ α, (Real.cos α) ^ 2 * (Real.sin α) ^ 2 ∂(uniformIcc (-r) r)

/-- Second cosine moment `k₊(r) = 𝔼_{α ~ Unif[-r, r]}[cos² α]` (Appendix B, Eq. (20)). -/
noncomputable def kPlus (r : ℝ) : ℝ :=
  ∫ α, (Real.cos α) ^ 2 ∂(uniformIcc (-r) r)

/-- Second sine moment `k₋(r) = 𝔼_{α ~ Unif[-r, r]}[sin² α]`. -/
noncomputable def kMinus (r : ℝ) : ℝ :=
  ∫ α, (Real.sin α) ^ 2 ∂(uniformIcc (-r) r)

theorem kPlus_add_kMinus {r : ℝ} (hr : 0 < r) : kPlus r + kMinus r = 1 := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have h1 : Integrable (fun α ↦ (Real.cos α) ^ 2) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have h2 : Integrable (fun α ↦ (Real.sin α) ^ 2) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  rw [kPlus, kMinus, ← integral_add h1 h2]
  simp_rw [Real.cos_sq_add_sin_sq]
  rw [integral_const, probReal_univ, one_smul]

theorem kPlus_nonneg {r : ℝ} (_hr : 0 < r) : 0 ≤ kPlus r := by
  rw [kPlus]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem kMinus_nonneg {r : ℝ} (_hr : 0 < r) : 0 ≤ kMinus r := by
  rw [kMinus]
  exact integral_nonneg fun _ ↦ sq_nonneg _

theorem kPlus_le_one {r : ℝ} (hr : 0 < r) : kPlus r ≤ 1 := by
  linarith [kPlus_add_kMinus hr, kMinus_nonneg hr]

theorem cPlus_add_cZero {r : ℝ} (hr : 0 < r) : cPlus r + cZero r = kPlus r := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have h1 : Integrable (fun α ↦ (Real.cos α) ^ 4) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have h2 : Integrable (fun α ↦ (Real.cos α) ^ 2 * (Real.sin α) ^ 2) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  rw [cPlus, cZero, kPlus, ← integral_add h1 h2]
  congr 1
  ext α
  have hcs := Real.cos_sq_add_sin_sq α
  linear_combination (Real.cos α) ^ 2 * hcs

theorem cMinus_add_cZero {r : ℝ} (hr : 0 < r) : cMinus r + cZero r = kMinus r := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have h1 : Integrable (fun α ↦ (Real.sin α) ^ 4) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have h2 : Integrable (fun α ↦ (Real.cos α) ^ 2 * (Real.sin α) ^ 2) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  rw [cMinus, cZero, kMinus, ← integral_add h1 h2]
  congr 1
  ext α
  have hcs := Real.cos_sq_add_sin_sq α
  linear_combination (Real.sin α) ^ 2 * hcs

theorem cPlus_sub_kPlus_sq_eq_neg_cZero_sub {r : ℝ} (hr : 0 < r) :
    cPlus r - kPlus r ^ 2 = -(cZero r - kPlus r * kMinus r) := by
  have h1 := kPlus_add_kMinus hr
  have h2 := cPlus_add_cZero hr
  linear_combination h2 - kPlus r * h1

theorem cPlus_sub_kPlus_sq_eq_cMinus_sub_kMinus_sq {r : ℝ} (hr : 0 < r) :
    cPlus r - kPlus r ^ 2 = cMinus r - kMinus r ^ 2 := by
  have h1 := kPlus_add_kMinus hr
  have h2 := cPlus_add_cZero hr
  have h3 := cMinus_add_cZero hr
  linear_combination h2 - h3 + (kMinus r - kPlus r) * h1

theorem cPlus_sub_kPlus_sq_eq_variance {r : ℝ} (hr : 0 < r) :
    cPlus r - kPlus r ^ 2 = variance (fun α ↦ (Real.cos α) ^ 2) (uniformIcc (-r) r) := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have hmem := memLp_uniformIcc_of_continuous (a := -r) (b := r) (by linarith)
    (f := fun α ↦ (Real.cos α) ^ 2) (by fun_prop)
  rw [variance_eq_sub hmem, cPlus, kPlus]
  congr 1
  congr 1
  ext α
  simp only [Pi.pow_apply]
  ring

theorem cPlus_sub_kPlus_sq_nonneg {r : ℝ} (hr : 0 < r) : 0 ≤ cPlus r - kPlus r ^ 2 := by
  rw [cPlus_sub_kPlus_sq_eq_variance hr]
  exact variance_nonneg _ _

/-- Exact closed form `k₊(r) = 1/2 + sin(2r) / (4r)` for `r > 0` (`main.tex:526`). -/
theorem kPlus_eq {r : ℝ} (hr : 0 < r) : kPlus r = 1 / 2 + Real.sin (2 * r) / (4 * r) := by
  rw [kPlus, integral_uniformIcc_symm hr]
  let F : ℝ → ℝ := fun x ↦ x / 2 + Real.sin (2 * x) / 4
  have hF : ∀ x ∈ Set.uIcc (-r) r, HasDerivAt F ((Real.cos x) ^ 2) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ t / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * x) / 2) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x) * 2) x :=
        (Real.hasDerivAt_sin (2 * x)).comp x ha
      have hc := hb.div_const 4
      rwa [show Real.cos (2 * x) * 2 / 4 = Real.cos (2 * x) / 2 by ring] at hc
    have hadd := h1.add h2
    convert hadd using 1
    rw [Real.cos_two_mul]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [F, mul_neg, Real.sin_neg]
  field_simp [hr.ne']
  ring

/-- Exact closed form `c₊(r) = 3/8 + sin(2r)/(4r) + sin(4r)/(32r)` for `r > 0`. -/
theorem cPlus_eq {r : ℝ} (hr : 0 < r) :
    cPlus r = 3 / 8 + Real.sin (2 * r) / (4 * r) + Real.sin (4 * r) / (32 * r) := by
  rw [cPlus, integral_uniformIcc_symm hr]
  let G : ℝ → ℝ := fun x ↦ (3 / 8) * x + Real.sin (2 * x) / 4 + Real.sin (4 * x) / 32
  have hG : ∀ x ∈ Set.uIcc (-r) r, HasDerivAt G ((Real.cos x) ^ 4) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 8 : ℝ) * t) (3 / 8) x := by
      simpa only [mul_one] using (hasDerivAt_id' x).const_mul (3 / 8 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t) / 4) (Real.cos (2 * x) / 2) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x) * 2) x :=
        (Real.hasDerivAt_sin (2 * x)).comp x ha
      have hc := hb.div_const 4
      rwa [show Real.cos (2 * x) * 2 / 4 = Real.cos (2 * x) / 2 by ring] at hc
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * t) / 32) (Real.cos (4 * x) / 8) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul (4 : ℝ)
      have hb : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * t)) (Real.cos (4 * x) * 4) x :=
        (Real.hasDerivAt_sin (4 * x)).comp x ha
      have hc := hb.div_const 32
      rwa [show Real.cos (4 * x) * 4 / 32 = Real.cos (4 * x) / 8 by ring] at hc
    convert (h1.add h2).add h3 using 1
    have h2x : Real.cos (2 * x) = 2 * (Real.cos x) ^ 2 - 1 := Real.cos_two_mul x
    have h4x : Real.cos (4 * x) = 2 * (Real.cos (2 * x)) ^ 2 - 1 := by
      rw [show (4 : ℝ) * x = 2 * (2 * x) by ring, Real.cos_two_mul]
    rw [h4x, h2x]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [G, mul_neg, Real.sin_neg]
  field_simp [hr.ne']
  ring

/-- Exact closed form of `c₊(r) - k₊(r)²` (`main.tex:466`):
`c₊(r) - k₊(r)² = (-1 + 4r² + cos(4r) + r sin(4r)) / (32 r²)`. -/
theorem cPlus_sub_kPlus_sq_eq {r : ℝ} (hr : 0 < r) :
    cPlus r - kPlus r ^ 2 =
      (-1 + 4 * r ^ 2 + Real.cos (4 * r) + r * Real.sin (4 * r)) / (32 * r ^ 2) := by
  rw [cPlus_eq hr, kPlus_eq hr]
  have hcos4 : Real.cos (4 * r) = 1 - 2 * (Real.sin (2 * r)) ^ 2 := by
    rw [show (4 : ℝ) * r = 2 * (2 * r) by ring, Real.cos_two_mul']
    linarith [Real.cos_sq_add_sin_sq (2 * r)]
  rw [hcos4]
  field_simp [hr.ne']
  ring

/-! ### Global analytic lower bounds on `k₊(r)` and `c₊(r) - k₊(r)²` -/

/-- Auxiliary monotonicity helper: if `f 0 = 0` and `f' ≥ 0` on `[0, ∞)`, then `f x ≥ 0`
for all `x ≥ 0`. -/
private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ}
    (hf0 : f 0 = 0) (hderiv : ∀ x : ℝ, HasDerivAt f (f' x) x)
    (hnonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hderiv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hderiv y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by rw [(hderiv y).deriv]; exact hnonneg y (interior_subset hy))
  rw [← hf0]
  exact hmono (Set.mem_Ici.mpr (le_refl 0)) hx hx

/-- Elementary trigonometric lower bound `x - x³ / 6 ≤ sin x` for all `x ≥ 0`. -/
theorem sub_cube_div_six_le_sin {x : ℝ} (hx : 0 ≤ x) : x - x ^ 3 / 6 ≤ Real.sin x := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.cos t - 1 + t ^ 2 / 2 := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg (f := fun u ↦ Real.cos u - 1 + u ^ 2 / 2)
      (f' := fun u ↦ -Real.sin u + u) (by norm_num) (fun u ↦ ?_) (fun u hu ↦ ?_) ht
    · have ha := (Real.hasDerivAt_cos u).sub_const 1
      have hb : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 2) u u := by
        convert ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
      exact ha.add hb
    · linarith [Real.sin_le hu]
  have h2 : 0 ≤ Real.sin x - x + x ^ 3 / 6 := by
    refine nonneg_of_hasDerivAt_nonneg (f := fun u ↦ Real.sin u - u + u ^ 3 / 6)
      (f' := fun u ↦ Real.cos u - 1 + u ^ 2 / 2) (by norm_num) (fun u ↦ ?_) h1 hx
    have ha := (Real.hasDerivAt_sin u).sub (hasDerivAt_id u)
    have hb : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 6) (u ^ 2 / 2) u := by
      convert ((hasDerivAt_pow 3 u).div_const 6) using 1; ring
    exact ha.add hb
  linarith

/-- Lower bound `1 - r² / 3 ≤ k₊(r)` for all `r > 0` (`main.tex:526`). -/
theorem kPlus_ge {r : ℝ} (hr : 0 < r) : 1 - r ^ 2 / 3 ≤ kPlus r := by
  rw [kPlus_eq hr]
  have hsin := sub_cube_div_six_le_sin (x := 2 * r) (by linarith)
  have hdiv : (2 * r - (2 * r) ^ 3 / 6) / (4 * r) ≤ Real.sin (2 * r) / (4 * r) :=
    div_le_div_of_nonneg_right hsin (by linarith)
  have hsimp : (2 * r - (2 * r) ^ 3 / 6) / (4 * r) = 1 / 2 - r ^ 2 / 3 := by
    field_simp [hr.ne']
    ring
  linarith

/-- Key quartic-to-octic inequality for `c₊(r) - k₊(r)²`: for all `x ≥ 0`,
`cos x + (x/4) sin x + x²/4 - 1 - x⁶/1440 + x⁸/40320 ≥ 0`. Its fourth derivative is
`(x/4)(sin x - x + x³/6) ≥ 0`. -/
private theorem trig_octic_nonneg {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x + x / 4 * Real.sin x + x ^ 2 / 4 - 1 - x ^ 6 / 1440 + x ^ 8 / 40320 := by
  -- `f'''(t) = (1/4) sin t - (t/4) cos t - t³/12 + t⁵/120`, with
  -- derivative `(t/4)(sin t - t + t³/6) ≥ 0`.
  have hf3 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ Real.sin t / 4 - t / 4 * Real.cos t - t ^ 3 / 12 + t ^ 5 / 120 := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ Real.sin u / 4 - u / 4 * Real.cos u - u ^ 3 / 12 + u ^ 5 / 120)
      (f' := fun u ↦ u / 4 * (Real.sin u - u + u ^ 3 / 6)) (by norm_num) (fun u ↦ ?_)
      (fun u hu ↦ mul_nonneg (by linarith) (by linarith [sub_cube_div_six_le_sin hu])) ht
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.sin v / 4) (Real.cos u / 4) u :=
      (Real.hasDerivAt_sin u).div_const 4
    have h2 : HasDerivAt (fun v : ℝ ↦ v / 4 * Real.cos v)
        (1 / 4 * Real.cos u + u / 4 * (-Real.sin u)) u :=
      ((hasDerivAt_id u).div_const 4).mul (Real.hasDerivAt_cos u)
    have h3 : HasDerivAt (fun v : ℝ ↦ v ^ 3 / 12) (u ^ 2 / 4) u := by
      convert ((hasDerivAt_pow 3 u).div_const 12) using 1; ring
    have h4 : HasDerivAt (fun v : ℝ ↦ v ^ 5 / 120) (u ^ 4 / 24) u := by
      convert ((hasDerivAt_pow 5 u).div_const 120) using 1; ring
    convert ((h1.sub h2).sub h3).add h4 using 1
    ring
  -- `f''(t) = -(1/2) cos t - (t/4) sin t + 1/2 - t⁴/48 + t⁶/720`.
  have hf2 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ -(Real.cos t / 2) - t / 4 * Real.sin t + 1 / 2 - t ^ 4 / 48 + t ^ 6 / 720 := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ -(Real.cos u / 2) - u / 4 * Real.sin u + 1 / 2 - u ^ 4 / 48 + u ^ 6 / 720)
      (f' := fun u ↦ Real.sin u / 4 - u / 4 * Real.cos u - u ^ 3 / 12 + u ^ 5 / 120)
      (by norm_num) (fun u ↦ ?_) hf3 ht
    have h1 : HasDerivAt (fun v : ℝ ↦ -(Real.cos v / 2)) (Real.sin u / 2) u := by
      convert ((Real.hasDerivAt_cos u).div_const 2).neg using 1; ring
    have h2 : HasDerivAt (fun v : ℝ ↦ v / 4 * Real.sin v)
        (1 / 4 * Real.sin u + u / 4 * Real.cos u) u :=
      ((hasDerivAt_id u).div_const 4).mul (Real.hasDerivAt_sin u)
    have h3 : HasDerivAt (fun v : ℝ ↦ v ^ 4 / 48) (u ^ 3 / 12) u := by
      convert ((hasDerivAt_pow 4 u).div_const 48) using 1; ring
    have h4 : HasDerivAt (fun v : ℝ ↦ v ^ 6 / 720) (u ^ 5 / 120) u := by
      convert ((hasDerivAt_pow 6 u).div_const 720) using 1; ring
    convert (((h1.sub h2).add_const (1 / 2)).sub h3).add h4 using 1
    ring
  -- `f'(t) = -(3/4) sin t + (t/4) cos t + t/2 - t⁵/240 + t⁷/5040`.
  have hf1 : ∀ t : ℝ, 0 ≤ t →
      0 ≤ -(3 / 4 * Real.sin t) + t / 4 * Real.cos t + t / 2 - t ^ 5 / 240 + t ^ 7 / 5040 := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg
      (f := fun u ↦ -(3 / 4 * Real.sin u) + u / 4 * Real.cos u + u / 2 -
        u ^ 5 / 240 + u ^ 7 / 5040)
      (f' := fun u ↦ -(Real.cos u / 2) - u / 4 * Real.sin u + 1 / 2 - u ^ 4 / 48 + u ^ 6 / 720)
      (by norm_num) (fun u ↦ ?_) hf2 ht
    have h1 : HasDerivAt (fun v : ℝ ↦ -(3 / 4 * Real.sin v)) (-(3 / 4 * Real.cos u)) u :=
      ((Real.hasDerivAt_sin u).const_mul (3 / 4)).neg
    have h2 : HasDerivAt (fun v : ℝ ↦ v / 4 * Real.cos v)
        (1 / 4 * Real.cos u + u / 4 * (-Real.sin u)) u :=
      ((hasDerivAt_id u).div_const 4).mul (Real.hasDerivAt_cos u)
    have h3 : HasDerivAt (fun v : ℝ ↦ v / 2) (1 / 2) u := (hasDerivAt_id u).div_const 2
    have h4 : HasDerivAt (fun v : ℝ ↦ v ^ 5 / 240) (u ^ 4 / 48) u := by
      convert ((hasDerivAt_pow 5 u).div_const 240) using 1; ring
    have h5 : HasDerivAt (fun v : ℝ ↦ v ^ 7 / 5040) (u ^ 6 / 720) u := by
      convert ((hasDerivAt_pow 7 u).div_const 5040) using 1; ring
    convert (((h1.add h2).add h3).sub h4).add h5 using 1
    ring
  -- `f(t) = cos t + (t/4) sin t + t²/4 - 1 - t⁶/1440 + t⁸/40320`.
  refine nonneg_of_hasDerivAt_nonneg
    (f := fun u ↦ Real.cos u + u / 4 * Real.sin u + u ^ 2 / 4 - 1 - u ^ 6 / 1440 + u ^ 8 / 40320)
    (f' := fun u ↦ -(3 / 4 * Real.sin u) + u / 4 * Real.cos u + u / 2 - u ^ 5 / 240 + u ^ 7 / 5040)
    (by norm_num) (fun u ↦ ?_) hf1 hx
  have h1 := Real.hasDerivAt_cos u
  have h2 : HasDerivAt (fun v : ℝ ↦ v / 4 * Real.sin v)
      (1 / 4 * Real.sin u + u / 4 * Real.cos u) u :=
    ((hasDerivAt_id u).div_const 4).mul (Real.hasDerivAt_sin u)
  have h3 : HasDerivAt (fun v : ℝ ↦ v ^ 2 / 4) (u / 2) u := by
    convert ((hasDerivAt_pow 2 u).div_const 4) using 1; ring
  have h4 : HasDerivAt (fun v : ℝ ↦ v ^ 6 / 1440) (u ^ 5 / 240) u := by
    convert ((hasDerivAt_pow 6 u).div_const 1440) using 1; ring
  have h5 : HasDerivAt (fun v : ℝ ↦ v ^ 8 / 40320) (u ^ 7 / 5040) u := by
    convert ((hasDerivAt_pow 8 u).div_const 40320) using 1; ring
  convert ((((h1.add h2).add h3).sub_const 1).sub h4).add h5 using 1
  ring

/-- Global analytic lower bound `(4r⁴ / 45)(1 - 4r² / 7) ≤ c₊(r) - k₊(r)²` for ALL `r > 0`
(`main.tex:514, 572`). -/
theorem cPlus_sub_kPlus_sq_ge {r : ℝ} (hr : 0 < r) :
    4 * r ^ 4 / 45 * (1 - 4 * r ^ 2 / 7) ≤ cPlus r - kPlus r ^ 2 := by
  rw [cPlus_sub_kPlus_sq_eq hr]
  have h := trig_octic_nonneg (x := 4 * r) (by linarith)
  have hpos : (0 : ℝ) < 32 * r ^ 2 := by positivity
  rw [le_div_iff₀ hpos]
  linarith

/-! ### 1D trigonometric expectation and variance bound -/

/-- Any odd function integrates to `0` under `uniformIcc (-r) r`. -/
theorem integral_uniformIcc_symm_of_odd {r : ℝ} (hr : 0 < r) {f : ℝ → ℝ}
    (hodd : ∀ x, f (-x) = -f x) :
    ∫ x, f x ∂(uniformIcc (-r) r) = 0 := by
  rw [integral_uniformIcc_symm hr]
  have hcomp : ∫ x in (-r)..r, f (-x) = ∫ x in (-r)..r, f x := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have hneg : ∫ x in (-r)..r, f x = -(∫ x in (-r)..r, f x) := by
    calc ∫ x in (-r)..r, f x
        = ∫ x in (-r)..r, f (-x) := hcomp.symm
      _ = ∫ x in (-r)..r, -f x := by congr 1; ext x; exact hodd x
      _ = -(∫ x in (-r)..r, f x) := intervalIntegral.integral_neg
  have h0 : ∫ x in (-r)..r, f x = 0 := by linarith
  rw [h0, mul_zero]

/-- Expectation of `A cos² α + B sin² α - D cos α sin α` on `[-r, r]` is `k₊ A + k₋ B`. -/
theorem integral_trig_combo {r : ℝ} (hr : 0 < r) (A B D : ℝ) :
    ∫ α, ((Real.cos α) ^ 2 * A + (Real.sin α) ^ 2 * B - Real.cos α * Real.sin α * D)
        ∂(uniformIcc (-r) r) =
      kPlus r * A + kMinus r * B := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  have h1 : Integrable (fun α ↦ (Real.cos α) ^ 2 * A) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have h2 : Integrable (fun α ↦ (Real.sin α) ^ 2 * B) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have h12 : Integrable (fun α ↦ (Real.cos α) ^ 2 * A + (Real.sin α) ^ 2 * B)
      (uniformIcc (-r) r) := h1.add h2
  have h3 : Integrable (fun α ↦ Real.cos α * Real.sin α * D) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have hodd : ∫ α, Real.cos α * Real.sin α * D ∂(uniformIcc (-r) r) = 0 :=
    integral_uniformIcc_symm_of_odd hr fun x ↦ by rw [Real.cos_neg, Real.sin_neg]; ring
  rw [integral_sub h12 h3, integral_add h1 h2, integral_mul_const, integral_mul_const,
    hodd, sub_zero, kPlus, kMinus]

/-- **1D trigonometric variance lower bound (Appendix B, Eq. (27))**:
`Var_{α ~ Unif[-r, r]}[A cos² α + B sin² α - D cos α sin α] ≥ (c₊(r) - k₊(r)²)(A - B)²`. -/
theorem variance_trig_combo_ge {r : ℝ} (hr : 0 < r) (A B D : ℝ) :
    (cPlus r - kPlus r ^ 2) * (A - B) ^ 2 ≤
      variance (fun α ↦ (Real.cos α) ^ 2 * A + (Real.sin α) ^ 2 * B -
        Real.cos α * Real.sin α * D) (uniformIcc (-r) r) := by
  have := isProbabilityMeasure_uniformIcc (a := -r) (b := r) (by linarith)
  let Y : ℝ → ℝ := fun α ↦
    (Real.cos α) ^ 2 * A + (Real.sin α) ^ 2 * B - Real.cos α * Real.sin α * D
  have hY_cont : Continuous Y := by fun_prop
  rw [variance_eq_integral hY_cont.measurable.aemeasurable, integral_trig_combo hr A B D]
  have hmean : ∀ α : ℝ, Y α - (kPlus r * A + kMinus r * B) =
      (A - B) * ((Real.cos α) ^ 2 - kPlus r) - D * (Real.cos α * Real.sin α) := by
    intro α
    have hk := kPlus_add_kMinus hr
    have hcs := Real.cos_sq_add_sin_sq α
    dsimp only [Y]
    linear_combination B * hcs - B * hk
  have hsq : ∀ α : ℝ, (Y α - (kPlus r * A + kMinus r * B)) ^ 2 =
      (A - B) ^ 2 * ((Real.cos α) ^ 2 - kPlus r) ^ 2 -
        (2 * (A - B) * D) * (((Real.cos α) ^ 2 - kPlus r) * (Real.cos α * Real.sin α)) +
        D ^ 2 * (Real.cos α * Real.sin α) ^ 2 := by
    intro α; rw [hmean α]; ring
  simp_rw [hsq]
  have hi1 : Integrable (fun α ↦ (A - B) ^ 2 * ((Real.cos α) ^ 2 - kPlus r) ^ 2)
      (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have hi2 : Integrable
      (fun α ↦ (2 * (A - B) * D) * (((Real.cos α) ^ 2 - kPlus r) * (Real.cos α * Real.sin α)))
      (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  have hi12 : Integrable
      (fun α ↦ (A - B) ^ 2 * ((Real.cos α) ^ 2 - kPlus r) ^ 2 -
        (2 * (A - B) * D) * (((Real.cos α) ^ 2 - kPlus r) * (Real.cos α * Real.sin α)))
      (uniformIcc (-r) r) := hi1.sub hi2
  have hi3 : Integrable (fun α ↦ D ^ 2 * (Real.cos α * Real.sin α) ^ 2) (uniformIcc (-r) r) :=
    (memLp_uniformIcc_of_continuous (by linarith) (by fun_prop)).integrable one_le_two
  rw [integral_add hi12 hi3, integral_sub hi1 hi2]
  have hodd :
      ∫ α, (2 * (A - B) * D) * (((Real.cos α) ^ 2 - kPlus r) * (Real.cos α * Real.sin α))
        ∂(uniformIcc (-r) r) = 0 :=
    integral_uniformIcc_symm_of_odd hr fun x ↦ by rw [Real.cos_neg, Real.sin_neg]; ring
  have h3_nonneg : 0 ≤ ∫ α, D ^ 2 * (Real.cos α * Real.sin α) ^ 2 ∂(uniformIcc (-r) r) :=
    integral_nonneg fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have h1_val : ∫ α, (A - B) ^ 2 * ((Real.cos α) ^ 2 - kPlus r) ^ 2 ∂(uniformIcc (-r) r) =
      (cPlus r - kPlus r ^ 2) * (A - B) ^ 2 := by
    have hcos2 : Continuous (fun α : ℝ ↦ (Real.cos α) ^ 2) := by fun_prop
    rw [integral_const_mul, cPlus_sub_kPlus_sq_eq_variance hr,
      variance_eq_integral hcos2.measurable.aemeasurable]
    rw [kPlus, mul_comm]
  linarith

end Papers.arxiv_2509_06360
