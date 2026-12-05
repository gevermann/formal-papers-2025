module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diana Al Zareef, Ahmad El Hajj, Hassan
   Ibrahim, Antoine Zurek, "Convergence of a semi-explicit scheme for a one dimensional periodic
   nonlocal eikonal equation modeling dislocation dynamics", arXiv:2501.18428,
   https://arxiv.org/abs/2501.18428. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.FourierTransform
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Papers.arxiv_2501_18428.ZygmundSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Standing Hypotheses, Weak Spatial Derivatives, and Full-Space PDE Formulations

This module formalizes the foundational norms, weak spatial derivatives, standing hypotheses
`(H1)`–`(H4)`, and full-space nonlocal eikonal/transport PDE formulations of `arXiv:2501.18428`:

1. Canonical `L^∞`, `L¹`, and total-variation functionals (`linftyNormReal`, `linftyNormPer`,
   `l1NormReal`, `periodicTV`) and weak spatial derivative predicates on `ℝ` and `I_P`
   (`HasWeakSpatialDeriv`, `HasPeriodicWeakDeriv`).
2. Standing hypotheses `(H1)` (`IsInitialDataH1`), `(H2)` (`IsKernelH2`), `(H2)'`
   (`IsKernelH2Prime`), `(H3)` (`IsPeriodicParamsH3`), and `(H4)` (`IsPeriodicInitialDataH4`),
   together with derived Sobolev/calculus properties (`IsInitialDataH1.continuous`,
   `sub_eq_intervalIntegral`, `dv_ae_nonneg`, `integral_abs_dv_le`, `periodicTV_le`).
3. Full-space nonlocal velocity convolution `nonlocalConv`, periodic Lebesgue convolution
   `periodicConv`, linear-ramp equivalence under `(H2)` and `(H2)'`
   (`nonlocalConv_add_linear_ramp`, `total_dislocation_density_preserved`), and distributional
   solution predicates `IsDistributionalTransportSolution` and `IsDistributionalEikonalSolution`.

## Main declarations

* `linftyNormReal`, `linftyNormPer`, `l1NormReal`, `periodicTV`: canonical norms and total
  variation.
* `HasWeakSpatialDeriv`, `HasPeriodicWeakDeriv`: weak spatial derivatives on `ℝ` and `I_P`.
* `IsInitialDataH1`, `IsKernelH2`, `IsKernelH2Prime`, `IsPeriodicParamsH3`,
  `IsPeriodicInitialDataH4`: standing hypotheses `(H1)`–`(H4)`.
* `nonlocalConv`, `periodicConv`, `total_dislocation_density_preserved`,
  `nonlocalConv_add_linear_ramp`, `IsDistributionalTransportSolution`,
  `IsDistributionalEikonalSolution`.

## Source correspondence

`main.tex` (`arXiv:2501.18428`):
* `\label{non periodic equation0}`, `\label{non periodic equation}`:
  `nonlocalConv`, `IsDistributionalEikonalSolution`, `IsDistributionalTransportSolution`.
* `(H1)`, `(H2)`, `(H2)'`, `(H3)`, `(H4)`: `IsInitialDataH1`, `IsKernelH2`, `IsKernelH2Prime`,
  `IsPeriodicParamsH3`, `IsPeriodicInitialDataH4`.
* `\label{densitetotale}`, `\label{equation involving u}`, `\label{conv.prod.perio}`:
  `total_dislocation_density_preserved`, `nonlocalConv_add_linear_ramp`, `periodicConv`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal FourierTransform NNReal Real

namespace Papers.arxiv_2501_18428

/-! ### Canonical Norms and Total Variation on `ℝ` and `I_P` -/

/-- Essential supremum norm `‖f‖_{L^∞(ℝ)}` on `(ℝ, volume)`. -/
noncomputable def linftyNormReal (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f ⊤ volume).toReal

theorem linftyNormReal_def (f : ℝ → ℝ) : linftyNormReal f = (eLpNorm f ⊤ volume).toReal := by rfl

theorem linftyNormReal_nonneg (f : ℝ → ℝ) : 0 ≤ linftyNormReal f := ENNReal.toReal_nonneg

/-- Essential supremum norm `‖f‖_{L^∞(I_P)}` on `[-P, P)`. -/
noncomputable def linftyNormPer (P : ℝ) (f : ℝ → ℝ) : ℝ :=
  (eLpNorm f ⊤ (volume.restrict (Ico (-P) P))).toReal

theorem linftyNormPer_def (P : ℝ) (f : ℝ → ℝ) :
    linftyNormPer P f = (eLpNorm f ⊤ (volume.restrict (Ico (-P) P))).toReal := by rfl

theorem linftyNormPer_nonneg (P : ℝ) (f : ℝ → ℝ) : 0 ≤ linftyNormPer P f := ENNReal.toReal_nonneg

/-- `L¹(ℝ)` norm `‖K‖_{L¹(ℝ)} = ∫ x, |K x|`. -/
noncomputable def l1NormReal (K : ℝ → ℝ) : ℝ :=
  ∫ x, |K x|

theorem l1NormReal_def (K : ℝ → ℝ) : l1NormReal K = ∫ x, |K x| := by rfl

theorem l1NormReal_nonneg (K : ℝ → ℝ) : 0 ≤ l1NormReal K :=
  integral_nonneg fun _ ↦ abs_nonneg _

/-- Total variation `TV(u)` on one period `[-P, P]`, defined via `eVariationOn u (Icc (-P) P)`. -/
noncomputable def periodicTV (P : ℝ) (u : ℝ → ℝ) : ℝ :=
  (eVariationOn u (Icc (-P) P)).toReal

theorem periodicTV_def (P : ℝ) (u : ℝ → ℝ) :
    periodicTV P u = (eVariationOn u (Icc (-P) P)).toReal := by rfl

theorem periodicTV_nonneg (P : ℝ) (u : ℝ → ℝ) : 0 ≤ periodicTV P u := ENNReal.toReal_nonneg

/-! ### Weak Spatial Derivatives and Fundamental Calculus Lemmas -/

/-- A locally integrable function `u : ℝ → ℝ` has weak spatial derivative `du : ℝ → ℝ` on `ℝ` if
`du` is locally integrable and `∫ u * φ' = - ∫ du * φ` for every `φ ∈ C_c^∞(ℝ)`. -/
def HasWeakSpatialDeriv (u du : ℝ → ℝ) : Prop :=
  LocallyIntegrable u volume ∧ LocallyIntegrable du volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, u x * deriv φ x = - ∫ x, du x * φ x

@[simp]
theorem hasWeakSpatialDeriv_iff (u du : ℝ → ℝ) :
    HasWeakSpatialDeriv u du ↔ LocallyIntegrable u volume ∧ LocallyIntegrable du volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
        ∫ x, u x * deriv φ x = - ∫ x, du x * φ x := Iff.rfl

/-- Periodic weak derivative predicate on `I_P = ℝ / 2 P ℤ`: `u` and `du` are `2 * P`-periodic,
integrable on `[-P, P)`, and satisfy integration by parts against every smooth `2 * P`-periodic
test function `φ`. -/
def HasPeriodicWeakDeriv (P : ℝ) (u du : ℝ → ℝ) : Prop :=
  (∀ x, u (x + 2 * P) = u x) ∧ (∀ x, du (x + 2 * P) = du x) ∧
    IntegrableOn u (Ico (-P) P) volume ∧ IntegrableOn du (Ico (-P) P) volume ∧
    ∀ φ : ℝ → ℝ, (∀ x, φ (x + 2 * P) = φ x) → ContDiff ℝ (⊤ : ℕ∞) φ →
      ∫ x in (-P)..P, u x * deriv φ x = - ∫ x in (-P)..P, du x * φ x

@[simp]
theorem hasPeriodicWeakDeriv_iff (P : ℝ) (u du : ℝ → ℝ) :
    HasPeriodicWeakDeriv P u du ↔
      (∀ x, u (x + 2 * P) = u x) ∧ (∀ x, du (x + 2 * P) = du x) ∧
        IntegrableOn u (Ico (-P) P) volume ∧ IntegrableOn du (Ico (-P) P) volume ∧
        ∀ φ : ℝ → ℝ, (∀ x, φ (x + 2 * P) = φ x) → ContDiff ℝ (⊤ : ℕ∞) φ →
          ∫ x in (-P)..P, u x * deriv φ x = - ∫ x in (-P)..P, du x * φ x := Iff.rfl

private lemma one_le_top_enat : (1 : WithTop ℕ∞) ≤ (⊤ : ℕ∞) := by simp

private lemma loc_intervalIntegrable {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) (a b : ℝ) :
    IntervalIntegrable f volume a b :=
  (hf.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

/-- Integration-by-parts identity for the primitive `x ↦ ∫ t in a..x, f t` against `deriv φ`
for `f ∈ L¹([a, b])` and `φ ∈ C¹`. -/
lemma intervalIntegral_primitive_mul_deriv {a b : ℝ} (hab : a ≤ b) {f φ : ℝ → ℝ}
    (hf : IntegrableOn f (Icc a b) volume) (hφ : ContDiff ℝ 1 φ) :
    ∫ x in a..b, (∫ t in a..x, f t) * deriv φ x =
      (∫ t in a..b, f t) * φ b - ∫ t in a..b, f t * φ t := by
  have hdφ_cont : Continuous (deriv φ) := hφ.continuous_deriv le_rfl
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    hdφ_cont.continuousOn
  set μI : Measure ℝ := volume.restrict (Ioc a b)
  have hfinI : IsFiniteMeasure μI := ⟨by simp⟩
  have hf_Ioc : Integrable f μI := hf.mono_set Ioc_subset_Icc_self
  let F : ℝ × ℝ → ℝ := fun p ↦ if p.1 ∈ Ioc a b ∧ p.2 ≤ p.1 then f p.2 * deriv φ p.1 else 0
  have hF_meas : AEStronglyMeasurable F (μI.prod μI) := by
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.2 * deriv φ p.1) (μI.prod μI) :=
      (hf_Ioc.aestronglyMeasurable.comp_snd).mul
        (hdφ_cont.aestronglyMeasurable.comp_fst)
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.2 ≤ p.1} :=
      (measurableSet_Ioc.preimage measurable_fst).inter
        (measurableSet_le measurable_snd measurable_fst)
    have heq : F = {p : ℝ × ℝ | p.1 ∈ Ioc a b ∧ p.2 ≤ p.1}.indicator
        (fun p ↦ f p.2 * deriv φ p.1) := by
      ext p; simp [F, Set.indicator]
    rw [heq]
    exact hm1.indicator hset
  have hF_int : Integrable F (μI.prod μI) := by
    have hdom : Integrable (fun p : ℝ × ℝ ↦ ‖f p.2‖ * max M 0) (μI.prod μI) :=
      ((integrable_const (max M 0)).mul_prod hf_Ioc.norm).congr
        (Eventually.of_forall fun p ↦ mul_comm _ _)
    refine hdom.mono' hF_meas (Eventually.of_forall fun p ↦ ?_)
    simp only [F]
    split_ifs with hp
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((hM p.1 (Ioc_subset_Icc_self hp.1)).trans (le_max_left M 0)) (norm_nonneg _)
    · simp only [norm_zero]
      exact mul_nonneg (norm_nonneg _) (le_max_right M 0)
  have hlhs : ∫ x in a..b, (∫ t in a..x, f t) * deriv φ x = ∫ x, (∫ t, F (x, t) ∂μI) ∂μI := by
    rw [intervalIntegral.integral_of_le hab]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    rw [intervalIntegral.integral_of_le hx.1.le, ← integral_mul_const]
    have hind : ∫ t, F (x, t) ∂μI =
        ∫ t in Ioc a b, (Iic x).indicator (fun t ↦ f t * deriv φ x) t :=
      setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ by simp [F, Set.indicator, hx.1, hx.2]
    rw [hind, setIntegral_indicator measurableSet_Iic,
      show Ioc a b ∩ Iic x = Ioc a x by rw [Ioc_inter_Iic, min_eq_right hx.2]]
  have hrhs : ∫ t, (∫ x, F (x, t) ∂μI) ∂μI =
      (∫ t in a..b, f t) * φ b - ∫ t in a..b, f t * φ t := by
    have hslice : ∀ t ∈ Ioc a b, ∫ x, F (x, t) ∂μI = f t * (φ b - φ t) := fun t ht ↦ by
      have hind : ∫ x, F (x, t) ∂μI =
          ∫ x in Ioc a b, (Ici t).indicator (fun x ↦ f t * deriv φ x) x :=
        setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ by
          simp [F, Set.indicator, hx.1, hx.2]
      have hinter : Ioc a b ∩ Ici t = Icc t b := by
        ext x; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨ht.1.trans_le h1, h2⟩, h1⟩⟩
      rw [hind, setIntegral_indicator measurableSet_Ici, hinter,
        ← setIntegral_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le ht.2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun x _ ↦ (hφ.differentiable one_ne_zero x).hasDerivAt)
          (hdφ_cont.intervalIntegrable t b)]
    have hcongr : ∫ t, (∫ x, F (x, t) ∂μI) ∂μI = ∫ t in a..b, f t * (φ b - φ t) := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc hslice
    have hf_int : IntervalIntegrable f volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hf_Ioc
    have hfφ_int : IntervalIntegrable (fun t ↦ f t * φ t) volume a b :=
      hf_int.mul_continuousOn hφ.continuous.continuousOn
    rw [hcongr]
    have hsplit : (fun t ↦ f t * (φ b - φ t)) = fun t ↦ f t * φ b - f t * φ t := by ext t; ring
    rw [hsplit, intervalIntegral.integral_sub (hf_int.mul_const (φ b)) hfφ_int,
      intervalIntegral.integral_mul_const]
  rw [hlhs, ← integral_prod F hF_int, integral_prod_symm F hF_int, hrhs]

private lemma continuous_primitive_zero {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    Continuous (fun x ↦ ∫ t in (0 : ℝ)..x, f t) :=
  intervalIntegral.continuous_primitive (fun a b ↦ loc_intervalIntegrable hf a b) 0

private lemma hasWeakSpatialDeriv_primitive {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    HasWeakSpatialDeriv (fun x ↦ ∫ t in (0 : ℝ)..x, f t) f := by
  let W : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, f t
  have hW_cont : Continuous W := continuous_primitive_zero hf
  refine ⟨hW_cont.locallyIntegrable, hf, fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1
    hsupp.isCompact.isBounded
  set M : ℝ := max (|R| + 1) 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hsupp_M : ∀ x, |x| ≥ M → φ x = 0 ∧ deriv φ x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport φ := fun hmem ↦ by
      have hdist := hR_sub hmem
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hdist
      have h1 : |R| + 1 ≤ M := le_max_left _ _
      linarith [le_abs_self R]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (fun hd ↦ hnot (tsupport_deriv_subset hd))⟩
  have hlhs_eq : (∫ x, W x * deriv φ x) = ∫ x in (-M)..M, W x * deriv φ x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have habs : M ≤ |x| := by
      rcases hx with hle | hlt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [(hsupp_M x habs).2, mul_zero]
  have hrhs_eq : (∫ x, f x * φ x) = ∫ x in (-M)..M, f x * φ x := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_).symm
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hx
    have habs : M ≤ |x| := by
      rcases hx with hle | hlt
      · rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [(hsupp_M x habs).1, mul_zero]
  have hW_shift : ∀ x, W x = W (-M) + ∫ t in (-M)..x, f t := fun x ↦ by
    dsimp only [W]
    rw [← intervalIntegral.integral_add_adjacent_intervals (loc_intervalIntegrable hf 0 (-M))
      (loc_intervalIntegrable hf (-M) x)]
  rw [hlhs_eq, hrhs_eq]
  have hcongr : (∫ x in (-M)..M, W x * deriv φ x) =
      W (-M) * (∫ x in (-M)..M, deriv φ x) +
        ∫ x in (-M)..M, (∫ t in (-M)..x, f t) * deriv φ x := by
    have h1 : (fun x ↦ W x * deriv φ x) =
        fun x ↦ W (-M) * deriv φ x + (∫ t in (-M)..x, f t) * deriv φ x := by
      ext x; rw [hW_shift x]; ring
    have hd_int : IntervalIntegrable (deriv φ) volume (-M) M :=
      (hφ.continuous_deriv one_le_top_enat).intervalIntegrable (-M) M
    have hp_int : IntervalIntegrable (fun x ↦ (∫ t in (-M)..x, f t) * deriv φ x) volume (-M) M :=
      ((intervalIntegral.continuous_primitive (fun a b ↦ loc_intervalIntegrable hf a b) (-M)).mul
        (hφ.continuous_deriv one_le_top_enat)).intervalIntegrable (-M) M
    rw [h1, intervalIntegral.integral_add (hd_int.const_mul _) hp_int,
      intervalIntegral.integral_const_mul]
  have hd_zero : ∫ x in (-M)..M, deriv φ x = 0 := by
    have hφ1 : ContDiff ℝ 1 φ := hφ.of_le one_le_top_enat
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ1.differentiable one_ne_zero x).hasDerivAt)
      ((hφ1.continuous_deriv le_rfl).intervalIntegrable (-M) M),
      (hsupp_M M (by rw [abs_of_pos hM_pos])).1,
      (hsupp_M (-M) (by rw [abs_neg, abs_of_pos hM_pos])).1, sub_self]
  have hibp := intervalIntegral_primitive_mul_deriv (a := -M) (b := M) (by linarith)
    (hf.integrableOn_isCompact isCompact_Icc) (hφ.of_le one_le_top_enat)
  rw [hcongr, hd_zero, mul_zero, zero_add, hibp,
    (hsupp_M M (by rw [abs_of_pos hM_pos])).1, mul_zero, zero_sub]

private lemma ae_eq_const_of_hasWeakSpatialDeriv_zero {g : ℝ → ℝ}
    (h : HasWeakSpatialDeriv g (fun _ ↦ 0)) :
    ∃ c : ℝ, g =ᵐ[volume] fun _ ↦ c := by
  let B : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let χ₀ : ℝ → ℝ := B.normed volume
  have hχ₀_smooth : ContDiff ℝ (⊤ : ℕ∞) χ₀ := B.contDiff_normed
  have hχ₀_supp : HasCompactSupport χ₀ := B.hasCompactSupport_normed
  have hχ₀_int : ∫ x, χ₀ x = 1 := B.integral_normed
  set c : ℝ := ∫ x, g x * χ₀ x
  refine ⟨c, ?_⟩
  have hloc : LocallyIntegrable (fun x ↦ g x - c) volume := h.1.sub (locallyIntegrable_const c)
  have hae0 := ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun ψ hψ hψ_supp ↦ by
    set Iψ : ℝ := ∫ t, ψ t
    let η : ℝ → ℝ := fun t ↦ ψ t - Iψ * χ₀ t
    have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η := hψ.sub (contDiff_const.mul hχ₀_smooth)
    have hη_supp : HasCompactSupport η := hψ_supp.sub (hχ₀_supp.mul_left)
    have hη_int : ∫ t, η t = 0 := by
      change ∫ t, (ψ t - Iψ * χ₀ t) = 0
      rw [integral_sub (hψ.continuous.integrable_of_hasCompactSupport hψ_supp)
        ((hχ₀_smooth.continuous.integrable_of_hasCompactSupport hχ₀_supp).const_mul Iψ),
        integral_const_mul, hχ₀_int, mul_one, sub_self]
    obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1
      hη_supp.isCompact.isBounded
    set M : ℝ := max (|R| + 1) 1
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hη_out : ∀ t, M ≤ |t| → η t = 0 := fun t ht ↦ by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hdist := hR_sub hmem
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hdist
      linarith [le_max_left (|R| + 1) 1, le_abs_self R]
    let Φ : ℝ → ℝ := fun x ↦ ∫ t in (-M)..x, η t
    have hΦ_deriv : ∀ x, HasDerivAt Φ (η x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right
        (hη_smooth.continuous.intervalIntegrable (-M) x)
        (hη_smooth.continuous.stronglyMeasurableAtFilter volume (𝓝 x))
        hη_smooth.continuous.continuousAt
    have hderiv_Φ_eq : deriv Φ = η := funext fun x ↦ (hΦ_deriv x).deriv
    have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
      contDiff_succ_iff_deriv.2 ⟨fun x ↦ (hΦ_deriv x).differentiableAt, by simp,
        hderiv_Φ_eq ▸ hη_smooth⟩
    have hΦ_supp : HasCompactSupport Φ := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -M) (b := M)) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      apply hx
      rw [mem_Icc, not_and_or, not_le, not_le] at hnot
      rcases hnot with hlt | hgt
      · dsimp only [Φ]
        rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hlt.le,
          setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦
            hη_out t (by have ht2 := ht.2; rw [abs_of_nonpos (ht2.trans (by linarith))]; linarith),
          neg_zero]
      · dsimp only [Φ]
        have htot : ∫ t in (-M)..x, η t = ∫ t, η t := by
          rw [intervalIntegral.integral_of_le (by linarith)]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
            simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
            rcases ht with hle | htx
            · exact hη_out t (by rw [abs_of_nonpos (by linarith)]; linarith)
            · exact hη_out t (by rw [abs_of_pos (by linarith)]; linarith)
        rw [htot, hη_int]
    have htest := h.2.2 Φ hΦ_smooth hΦ_supp
    dsimp only at htest
    simp only [zero_mul, integral_zero, neg_zero, hderiv_Φ_eq] at htest
    have hgψ_int : Integrable (fun x ↦ g x * ψ x) volume :=
      (h.1.integrable_smul_right_of_hasCompactSupport hψ.continuous hψ_supp).congr
        (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    have hsub : (fun x ↦ g x * η x) = fun x ↦ g x * ψ x - Iψ * (g x * χ₀ x) := by
      ext x; dsimp only [η]; ring
    have hgχ0 : Integrable (fun x ↦ g x * χ₀ x) volume :=
      (h.1.integrable_smul_right_of_hasCompactSupport hχ₀_smooth.continuous hχ₀_supp).congr
        (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    rw [hsub, integral_sub hgψ_int (hgχ0.const_mul Iψ), integral_const_mul] at htest
    have hgoal : (fun x ↦ ψ x • (g x - c)) = fun x ↦ g x * ψ x - ψ x * c := by
      ext x; simp [smul_eq_mul]; ring
    rw [hgoal, integral_sub hgψ_int
      ((hψ.continuous.integrable_of_hasCompactSupport hψ_supp).mul_const c),
      integral_mul_const]
    dsimp only [Iψ, c] at htest ⊢
    linarith
  filter_upwards [hae0] with x hx
  linarith

private lemma exists_mem_Ioo_of_ae {p : ℝ → Prop} (hp : ∀ᵐ y ∂volume, p y) {a b : ℝ}
    (hab : a < b) : ∃ y ∈ Ioo a b, p y := by
  by_contra hnone
  push Not at hnone
  have hsub : Ioo a b ⊆ {y : ℝ | ¬ p y} := fun y hy ↦ hnone y hy
  have hnull : volume (Ioo a b) = 0 := measure_mono_null hsub (ae_iff.1 hp)
  rw [Real.volume_Ioo] at hnull
  linarith [ENNReal.ofReal_eq_zero.1 hnull]

private lemma monotone_eq_of_ae_eq_continuous {u w : ℝ → ℝ} (hu : Monotone u) (hw : Continuous w)
    (hae : u =ᵐ[volume] w) : u = w := by
  ext x
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 hw.continuousAt ε hε
  obtain ⟨y₁, hy₁, heq₁⟩ := exists_mem_Ioo_of_ae hae (by linarith : x - δ < x)
  obtain ⟨y₂, hy₂, heq₂⟩ := exists_mem_Ioo_of_ae hae (by linarith : x < x + δ)
  have hc₁ : |w y₁ - w x| < ε :=
    hclose (by rw [Real.dist_eq, abs_of_neg (by linarith [hy₁.2])]; linarith [hy₁.1])
  have hc₂ : |w y₂ - w x| < ε :=
    hclose (by rw [Real.dist_eq, abs_of_pos (by linarith [hy₂.1])]; linarith [hy₂.2])
  have hlo : w x - ε ≤ u x := by
    have := (abs_lt.1 hc₁).1; have := hu hy₁.2.le; linarith
  have hhi : u x ≤ w x + ε := by
    have := (abs_lt.1 hc₂).2; have := hu hy₂.1.le; linarith
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith, by linarith⟩

private lemma eq_of_ae_eq_continuous {u w : ℝ → ℝ} (hu : Continuous u) (hw : Continuous w)
    (hae : u =ᵐ[volume] w) : u = w := by
  ext x
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hcu⟩ := Metric.continuousAt_iff.1 hu.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨δ', hδ', hcw⟩ := Metric.continuousAt_iff.1 hw.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨y, hy, heq⟩ := exists_mem_Ioo_of_ae hae (by linarith [lt_min hδ hδ'] : x < x + min δ δ')
  have h1 : |u y - u x| < ε / 2 := hcu (by
    rw [Real.dist_eq, abs_of_pos (by linarith [hy.1])]; linarith [hy.2, min_le_left δ δ'])
  have h2 : |w y - w x| < ε / 2 := hcw (by
    rw [Real.dist_eq, abs_of_pos (by linarith [hy.1])]; linarith [hy.2, min_le_right δ δ'])
  rw [Real.dist_eq, abs_le]
  have h1' := abs_lt.1 h1
  have h2' := abs_lt.1 h2
  exact ⟨by linarith, by linarith⟩

/-! ### Standing Hypotheses `(H1)`–`(H4)` and Distributional PDE Formulations -/

/-- Hypothesis `(H1)`: initial data `v₀ ∈ L^∞(ℝ)` is nondecreasing with weak spatial derivative
`dv₀ ∈ L¹(ℝ) ∩ L log L(ℝ)`. -/
structure IsInitialDataH1 (v₀ dv₀ : ℝ → ℝ) : Prop where
  memLp_top : MemLp v₀ ⊤ volume
  mono : Monotone v₀
  weakDeriv : HasWeakSpatialDeriv v₀ dv₀
  dv_l1 : Integrable dv₀ volume
  dv_llogL : MemLlogL dv₀ volume

/-- Pointwise bound `|v₀ x| ≤ linftyNormReal v₀` everywhere on `ℝ` from `(H1)`. -/
theorem IsInitialDataH1.abs_le {v₀ dv₀ : ℝ → ℝ} (h : IsInitialDataH1 v₀ dv₀) (x : ℝ) :
    |v₀ x| ≤ linftyNormReal v₀ := by
  have hae : ∀ᵐ y ∂volume, |v₀ y| ≤ linftyNormReal v₀ := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup v₀ volume] with y hy
    rw [← eLpNorm_exponent_top h.memLp_top.aestronglyMeasurable] at hy
    have hle := ENNReal.toReal_mono h.memLp_top.eLpNorm_lt_top.ne hy
    simpa [linftyNormReal_def, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _)] using hle
  obtain ⟨y₁, hy₁, hb₁⟩ := exists_mem_Ioo_of_ae hae (by linarith : x - 1 < x)
  obtain ⟨y₂, hy₂, hb₂⟩ := exists_mem_Ioo_of_ae hae (by linarith : x < x + 1)
  rw [_root_.abs_le]
  exact ⟨(_root_.abs_le.1 hb₁).1.trans (h.mono hy₁.2.le),
    (h.mono hy₂.1.le).trans (_root_.abs_le.1 hb₂).2⟩

/-- Fundamental theorem of calculus `v₀ b - v₀ a = ∫ t in a..b, dv₀ t` from `(H1)`. -/
theorem IsInitialDataH1.sub_eq_intervalIntegral {v₀ dv₀ : ℝ → ℝ} (h : IsInitialDataH1 v₀ dv₀)
    (a b : ℝ) : v₀ b - v₀ a = ∫ t in a..b, dv₀ t := by
  let W : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, dv₀ t
  have hW_wd : HasWeakSpatialDeriv W dv₀ := hasWeakSpatialDeriv_primitive h.dv_l1.locallyIntegrable
  have hdiff_wd : HasWeakSpatialDeriv (fun x ↦ v₀ x - W x) (fun _ ↦ 0) := by
    refine ⟨h.weakDeriv.1.sub hW_wd.1, locallyIntegrable_const 0, fun φ hφ hsupp ↦ ?_⟩
    simp only [zero_mul, integral_zero, neg_zero]
    have h1 : (fun x ↦ (v₀ x - W x) * deriv φ x) =
        fun x ↦ v₀ x * deriv φ x - W x * deriv φ x := by ext x; ring
    have hd_cont := hφ.continuous_deriv one_le_top_enat
    have hint1 := (h.weakDeriv.1.integrable_smul_right_of_hasCompactSupport hd_cont
      hsupp.deriv).congr (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    have hint2 := (hW_wd.1.integrable_smul_right_of_hasCompactSupport hd_cont
      hsupp.deriv).congr (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    rw [h1, integral_sub hint1 hint2, h.weakDeriv.2.2 φ hφ hsupp, hW_wd.2.2 φ hφ hsupp, sub_self]
  obtain ⟨c, hc⟩ := ae_eq_const_of_hasWeakSpatialDeriv_zero hdiff_wd
  have hae : v₀ =ᵐ[volume] fun x ↦ W x + c := by filter_upwards [hc] with x hx; linarith
  have heq : v₀ = fun x ↦ W x + c := monotone_eq_of_ae_eq_continuous h.mono
    ((continuous_primitive_zero h.dv_l1.locallyIntegrable).add continuous_const) hae
  have hb := congr_fun heq b
  have ha := congr_fun heq a
  dsimp only [W] at ha hb
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (h.dv_l1.intervalIntegrable (a := 0) (b := a)) (h.dv_l1.intervalIntegrable (a := a) (b := b))
  linarith

/-- Continuity of `v₀` on `ℝ` implied by `(H1)` (`main.tex` line 158). -/
theorem IsInitialDataH1.continuous {v₀ dv₀ : ℝ → ℝ} (h : IsInitialDataH1 v₀ dv₀) :
    Continuous v₀ := by
  have heq : v₀ = fun x ↦ v₀ 0 + ∫ t in (0 : ℝ)..x, dv₀ t :=
    funext fun x ↦ eq_add_of_sub_eq' (h.sub_eq_intervalIntegral 0 x)
  rw [heq]
  exact continuous_const.add (continuous_primitive_zero h.dv_l1.locallyIntegrable)

private lemma ae_nonneg_of_intervalIntegral_nonneg {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    (h_int : ∀ a b : ℝ, a ≤ b → 0 ≤ ∫ t in a..b, f t) :
    ∀ᵐ x ∂volume, 0 ≤ f x := by
  filter_upwards [(Besicovitch.vitaliFamily volume).ae_tendsto_average hf] with x hx
  have hseq : Tendsto (fun n : ℕ ↦ ⨍ y in Metric.closedBall x (1 / ((n : ℝ) + 1)), f y)
      atTop (𝓝 (f x)) :=
    (hx.comp (Besicovitch.tendsto_filterAt volume x)).comp <|
      tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n ↦ one_div_pos.2 (by positivity)⟩
  refine ge_of_tendsto hseq (Eventually.of_forall fun n ↦ ?_)
  set r : ℝ := 1 / ((n : ℝ) + 1)
  have hr : 0 < r := one_div_pos.2 (by positivity)
  rw [average_eq, smul_eq_mul]
  refine mul_nonneg (inv_nonneg.2 measureReal_nonneg) ?_
  rw [Real.closedBall_eq_Icc, ← setIntegral_congr_set Ioc_ae_eq_Icc,
    ← intervalIntegral.integral_of_le (by linarith)]
  exact h_int (x - r) (x + r) (by linarith)

/-- Almost-everywhere nonnegativity `0 ≤ᵃᵉ dv₀` from `(H1)`. -/
theorem IsInitialDataH1.dv_ae_nonneg {v₀ dv₀ : ℝ → ℝ} (h : IsInitialDataH1 v₀ dv₀) :
    ∀ᵐ x ∂volume, 0 ≤ dv₀ x :=
  ae_nonneg_of_intervalIntegral_nonneg h.dv_l1.locallyIntegrable fun a b hab ↦ by
    rw [← h.sub_eq_intervalIntegral a b]
    exact sub_nonneg.2 (h.mono hab)

/-- Global `L¹` bound `∫ x, |dv₀ x| ≤ 2 * linftyNormReal v₀` from `(H1)`. -/
theorem IsInitialDataH1.integral_abs_dv_le {v₀ dv₀ : ℝ → ℝ} (h : IsInitialDataH1 v₀ dv₀) :
    ∫ x, |dv₀ x| ≤ 2 * linftyNormReal v₀ := by
  have hae_abs : (fun x ↦ |dv₀ x|) =ᵐ[volume] dv₀ :=
    h.dv_ae_nonneg.mono fun x hx ↦ abs_of_nonneg hx
  rw [integral_congr_ae hae_abs]
  have htend : Tendsto (fun n : ℕ ↦ ∫ x in (-(n : ℝ))..(n : ℝ), dv₀ x) atTop
      (𝓝 (∫ x, dv₀ x)) :=
    intervalIntegral_tendsto_integral h.dv_l1
      (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
      tendsto_natCast_atTop_atTop
  refine le_of_tendsto htend (Eventually.of_forall fun n ↦ ?_)
  rw [← h.sub_eq_intervalIntegral (-(n : ℝ)) (n : ℝ)]
  have h1 := (_root_.abs_le.1 (h.abs_le (n : ℝ))).2
  have h2 := (_root_.abs_le.1 (h.abs_le (-(n : ℝ)))).1
  linarith

/-- Increment bounds `0 ≤ v₀ b - v₀ a ≤ 2 * linftyNormReal v₀` for `a ≤ b` under `(H1)`. -/
theorem IsInitialDataH1.sub_bounds {v₀ dv₀ : ℝ → ℝ} (h : IsInitialDataH1 v₀ dv₀)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ v₀ b - v₀ a ∧ v₀ b - v₀ a ≤ 2 * linftyNormReal v₀ :=
  ⟨sub_nonneg.2 (h.mono hab),
    by linarith [(_root_.abs_le.1 (h.abs_le b)).2, (_root_.abs_le.1 (h.abs_le a)).1]⟩

/-- Hypothesis `(H2)`: `K ∈ L¹(ℝ)` is even, has integral zero, and satisfies
`(𝓕 K ξ).re ≤ 0` for all `ξ ≠ 0` (`\label{fourier transform is negative}`). -/
structure IsKernelH2 (K : ℝ → ℝ) : Prop where
  integrable : Integrable K volume
  even : ∀ x, K (-x) = K x
  integral_zero : ∫ x, K x = 0
  fourier_re_nonpos : ∀ ξ : ℝ, ξ ≠ 0 → (𝓕 (fun x ↦ (K x : ℂ)) ξ).re ≤ 0

/-- Hypothesis `(H2)'`: `x ↦ x * K x` belongs to `L¹(ℝ)` (`main.tex` line 199). -/
def IsKernelH2Prime (K : ℝ → ℝ) : Prop :=
  Integrable (fun x ↦ x * K x) volume

@[simp]
theorem isKernelH2Prime_iff (K : ℝ → ℝ) :
    IsKernelH2Prime K ↔ Integrable (fun x ↦ x * K x) volume := Iff.rfl

/-- Hypothesis `(H3)`: positive half-period `P > 0` and positive integer truncation `M > 0`. -/
def IsPeriodicParamsH3 (P : ℝ) (M : ℕ) : Prop :=
  0 < P ∧ 0 < M

@[simp]
theorem isPeriodicParamsH3_iff (P : ℝ) (M : ℕ) :
    IsPeriodicParamsH3 P M ↔ 0 < P ∧ 0 < M := Iff.rfl

/-- Hypothesis `(H4)` for `2 * P`-periodic initial data `u₀` (continuous Sobolev representative on
`I_P`) with weak spatial derivative `du₀` and drift slope `LP`: `u₀ ∈ L^∞(I_P)` is `2 * P`-periodic,
`du₀ ∈ L¹(I_P) ∩ L log L(I_P)`, and `x ↦ u₀ x + LP * x` is nondecreasing on `[-P, P)`. -/
structure IsPeriodicInitialDataH4 (P LP : ℝ) (u₀ du₀ : ℝ → ℝ) : Prop where
  P_pos : 0 < P
  cont : Continuous u₀
  per : ∀ x, u₀ (x + 2 * P) = u₀ x
  memLp_top : MemLp u₀ ⊤ (volume.restrict (Ico (-P) P))
  weakDeriv : HasPeriodicWeakDeriv P u₀ du₀
  du_l1 : IntegrableOn du₀ (Ico (-P) P) volume
  du_llogL : MemLlogL du₀ (volume.restrict (Ico (-P) P))
  ramp_mono : MonotoneOn (fun x ↦ u₀ x + LP * x) (Ico (-P) P)

private lemma locallyIntegrable_of_periodic_integrableOn {P : ℝ} (hP : 0 < P) {g : ℝ → ℝ}
    (hg_per : ∀ x, g (x + 2 * P) = g x) (hg_int : IntegrableOn g (Ico (-P) P) volume) :
    LocallyIntegrable g volume := by
  have hper : Function.Periodic g (2 * P) := hg_per
  have hint_a : IntervalIntegrable g volume (-P) (-P + 2 * P) := by
    rw [show -P + 2 * P = P by ring, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    dsimp only [IntegrableOn]
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
  intro x
  refine ⟨Ioo (x - 1) (x + 1), Ioo_mem_nhds (by linarith) (by linarith), ?_⟩
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).1
    (hper.intervalIntegrable (by linarith) hint_a (x - 1) (x + 1))).mono_set Ioo_subset_Ioc_self

/-- Every smooth compactly supported test function pushed forward by `2 * P`-periodization satisfies
integration by parts against a periodic weak derivative, so a `HasPeriodicWeakDeriv` pair also
satisfies `HasWeakSpatialDeriv` on all of `ℝ`. -/
theorem HasPeriodicWeakDeriv.toHasWeakSpatialDeriv {P : ℝ} (hP : 0 < P) {u du : ℝ → ℝ}
    (h : HasPeriodicWeakDeriv P u du) : HasWeakSpatialDeriv u du := by
  have hu_loc := locallyIntegrable_of_periodic_integrableOn hP h.1 h.2.2.1
  have hdu_loc := locallyIntegrable_of_periodic_integrableOn hP h.2.1 h.2.2.2.1
  refine ⟨hu_loc, hdu_loc, fun φ hφ hsupp ↦ ?_⟩
  obtain ⟨R, hR_sub⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).1
    hsupp.isCompact.isBounded
  obtain ⟨K, hK⟩ := exists_nat_gt ((|R| + P + 1) / (2 * P))
  have h2P : 0 < 2 * P := by linarith
  have hKP : |R| + P + 1 < (K : ℝ) * (2 * P) := (div_lt_iff₀ h2P).1 hK
  have hφ_out : ∀ x, (K : ℝ) * (2 * P) - P ≤ |x| → φ x = 0 ∧ deriv φ x = 0 := fun x hx ↦ by
    have hnot : x ∉ tsupport φ := fun hmem ↦ by
      have hd := hR_sub hmem
      rw [Metric.mem_closedBall, Real.dist_0_eq_abs] at hd
      linarith [le_abs_self R]
    exact ⟨image_eq_zero_of_notMem_tsupport hnot,
      image_eq_zero_of_notMem_tsupport (fun hd ↦ hnot (tsupport_deriv_subset hd))⟩
  let S : Finset ℤ := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let Φ : ℝ → ℝ := fun x ↦ ∑ m ∈ S, φ (x + (m : ℝ) * (2 * P))
  have hΦ_eq_sum_all : ∀ x, |x| ≤ P + P / 2 →
      Φ x = ∑ m ∈ Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) + 1), φ (x + (m : ℝ) * (2 * P)) := by
    intro x hx
    have hsub_S : S ⊆ Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) + 1) :=
      Finset.Icc_subset_Icc (by omega) (by omega)
    dsimp only [Φ]
    refine Finset.sum_subset (f := fun m : ℤ ↦ φ (x + (m : ℝ) * (2 * P))) hsub_S
      fun m hm hnotS ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm_abs : (K : ℝ) + 1 ≤ |(m : ℝ)| := by
      have hnot : ¬ (-(K : ℤ) ≤ m ∧ m ≤ K) := by simpa [S, Finset.mem_Icc] using hnotS
      rcases le_or_gt (-(K : ℤ)) m with hlo | hlt
      · have hgt : (K : ℤ) + 1 ≤ m := by omega
        rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ m))]
        exact_mod_cast hgt
      · have hle : m ≤ -(K : ℤ) - 1 := by omega
        rw [abs_of_neg (by exact_mod_cast (by omega : m < 0))]
        have : (K : ℤ) + 1 ≤ -m := by omega
        exact_mod_cast this
    refine (hφ_out (x + (m : ℝ) * (2 * P)) ?_).1
    have hmul : ((K : ℝ) + 1) * (2 * P) ≤ |(m : ℝ) * (2 * P)| := by
      rw [abs_mul, abs_of_pos h2P]
      exact mul_le_mul_of_nonneg_right hm_abs h2P.le
    have htri : |(m : ℝ) * (2 * P)| - |x| ≤ |x + (m : ℝ) * (2 * P)| := by
      have := abs_add_le (x + (m : ℝ) * (2 * P)) (-x)
      simpa using this
    linarith
  have hΦ_per_near : ∀ x ∈ Icc (-P - P / 4) (-P + P / 4), Φ (x + 2 * P) = Φ x := fun x hx ↦ by
    have hx1 : |x| ≤ P + P / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx2 : |x + 2 * P| ≤ P + P / 2 := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [hΦ_eq_sum_all x hx1]
    have hshift : ∑ m ∈ S, φ (x + 2 * P + (m : ℝ) * (2 * P)) =
        ∑ k ∈ Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) + 1), φ (x + (k : ℝ) * (2 * P)) := by
      refine Finset.sum_nbij (fun m ↦ m + 1)
        (fun m hm ↦ by rw [Finset.mem_Icc] at hm ⊢; omega)
        (fun _ _ _ _ heq ↦ by dsimp at heq; omega)
        (fun k hk ↦ ⟨k - 1, by rw [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega, by dsimp; omega⟩)
        fun m _ ↦ by congr 1; push_cast; ring
    dsimp only [Φ]
    rw [hshift]
    have hsub2 : Finset.Icc (-(K : ℤ) + 1) ((K : ℤ) + 1) ⊆
        Finset.Icc (-(K : ℤ) - 1) ((K : ℤ) + 1) :=
      Finset.Icc_subset_Icc (by omega) le_rfl
    refine Finset.sum_subset (f := fun k : ℤ ↦ φ (x + (k : ℝ) * (2 * P))) hsub2
      fun k hk hnot ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_le : k ≤ -(K : ℤ) := by
      have : ¬ (-(K : ℤ) + 1 ≤ k ∧ k ≤ (K : ℤ) + 1) := by simpa [Finset.mem_Icc] using hnot
      omega
    have hneg_k : (K : ℝ) ≤ -(k : ℝ) := by exact_mod_cast (by omega : (K : ℤ) ≤ -k)
    refine (hφ_out (x + (k : ℝ) * (2 * P)) ?_).1
    have hval : x + (k : ℝ) * (2 * P) ≤ -P + P / 4 - (K : ℝ) * (2 * P) := by nlinarith [hx.2]
    have hneg_arg : x + (k : ℝ) * (2 * P) < 0 := by linarith [hKP, abs_nonneg R]
    rw [abs_of_neg hneg_arg]
    linarith [hKP, abs_nonneg R]
  let Ψ : ℝ → ℝ := fun x ↦
    let _ : Fact (0 < 2 * P) := ⟨h2P⟩
    AddCircle.liftIco (2 * P) (-P) Φ (x : AddCircle (2 * P))
  have hΨ_per : ∀ x, Ψ (x + 2 * P) = Ψ x := fun x ↦ by
    dsimp only [Ψ]
    have hcoe : ((x + 2 * P : ℝ) : AddCircle (2 * P)) = (x : AddCircle (2 * P)) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    rw [hcoe]
  have hΨ_eq_Ico : ∀ x ∈ Ico (-P) P, Ψ x = Φ x := fun x hx ↦ by
    let _ : Fact (0 < 2 * P) := ⟨h2P⟩
    exact AddCircle.liftIco_coe_apply ⟨hx.1, by linarith [hx.2]⟩
  have hΦ_smooth : ContDiff ℝ (⊤ : ℕ∞) Φ :=
    ContDiff.sum fun m _ ↦ hφ.comp (contDiff_id.add contDiff_const)
  have hΨ_eq_on_nhds : ∀ x₀, ∃ k : ℤ, Ψ =ᶠ[𝓝 x₀] fun x ↦ Φ (x + (k : ℝ) * (2 * P)) := by
    intro x₀
    rcases (existsUnique_add_zsmul_mem_Ico h2P x₀ (-P)).exists with ⟨k, hk⟩
    rw [zsmul_eq_mul] at hk
    have hk' : x₀ + (k : ℝ) * (2 * P) ∈ Ico (-P) P := ⟨hk.1, by linarith [hk.2]⟩
    by_cases hgt : -P < x₀ + (k : ℝ) * (2 * P)
    · refine ⟨k, ?_⟩
      have hopen : IsOpen {x : ℝ | x + (k : ℝ) * (2 * P) ∈ Ioo (-P) P} :=
        isOpen_Ioo.preimage (continuous_id.add continuous_const)
      filter_upwards [hopen.mem_nhds ⟨hgt, hk'.2⟩] with x hx
      have hshift_Ψ : Ψ x = Ψ (x + (k : ℝ) * (2 * P)) :=
        (Function.Periodic.int_mul hΨ_per k x).symm
      rw [hshift_Ψ, hΨ_eq_Ico _ (Ioo_subset_Ico_self hx)]
    · have heqP : x₀ + (k : ℝ) * (2 * P) = -P := le_antisymm (not_lt.1 hgt) hk'.1
      refine ⟨k, ?_⟩
      set δ : ℝ := P / 4
      have hδ : 0 < δ := by positivity
      have hopen : IsOpen {x : ℝ | |x - x₀| < δ} :=
        isOpen_lt (continuous_id.sub continuous_const).abs continuous_const
      filter_upwards [hopen.mem_nhds (by simp [hδ])] with x hx
      have hshift_Ψ : Ψ x = Ψ (x + (k : ℝ) * (2 * P)) :=
        (Function.Periodic.int_mul hΨ_per k x).symm
      set y : ℝ := x + (k : ℝ) * (2 * P)
      have hy_dist : |y - (-P)| < δ := by
        have : y - (-P) = x - x₀ := by dsimp [y]; linarith
        rwa [this]
      rcases le_or_gt (-P) y with hge | hlt
      · have hy_mem : y ∈ Ico (-P) P :=
          ⟨hge, by have := (abs_lt.1 hy_dist).2; dsimp [δ] at this; linarith⟩
        rw [hshift_Ψ, hΨ_eq_Ico y hy_mem]
      · have hy2_mem : y + 2 * P ∈ Ico (-P) P := ⟨by
          have := (abs_lt.1 hy_dist).1; dsimp [δ] at this; linarith, by linarith⟩
        have hy_near : y ∈ Icc (-P - P / 4) (-P + P / 4) := ⟨by
          have := (abs_lt.1 hy_dist).1; dsimp [δ] at this; linarith, by linarith⟩
        rw [hshift_Ψ, ← hΨ_per y, hΨ_eq_Ico (y + 2 * P) hy2_mem, hΦ_per_near y hy_near]
  have hΨ_smooth : ContDiff ℝ (⊤ : ℕ∞) Ψ := by
    rw [contDiff_iff_contDiffAt]
    intro x₀
    obtain ⟨k, hev⟩ := hΨ_eq_on_nhds x₀
    exact (hΦ_smooth.comp (contDiff_id.add contDiff_const)).contDiffAt.congr_of_eventuallyEq hev
  have hΨ_deriv_Ioo : ∀ x ∈ Ioo (-P) P, deriv Ψ x = ∑ m ∈ S, deriv φ (x + (m : ℝ) * (2 * P)) := by
    intro x hx
    have hev : Ψ =ᶠ[𝓝 x] Φ := by
      filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      exact hΨ_eq_Ico y (Ioo_subset_Ico_self hy)
    rw [hev.deriv_eq]
    have hd : HasDerivAt Φ (∑ m ∈ S, deriv φ (x + (m : ℝ) * (2 * P))) x := by
      dsimp only [Φ]
      refine HasDerivAt.fun_sum fun m _ ↦ ?_
      have h1 := ((hφ.of_le one_le_top_enat).differentiable one_ne_zero
        (x + (m : ℝ) * (2 * P))).hasDerivAt.scomp x ((hasDerivAt_id x).add_const _)
      simpa [Function.comp_def] using h1
    exact hd.deriv
  have hibp := h.2.2.2.2 Ψ hΨ_per hΨ_smooth
  have hlhs_sum : ∫ x in (-P)..P, u x * deriv Ψ x = ∫ x, u x * deriv φ x := by
    have hcongr_oo : ∫ x in (-P)..P, u x * deriv Ψ x =
        ∑ m ∈ S, ∫ x in (-P)..P, u x * deriv φ (x + (m : ℝ) * (2 * P)) := by
      have hioo_ioc : Ioo (-P) P =ᵐ[volume] Ioc (-P) P :=
        Ioo_ae_eq_Icc.trans Ioc_ae_eq_Icc.symm
      rw [intervalIntegral.integral_of_le (by linarith),
        ← setIntegral_congr_set hioo_ioc,
        setIntegral_congr_fun measurableSet_Ioo (fun x hx ↦ by
          rw [hΨ_deriv_Ioo x hx, Finset.mul_sum]),
        setIntegral_congr_set hioo_ioc,
        Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_of_le (by linarith)]
      exact integral_finsetSum S fun m _ ↦
        ((loc_intervalIntegrable hu_loc (-P) P).mul_continuousOn
          (((hφ.continuous_deriv one_le_top_enat).comp
            (continuous_id.add continuous_const)).continuousOn)).1
    rw [hcongr_oo]
    have hshift_term : ∀ m ∈ S, ∫ x in (-P)..P, u x * deriv φ (x + (m : ℝ) * (2 * P)) =
        ∫ y in (-P + (m : ℝ) * (2 * P))..(P + (m : ℝ) * (2 * P)), u y * deriv φ y := by
      intro m _
      have hu_m : ∀ x, u (x + (m : ℝ) * (2 * P)) = u x := Function.Periodic.int_mul h.1 m
      have hsub := intervalIntegral.integral_comp_add_right
        (fun y ↦ u y * deriv φ y) ((m : ℝ) * (2 * P)) (a := -P) (b := P)
      simp_rw [hu_m] at hsub
      exact hsub
    rw [Finset.sum_congr rfl hshift_term]
    have hchain : ∑ m ∈ S, ∫ y in (-P + (m : ℝ) * (2 * P))..(P + (m : ℝ) * (2 * P)),
        u y * deriv φ y =
        ∫ y in (-P - (K : ℝ) * (2 * P))..(P + (K : ℝ) * (2 * P)), u y * deriv φ y := by
      dsimp only [S]
      have hrec : ∀ n : ℕ,
          ∑ m ∈ Finset.Icc (-(K : ℤ)) (-(K : ℤ) + (n : ℤ)),
            ∫ y in (-P + (m : ℝ) * (2 * P))..(P + (m : ℝ) * (2 * P)), u y * deriv φ y =
          ∫ y in (-P - (K : ℝ) * (2 * P))..(P + ((-(K : ℤ) + (n : ℤ) : ℤ) : ℝ) * (2 * P)),
            u y * deriv φ y := by
        intro n
        induction n with
        | zero =>
          simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
          have hlo_eq : -P + ((-(K : ℤ) : ℤ) : ℝ) * (2 * P) = -P - (K : ℝ) * (2 * P) := by
            push_cast; ring
          rw [hlo_eq]
        | succ n ih =>
          have hsplit_Icc : Finset.Icc (-(K : ℤ)) (-(K : ℤ) + ((n + 1 : ℕ) : ℤ)) =
              insert (-(K : ℤ) + ((n + 1 : ℕ) : ℤ))
                (Finset.Icc (-(K : ℤ)) (-(K : ℤ) + (n : ℤ))) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_Icc, Finset.sum_insert (by simp), add_comm, ih]
          have hend : P + ((-(K : ℤ) + (n : ℤ) : ℤ) : ℝ) * (2 * P) =
              -P + ((-(K : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * P) := by push_cast; ring
          rw [hend]
          exact intervalIntegral.integral_add_adjacent_intervals
            ((loc_intervalIntegrable hu_loc _ _).mul_continuousOn
              (hφ.continuous_deriv one_le_top_enat).continuousOn)
            ((loc_intervalIntegrable hu_loc _ _).mul_continuousOn
              (hφ.continuous_deriv one_le_top_enat).continuousOn)
      have h2K := hrec (2 * K)
      have htop : -(K : ℤ) + ((2 * K : ℕ) : ℤ) = (K : ℤ) := by omega
      rw [htop] at h2K
      exact h2K
    rw [hchain, intervalIntegral.integral_of_le (by nlinarith [hP])]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have habs : (K : ℝ) * (2 * P) - P ≤ |y| := by
      rcases hy with hle | hgt
      · rw [abs_of_nonpos (by nlinarith)]; linarith
      · rw [abs_of_pos (by nlinarith)]; linarith
    rw [(hφ_out y habs).2, mul_zero]
  have hrhs_sum : ∫ x in (-P)..P, du x * Ψ x = ∫ x, du x * φ x := by
    have hcongr_co : ∫ x in (-P)..P, du x * Ψ x =
        ∑ m ∈ S, ∫ x in (-P)..P, du x * φ (x + (m : ℝ) * (2 * P)) := by
      have h_eqOn : EqOn (fun x ↦ du x * Ψ x)
          (fun x ↦ ∑ m ∈ S, du x * φ (x + (m : ℝ) * (2 * P))) (Ico (-P) P) := by
        intro x hx
        dsimp only
        rw [hΨ_eq_Ico x hx]
        dsimp only [Φ]
        rw [Finset.mul_sum]
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_congr_set Ico_ae_eq_Ioc.symm,
        setIntegral_congr_fun measurableSet_Ico h_eqOn,
        ← setIntegral_congr_set Ico_ae_eq_Ioc.symm,
        Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_of_le (by linarith)]
      exact integral_finsetSum S fun m _ ↦
        ((loc_intervalIntegrable hdu_loc (-P) P).mul_continuousOn
          ((hφ.continuous.comp (continuous_id.add continuous_const)).continuousOn)).1
    rw [hcongr_co]
    have hshift_term : ∀ m ∈ S, ∫ x in (-P)..P, du x * φ (x + (m : ℝ) * (2 * P)) =
        ∫ y in (-P + (m : ℝ) * (2 * P))..(P + (m : ℝ) * (2 * P)), du y * φ y := by
      intro m _
      have hdu_m : ∀ x, du (x + (m : ℝ) * (2 * P)) = du x := Function.Periodic.int_mul h.2.1 m
      have hsub := intervalIntegral.integral_comp_add_right
        (fun y ↦ du y * φ y) ((m : ℝ) * (2 * P)) (a := -P) (b := P)
      simp_rw [hdu_m] at hsub
      exact hsub
    rw [Finset.sum_congr rfl hshift_term]
    have hchain : ∑ m ∈ S, ∫ y in (-P + (m : ℝ) * (2 * P))..(P + (m : ℝ) * (2 * P)),
        du y * φ y =
        ∫ y in (-P - (K : ℝ) * (2 * P))..(P + (K : ℝ) * (2 * P)), du y * φ y := by
      dsimp only [S]
      have hrec : ∀ n : ℕ,
          ∑ m ∈ Finset.Icc (-(K : ℤ)) (-(K : ℤ) + (n : ℤ)),
            ∫ y in (-P + (m : ℝ) * (2 * P))..(P + (m : ℝ) * (2 * P)), du y * φ y =
          ∫ y in (-P - (K : ℝ) * (2 * P))..(P + ((-(K : ℤ) + (n : ℤ) : ℤ) : ℝ) * (2 * P)),
            du y * φ y := by
        intro n
        induction n with
        | zero =>
          simp only [Nat.cast_zero, add_zero, Finset.Icc_self, Finset.sum_singleton]
          have hlo_eq : -P + ((-(K : ℤ) : ℤ) : ℝ) * (2 * P) = -P - (K : ℝ) * (2 * P) := by
            push_cast; ring
          rw [hlo_eq]
        | succ n ih =>
          have hsplit_Icc : Finset.Icc (-(K : ℤ)) (-(K : ℤ) + ((n + 1 : ℕ) : ℤ)) =
              insert (-(K : ℤ) + ((n + 1 : ℕ) : ℤ))
                (Finset.Icc (-(K : ℤ)) (-(K : ℤ) + (n : ℤ))) := by
            ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsplit_Icc, Finset.sum_insert (by simp), add_comm, ih]
          have hend : P + ((-(K : ℤ) + (n : ℤ) : ℤ) : ℝ) * (2 * P) =
              -P + ((-(K : ℤ) + ((n + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (2 * P) := by push_cast; ring
          rw [hend]
          exact intervalIntegral.integral_add_adjacent_intervals
            ((loc_intervalIntegrable hdu_loc _ _).mul_continuousOn hφ.continuous.continuousOn)
            ((loc_intervalIntegrable hdu_loc _ _).mul_continuousOn hφ.continuous.continuousOn)
      have h2K := hrec (2 * K)
      have htop : -(K : ℤ) + ((2 * K : ℕ) : ℤ) = (K : ℤ) := by omega
      rw [htop] at h2K
      exact h2K
    rw [hchain, intervalIntegral.integral_of_le (by nlinarith [hP])]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hy
    have habs : (K : ℝ) * (2 * P) - P ≤ |y| := by
      rcases hy with hle | hgt
      · rw [abs_of_nonpos (by nlinarith)]; linarith
      · rw [abs_of_pos (by nlinarith)]; linarith
    rw [(hφ_out y habs).1, mul_zero]
  rw [← hlhs_sum, ← hrhs_sum, hibp]

/-- Fundamental theorem of calculus `u₀ b - u₀ a = ∫ t in a..b, du₀ t` from `(H4)`. -/
theorem IsPeriodicInitialDataH4.sub_eq_intervalIntegral {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h : IsPeriodicInitialDataH4 P LP u₀ du₀) (a b : ℝ) :
    u₀ b - u₀ a = ∫ t in a..b, du₀ t := by
  have hwd := h.weakDeriv.toHasWeakSpatialDeriv h.P_pos
  have hdu_loc := hwd.2.1
  let W : ℝ → ℝ := fun x ↦ ∫ t in (0 : ℝ)..x, du₀ t
  have hW_wd : HasWeakSpatialDeriv W du₀ := hasWeakSpatialDeriv_primitive hdu_loc
  have hdiff_wd : HasWeakSpatialDeriv (fun x ↦ u₀ x - W x) (fun _ ↦ 0) := by
    refine ⟨hwd.1.sub hW_wd.1, locallyIntegrable_const 0, fun φ hφ hsupp ↦ ?_⟩
    simp only [zero_mul, integral_zero, neg_zero]
    have h1 : (fun x ↦ (u₀ x - W x) * deriv φ x) =
        fun x ↦ u₀ x * deriv φ x - W x * deriv φ x := by ext x; ring
    have hd_cont := hφ.continuous_deriv one_le_top_enat
    have hint1 := (hwd.1.integrable_smul_right_of_hasCompactSupport hd_cont
      hsupp.deriv).congr (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    have hint2 := (hW_wd.1.integrable_smul_right_of_hasCompactSupport hd_cont
      hsupp.deriv).congr (Eventually.of_forall fun x ↦ smul_eq_mul _ _)
    rw [h1, integral_sub hint1 hint2, hwd.2.2 φ hφ hsupp, hW_wd.2.2 φ hφ hsupp, sub_self]
  obtain ⟨c, hc⟩ := ae_eq_const_of_hasWeakSpatialDeriv_zero hdiff_wd
  have hae : u₀ =ᵐ[volume] fun x ↦ W x + c := by filter_upwards [hc] with x hx; linarith
  have heq : u₀ = fun x ↦ W x + c :=
    eq_of_ae_eq_continuous h.cont ((continuous_primitive_zero hdu_loc).add continuous_const) hae
  have hb := congr_fun heq b
  have ha := congr_fun heq a
  dsimp only [W] at ha hb
  have hadj := intervalIntegral.integral_add_adjacent_intervals
    (loc_intervalIntegrable hdu_loc 0 a) (loc_intervalIntegrable hdu_loc a b)
  linarith

/-- Nonnegativity `0 ≤ LP` derived from `(H4)`. -/
theorem IsPeriodicInitialDataH4.LP_nonneg {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h : IsPeriodicInitialDataH4 P LP u₀ du₀) : 0 ≤ LP := by
  have hlim : Tendsto (fun n : ℕ ↦ (u₀ (P - P / ((n : ℝ) + 2)) + LP * (P - P / ((n : ℝ) + 2))) -
      (u₀ (-P) + LP * (-P))) atTop (𝓝 ((u₀ P + LP * P) - (u₀ (-P) + LP * (-P)))) := by
    have hpt : Tendsto (fun n : ℕ ↦ P - P / ((n : ℝ) + 2)) atTop (𝓝 (P - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
      simpa [div_eq_mul_inv] using h1.const_mul P
    rw [sub_zero] at hpt
    exact ((h.cont.tendsto P).comp hpt |>.add (tendsto_const_nhds.mul hpt)).sub tendsto_const_nhds
  have hnn : ∀ n : ℕ, 0 ≤ (u₀ (P - P / ((n : ℝ) + 2)) + LP * (P - P / ((n : ℝ) + 2))) -
      (u₀ (-P) + LP * (-P)) := fun n ↦ by
    have hpos : 0 < P / ((n : ℝ) + 2) := div_pos h.P_pos (by positivity)
    have hlt : P / ((n : ℝ) + 2) < 2 * P := by
      rw [div_lt_iff₀ (by positivity)]
      nlinarith [h.P_pos]
    exact sub_nonneg.2 (h.ramp_mono ⟨le_rfl, by linarith [h.P_pos]⟩
      ⟨by linarith, by linarith⟩ (by linarith))
  have hge := ge_of_tendsto hlim (Eventually.of_forall hnn)
  have hperP : u₀ P = u₀ (-P) := by have := h.per (-P); rwa [show -P + 2 * P = P by ring] at this
  rw [hperP] at hge
  have h2P : 0 ≤ 2 * P * LP := by linarith
  exact nonneg_of_mul_nonneg_right h2P (by linarith [h.P_pos])

/-- Global monotonicity of `x ↦ u₀ x + LP * x` on all of `ℝ` from `(H4)`. -/
theorem IsPeriodicInitialDataH4.ramp_monotone {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h : IsPeriodicInitialDataH4 P LP u₀ du₀) : Monotone (fun x ↦ u₀ x + LP * x) := by
  let R : ℝ → ℝ := fun x ↦ u₀ x + LP * x
  have hR_shift : ∀ (m : ℤ) (x : ℝ), R (x + (m : ℝ) * (2 * P)) = R x + (m : ℝ) * (2 * P * LP) := by
    intro m x
    dsimp only [R]
    rw [Function.Periodic.int_mul h.per m x]
    ring
  have hR_Icc : MonotoneOn R (Icc (-P) P) := by
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hy.2 with hy_eq | hyP
    · rw [hy_eq] at hxy ⊢
      rcases eq_or_lt_of_le hxy with hx_eq | hxP
      · rw [hx_eq]
      · have hlim : Tendsto (fun n : ℕ ↦ R (P - (P - x) / ((n : ℝ) + 2))) atTop (𝓝 (R P)) := by
          have hpt : Tendsto (fun n : ℕ ↦ P - (P - x) / ((n : ℝ) + 2)) atTop (𝓝 (P - 0)) :=
            tendsto_const_nhds.sub <| by
              have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
                tendsto_inv_atTop_zero.comp
                  (tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
              simpa [div_eq_mul_inv] using h1.const_mul (P - x)
          rw [sub_zero] at hpt
          exact (h.cont.add (continuous_const.mul continuous_id)).tendsto P |>.comp hpt
        refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
        have hd_pos : 0 < (P - x) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        have hd_lt : (P - x) / ((n : ℝ) + 2) < P - x :=
          div_lt_self (by linarith) (by linarith : (1 : ℝ) < (n : ℝ) + 2)
        exact h.ramp_mono ⟨hx.1, hxP⟩ ⟨by linarith [hx.1], by linarith⟩ (by linarith)
    · exact h.ramp_mono ⟨hx.1, hxy.trans_lt hyP⟩ ⟨hy.1, hyP⟩ hxy
  intro x y hxy
  change R x ≤ R y
  have h2P : 0 < 2 * P := by linarith [h.P_pos]
  rcases (existsUnique_add_zsmul_mem_Ico h2P x (-P)).exists with ⟨kx, hkx⟩
  rcases (existsUnique_add_zsmul_mem_Ico h2P y (-P)).exists with ⟨ky, hky⟩
  rw [zsmul_eq_mul] at hkx hky
  set rx : ℝ := x + (kx : ℝ) * (2 * P)
  set ry : ℝ := y + (ky : ℝ) * (2 * P)
  have hrx : rx ∈ Ico (-P) P := ⟨hkx.1, by linarith [hkx.2]⟩
  have hry : ry ∈ Ico (-P) P := ⟨hky.1, by linarith [hky.2]⟩
  have hx_eq : x = rx + (-kx : ℤ) * (2 * P) := by dsimp [rx]; push_cast; ring
  have hy_eq : y = ry + (-ky : ℤ) * (2 * P) := by dsimp [ry]; push_cast; ring
  rw [hx_eq, hy_eq, hR_shift (-kx) rx, hR_shift (-ky) ry]
  rcases lt_trichotomy (-kx) (-ky) with hlt | heq | hgt
  · have hm : (-kx : ℤ) + 1 ≤ (-ky : ℤ) := by omega
    have hstep1 : R rx ≤ R P := hR_Icc ⟨hrx.1, hrx.2.le⟩ ⟨by linarith [h.P_pos], le_rfl⟩ hrx.2.le
    have hRP : R P = R (-P) + 2 * P * LP := by
      have := hR_shift 1 (-P); simp only [Int.cast_one, one_mul] at this
      rwa [show -P + 2 * P = P by ring] at this
    have hstep2 : R (-P) ≤ R ry := hR_Icc ⟨le_rfl, by linarith [h.P_pos]⟩ ⟨hry.1, hry.2.le⟩ hry.1
    have hmul : (((-kx : ℤ) : ℝ) + 1) * (2 * P * LP) ≤ ((-ky : ℤ) : ℝ) * (2 * P * LP) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (mul_nonneg h2P.le h.LP_nonneg)
    linarith
  · have hk_eq : ((-kx : ℤ) : ℝ) = ((-ky : ℤ) : ℝ) := by exact_mod_cast heq
    rw [hk_eq]
    have hr_le : rx ≤ ry := by
      dsimp only [rx, ry]
      have hkeq : (kx : ℝ) = (ky : ℝ) := by exact_mod_cast neg_inj.1 heq
      rw [hkeq]
      linarith
    linarith [hR_Icc ⟨hrx.1, hrx.2.le⟩ ⟨hry.1, hry.2.le⟩ hr_le]
  · exfalso
    have hm : (-ky : ℤ) + 1 ≤ (-kx : ℤ) := by omega
    have hmR : (((-ky : ℤ) : ℝ) + 1) * (2 * P) ≤ ((-kx : ℤ) : ℝ) * (2 * P) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) h2P.le
    linarith [hrx.1, hry.2]

/-- Pointwise bound `|u₀ x| ≤ linftyNormPer P u₀` everywhere on `ℝ` from `(H4)`. -/
theorem IsPeriodicInitialDataH4.abs_le {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h : IsPeriodicInitialDataH4 P LP u₀ du₀) (x : ℝ) :
    |u₀ x| ≤ linftyNormPer P u₀ := by
  have h2P : 0 < 2 * P := by linarith [h.P_pos]
  rcases (existsUnique_add_zsmul_mem_Ico h2P x (-P)).exists with ⟨k, hk⟩
  rw [zsmul_eq_mul] at hk
  set y : ℝ := x + (k : ℝ) * (2 * P)
  have hy : y ∈ Ico (-P) P := ⟨hk.1, by linarith [hk.2]⟩
  have hshift : u₀ y = u₀ x := Function.Periodic.int_mul h.per k x
  rw [← hshift]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.1 h.cont.continuousAt ε hε
  set r : ℝ := min δ (P - y)
  have hr : 0 < r := lt_min hδ (sub_pos.2 hy.2)
  have hae_sub : ∀ᵐ z ∂volume, z ∈ Ioo y (y + r) → |u₀ z| ≤ linftyNormPer P u₀ := by
    have hae0 : ∀ᵐ z ∂(volume.restrict (Ico (-P) P)), |u₀ z| ≤ linftyNormPer P u₀ := by
      filter_upwards [eNorm_ae_le_eLpNormEssSup u₀ (volume.restrict (Ico (-P) P))]
        with z hz
      rw [← eLpNorm_exponent_top h.memLp_top.aestronglyMeasurable] at hz
      have hle := ENNReal.toReal_mono h.memLp_top.eLpNorm_lt_top.ne hz
      simpa [linftyNormPer_def, Real.eNorm_eq_ofReal_abs,
        ENNReal.toReal_ofReal (abs_nonneg _)] using hle
    rw [ae_restrict_iff' measurableSet_Ico] at hae0
    filter_upwards [hae0] with z hz hzioo
    exact hz ⟨hy.1.trans hzioo.1.le, hzioo.2.trans_le (by linarith [min_le_right δ (P - y)])⟩
  obtain ⟨z, hz, hbz⟩ := exists_mem_Ioo_of_ae hae_sub (by linarith : y < y + r)
  have hbz' := hbz hz
  have hc : |u₀ z - u₀ y| < ε := hclose (by
    rw [Real.dist_eq, abs_of_pos (by linarith [hz.1])]
    linarith [hz.2, min_le_left δ (P - y)])
  linarith [abs_sub_abs_le_abs_sub (u₀ y) (u₀ z), abs_sub_comm (u₀ z) (u₀ y)]

/-- Almost-everywhere nonnegativity `0 ≤ᵃᵉ du₀ + LP` on `ℝ` from `(H4)`. -/
theorem IsPeriodicInitialDataH4.du_add_ae_nonneg {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h : IsPeriodicInitialDataH4 P LP u₀ du₀) :
    ∀ᵐ x ∂volume, 0 ≤ du₀ x + LP := by
  have hdu_loc := (h.weakDeriv.toHasWeakSpatialDeriv h.P_pos).2.1
  refine ae_nonneg_of_intervalIntegral_nonneg (hdu_loc.add (locallyIntegrable_const LP))
    fun a b hab ↦ ?_
  rw [intervalIntegral.integral_add (loc_intervalIntegrable hdu_loc a b)
    (intervalIntegrable_const), intervalIntegral.integral_const, smul_eq_mul,
    ← h.sub_eq_intervalIntegral a b]
  have hmono := h.ramp_monotone hab
  dsimp only at hmono
  linarith

/-- Total variation bound `periodicTV P u₀ ≤ ∫ x in Ico (-P) P, |du₀ x|` from `(H4)`. -/
theorem IsPeriodicInitialDataH4.periodicTV_le {P LP : ℝ} {u₀ du₀ : ℝ → ℝ}
    (h : IsPeriodicInitialDataH4 P LP u₀ du₀) :
    periodicTV P u₀ ≤ ∫ x in Ico (-P) P, |du₀ x| := by
  rw [periodicTV_def]
  set I_tot : ℝ := ∫ x in Ico (-P) P, |du₀ x|
  have hI_nn : 0 ≤ I_tot := setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _
  have hevar : eVariationOn u₀ (Icc (-P) P) ≤ ENNReal.ofReal I_tot := by
    refine iSup_le ?_
    rintro ⟨n, ⟨f, hf_mono, hf_mem⟩⟩
    have hterm : ∀ i ∈ Finset.range n,
        edist (u₀ (f (i + 1))) (u₀ (f i)) ≤
          ENNReal.ofReal (∫ x in Ico (f i) (f (i + 1)), |du₀ x|) := by
      intro i _
      have hle : f i ≤ f (i + 1) := hf_mono (Nat.le_succ i)
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h.sub_eq_intervalIntegral (f i) (f (i + 1)),
        intervalIntegral.integral_of_le hle, setIntegral_congr_set Ico_ae_eq_Ioc.symm]
      exact (norm_integral_le_integral_norm du₀).trans_eq (by simp [Real.norm_eq_abs])
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦
      setIntegral_nonneg measurableSet_Ico fun _ _ ↦ abs_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range n))
        (fun i : ℕ ↦ Ico (f i) (f (i + 1))) := by
      intro i _ j _ hij
      rw [Function.onFun, Set.disjoint_left]
      intro x hxi hxj
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact not_lt.2 ((hf_mono (by omega : i + 1 ≤ j)).trans hxj.1) hxi.2
      · exact not_lt.2 ((hf_mono (by omega : j + 1 ≤ i)).trans hxi.1) hxj.2
    have hbiU_sub : (⋃ i ∈ Finset.range n, Ico (f i) (f (i + 1))) ⊆ Ico (-P) P := by
      intro x hx
      rw [mem_iUnion₂] at hx
      rcases hx with ⟨i, _, hxi⟩
      exact ⟨(hf_mem i).1.trans hxi.1, hxi.2.trans_le (hf_mem (i + 1)).2⟩
    rw [← integral_biUnion_finset (Finset.range n) (fun _ _ ↦ measurableSet_Ico) hdisj
      (fun i _ ↦ IntegrableOn.mono_set h.du_l1.abs fun x hx ↦
        ⟨(hf_mem i).1.trans hx.1, hx.2.trans_le (hf_mem (i + 1)).2⟩)]
    exact setIntegral_mono_set h.du_l1.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)
      (Eventually.of_forall hbiU_sub)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hevar).trans_eq (ENNReal.toReal_ofReal hI_nn)

/-! ### Nonlocal Convolutions and Distributional PDE Formulations -/

/-- Full-line nonlocal velocity convolution `(K ⋆ w)(x) = ∫ z, K (x - z) * w z`
(`main.tex` line 100). -/
noncomputable def nonlocalConv (K w : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ z, K (x - z) * w z

theorem nonlocalConv_def (K w : ℝ → ℝ) (x : ℝ) :
    nonlocalConv K w x = ∫ z, K (x - z) * w z := by rfl

/-- Periodic Lebesgue convolution `(w ∗ z)(x) = ∫ y in (-P)..P, w (x - y) * z y`
(`\label{conv.prod.perio}`). -/
noncomputable def periodicConv (P : ℝ) (w z : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y in (-P)..P, w (x - y) * z y

theorem periodicConv_def (P : ℝ) (w z : ℝ → ℝ) (x : ℝ) :
    periodicConv P w z x = ∫ y in (-P)..P, w (x - y) * z y := by rfl

/-- Conservation of total dislocation density `\label{densitetotale}`: for any `2 * P`-periodic
function `vP` at time `t` with `v(x, t) = vP(x, t) + L^P * x` and
`L^P = (v₀ P - v₀ (-P)) / (2 * P)`,
`v P - v (-P) = v₀ P - v₀ (-P)` and `∫_{-P}^P (dvP + L^P) = v₀ P - v₀ (-P)`. -/
theorem total_dislocation_density_preserved {P : ℝ} (hP : 0 < P) {v₀ vP dvP : ℝ → ℝ}
    (hwd : HasPeriodicWeakDeriv P vP dvP) :
    ∫ x in (-P)..P, (dvP x + (v₀ P - v₀ (-P)) / (2 * P)) = v₀ P - v₀ (-P) := by
  have hzero : ∫ x in (-P)..P, dvP x = 0 := by
    have hibp := hwd.2.2.2.2 (fun _ ↦ 1) (fun _ ↦ rfl) contDiff_const
    simp only [deriv_const', mul_zero, intervalIntegral.integral_zero, mul_one] at hibp
    linarith
  have hdu_int : IntervalIntegrable dvP volume (-P) P := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
    dsimp only [IntegrableOn]
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc.symm]
    exact hwd.2.2.2.1
  rw [intervalIntegral.integral_add hdu_int intervalIntegrable_const, hzero, zero_add,
    intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hP.ne']
  ring

/-- Linear-ramp invariance of the nonlocal velocity `\label{equation involving u}` (`main.tex`
lines 203–206): under `(H2)` and `(H2)'`, if `vP` is measurable and bounded, then
`K ⋆ (vP + L * id) = K ⋆ vP`. -/
theorem nonlocalConv_add_linear_ramp {K vP : ℝ → ℝ} (hK : IsKernelH2 K)
    (hK' : IsKernelH2Prime K) (hvP_meas : AEStronglyMeasurable vP volume)
    {B : ℝ} (hvP_bdd : ∀ x, |vP x| ≤ B) (L x : ℝ) :
    nonlocalConv K (fun z ↦ vP z + L * z) x = nonlocalConv K vP x := by
  simp only [nonlocalConv_def]
  have hsub_K : Integrable (fun z ↦ K (x - z)) volume := hK.integrable.comp_sub_left x
  have hv_int : Integrable (fun z ↦ K (x - z) * vP z) volume := by
    refine (hsub_K.norm.mul_const (max B 0)).mono'
      (hsub_K.aestronglyMeasurable.mul hvP_meas) (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hvP_bdd z).trans (le_max_left B 0)) (abs_nonneg _)
  have hlin_eq : ∀ z, K (x - z) * (L * z) = (L * x) * K (x - z) - L * ((x - z) * K (x - z)) :=
    fun z ↦ by ring
  have hmom_int : Integrable (fun z ↦ (x - z) * K (x - z)) volume := hK'.comp_sub_left x
  have hlin_int : Integrable (fun z ↦ K (x - z) * (L * z)) volume := by
    simp_rw [hlin_eq]
    exact (hsub_K.const_mul (L * x)).sub (hmom_int.const_mul L)
  have hsplit : (fun z ↦ K (x - z) * (vP z + L * z)) =
      fun z ↦ K (x - z) * vP z + K (x - z) * (L * z) := by ext z; ring
  rw [hsplit, integral_add hv_int hlin_int]
  have hzero_lin : ∫ z, K (x - z) * (L * z) = 0 := by
    simp_rw [hlin_eq]
    rw [integral_sub (hsub_K.const_mul (L * x)) (hmom_int.const_mul L),
      integral_const_mul, integral_const_mul,
      integral_sub_left_eq_self K volume x, hK.integral_zero, mul_zero, zero_sub,
      integral_sub_left_eq_self (fun y ↦ y * K y) volume x]
    have hodd : ∫ y, y * K y = 0 := by
      have hneg := integral_neg_eq_self (fun y ↦ y * K y) volume
      have hneg2 : (fun y ↦ (-y) * K (-y)) = fun y ↦ -(y * K y) := by
        ext y; rw [hK.even y]; ring
      rw [hneg2, integral_neg] at hneg
      linarith
    rw [hodd, mul_zero, neg_zero]
  linarith

/-- Distributional solution of the full-space nonlocal transport PDE
`\label{non periodic equation}`:
`∂_t v = (K ⋆ v) * ∂_x v` in `𝓓'(ℝ × (0, T))` with initial condition `v(·, 0) = v₀`. -/
structure IsDistributionalTransportSolution (T : ℝ) (K v₀ : ℝ → ℝ)
    (v vx : ℝ × ℝ → ℝ) : Prop where
  init : ∀ x, v (x, 0) = v₀ x
  v_loc : LocallyIntegrableOn v (univ ×ˢ Ioo 0 T) volume
  vx_loc : LocallyIntegrableOn vx (univ ×ˢ Ioo 0 T) volume
  weakDeriv_x : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ univ ×ˢ Ioo 0 T →
    ∫ p in univ ×ˢ Ioo 0 T, v p * deriv (fun x ↦ φ (x, p.2)) p.1 =
      - ∫ p in univ ×ˢ Ioo 0 T, vx p * φ p
  pde : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ univ ×ˢ Ioo 0 T →
    - ∫ p in univ ×ˢ Ioo 0 T, v p * deriv (fun t ↦ φ (p.1, t)) p.2 =
      ∫ p in univ ×ˢ Ioo 0 T, nonlocalConv K (fun z ↦ v (z, p.2)) p.1 * vx p * φ p

/-- Distributional solution of the full-space nonlocal eikonal PDE `\label{non periodic equation0}`:
`∂_t v = (K ⋆ v) * |∂_x v|` in `𝓓'(ℝ × (0, T))` with initial condition `v(·, 0) = v₀`. -/
structure IsDistributionalEikonalSolution (T : ℝ) (K v₀ : ℝ → ℝ)
    (v vx : ℝ × ℝ → ℝ) : Prop where
  init : ∀ x, v (x, 0) = v₀ x
  v_loc : LocallyIntegrableOn v (univ ×ˢ Ioo 0 T) volume
  vx_loc : LocallyIntegrableOn vx (univ ×ˢ Ioo 0 T) volume
  weakDeriv_x : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ univ ×ˢ Ioo 0 T →
    ∫ p in univ ×ˢ Ioo 0 T, v p * deriv (fun x ↦ φ (x, p.2)) p.1 =
      - ∫ p in univ ×ˢ Ioo 0 T, vx p * φ p
  pde : ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
    tsupport φ ⊆ univ ×ˢ Ioo 0 T →
    - ∫ p in univ ×ˢ Ioo 0 T, v p * deriv (fun t ↦ φ (p.1, t)) p.2 =
      ∫ p in univ ×ˢ Ioo 0 T, nonlocalConv K (fun z ↦ v (z, p.2)) p.1 * |vx p| * φ p

/-- Any distributional transport solution with `vx ≥ 0` a.e. on `ℝ × (0, T)` is automatically a
distributional solution of the nonlocal eikonal equation `\label{non periodic equation0}`. -/
theorem IsDistributionalTransportSolution.toEikonal {T : ℝ} {K v₀ : ℝ → ℝ}
    {v vx : ℝ × ℝ → ℝ} (h : IsDistributionalTransportSolution T K v₀ v vx)
    (hvx_nn : ∀ᵐ p ∂(volume.restrict (univ ×ˢ Ioo 0 T)), 0 ≤ vx p) :
    IsDistributionalEikonalSolution T K v₀ v vx where
  init := h.init
  v_loc := h.v_loc
  vx_loc := h.vx_loc
  weakDeriv_x := h.weakDeriv_x
  pde φ hφ hsupp hsub := by
    rw [h.pde φ hφ hsupp hsub]
    refine integral_congr_ae ?_
    filter_upwards [hvx_nn] with p hp
    rw [abs_of_nonneg hp]


end Papers.arxiv_2501_18428
