module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Baptista, Panagiota Birmpa, Markos
   A. Katsoulakis, Luc Rey-Bellet, Benjamin J. Zhang, "Proximal optimal transport divergences",
   arXiv:2505.12097, https://arxiv.org/abs/2505.12097. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import Papers.arxiv_2505_12097.Defs
public import Papers.arxiv_2505_12097.Optimizers

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.OptimalTransport.CTransform.Basic
import TauCeti.MeasureTheory.OptimalTransport.Coupling

/-!
# Proximal Optimal Transport Divergences: First Variation and Directional Derivative

This file formalizes Section 4.1 (Theorem 4.1 and Remark 4.2) and Appendix E of
`arXiv:2505.12097`: the canonical `c`-transform extension `φ̂*` of an optimal dual potential from
`supp(P)` to all of `X`, absolute continuity of the negative part of a signed perturbation
preserving probability measures, the directional (right-hand) variational derivative of
`proxKLDiv` along possibly singular perturbations, and two-sided differentiability at `0` for
two-sided perturbations.

## Main declarations

- `potentialExtension`, `potentialExtension_def`, `potentialExtension_add_le`,
  `potentialExtension_maximality`, `potentialExtension_uniformContinuous`,
  `potentialExtension_bounded`, `potentialExtension_eq_on_support`: Canonical extension
  `φ̂*(x) = inf_{y ∈ supp(Q)} (c(x, y) - ψ*(y))` and its regularity, maximality, and agreement
  with `φ*` on `supp(P)` (eq. `\label{eq:phistarextension}`).
- `perturbedMeasure`, `perturbedMeasure_def`, `perturbedMeasure_zero`,
  `perturbedMeasure_add_smul`, `smul_le_of_mutuallySingular_perturbation`,
  `perturbation_le_of_le`, `mutuallySingular_perturbation_absolutelyContinuous`,
  `isProbabilityMeasure_perturbedMeasure`, `integral_perturbedMeasure`: Perturbed probability
  measures `P + α (ρ_+ - ρ_-)` and absolute continuity `ρ_- ≪ P` (eq.
  `\label{eq:perturb:abs_contin}`).
- `tendsto_proxKLDiv_perturbation_rightDeriv`: Right-hand directional derivative of
  `α ↦ proxKLDiv c ε (P + α (ρ_+ - ρ_-)) Q` at `α = 0` equals `∫ φ̂* dρ_+ - ∫ φ̂* dρ_-`
  (Theorem 4.1, `\label{thm:first variation}`).
- `hasDerivAt_proxKLDiv_perturbation`: Two-sided differentiability at `α = 0` when the
  perturbation remains a probability measure on `[-α₀, α₀]`, together with `ρ_+ ≪ P` and
  `ρ_- ≪ P` (Remark 4.2).

## Source correspondence

- `journal.tex` (`arXiv:2505.12097`):
  - Section 4.1, eq. `\label{eq:phistarextension}`: `potentialExtension`,
    `potentialExtension_uniformContinuous`, `potentialExtension_bounded`,
    `potentialExtension_add_le`, `potentialExtension_eq_on_support`,
    `potentialExtension_maximality`.
  - Appendix E, eq. `\label{eq:perturb:abs_contin}`:
    `mutuallySingular_perturbation_absolutelyContinuous`.
  - Section 4.1, Theorem 4.1 (`\label{thm:first variation}`) and Appendix E
    (`\label{sec:proofs:firstvariation}`): `tendsto_proxKLDiv_perturbation_rightDeriv`.
  - Section 4.1, Remark 4.2: `hasDerivAt_proxKLDiv_perturbation`.
-/

public section

open scoped ENNReal NNReal BoundedContinuousFunction
open MeasureTheory InformationTheory Filter Topology Set

namespace Papers.arxiv_2505_12097

section Helpers

private lemma proxKLDiv_ne_top_of_bdd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {c : X × Y → ℝ} {M : ℝ} (hM : ∀ z, 0 ≤ c z ∧ c z ≤ M) {ε : ℝ≥0}
    (P : Measure X) [IsProbabilityMeasure P] (Q : Measure Y) [IsProbabilityMeasure Q] :
    proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q ≠ ∞ := by
  have hle : proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q ≤ ENNReal.ofReal M := by
    rw [proxKLDiv_def, proxCostOTDiv_def]
    calc proxOTDiv (TauCeti.transportCost fun z ↦ ENNReal.ofReal (c z)) klDiv ε P Q
        ≤ TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) P Q +
            (ε : ℝ≥0∞) * klDiv Q Q :=
          proxOTDiv_le_of_isProbabilityMeasure Q
      _ = TauCeti.transportCost (fun z ↦ ENNReal.ofReal (c z)) P Q := by
          rw [klDiv_self, mul_zero, add_zero]
      _ ≤ ∫⁻ z, ENNReal.ofReal (c z) ∂(P.prod Q) :=
          TauCeti.transportCost_le_lintegral (TauCeti.isCoupling_prod P Q) _
      _ ≤ ∫⁻ _, ENNReal.ofReal M ∂(P.prod Q) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hM z).2
      _ = ENNReal.ofReal M := by simp
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

private lemma integrable_of_continuous_bound {α : Type*} [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ x, |f x| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

private lemma integrable_exp_neg_div_of_continuous_bound {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {Q : Measure Y} [IsFiniteMeasure Q]
    {ε : ℝ≥0} (hε : 0 < ε) {ψ : Y → ℝ} (hψ : Continuous ψ) {B : ℝ} (hB : ∀ y, |ψ y| ≤ B) :
    Integrable (fun y ↦ Real.exp (-(ψ y) / (ε : ℝ))) Q := by
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  refine Integrable.of_bound
    (Real.continuous_exp.comp ((continuous_neg.comp hψ).div_const (ε : ℝ))).aestronglyMeasurable
    (Real.exp (B / (ε : ℝ))) (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ((neg_le_abs _).trans (hB y)) hεr.le)

private lemma integral_exp_pos_of_integrable {Y : Type*} [MeasurableSpace Y]
    {Q : Measure Y} [IsProbabilityMeasure Q] {g : Y → ℝ}
    (hg : Integrable (fun y ↦ Real.exp (g y)) Q) :
    0 < ∫ y, Real.exp (g y) ∂Q := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hg]
  have hsupp : Function.support (fun y ↦ Real.exp (g y)) = Set.univ := by
    ext y; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

private lemma modulus_of_eq_iInf_sub' {α β : Type*} [PseudoMetricSpace α] [Nonempty β]
    {k : α → β → ℝ} {f : α → ℝ} {g : β → ℝ}
    (hf : ∀ a, f a = ⨅ b, (k a b - g b))
    (hbdd : ∀ a, BddBelow (Set.range fun b ↦ k a b - g b))
    {δ r : ℝ} (hk : ∀ a₁ a₂ b, dist a₁ a₂ < r → |k a₁ b - k a₂ b| ≤ δ)
    {a₁ a₂ : α} (ha : dist a₁ a₂ < r) : |f a₁ - f a₂| ≤ δ := by
  have hstep : ∀ u v, dist u v < r → f u - δ ≤ f v := fun u v huv ↦
    hf v ▸ le_ciInf fun b ↦ by
      have h1 : f u ≤ k u b - g b := hf u ▸ ciInf_le (hbdd u) b
      linarith [(abs_le.mp (hk u v b huv)).2]
  exact abs_le.mpr
    ⟨by linarith [hstep a₂ a₁ (by rwa [dist_comm])], by linarith [hstep a₁ a₂ ha]⟩

end Helpers

section PotentialExtension

/-- **Canonical `c`-transform extension (`eq:phistarextension`)** of an optimal dual potential from
`supp(P)` to all of `X` relative to `ψ` on `supp(Q)`:
`φ̂*(x) = inf_{y ∈ supp(Q)} (c(x, y) - ψ(y))`. -/
noncomputable def potentialExtension {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (Q : Measure Y) (ψ : Y → ℝ) (x : X) : ℝ :=
  ⨅ y : Q.support, (c (x, y.1) - ψ y.1)

theorem potentialExtension_def {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (c : X × Y → ℝ) (Q : Measure Y) (ψ : Y → ℝ) (x : X) :
    potentialExtension c Q ψ x = ⨅ y : Q.support, (c (x, y.1) - ψ y.1) := by
  rfl

/-- Admissibility of `potentialExtension c Q ψ` together with `ψ` on `X × supp(Q)`. -/
theorem potentialExtension_add_le {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {c : X × Y → ℝ} {Q : Measure Y} {ψ : Y → ℝ} {x : X}
    (hbdd : BddBelow (Set.range fun y : Q.support ↦ c (x, y.1) - ψ y.1))
    {y : Y} (hy : y ∈ Q.support) :
    potentialExtension c Q ψ x + ψ y ≤ c (x, y) := by
  have hle : potentialExtension c Q ψ x ≤ c (x, y) - ψ y :=
    ciInf_le hbdd ⟨y, hy⟩
  linarith

/-- **Maximality of `potentialExtension` (`eq:phistarextension`)**: any function `h : X → ℝ`
satisfying `h(x) + ψ(y) ≤ c(x, y)` on `X × supp(Q)` is dominated pointwise by
`potentialExtension c Q ψ`. -/
theorem potentialExtension_maximality {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {c : X × Y → ℝ} {Q : Measure Y} (hsupp : Q.support.Nonempty) {ψ : Y → ℝ} {h : X → ℝ}
    (hadm : ∀ x, ∀ y ∈ Q.support, h x + ψ y ≤ c (x, y)) (x : X) :
    h x ≤ potentialExtension c Q ψ x := by
  have : Nonempty Q.support := hsupp.to_subtype
  exact le_ciInf fun y ↦ by linarith [hadm x y.1 y.2]

/-- `potentialExtension c Q ψ` inherits uniform continuity from a uniformly continuous cost `c`. -/
theorem potentialExtension_uniformContinuous {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [MeasurableSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) (Q : Measure Y) {ψ : Y → ℝ}
    (hbdd : ∀ x, BddBelow (Set.range fun y : Q.support ↦ c (x, y.1) - ψ y.1)) :
    UniformContinuous (potentialExtension c Q ψ) :=
  TauCeti.uniformContinuous_iInf_sub
    (c := fun p : Q.support × X ↦ c (p.2, p.1.1)) (φ := fun y : Q.support ↦ ψ y.1)
    (fun δ hδ ↦ by
      obtain ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc δ hδ
      exact ⟨r, hr, fun y x x' hxx' ↦ hcr (by simpa [Prod.dist_eq] using hxx')⟩)
    hbdd

/-- Uniform bound on `potentialExtension c Q ψ` when `0 ≤ c ≤ M` and `|ψ| ≤ B` on `supp(Q)`. -/
theorem potentialExtension_bounded {X Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    {c : X × Y → ℝ} {M : ℝ} (hM : ∀ z, 0 ≤ c z ∧ c z ≤ M) {Q : Measure Y}
    (hsupp : Q.support.Nonempty) {ψ : Y → ℝ} {B : ℝ} (hB : ∀ y ∈ Q.support, |ψ y| ≤ B) (x : X) :
    |potentialExtension c Q ψ x| ≤ M + B := by
  have : Nonempty Q.support := hsupp.to_subtype
  obtain ⟨y₀, hy₀⟩ := hsupp
  have hM0 : 0 ≤ M := (hM (x, y₀)).1.trans (hM (x, y₀)).2
  have hbdd : BddBelow (Set.range fun y : Q.support ↦ c (x, y.1) - ψ y.1) :=
    ⟨-B, by rintro _ ⟨y, rfl⟩; linarith [(hM (x, y.1)).1, (abs_le.mp (hB y.1 y.2)).2]⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hlow : -B ≤ potentialExtension c Q ψ x :=
      le_ciInf fun y ↦ by linarith [(hM (x, y.1)).1, (abs_le.mp (hB y.1 y.2)).2]
    linarith
  · have hup : potentialExtension c Q ψ x ≤ c (x, y₀) - ψ y₀ :=
      ciInf_le hbdd ⟨y₀, hy₀⟩
    linarith [(hM (x, y₀)).2, (abs_le.mp (hB y₀ hy₀)).1]

/-- **Agreement of `potentialExtension` with an optimal potential on `supp(P)`**: for any bounded
continuous dual maximizer `(φ*, ψ*)`, the canonical extension `φ̂* = potentialExtension c Q ψ*`
satisfies `φ* ≤ φ̂*` everywhere, `φ* =ᵐ[P] φ̂*`, `φ̂*(x) = φ*(x)` for every `x ∈ supp(P)`, and
achieves the same dual objective value. -/
theorem potentialExtension_eq_on_support {X Y : Type*}
    [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [PseudoMetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) (hc_bdd : ∃ M, ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {φstar : X →ᵇ ℝ} {ψstar : Y →ᵇ ℝ}
    (hadm : DualAdmissibleReal c φstar ψstar)
    (hmax : dualObj ε P Q φstar ψstar =
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q).toReal) :
    (∀ x, φstar x ≤ potentialExtension c Q ψstar x) ∧
    (φstar =ᵐ[P] potentialExtension c Q ψstar) ∧
    (∀ x ∈ P.support, potentialExtension c Q ψstar x = φstar x) ∧
    dualObj ε P Q (potentialExtension c Q ψstar) ψstar = dualObj ε P Q φstar ψstar := by
  obtain ⟨M, hM⟩ := hc_bdd
  have hsupp : Q.support.Nonempty := Q.nonempty_support (IsProbabilityMeasure.ne_zero Q)
  have hψ_bdd : ∀ y ∈ Q.support, |ψstar y| ≤ ‖ψstar‖ := fun y _ ↦ by
    simpa [Real.norm_eq_abs] using ψstar.norm_coe_le_norm y
  have hbdd : ∀ x, BddBelow (Set.range fun y : Q.support ↦ c (x, y.1) - ψstar y.1) := fun x ↦
    ⟨-‖ψstar‖, by rintro _ ⟨y, rfl⟩; linarith [(hM (x, y.1)).1, (abs_le.mp (hψ_bdd y.1 y.2)).2]⟩
  let φhat : X → ℝ := potentialExtension c Q ψstar
  have hφhat_uc : UniformContinuous φhat := potentialExtension_uniformContinuous hc_uc Q hbdd
  have hφhat_bdd : ∀ x, |φhat x| ≤ M + ‖ψstar‖ :=
    potentialExtension_bounded hM hsupp hψ_bdd
  have hle : ∀ x, φstar x ≤ φhat x := fun x ↦
    potentialExtension_maximality hsupp
      (fun u y _ ↦ (dualAdmissibleReal_iff _ _ _).mp hadm u y) x
  have hφhat_int : Integrable φhat P :=
    integrable_of_continuous_bound hφhat_uc.continuous hφhat_bdd
  have hφstar_int : Integrable φstar P :=
    integrable_of_continuous_bound φstar.continuous
      (fun x ↦ by simpa [Real.norm_eq_abs] using φstar.norm_coe_le_norm x)
  have hψ_exp : Integrable (fun y ↦ Real.exp (-(ψstar y) / (ε : ℝ))) Q :=
    integrable_exp_neg_div_of_continuous_bound hε ψstar.continuous
      (fun y ↦ by simpa [Real.norm_eq_abs] using ψstar.norm_coe_le_norm y)
  have hfin : proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q ≠ ∞ :=
    proxKLDiv_ne_top_of_bdd hM P Q
  have hweak : dualObj ε P Q φhat ψstar ≤ dualObj ε P Q φstar ψstar := by
    rw [hmax]
    refine (ENNReal.ofReal_le_iff_le_toReal hfin).mp ?_
    exact dualObj_le_proxKLDiv_of_ae_admissible hε MeasurableSet.univ
      Measure.isClosed_support.measurableSet (by simp) Q.measure_compl_support
      hφhat_int hψ_exp fun x _ y hy ↦
        ENNReal.ofReal_le_ofReal (potentialExtension_add_le (hbdd x) hy)
  have hint_le : ∫ x, φhat x ∂P ≤ ∫ x, φstar x ∂P := by
    rw [dualObj_def, dualObj_def] at hweak
    linarith
  have hint_ge : ∫ x, φstar x ∂P ≤ ∫ x, φhat x ∂P :=
    integral_mono hφstar_int hφhat_int hle
  have hdiff_zero : ∫ x, (φhat x - φstar x) ∂P = 0 := by
    rw [integral_sub hφhat_int hφstar_int]
    linarith
  have hae_diff : (fun x ↦ φhat x - φstar x) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hle x))
      (hφhat_int.sub hφstar_int)).mp hdiff_zero
  have hae : φstar =ᵐ[P] φhat :=
    hae_diff.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx; linarith
  have hsupp_eq : ∀ x ∈ P.support, φhat x = φstar x := by
    have hsub : P.support ⊆ {x : X | φhat x = φstar x} :=
      Measure.support_subset_of_isClosed (isClosed_eq hφhat_uc.continuous φstar.continuous)
        (hae.mono fun _ hx ↦ hx.symm)
    exact fun x hx ↦ hsub hx
  have hobj_eq : dualObj ε P Q φhat ψstar = dualObj ε P Q φstar ψstar := by
    rw [dualObj_def, dualObj_def, integral_congr_ae hae.symm]
  exact ⟨hle, hae, hsupp_eq, hobj_eq⟩

end PotentialExtension

section PerturbationMeasure

/-- **Perturbed measure `P + α (ρ_+ - ρ_-)`**: given a base measure `P`, mutually singular
measures `ρ_pos`, `ρ_neg` representing a zero-mass signed perturbation `ρ = ρ_+ - ρ_-`, and
step size `α ≥ 0`, defines `(P + α • ρ_+) - α • ρ_-`. -/
noncomputable def perturbedMeasure {X : Type*} [MeasurableSpace X]
    (P ρ_pos ρ_neg : Measure X) (α : ℝ) : Measure X :=
  P + ENNReal.ofReal α • ρ_pos - ENNReal.ofReal α • ρ_neg

theorem perturbedMeasure_def {X : Type*} [MeasurableSpace X]
    (P ρ_pos ρ_neg : Measure X) (α : ℝ) :
    perturbedMeasure P ρ_pos ρ_neg α =
      P + ENNReal.ofReal α • ρ_pos - ENNReal.ofReal α • ρ_neg := by
  rfl

@[simp]
theorem perturbedMeasure_zero {X : Type*} [MeasurableSpace X]
    (P ρ_pos ρ_neg : Measure X) :
    perturbedMeasure P ρ_pos ρ_neg 0 = P := by
  simp [perturbedMeasure_def]

/-- Additive cancellation identity for `perturbedMeasure` when `α • ρ_- ≤ P + α • ρ_+`. -/
theorem perturbedMeasure_add_smul {X : Type*} [MeasurableSpace X]
    {P ρ_pos ρ_neg : Measure X} [IsFiniteMeasure ρ_neg] {α : ℝ}
    (hpert : ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos) :
    perturbedMeasure P ρ_pos ρ_neg α + ENNReal.ofReal α • ρ_neg =
      P + ENNReal.ofReal α • ρ_pos := by
  have : IsFiniteMeasure (ENNReal.ofReal α • ρ_neg) :=
    ⟨by simp [ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top ρ_neg _)]⟩
  exact Measure.sub_add_cancel_of_le hpert

/-- When `ρ_+ ⟂ₘ ρ_-` and `α₀ • ρ_- ≤ P + α₀ • ρ_+`, the mutual singularity eliminates `ρ_+`
and yields the stronger dominance `α₀ • ρ_- ≤ P`. -/
theorem smul_le_of_mutuallySingular_perturbation {X : Type*} [MeasurableSpace X]
    {P ρ_pos ρ_neg : Measure X} (hmut : ρ_pos ⟂ₘ ρ_neg) {α₀ : ℝ}
    (hpert : ENNReal.ofReal α₀ • ρ_neg ≤ P + ENNReal.ofReal α₀ • ρ_pos) :
    ENNReal.ofReal α₀ • ρ_neg ≤ P := by
  refine Measure.le_iff'.mpr fun A ↦ ?_
  set s : Set X := hmut.nullSet
  have hs : MeasurableSet s := hmut.measurableSet_nullSet
  have hpos_s : ρ_pos s = 0 := hmut.measure_nullSet
  have hneg_sc : ρ_neg sᶜ = 0 := hmut.measure_compl_nullSet
  have hneg_eq : ρ_neg A = ρ_neg (A ∩ s) := by
    have hsplit := measure_inter_add_sdiff A hs (μ := ρ_neg)
    have hdiff0 : ρ_neg (A \ s) = 0 := measure_mono_null (Set.sdiff_subset_compl A s) hneg_sc
    rw [hdiff0, add_zero] at hsplit
    exact hsplit.symm
  have hle_s := hpert (A ∩ s)
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hle_s ⊢
  have hpos_As : ρ_pos (A ∩ s) = 0 := measure_mono_null inter_subset_right hpos_s
  rw [hpos_As, mul_zero, add_zero] at hle_s
  rw [hneg_eq]
  exact hle_s.trans (measure_mono inter_subset_left)

/-- If `ρ_+ ⟂ₘ ρ_-` and `α₀ • ρ_- ≤ P + α₀ • ρ_+`, then the same inequality holds for every
`α ≤ α₀`. -/
theorem perturbation_le_of_le {X : Type*} [MeasurableSpace X]
    {P ρ_pos ρ_neg : Measure X} (hmut : ρ_pos ⟂ₘ ρ_neg) {α₀ α : ℝ} (hα : α ≤ α₀)
    (hpert : ENNReal.ofReal α₀ • ρ_neg ≤ P + ENNReal.ofReal α₀ • ρ_pos) :
    ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos := by
  have hleP : ENNReal.ofReal α₀ • ρ_neg ≤ P :=
    smul_le_of_mutuallySingular_perturbation hmut hpert
  refine Measure.le_iff'.mpr fun A ↦ ?_
  simp only [FunLike.coe_smul, FunLike.coe_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  calc ENNReal.ofReal α * ρ_neg A
      ≤ ENNReal.ofReal α₀ * ρ_neg A :=
        mul_le_mul_left (ENNReal.ofReal_le_ofReal hα) _
    _ ≤ P A := by simpa [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] using hleP A
    _ ≤ P A + ENNReal.ofReal α * ρ_pos A := le_self_add

/-- **Absolute continuity of the negative perturbation (`eq:perturb:abs_contin`)**: if
`ρ_+ ⟂ₘ ρ_-` and `α₀ • ρ_- ≤ P + α₀ • ρ_+` for some `α₀ > 0`, then `ρ_- ≪ P`. -/
theorem mutuallySingular_perturbation_absolutelyContinuous {X : Type*} [MeasurableSpace X]
    {P ρ_pos ρ_neg : Measure X} (hmut : ρ_pos ⟂ₘ ρ_neg) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hpert : ENNReal.ofReal α₀ • ρ_neg ≤ P + ENNReal.ofReal α₀ • ρ_pos) :
    ρ_neg ≪ P := by
  have hleP : ENNReal.ofReal α₀ • ρ_neg ≤ P :=
    smul_le_of_mutuallySingular_perturbation hmut hpert
  have hc0 : ENNReal.ofReal α₀ ≠ 0 := (ENNReal.ofReal_pos.mpr hα₀).ne'
  refine Measure.AbsolutelyContinuous.mk fun A _ hPA ↦ ?_
  have hmul : ENNReal.ofReal α₀ * ρ_neg A = 0 := by
    have h1 := hleP A
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at h1
    exact le_antisymm (h1.trans hPA.le) zero_le
  exact (mul_eq_zero.mp hmul).resolve_left hc0

/-- Under `α • ρ_- ≤ P + α • ρ_+`, the perturbed measure `perturbedMeasure P ρ_pos ρ_neg α`
is a probability measure whenever `P`, `ρ_pos`, `ρ_neg` are probability measures. -/
theorem isProbabilityMeasure_perturbedMeasure {X : Type*} [MeasurableSpace X]
    {P ρ_pos ρ_neg : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure ρ_pos]
    [IsProbabilityMeasure ρ_neg] {α : ℝ}
    (hpert : ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos) :
    IsProbabilityMeasure (perturbedMeasure P ρ_pos ρ_neg α) := by
  constructor
  have heq := congrArg (fun μ : Measure X ↦ μ Set.univ) (perturbedMeasure_add_smul hpert)
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one] at heq
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp heq

/-- **Linearity of integration with respect to `perturbedMeasure`**: for any `α ≥ 0` with
`α • ρ_- ≤ P + α • ρ_+` and any function `f` integrable under `P`, `ρ_pos`, and `ρ_neg`,
`∫ f d(P + α (ρ_+ - ρ_-)) = ∫ f dP + α (∫ f dρ_+ - ∫ f dρ_-)`. -/
theorem integral_perturbedMeasure {X : Type*} [MeasurableSpace X]
    {P ρ_pos ρ_neg : Measure X} [IsFiniteMeasure ρ_neg] {α : ℝ} (hα : 0 ≤ α)
    (hpert : ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos)
    {f : X → ℝ} (hfP : Integrable f P) (hfpos : Integrable f ρ_pos) (hfneg : Integrable f ρ_neg) :
    ∫ x, f x ∂(perturbedMeasure P ρ_pos ρ_neg α) =
      (∫ x, f x ∂P) + α * ((∫ x, f x ∂ρ_pos) - ∫ x, f x ∂ρ_neg) := by
  have hpos_smul : Integrable f (ENNReal.ofReal α • ρ_pos) :=
    hfpos.smul_measure ENNReal.ofReal_ne_top
  have hneg_smul : Integrable f (ENNReal.ofReal α • ρ_neg) :=
    hfneg.smul_measure ENNReal.ofReal_ne_top
  have hpert_int : Integrable f (perturbedMeasure P ρ_pos ρ_neg α) :=
    (hfP.add_measure hpos_smul).mono_measure Measure.sub_le
  have heq := congrArg (fun μ : Measure X ↦ ∫ x, f x ∂μ) (perturbedMeasure_add_smul hpert)
  rw [integral_add_measure hpert_int hneg_smul, integral_add_measure hfP hpos_smul,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hα,
    smul_eq_mul, smul_eq_mul] at heq
  linarith

end PerturbationMeasure

section FirstVariation

private lemma exists_normalized_maximizer {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) {M : ℝ} (hM : ∀ z, 0 ≤ c z ∧ c z ≤ M)
    (y₀ : Y) {ε : ℝ≥0} (hε : 0 < ε)
    (μ : Measure X) [IsProbabilityMeasure μ] (Q : Measure Y) [IsProbabilityMeasure Q] :
    ∃ (φ : X → ℝ) (ψ : Y → ℝ),
      (∀ x, |φ x| ≤ M) ∧ (∀ y, |ψ y| ≤ M) ∧
      UniformContinuous φ ∧ UniformContinuous ψ ∧ DualAdmissibleReal c φ ψ ∧
      (∀ x, φ x = ⨅ y, (c (x, y) - ψ y)) ∧ (∀ y, ψ y = ⨅ x, (c (x, y) - φ x)) ∧
      dualObj ε μ Q φ ψ =
        (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε μ Q).toReal := by
  have hμ_ne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 : μ univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set X)]
    exact one_ne_zero (measure_univ (μ := μ) ▸ h0)
  have : Nonempty Y := ⟨y₀⟩
  obtain ⟨φ₀, ψ₀, hφ₀_uc, hψ₀_uc, hadm₀, hψ₀_c, hφ₀_c, hobj₀, _⟩ :=
    exists_dual_maximizer_uniformContinuous hc_uc ⟨M, hM⟩ hε μ Q
  let a : ℝ := ψ₀ y₀
  let φ : X → ℝ := fun x ↦ φ₀ x + a
  let ψ : Y → ℝ := fun y ↦ ψ₀ y - a
  have hψ_y₀ : ψ y₀ = 0 := sub_self a
  have hadm : ∀ x y, φ x + ψ y ≤ c (x, y) := fun x y ↦ by
    simp only [φ, ψ]
    linarith [(dualAdmissibleReal_iff _ _ _).mp hadm₀ x y]
  have hbdd_φ : ∀ x, BddBelow (Set.range fun y ↦ c (x, y) - ψ y) := fun x ↦
    ⟨φ x, by rintro _ ⟨y, rfl⟩; linarith [hadm x y]⟩
  have hbdd_ψ : ∀ y, BddBelow (Set.range fun x ↦ c (x, y) - φ x) := fun y ↦
    ⟨ψ y, by rintro _ ⟨x, rfl⟩; linarith [hadm x y]⟩
  have hφ_c : ∀ x, φ x = ⨅ y, (c (x, y) - ψ y) := fun x ↦
    le_antisymm (le_ciInf fun y ↦ by linarith [hadm x y]) <| by
      have h1 : (⨅ y, (c (x, y) - ψ y)) - a ≤ φ₀ x := by
        rw [hφ₀_c x]
        exact le_ciInf fun y ↦ by
          have := ciInf_le (hbdd_φ x) y; simp only [ψ] at this; linarith
      simp only [φ]; linarith
  have hψ_c : ∀ y, ψ y = ⨅ x, (c (x, y) - φ x) := fun y ↦
    le_antisymm (le_ciInf fun x ↦ by linarith [hadm x y]) <| by
      have h1 : (⨅ x, (c (x, y) - φ x)) + a ≤ ψ₀ y := by
        rw [hψ₀_c y]
        exact le_ciInf fun x ↦ by
          have := ciInf_le (hbdd_ψ y) x; simp only [φ] at this; linarith
      simp only [ψ]; linarith
  have hφ_le_M : ∀ x, φ x ≤ M := fun x ↦ by
    have h1 : φ x ≤ c (x, y₀) - ψ y₀ := hφ_c x ▸ ciInf_le (hbdd_φ x) y₀
    rw [hψ_y₀, sub_zero] at h1
    exact h1.trans (hM (x, y₀)).2
  have hψ_le_M : ∀ y, ψ y ≤ M := fun y ↦ by
    have h1 : ψ y - M ≤ ψ y₀ := hψ_c y₀ ▸
      le_ciInf fun x ↦ by linarith [hadm x y, (hM (x, y)).2, (hM (x, y₀)).1]
    linarith [hψ_y₀]
  have hφ_abs : ∀ x, |φ x| ≤ M := fun x ↦ abs_le.mpr
    ⟨hφ_c x ▸ le_ciInf fun y ↦ by linarith [(hM (x, y)).1, hψ_le_M y], hφ_le_M x⟩
  have hψ_abs : ∀ y, |ψ y| ≤ M := fun y ↦ abs_le.mpr
    ⟨hψ_c y ▸ le_ciInf fun x ↦ by linarith [(hM (x, y)).1, hφ_le_M x], hψ_le_M y⟩
  have hφ₀_int : Integrable φ₀ μ :=
    integrable_of_continuous_bound φ₀.continuous
      (fun x ↦ by simpa [Real.norm_eq_abs] using φ₀.norm_coe_le_norm x)
  have hψ₀_exp : Integrable (fun y ↦ Real.exp (-(ψ₀ y) / (ε : ℝ))) Q :=
    integrable_exp_neg_div_of_continuous_bound hε ψ₀.continuous
      (fun y ↦ by simpa [Real.norm_eq_abs] using ψ₀.norm_coe_le_norm y)
  have hobj : dualObj ε μ Q φ ψ =
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε μ Q).toReal := by
    rw [← hobj₀]
    exact dualObj_add_const_sub_const hε hφ₀_int hψ₀_exp a
  exact ⟨φ, ψ, hφ_abs, hψ_abs, hφ₀_uc.add uniformContinuous_const,
    hψ₀_uc.sub uniformContinuous_const, (dualAdmissibleReal_iff _ _ _).mpr hadm, hφ_c, hψ_c, hobj⟩

private lemma exists_subseq_tendsto_rightDeriv {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) {M : ℝ} (hM : ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {ρ_pos ρ_neg : Measure X} [IsProbabilityMeasure ρ_pos] [IsProbabilityMeasure ρ_neg]
    (hmut : ρ_pos ⟂ₘ ρ_neg) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hpert : ∀ α ∈ Set.Icc (0 : ℝ) α₀, ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos)
    {φstar : X →ᵇ ℝ} {ψstar : Y →ᵇ ℝ}
    (hadm : DualAdmissibleReal c φstar ψstar)
    (hmax : dualObj ε P Q φstar ψstar =
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q).toReal)
    {αs : ℕ → ℝ} (hα_mem : ∀ n, αs n ∈ Set.Ioc (0 : ℝ) α₀)
    (hα_tend : Tendsto αs atTop (𝓝 0)) :
    let F : ℝ → ℝ := fun α ↦
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε (perturbedMeasure P ρ_pos ρ_neg α) Q).toReal
    let φhat : X → ℝ := potentialExtension c Q ψstar
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun k ↦ (F (αs (σ k)) - F 0) / αs (σ k)) atTop
        (𝓝 ((∫ x, φhat x ∂ρ_pos) - ∫ x, φhat x ∂ρ_neg)) := by
  intro F φhat
  have hεr : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  set cE : X × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c z)
  set L : ℝ := (∫ x, φhat x ∂ρ_pos) - ∫ x, φhat x ∂ρ_neg
  have hsuppQ : Q.support.Nonempty := Q.nonempty_support (IsProbabilityMeasure.ne_zero Q)
  rcases hsuppQ with ⟨y₀, hy₀⟩
  have hsuppQ : Q.support.Nonempty := ⟨y₀, hy₀⟩
  have : Nonempty Y := ⟨y₀⟩
  have hX_ne : Nonempty X := by
    by_contra h; rw [not_nonempty_iff] at h
    have h0 : P univ = 0 := by simp [eq_empty_of_isEmpty (univ : Set X)]
    exact one_ne_zero (measure_univ (μ := P) ▸ h0)
  have hψs_bdd : ∀ y ∈ Q.support, |ψstar y| ≤ ‖ψstar‖ := fun y _ ↦ by
    simpa [Real.norm_eq_abs] using ψstar.norm_coe_le_norm y
  have hbdd_star : ∀ x, BddBelow (Set.range fun y : Q.support ↦ c (x, y.1) - ψstar y.1) := fun x ↦
    ⟨-‖ψstar‖, by rintro _ ⟨y, rfl⟩; linarith [(hM (x, y.1)).1, (abs_le.mp (hψs_bdd y.1 y.2)).2]⟩
  have hφhat_uc : UniformContinuous φhat := potentialExtension_uniformContinuous hc_uc Q hbdd_star
  have hφhat_bdd : ∀ x, |φhat x| ≤ M + ‖ψstar‖ :=
    potentialExtension_bounded hM hsuppQ hψs_bdd
  obtain ⟨_, hφ_ae_P, _, hobj_hat⟩ :=
    potentialExtension_eq_on_support hc_uc ⟨M, hM⟩ hε hadm hmax
  have hψstar_exp : Integrable (fun y ↦ Real.exp (-(ψstar y) / (ε : ℝ))) Q :=
    integrable_exp_neg_div_of_continuous_bound hε ψstar.continuous
      (fun y ↦ by simpa [Real.norm_eq_abs] using ψstar.norm_coe_le_norm y)
  have hfin0 : proxKLDiv cE ε P Q ≠ ∞ := proxKLDiv_ne_top_of_bdd hM P Q
  have hF0 : F 0 = (proxKLDiv cE ε P Q).toReal := by simp [F, cE]
  have hPα_prob : ∀ n, IsProbabilityMeasure (perturbedMeasure P ρ_pos ρ_neg (αs n)) := fun n ↦
    isProbabilityMeasure_perturbedMeasure (hpert (αs n) ⟨(hα_mem n).1.le, (hα_mem n).2⟩)
  -- Lower bound: `F 0 + α_n * L ≤ F (α_n)` for all `n`.
  have hlow_mul : ∀ n, F 0 + αs n * L ≤ F (αs n) := fun n ↦ by
    have := hPα_prob n
    have hpert_n := hpert (αs n) ⟨(hα_mem n).1.le, (hα_mem n).2⟩
    have hfin_n : proxKLDiv cE ε (perturbedMeasure P ρ_pos ρ_neg (αs n)) Q ≠ ∞ :=
      proxKLDiv_ne_top_of_bdd hM _ Q
    have hweak : dualObj ε (perturbedMeasure P ρ_pos ρ_neg (αs n)) Q φhat ψstar ≤ F (αs n) :=
      (ENNReal.ofReal_le_iff_le_toReal hfin_n).mp <|
        dualObj_le_proxKLDiv_of_ae_admissible hε MeasurableSet.univ
          Measure.isClosed_support.measurableSet (by simp) Q.measure_compl_support
          (integrable_of_continuous_bound hφhat_uc.continuous hφhat_bdd) hψstar_exp
          fun x _ y hy ↦ ENNReal.ofReal_le_ofReal (potentialExtension_add_le (hbdd_star x) hy)
    have hint_n := integral_perturbedMeasure (hα_mem n).1.le hpert_n
      (integrable_of_continuous_bound hφhat_uc.continuous hφhat_bdd)
      (integrable_of_continuous_bound hφhat_uc.continuous hφhat_bdd)
      (integrable_of_continuous_bound hφhat_uc.continuous hφhat_bdd)
    have hobj_n : dualObj ε (perturbedMeasure P ρ_pos ρ_neg (αs n)) Q φhat ψstar =
        F 0 + αs n * L := by
      rw [dualObj_def, hint_n, hF0, ← hmax, ← hobj_hat, dualObj_def]
      ring
    linarith
  have hlow : ∀ n, L ≤ (F (αs n) - F 0) / αs n := fun n ↦
    (le_div_iff₀ (hα_mem n).1).mpr (by linarith [hlow_mul n])
  -- Choose normalized conjugate dual maximizers `(φn n, ψn n)` for `(P_{α_n}, Q)`.
  have hex_max : ∀ n, ∃ (φ : X → ℝ) (ψ : Y → ℝ),
      (∀ x, |φ x| ≤ M) ∧ (∀ y, |ψ y| ≤ M) ∧
      UniformContinuous φ ∧ UniformContinuous ψ ∧ DualAdmissibleReal c φ ψ ∧
      (∀ x, φ x = ⨅ y, (c (x, y) - ψ y)) ∧ (∀ y, ψ y = ⨅ x, (c (x, y) - φ x)) ∧
      dualObj ε (perturbedMeasure P ρ_pos ρ_neg (αs n)) Q φ ψ = F (αs n) := fun n ↦ by
    have := hPα_prob n
    exact exists_normalized_maximizer hc_uc hM y₀ hε (perturbedMeasure P ρ_pos ρ_neg (αs n)) Q
  choose φn ψn hφnM hψnM hφn_uc hψn_uc hadmn hφn_c hψn_c hobjn using hex_max
  -- Upper bound: `(F (α_n) - F 0) / α_n ≤ ∫ φ_n dρ_pos - ∫ φ_n dρ_neg`.
  have hup : ∀ n, (F (αs n) - F 0) / αs n ≤ (∫ x, φn n x ∂ρ_pos) - ∫ x, φn n x ∂ρ_neg := fun n ↦ by
    have hpert_n := hpert (αs n) ⟨(hα_mem n).1.le, (hα_mem n).2⟩
    have hweak0 : dualObj ε P Q (φn n) (ψn n) ≤ F 0 := by
      rw [hF0]
      exact (ENNReal.ofReal_le_iff_le_toReal hfin0).mp <|
        dualObj_le_of_dualAdmissibleReal (fun z ↦ (hM z).1) hε
          (hφn_uc n).continuous.measurable ⟨M, hφnM n⟩
          (hψn_uc n).continuous.measurable ⟨M, hψnM n⟩ (hadmn n)
    have hint_n := integral_perturbedMeasure (hα_mem n).1.le hpert_n
      (integrable_of_continuous_bound (hφn_uc n).continuous (hφnM n))
      (integrable_of_continuous_bound (hφn_uc n).continuous (hφnM n))
      (integrable_of_continuous_bound (hφn_uc n).continuous (hφnM n))
    have hsplit : F (αs n) = dualObj ε P Q (φn n) (ψn n) +
        αs n * ((∫ x, φn n x ∂ρ_pos) - ∫ x, φn n x ∂ρ_neg) := by
      rw [← hobjn n, dualObj_def, dualObj_def, hint_n]
      ring
    exact (div_le_iff₀ (hα_mem n).1).mpr (by linarith)
  -- Uniform equicontinuity of `φn` and `ψn` from `c`-conjugacy.
  have hequi_φ : ∀ δ > 0, ∃ r > 0, ∀ n x x', dist x x' < r → |φn n x - φn n x'| ≤ δ :=
    fun δ hδ ↦
      let ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc δ hδ
      ⟨r, hr, fun n x x' h ↦ modulus_of_eq_iInf_sub' (hφn_c n) (fun u ↦ ⟨φn n u, by
        rintro _ ⟨y, rfl⟩; linarith [(dualAdmissibleReal_iff _ _ _).mp (hadmn n) u y]⟩)
        (fun x₁ x₂ y h' ↦ by simpa [Real.dist_eq] using (hcr (by simpa [Prod.dist_eq] using h')).le)
        h⟩
  have hequi_ψ : ∀ δ > 0, ∃ r > 0, ∀ n y y', dist y y' < r → |ψn n y - ψn n y'| ≤ δ :=
    fun δ hδ ↦
      let ⟨r, hr, hcr⟩ := Metric.uniformContinuous_iff.mp hc_uc δ hδ
      ⟨r, hr, fun n y y' h ↦ modulus_of_eq_iInf_sub' (k := fun y x ↦ c (x, y)) (hψn_c n)
        (fun v ↦ ⟨ψn n v, by
          rintro _ ⟨x, rfl⟩; linarith [(dualAdmissibleReal_iff _ _ _).mp (hadmn n) x v]⟩)
        (fun y₁ y₂ x h' ↦ by simpa [Real.dist_eq] using (hcr (by simpa [Prod.dist_eq] using h')).le)
        h⟩
  -- Extract a common convergent subsequence `σ = σ₁ ∘ σ₂`.
  obtain ⟨σ₁, φ_lim, hσ₁, hφlimM, hφlim_uc, hφ_tend⟩ :=
    exists_subseq_tendsto_of_uniformEquicontinuous hφnM hequi_φ
  obtain ⟨σ₂, ψ_lim, hσ₂, hψlimM, hψlim_uc, hψ_tend⟩ :=
    exists_subseq_tendsto_of_uniformEquicontinuous (fun k ↦ hψnM (σ₁ k))
      (fun δ hδ ↦ let ⟨r, hr, h⟩ := hequi_ψ δ hδ; ⟨r, hr, fun k ↦ h (σ₁ k)⟩)
  let σ : ℕ → ℕ := σ₁ ∘ σ₂
  have hσ_mono : StrictMono σ := hσ₁.comp hσ₂
  have hφ_tend' : ∀ x, Tendsto (fun k ↦ φn (σ k) x) atTop (𝓝 (φ_lim x)) :=
    fun x ↦ (hφ_tend x).comp hσ₂.tendsto_atTop
  have hα_sub : Tendsto (fun k ↦ αs (σ k)) atTop (𝓝 0) := hα_tend.comp hσ_mono.tendsto_atTop
  have hadm_lim : DualAdmissibleReal c φ_lim ψ_lim :=
    (dualAdmissibleReal_iff _ _ _).mpr fun x y ↦ le_of_tendsto ((hφ_tend' x).add (hψ_tend y))
      (Eventually.of_forall fun k ↦ (dualAdmissibleReal_iff _ _ _).mp (hadmn (σ k)) x y)
  -- Dominated convergence for integrals under `P`, `ρ_pos`, `ρ_neg`, and `Q`.
  have hdom_φ : ∀ (μ : Measure X) [IsProbabilityMeasure μ],
      Tendsto (fun k ↦ ∫ x, φn (σ k) x ∂μ) atTop (𝓝 (∫ x, φ_lim x ∂μ)) := fun μ _ ↦
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun k ↦ (hφn_uc (σ k)).continuous.aestronglyMeasurable) (integrable_const M)
      (fun k ↦ Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hφnM (σ k) x)
      (Eventually.of_forall hφ_tend')
  have hint_P := hdom_φ P
  have hint_pos := hdom_φ ρ_pos
  have hint_neg := hdom_φ ρ_neg
  have hint_exp : Tendsto (fun k ↦ ∫ y, Real.exp (-(ψn (σ k) y) / (ε : ℝ)) ∂Q) atTop
      (𝓝 (∫ y, Real.exp (-(ψ_lim y) / (ε : ℝ)) ∂Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ Real.exp (M / (ε : ℝ)))
      (fun k ↦ (Real.continuous_exp.comp
        ((continuous_neg.comp (hψn_uc (σ k)).continuous).div_const (ε : ℝ))).aestronglyMeasurable)
      (integrable_const _) (fun k ↦ Eventually.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right ((neg_le_abs _).trans (hψnM (σ k) y)) hεr.le))
      (Eventually.of_forall fun y ↦
        (Real.continuous_exp.tendsto _).comp (((hψ_tend y).neg).div_const (ε : ℝ)))
  have hψlim_exp : Integrable (fun y ↦ Real.exp (-(ψ_lim y) / (ε : ℝ))) Q :=
    integrable_exp_neg_div_of_continuous_bound hε hψlim_uc.continuous hψlimM
  have hobj_tend : Tendsto (fun k ↦ dualObj ε P Q (φn (σ k)) (ψn (σ k))) atTop
      (𝓝 (dualObj ε P Q φ_lim ψ_lim)) := by
    simp only [dualObj_def]
    exact hint_P.sub (tendsto_const_nhds.mul
      ((Real.continuousAt_log (integral_exp_pos_of_integrable hψlim_exp).ne').tendsto.comp
        hint_exp))
  have hF_tend : Tendsto (fun k ↦ F (αs (σ k))) atTop (𝓝 (dualObj ε P Q φ_lim ψ_lim)) := by
    have hrewrite : ∀ k, F (αs (σ k)) = dualObj ε P Q (φn (σ k)) (ψn (σ k)) +
        αs (σ k) * ((∫ x, φn (σ k) x ∂ρ_pos) - ∫ x, φn (σ k) x ∂ρ_neg) := fun k ↦ by
      have hpert_k := hpert (αs (σ k)) ⟨(hα_mem (σ k)).1.le, (hα_mem (σ k)).2⟩
      have hint_k := integral_perturbedMeasure (hα_mem (σ k)).1.le hpert_k
        (integrable_of_continuous_bound (hφn_uc (σ k)).continuous (hφnM (σ k)))
        (integrable_of_continuous_bound (hφn_uc (σ k)).continuous (hφnM (σ k)))
        (integrable_of_continuous_bound (hφn_uc (σ k)).continuous (hφnM (σ k)))
      rw [← hobjn (σ k), dualObj_def, dualObj_def, hint_k]
      ring
    simp_rw [hrewrite]
    simpa only [zero_mul, add_zero] using hobj_tend.add (hα_sub.mul (hint_pos.sub hint_neg))
  -- Identify `(φ_lim, ψ_lim)` as a dual maximizer for `(P, Q)`.
  have hlim_max : dualObj ε P Q φ_lim ψ_lim = (proxKLDiv cE ε P Q).toReal := by
    refine le_antisymm ?_ ?_
    · exact (ENNReal.ofReal_le_iff_le_toReal hfin0).mp <|
        dualObj_le_of_dualAdmissibleReal (fun z ↦ (hM z).1) hε
          hφlim_uc.continuous.measurable ⟨M, hφlimM⟩
          hψlim_uc.continuous.measurable ⟨M, hψlimM⟩ hadm_lim
    · rw [← hF0]
      exact le_of_tendsto_of_tendsto
        (by simpa only [zero_mul, add_zero] using
          tendsto_const_nhds.add (hα_sub.mul (tendsto_const_nhds (x := L))))
        hF_tend (Eventually.of_forall fun k ↦ hlow_mul (σ k))
  -- Compare `(φ_lim, ψ_lim)` with `(φstar, ψstar)` via almost-sure uniqueness of dual maximizers.
  obtain ⟨a, hφlim_ae, hψlim_ae⟩ := proxKLDiv_dual_maximizer_unique
    (ENNReal.continuous_ofReal.comp hc_uc.continuous).lowerSemicontinuous hε hfin0
    MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ MeasurableSet.univ
    (by simp) (by simp) (by simp) (by simp)
    (integrable_of_continuous_bound hφlim_uc.continuous hφlimM)
    (integrable_of_continuous_bound φstar.continuous
      (fun x ↦ by simpa [Real.norm_eq_abs] using φstar.norm_coe_le_norm x))
    hψlim_exp hψstar_exp
    (fun x _ y _ ↦ ENNReal.ofReal_le_ofReal ((dualAdmissibleReal_iff _ _ _).mp hadm_lim x y))
    (fun x _ y _ ↦ ENNReal.ofReal_le_ofReal ((dualAdmissibleReal_iff _ _ _).mp hadm x y))
    hlim_max hmax
  have hψlim_supp : ∀ y ∈ Q.support, ψ_lim y = ψstar y + a := by
    have hsub : Q.support ⊆ {y : Y | ψ_lim y = ψstar y + a} :=
      Measure.support_subset_of_isClosed
        (isClosed_eq hψlim_uc.continuous (ψstar.continuous.add continuous_const)) hψlim_ae
    exact fun y hy ↦ hsub hy
  have hφlim_le_hat : ∀ x : X, φ_lim x + a ≤ φhat x := fun x ↦
    potentialExtension_maximality (c := c) (ψ := ψstar) (h := fun u ↦ φ_lim u + a) hsuppQ
      (fun u y hy ↦ by
        have hadm_uy := (dualAdmissibleReal_iff _ _ _).mp hadm_lim u y
        rw [hψlim_supp y hy] at hadm_uy
        linarith) x
  have hρneg_ac : ρ_neg ≪ P :=
    mutuallySingular_perturbation_absolutelyContinuous hmut hα₀ (hpert α₀ ⟨hα₀.le, le_rfl⟩)
  have hφlim_ae_neg : (fun x ↦ φ_lim x + a) =ᵐ[ρ_neg] φhat := by
    have hP_ae : (fun x ↦ φ_lim x + a) =ᵐ[P] φhat := by
      filter_upwards [hφlim_ae, hφ_ae_P] with x h1 h2
      linarith
    exact hρneg_ac hP_ae
  have hφlim_int_pos : Integrable φ_lim ρ_pos :=
    integrable_of_continuous_bound hφlim_uc.continuous hφlimM
  have hφlim_int_neg : Integrable φ_lim ρ_neg :=
    integrable_of_continuous_bound hφlim_uc.continuous hφlimM
  have hφhat_int_pos : Integrable φhat ρ_pos :=
    integrable_of_continuous_bound hφhat_uc.continuous hφhat_bdd
  have hL'_le_L : (∫ x, φ_lim x ∂ρ_pos) - (∫ x, φ_lim x ∂ρ_neg) ≤ L := by
    have hpos_le : ∫ x, (φ_lim x + a) ∂ρ_pos ≤ ∫ x, φhat x ∂ρ_pos :=
      integral_mono (hφlim_int_pos.add (integrable_const a)) hφhat_int_pos hφlim_le_hat
    have hneg_eq : ∫ x, (φ_lim x + a) ∂ρ_neg = ∫ x, φhat x ∂ρ_neg :=
      integral_congr_ae hφlim_ae_neg
    rw [integral_add hφlim_int_pos (integrable_const a), integral_const, probReal_univ,
      one_smul] at hpos_le
    rw [integral_add hφlim_int_neg (integrable_const a), integral_const, probReal_univ,
      one_smul] at hneg_eq
    linarith
  have hup_tend : Tendsto (fun k ↦ (∫ x, φn (σ k) x ∂ρ_pos) - ∫ x, φn (σ k) x ∂ρ_neg) atTop
      (𝓝 ((∫ x, φ_lim x ∂ρ_pos) - ∫ x, φ_lim x ∂ρ_neg)) :=
    hint_pos.sub hint_neg
  have hL_le_L' : L ≤ (∫ x, φ_lim x ∂ρ_pos) - ∫ x, φ_lim x ∂ρ_neg :=
    ge_of_tendsto hup_tend (Eventually.of_forall fun k ↦ (hlow (σ k)).trans (hup (σ k)))
  have hL'_eq : (∫ x, φ_lim x ∂ρ_pos) - ∫ x, φ_lim x ∂ρ_neg = L :=
    le_antisymm hL'_le_L hL_le_L'
  rw [hL'_eq] at hup_tend
  exact ⟨σ, hσ_mono,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_tend
      (fun k ↦ hlow (σ k)) (fun k ↦ hup (σ k))⟩

/-- **Theorem 4.1 (`thm:first variation`, Variational derivative of the proximal OT divergence)**:
On Polish metric Borel spaces `X, Y` with a bounded uniformly continuous nonnegative cost `c` and
`ε > 0`, let `ρ = ρ_+ - ρ_-` be a zero-mass signed perturbation (`ρ_+ ⟂ₘ ρ_-` probability
measures) such that `P + α (ρ_+ - ρ_-)` is a probability measure for `α ∈ [0, α₀]` (`α₀ > 0`).
For any bounded continuous dual maximizer `(φ*, ψ*)` for `(c, ε, P, Q)`, the right-hand
directional derivative of `α ↦ proxKLDiv c ε (P + α (ρ_+ - ρ_-)) Q` at `0` exists and equals
`∫ φ̂* dρ_+ - ∫ φ̂* dρ_-`, where `φ̂* = potentialExtension c Q ψ*`. -/
theorem tendsto_proxKLDiv_perturbation_rightDeriv {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) (hc_bdd : ∃ M, ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {ρ_pos ρ_neg : Measure X} [IsProbabilityMeasure ρ_pos] [IsProbabilityMeasure ρ_neg]
    (hmut : ρ_pos ⟂ₘ ρ_neg) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hpert : ∀ α ∈ Set.Icc (0 : ℝ) α₀, ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos)
    {φstar : X →ᵇ ℝ} {ψstar : Y →ᵇ ℝ}
    (hadm : DualAdmissibleReal c φstar ψstar)
    (hmax : dualObj ε P Q φstar ψstar =
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q).toReal) :
    let F : ℝ → ℝ := fun α ↦
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε (perturbedMeasure P ρ_pos ρ_neg α) Q).toReal
    let φhat : X → ℝ := potentialExtension c Q ψstar
    Tendsto (fun α : ℝ ↦ (F α - F 0) / α) (𝓝[>] 0)
      (𝓝 ((∫ x, φhat x ∂ρ_pos) - ∫ x, φhat x ∂ρ_neg)) := by
  intro F φhat
  obtain ⟨M, hM⟩ := hc_bdd
  set L : ℝ := (∫ x, φhat x ∂ρ_pos) - ∫ x, φhat x ∂ρ_neg
  by_contra hnot
  rw [Metric.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨δ, hδ, hfreq⟩ := hnot
  have hex : ∀ n : ℕ, ∃ α : ℝ,
      α ∈ Set.Ioc (0 : ℝ) (min α₀ (1 / ((n : ℝ) + 1))) ∧ δ ≤ dist ((F α - F 0) / α) L := by
    intro n
    have hmem : Set.Ioc (0 : ℝ) (min α₀ (1 / ((n : ℝ) + 1))) ∈ 𝓝[>] (0 : ℝ) :=
      Ioc_mem_nhdsGT (lt_min hα₀ (by positivity))
    obtain ⟨α, hα1, hα2⟩ := (hfreq.and_eventually hmem).exists
    exact ⟨α, hα2, hα1⟩
  choose αs hαs_mem hαs_dist using hex
  have hαs_Ioc : ∀ n, αs n ∈ Set.Ioc (0 : ℝ) α₀ := fun n ↦
    ⟨(hαs_mem n).1, (hαs_mem n).2.trans (min_le_left _ _)⟩
  have hαs_tend : Tendsto αs atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      (fun n ↦ (hαs_mem n).1.le)
      (fun n ↦ (hαs_mem n).2.trans (min_le_right _ _))
  obtain ⟨σ, _, hσ_tend⟩ :=
    exists_subseq_tendsto_rightDeriv hc_uc hM hε hmut hα₀ hpert hadm hmax hαs_Ioc hαs_tend
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hσ_tend δ hδ).exists
  exact not_lt_of_ge (hαs_dist (σ k)) hk

/-- **Remark 4.2 (Two-sided differentiability at `0`)**: If the signed perturbation
`P + α (ρ_+ - ρ_-)` stays a probability measure on both sides of `0` (i.e., for `α ∈ [-α₀, α₀]`),
then both `ρ_+ ≪ P` and `ρ_- ≪ P`, and the map `α ↦ proxKLDiv c ε (P + α (ρ_+ - ρ_-)) Q` is
differentiable at `0` with derivative `∫ φ̂* dρ_+ - ∫ φ̂* dρ_- = ∫ φ* dρ_+ - ∫ φ* dρ_-`. -/
theorem hasDerivAt_proxKLDiv_perturbation {X Y : Type*}
    [MetricSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {c : X × Y → ℝ} (hc_uc : UniformContinuous c) (hc_bdd : ∃ M, ∀ z, 0 ≤ c z ∧ c z ≤ M)
    {ε : ℝ≥0} (hε : 0 < ε)
    {P : Measure X} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
    {ρ_pos ρ_neg : Measure X} [IsProbabilityMeasure ρ_pos] [IsProbabilityMeasure ρ_neg]
    (hmut : ρ_pos ⟂ₘ ρ_neg) {α₀ : ℝ} (hα₀ : 0 < α₀)
    (hpert_pos : ENNReal.ofReal α₀ • ρ_neg ≤ P + ENNReal.ofReal α₀ • ρ_pos)
    (hpert_neg : ENNReal.ofReal α₀ • ρ_pos ≤ P + ENNReal.ofReal α₀ • ρ_neg)
    {φstar : X →ᵇ ℝ} {ψstar : Y →ᵇ ℝ}
    (hadm : DualAdmissibleReal c φstar ψstar)
    (hmax : dualObj ε P Q φstar ψstar =
      (proxKLDiv (fun z ↦ ENNReal.ofReal (c z)) ε P Q).toReal) :
    let cE : X × Y → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (c z)
    let G : ℝ → ℝ := fun α ↦
      if 0 ≤ α then (proxKLDiv cE ε (perturbedMeasure P ρ_pos ρ_neg α) Q).toReal
      else (proxKLDiv cE ε (perturbedMeasure P ρ_neg ρ_pos (-α)) Q).toReal
    let φhat : X → ℝ := potentialExtension c Q ψstar
    ρ_pos ≪ P ∧ ρ_neg ≪ P ∧
    HasDerivAt G ((∫ x, φhat x ∂ρ_pos) - ∫ x, φhat x ∂ρ_neg) 0 ∧
    (∫ x, φhat x ∂ρ_pos) - (∫ x, φhat x ∂ρ_neg) =
      (∫ x, φstar x ∂ρ_pos) - ∫ x, φstar x ∂ρ_neg := by
  intro cE G φhat
  have hρneg_ac : ρ_neg ≪ P :=
    mutuallySingular_perturbation_absolutelyContinuous hmut hα₀ hpert_pos
  have hρpos_ac : ρ_pos ≪ P :=
    mutuallySingular_perturbation_absolutelyContinuous hmut.symm hα₀ hpert_neg
  have hpert_pos_Icc : ∀ α ∈ Set.Icc (0 : ℝ) α₀,
      ENNReal.ofReal α • ρ_neg ≤ P + ENNReal.ofReal α • ρ_pos :=
    fun α hα ↦ perturbation_le_of_le hmut hα.2 hpert_pos
  have hpert_neg_Icc : ∀ α ∈ Set.Icc (0 : ℝ) α₀,
      ENNReal.ofReal α • ρ_pos ≤ P + ENNReal.ofReal α • ρ_neg :=
    fun α hα ↦ perturbation_le_of_le hmut.symm hα.2 hpert_neg
  have hright_raw := tendsto_proxKLDiv_perturbation_rightDeriv hc_uc hc_bdd hε hmut hα₀
    hpert_pos_Icc hadm hmax
  have hleft_raw := tendsto_proxKLDiv_perturbation_rightDeriv hc_uc hc_bdd hε hmut.symm hα₀
    hpert_neg_Icc hadm hmax
  set L : ℝ := (∫ x, φhat x ∂ρ_pos) - ∫ x, φhat x ∂ρ_neg
  have hG0 : G 0 = (proxKLDiv cE ε P Q).toReal := by simp [G]
  have hright : Tendsto (slope G 0) (𝓝[>] 0) (𝓝 L) := by
    refine hright_raw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [slope_def_field, sub_zero, hG0]
    simp only [G, cE, hα.le, ↓reduceIte, perturbedMeasure_zero]
  have hneg_tend : Tendsto (fun α : ℝ ↦ -α) (𝓝[<] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with α (hα : α < 0); exact neg_pos.mpr hα)
  have hleft : Tendsto (slope G 0) (𝓝[<] 0) (𝓝 L) := by
    have hcomp : Tendsto (fun α : ℝ ↦
        -((proxKLDiv cE ε (perturbedMeasure P ρ_neg ρ_pos (-α)) Q).toReal -
          (proxKLDiv cE ε (perturbedMeasure P ρ_neg ρ_pos 0) Q).toReal) / (-α))
        (𝓝[<] 0) (𝓝 L) := by
      have h1 := (hleft_raw.comp hneg_tend).neg
      have hnegL : -((∫ x, φhat x ∂ρ_neg) - ∫ x, φhat x ∂ρ_pos) = L := by simp only [L]; ring
      rw [hnegL] at h1
      simpa only [Function.comp_def, neg_div] using h1
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : α < 0)
    rw [slope_def_field, sub_zero, hG0]
    simp only [G, not_le.mpr hα, ↓reduceIte, perturbedMeasure_zero]
    rw [neg_div_neg_eq]
  have hderiv : HasDerivAt G L 0 :=
    hasDerivAt_iff_tendsto_slope_left_right.mpr ⟨hleft, hright⟩
  obtain ⟨_, hφ_ae_P, _, _⟩ := potentialExtension_eq_on_support hc_uc hc_bdd hε hadm hmax
  have hL_eq : L = (∫ x, φstar x ∂ρ_pos) - ∫ x, φstar x ∂ρ_neg := by
    simp only [L]
    rw [integral_congr_ae (hρpos_ac hφ_ae_P.symm), integral_congr_ae (hρneg_ac hφ_ae_P.symm)]
  exact ⟨hρpos_ac, hρneg_ac, hderiv, hL_eq⟩

end FirstVariation

end Papers.arxiv_2505_12097
