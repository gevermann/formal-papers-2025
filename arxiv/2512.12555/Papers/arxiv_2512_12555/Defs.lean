module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Friedemann Krannich, "A Benamou-Brenier
   formulation for the multi-marginal optimal transport problem with infimal convolution cost",
   arXiv:2512.12555, https://arxiv.org/abs/2512.12555. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Definitions for Multi-Marginal Benamou–Brenier with Infimal Convolution Cost

This module introduces the core functionals and objects of Friedemann Krannich,
*A Benamou-Brenier formulation for the multi-marginal optimal transport problem with infimal
convolution cost* (`arXiv:2512.12555`):

* `infConvCostReal` and `infConvCost`: the infimal convolution cost
  `c(x₁, ..., x_N) = inf_{z ∈ E} ∑_{i=1}^N ‖x_i - z‖^p`.
* `mmotInfConvCost`: the static multi-marginal optimal transport problem `C(μ₁, ..., μ_N)`
  over multi-marginal couplings `TauCeti.Measure.IsMultiCoupling`.
* `wassersteinBarycenterCost` and `wassersteinBarycenterCostFiniteMoment`: the unweighted
  `p`-Wasserstein barycenter problem `WB(μ₁, ..., μ_N)`.
* `benamouBrenierCost`: the classical two-marginal Benamou–Brenier dynamic action functional
  `BB(μ₁, μ₂)` defined via `TauCeti.IsContinuityEquation`.
* `dynamicalMMOTCost`: the proposed dynamical multi-marginal formulation `DC(μ₁, ..., μ_N)`
  with coupled initial marginal `ρ¹₀ = ... = ρ^N₀` and prescribed terminal marginals `ρ^i₁ = μ_i`.
* `passShenfeldCost`: the Pass–Shenfeld dynamical multi-marginal formulation `PS(μ₁, ..., μ_N)`
  with fixed initial coupling `γ₀ = ω` and terminal marginals `π^i_# γ₁ = μ_i`.
* `realCTransform` and `displacementInterp`: the `c_p`-transform `ψ^{c_p}` and McCann's
  displacement interpolation `T^i_t(y) = (1 - t) • y + t • T^i(y)`.
* `IsTranslationInvariantCost`: translation invariance of costs with respect to a reference
  coupling `ω` (Pass–Shenfeld, Definition 1.1).

## Source correspondence

* Equation (1): `benamouBrenierCost`
* Equation (2): `mmotInfConvCost`
* Equation (3): `passShenfeldCost`
* Equation (4): `infConvCostReal`, `infConvCost`
* Equation (5): `wassersteinBarycenterCost`, `wassersteinBarycenterCostFiniteMoment`
* Equation (6): `dynamicalMMOTCost`
* Section 2: `realCTransform`, `displacementInterp`
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2512_12555

section CostDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- The real-valued infimal convolution cost
`c(x₁, ..., x_N) = inf_{z ∈ E} ∑_{i=1}^N ‖x_i - z‖^p` (Equation `(4)`). -/
noncomputable def infConvCostReal {N : ℕ} (p : ℝ) (x : Fin N → E) : ℝ :=
  ⨅ z : E, ∑ i : Fin N, ‖x i - z‖ ^ p

theorem infConvCostReal_def {N : ℕ} (p : ℝ) (x : Fin N → E) :
    infConvCostReal p x = ⨅ z : E, ∑ i : Fin N, ‖x i - z‖ ^ p := by
  rw [infConvCostReal]

/-- The extended nonnegative real-valued infimal convolution cost
`c(x₁, ..., x_N) = inf_{z ∈ E} ∑_{i=1}^N ‖x_i - z‖ₑ^p` (Equation `(4)`). -/
noncomputable def infConvCost {N : ℕ} (p : ℝ) (x : Fin N → E) : ℝ≥0∞ :=
  ⨅ z : E, ∑ i : Fin N, ‖x i - z‖ₑ ^ p

theorem infConvCost_def {N : ℕ} (p : ℝ) (x : Fin N → E) :
    infConvCost p x = ⨅ z : E, ∑ i : Fin N, ‖x i - z‖ₑ ^ p := by
  rw [infConvCost]

lemma infConvCost_le_sum {N : ℕ} (p : ℝ) (x : Fin N → E) (z : E) :
    infConvCost p x ≤ ∑ i : Fin N, ‖x i - z‖ₑ ^ p := by
  rw [infConvCost_def]
  exact iInf_le _ z

lemma le_infConvCost {N : ℕ} {p : ℝ} {x : Fin N → E} {a : ℝ≥0∞}
    (h : ∀ z : E, a ≤ ∑ i : Fin N, ‖x i - z‖ₑ ^ p) :
    a ≤ infConvCost p x := by
  rw [infConvCost_def]
  exact le_iInf h

lemma infConvCostReal_nonneg {N : ℕ} (p : ℝ) (x : Fin N → E) :
    0 ≤ infConvCostReal p x := by
  rw [infConvCostReal_def]
  exact Real.iInf_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p

lemma infConvCostReal_bddBelow {N : ℕ} (p : ℝ) (x : Fin N → E) :
    BddBelow (range fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p) :=
  ⟨0, forall_mem_range.2 fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p⟩

lemma infConvCost_eq_ofReal_infConvCostReal {N : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin N → E) :
    infConvCost p x = ENNReal.ofReal (infConvCostReal p x) := by
  have hnonneg : ∀ z : E, 0 ≤ ∑ i : Fin N, ‖x i - z‖ ^ p :=
    fun _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p
  have hterm (z : E) :
      ENNReal.ofReal (∑ i : Fin N, ‖x i - z‖ ^ p) = ∑ i : Fin N, ‖x i - z‖ₑ ^ p := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) p)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  apply le_antisymm
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hlt : infConvCostReal p x < infConvCostReal p x + (ε : ℝ) :=
      lt_add_of_pos_right _ (NNReal.coe_pos.2 hε)
    rw [infConvCostReal_def] at hlt
    obtain ⟨z, hz⟩ := exists_lt_of_ciInf_lt hlt
    calc infConvCost p x
        ≤ ∑ i : Fin N, ‖x i - z‖ₑ ^ p := infConvCost_le_sum p x z
      _ = ENNReal.ofReal (∑ i : Fin N, ‖x i - z‖ ^ p) := (hterm z).symm
      _ ≤ ENNReal.ofReal (infConvCostReal p x + (ε : ℝ)) := ENNReal.ofReal_le_ofReal hz.le
      _ ≤ ENNReal.ofReal (infConvCostReal p x) + (ε : ℝ≥0∞) := by
        rw [ENNReal.ofReal_add (infConvCostReal_nonneg p x) (NNReal.coe_nonneg ε),
          ENNReal.ofReal_coe_nnreal]
  · refine le_infConvCost fun z ↦ ?_
    rw [← hterm z]
    exact ENNReal.ofReal_le_ofReal (ciInf_le (infConvCostReal_bddBelow p x) z)

lemma infConvCost_sub_const {N : ℕ} (p : ℝ) (x : Fin N → E) (w : E) :
    infConvCost p (fun i ↦ x i - w) = infConvCost p x := by
  simp only [infConvCost_def]
  refine le_antisymm (le_iInf fun z ↦ ?_) (le_iInf fun z ↦ ?_)
  · refine (iInf_le _ (z - w)).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sub_sub_sub_cancel_right]
  · refine (iInf_le _ (z + w)).trans_eq ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : x i - (z + w) = x i - w - z := by abel
    rw [heq]

lemma infConvCostReal_sub_const {N : ℕ} (p : ℝ) (x : Fin N → E) (w : E) :
    infConvCostReal p (fun i ↦ x i - w) = infConvCostReal p x := by
  simp only [infConvCostReal_def]
  have hfn : (fun z : E ↦ ∑ i : Fin N, ‖x i - w - z‖ ^ p) =
      (fun z : E ↦ ∑ i : Fin N, ‖x i - (z + w)‖ ^ p) := by
    ext z
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have heq : x i - w - z = x i - (z + w) := by abel
    rw [heq]
  rw [hfn]
  exact (Equiv.addRight w).iInf_comp (g := fun z : E ↦ ∑ i : Fin N, ‖x i - z‖ ^ p)

/-- The `c_p`-transform `ψ^{c_p}(x) = inf_{y ∈ E} (‖x - y‖^p - ψ(y))` (Section 2). -/
noncomputable def realCTransform (p : ℝ) (ψ : E → ℝ) (x : E) : ℝ :=
  ⨅ y : E, (‖x - y‖ ^ p - ψ y)

theorem realCTransform_def (p : ℝ) (ψ : E → ℝ) (x : E) :
    realCTransform p ψ x = ⨅ y : E, (‖x - y‖ ^ p - ψ y) := by
  rw [realCTransform]

lemma realCTransform_le {p : ℝ} {ψ : E → ℝ} {x : E}
    (hbdd : BddBelow (range fun y : E ↦ ‖x - y‖ ^ p - ψ y)) (y : E) :
    realCTransform p ψ x ≤ ‖x - y‖ ^ p - ψ y := by
  rw [realCTransform_def]
  exact ciInf_le hbdd y

lemma add_realCTransform_le {p : ℝ} {ψ : E → ℝ} {x : E}
    (hbdd : BddBelow (range fun y : E ↦ ‖x - y‖ ^ p - ψ y)) (y : E) :
    ψ y + realCTransform p ψ x ≤ ‖x - y‖ ^ p := by
  linarith [realCTransform_le hbdd y]

end CostDefs

section DisplacementDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- McCann's linear displacement interpolation `T_t(y) = (1 - t) • y + t • T(y)` (Section 2). -/
def displacementInterp (T : E → E) (t : ℝ) (y : E) : E :=
  (1 - t) • y + t • T y

@[simp]
lemma displacementInterp_apply (T : E → E) (t : ℝ) (y : E) :
    displacementInterp T t y = (1 - t) • y + t • T y := by
  rw [displacementInterp]

lemma displacementInterp_zero (T : E → E) (y : E) :
    displacementInterp T 0 y = y := by
  simp [displacementInterp_apply]

lemma displacementInterp_one (T : E → E) (y : E) :
    displacementInterp T 1 y = T y := by
  simp [displacementInterp_apply]

lemma hasDerivAt_displacementInterp (T : E → E) (y : E) (t : ℝ) :
    HasDerivAt (fun s ↦ displacementInterp T s y) (T y - y) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • y) ((-1 : ℝ) • y) t :=
    ((hasDerivAt_id' t).const_sub 1).smul_const y
  have h2 : HasDerivAt (fun s : ℝ ↦ s • T y) ((1 : ℝ) • T y) t :=
    (hasDerivAt_id' t).smul_const (T y)
  refine (h1.add h2).congr_deriv ?_
  simp [neg_add_eq_sub]

end DisplacementDefs

section StaticVariationalProblems

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- The static multi-marginal optimal transport problem `C(μ₁, ..., μ_N)` with infimal
convolution cost (Equation `(2)`). -/
noncomputable def mmotInfConvCost {N : ℕ} (p : ℝ) (μ : Fin N → Measure E) : ℝ≥0∞ :=
  ⨅ (γ : Measure (Fin N → E)) (_ : TauCeti.Measure.IsMultiCoupling γ μ),
    ∫⁻ x, infConvCost p x ∂γ

theorem mmotInfConvCost_def {N : ℕ} (p : ℝ) (μ : Fin N → Measure E) :
    mmotInfConvCost p μ =
      ⨅ (γ : Measure (Fin N → E)) (_ : TauCeti.Measure.IsMultiCoupling γ μ),
        ∫⁻ x, infConvCost p x ∂γ := by
  rw [mmotInfConvCost]

/-- The unweighted `p`-Wasserstein barycenter problem `WB(μ₁, ..., μ_N)` over probability
measures (Equation `(5)`). -/
noncomputable def wassersteinBarycenterCost {N : ℕ} (p : ℝ≥0∞) (μ : Fin N → Measure E) : ℝ≥0∞ :=
  ⨅ (ν : Measure E) (_ : IsProbabilityMeasure ν),
    ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal

theorem wassersteinBarycenterCost_def {N : ℕ} (p : ℝ≥0∞) (μ : Fin N → Measure E) :
    wassersteinBarycenterCost p μ =
      ⨅ (ν : Measure E) (_ : IsProbabilityMeasure ν),
        ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
  rw [wassersteinBarycenterCost]

/-- The unweighted `p`-Wasserstein barycenter problem restricted to `P_p(E)`, i.e. probability
measures with finite `p`-th moment (Equation `(5)`). -/
noncomputable def wassersteinBarycenterCostFiniteMoment {N : ℕ} (p : ℝ≥0∞)
    (μ : Fin N → Measure E) : ℝ≥0∞ :=
  ⨅ (ν : Measure E) (_ : IsProbabilityMeasure ν) (_ : TauCeti.HasFiniteMoment p ν),
    ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal

theorem wassersteinBarycenterCostFiniteMoment_def {N : ℕ} (p : ℝ≥0∞) (μ : Fin N → Measure E) :
    wassersteinBarycenterCostFiniteMoment p μ =
      ⨅ (ν : Measure E) (_ : IsProbabilityMeasure ν) (_ : TauCeti.HasFiniteMoment p ν),
        ∑ i : Fin N, TauCeti.wassersteinEDist p ν (μ i) ^ p.toReal := by
  rw [wassersteinBarycenterCostFiniteMoment]

/-- A cost function `c : (Fin N → E) → ℝ≥0∞` is `ω`-translation-invariant if for every
`x : Fin N → E`, `c (x - ξ) = c x` for `ω`-almost every `ξ` (Pass–Shenfeld, Definition 1.1). -/
def IsTranslationInvariantCost {N : ℕ} (c : (Fin N → E) → ℝ≥0∞)
    (ω : Measure (Fin N → E)) : Prop :=
  ∀ x : Fin N → E, ∀ᵐ ξ ∂ω, c (x - ξ) = c x

theorem isTranslationInvariantCost_iff {N : ℕ} (c : (Fin N → E) → ℝ≥0∞)
    (ω : Measure (Fin N → E)) :
    IsTranslationInvariantCost c ω ↔ ∀ x : Fin N → E, ∀ᵐ ξ ∂ω, c (x - ξ) = c x := by
  rw [IsTranslationInvariantCost]

end StaticVariationalProblems

section DynamicVariationalProblems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The classical two-marginal Benamou–Brenier dynamic action infimum `BB(μ₁, μ₂)`
(Equation `(1)`). -/
noncomputable def benamouBrenierCost (p : ℝ≥0∞) (μ₀ μ₁ : Measure E) : ℝ≥0∞ :=
  ⨅ (ρ : ℝ → FiniteMeasure E) (v : ℝ → E → E)
    (_ : TauCeti.IsContinuityEquation (fun t ↦ (ρ t : Measure E)) v 0 1)
    (_ : ContinuousOn ρ (Icc 0 1))
    (_ : (ρ 0 : Measure E) = μ₀)
    (_ : (ρ 1 : Measure E) = μ₁),
    ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ρ t : Measure E)

theorem benamouBrenierCost_def (p : ℝ≥0∞) (μ₀ μ₁ : Measure E) :
    benamouBrenierCost p μ₀ μ₁ =
      ⨅ (ρ : ℝ → FiniteMeasure E) (v : ℝ → E → E)
        (_ : TauCeti.IsContinuityEquation (fun t ↦ (ρ t : Measure E)) v 0 1)
        (_ : ContinuousOn ρ (Icc 0 1))
        (_ : (ρ 0 : Measure E) = μ₀)
        (_ : (ρ 1 : Measure E) = μ₁),
        ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v t x‖ₑ ^ p.toReal ∂(ρ t : Measure E) := by
  rw [benamouBrenierCost]

/-- The dynamical multi-marginal optimal transport problem `DC(μ₁, ..., μ_N)` with coupled
initial marginal `ρ¹₀ = ... = ρ^N₀` and fixed terminal marginals `ρ^i₁ = μ_i`
(Equation `(6)`). -/
noncomputable def dynamicalMMOTCost {N : ℕ} (p : ℝ≥0∞) (μ : Fin N → Measure E) : ℝ≥0∞ :=
  ⨅ (ρ : Fin N → ℝ → FiniteMeasure E) (v : Fin N → ℝ → E → E)
    (_ : ∀ i, TauCeti.IsContinuityEquation (fun t ↦ (ρ i t : Measure E)) (v i) 0 1)
    (_ : ∀ i, ContinuousOn (ρ i) (Icc 0 1))
    (_ : ∀ i j, (ρ i 0 : Measure E) = (ρ j 0 : Measure E))
    (_ : ∀ i, (ρ i 1 : Measure E) = μ i),
    ∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v i t x‖ₑ ^ p.toReal ∂(ρ i t : Measure E)

theorem dynamicalMMOTCost_def {N : ℕ} (p : ℝ≥0∞) (μ : Fin N → Measure E) :
    dynamicalMMOTCost p μ =
      ⨅ (ρ : Fin N → ℝ → FiniteMeasure E) (v : Fin N → ℝ → E → E)
        (_ : ∀ i, TauCeti.IsContinuityEquation (fun t ↦ (ρ i t : Measure E)) (v i) 0 1)
        (_ : ∀ i, ContinuousOn (ρ i) (Icc 0 1))
        (_ : ∀ i j, (ρ i 0 : Measure E) = (ρ j 0 : Measure E))
        (_ : ∀ i, (ρ i 1 : Measure E) = μ i),
        ∑ i : Fin N, ∫⁻ t in Ioo 0 1, ∫⁻ x, ‖v i t x‖ₑ ^ p.toReal ∂(ρ i t : Measure E) := by
  rw [dynamicalMMOTCost]

/-- The Pass–Shenfeld dynamical multi-marginal optimal transport problem `PS(μ₁, ..., μ_N)`
with fixed reference initial coupling `γ₀ = ω` and terminal marginals `π^i_# γ₁ = μ_i`
(Equation `(3)`). -/
noncomputable def passShenfeldCost {N : ℕ} (c : (Fin N → E) → ℝ≥0∞)
    (ω : Measure (Fin N → E)) (μ : Fin N → Measure E) : ℝ≥0∞ :=
  ⨅ (γ : ℝ → FiniteMeasure (Fin N → E)) (V : ℝ → (Fin N → E) → (Fin N → E))
    (_ : TauCeti.IsContinuityEquation (fun t ↦ (γ t : Measure (Fin N → E))) V 0 1)
    (_ : ContinuousOn γ (Icc 0 1))
    (_ : (γ 0 : Measure (Fin N → E)) = ω)
    (_ : ∀ i, (γ 1 : Measure (Fin N → E)).map (Function.eval i) = μ i),
    ∫⁻ t in Ioo 0 1, ∫⁻ x, c (V t x) ∂(γ t : Measure (Fin N → E))

theorem passShenfeldCost_def {N : ℕ} (c : (Fin N → E) → ℝ≥0∞)
    (ω : Measure (Fin N → E)) (μ : Fin N → Measure E) :
    passShenfeldCost c ω μ =
      ⨅ (γ : ℝ → FiniteMeasure (Fin N → E)) (V : ℝ → (Fin N → E) → (Fin N → E))
        (_ : TauCeti.IsContinuityEquation (fun t ↦ (γ t : Measure (Fin N → E))) V 0 1)
        (_ : ContinuousOn γ (Icc 0 1))
        (_ : (γ 0 : Measure (Fin N → E)) = ω)
        (_ : ∀ i, (γ 1 : Measure (Fin N → E)).map (Function.eval i) = μ i),
        ∫⁻ t in Ioo 0 1, ∫⁻ x, c (V t x) ∂(γ t : Measure (Fin N → E)) := by
  rw [passShenfeldCost]

end DynamicVariationalProblems

end Papers.arxiv_2512_12555
