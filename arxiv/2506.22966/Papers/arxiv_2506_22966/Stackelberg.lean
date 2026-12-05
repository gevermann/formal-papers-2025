module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Papers.arxiv_2506_22966.Convexity

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stackelberg, Wardrop, and Simultaneous Nash Routing

Pure and mixed-strategy equilibrium routing theory comparing sequential Stackelberg leadership,
simultaneous Wardrop–Nash equilibrium, and boundary support of optimal malicious mixtures in
two-route urban networks.

Sections 4–6 of Appendix A — symmetric two-route malicious routing, `quadBPR` specialization,
Corollary 50 delay-oscillation vs. myopic efficiency comparison, `affineBPR` strict-convexity
sharpness counterexamples, mixed-fleet Nash existence, and zero-sum group-HDV saddle-point
coincidence — reside in `Papers.«arxiv-2506.22966».StackelbergSymmetric`.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».IsWardropUE`, `Papers.«arxiv-2506.22966».IsPureWardropNashEq`,
  `Papers.«arxiv-2506.22966».IsPureStackelbergEq`: pure Wardrop, Wardrop–Nash, and Stackelberg
  equilibria.
* `Papers.«arxiv-2506.22966».IsFleetMixMeasure`, `Papers.«arxiv-2506.22966».cornerMixMeasure`:
  Borel probability measures supported on `Set.Icc 0 1` and boundary mixtures
  `k • δ₀ + (1 - k) • δ₁`.
* `Papers.«arxiv-2506.22966».expectedRoute1Delay`,
  `Papers.«arxiv-2506.22966».expectedRoute2Delay`,
  `Papers.«arxiv-2506.22966».integrableOn_route1Delay`,
  `Papers.«arxiv-2506.22966».integrableOn_route2Delay`,
  `Papers.«arxiv-2506.22966».setIntegral_mem_Icc_of_mapsTo`,
  `Papers.«arxiv-2506.22966».IsMixedWardropUE`, `Papers.«arxiv-2506.22966».feasible_fin2_eq`,
  `Papers.«arxiv-2506.22966».existsUnique_isMixedWardropUE`,
  `Papers.«arxiv-2506.22966».isMixedWardropUE_iff_eq_of_mem`: expected route delays, integrability
  and mean-value bounds, and existence/uniqueness of the induced mixed Wardrop equilibrium.
* `Papers.«arxiv-2506.22966».expectedHDVTravelTime`,
  `Papers.«arxiv-2506.22966».IsMaliciousStackelbergEq`,
  `Papers.«arxiv-2506.22966».IsMixedFleetPureHDVNashEq`: expected HDV travel time and mixed
  equilibria.
* `Papers.«arxiv-2506.22966».exists_cornerMixMeasure_strict_dominates`,
  `Papers.«arxiv-2506.22966».isMaliciousStackelbergEq_supported_on_corners`,
  `Papers.«arxiv-2506.22966».exists_isMaliciousStackelbergEq`: boundary dominance, corner support,
  and existence of optimal malicious mixed Stackelberg equilibria.

## Source correspondence

Formalizes Section A.1 (Definition 46) and Proposition 48 (`\label{Prop_boundary}`) of Appendix A
(`\label{Sec_Stackelberg}`) of `arXiv:2506.22966v1` under standard Lean axioms (see
`Papers.«arxiv-2506.22966».StackelbergSymmetric` for Example 47, Remark 49, Corollary 50, affine
sharpness, and zero-sum saddle-point coincidence):

* Section A.1 (Definition 46): `IsWardropUE`, `IsPureWardropNashEq`, `IsPureStackelbergEq`,
  `IsFleetMixMeasure`, `cornerMixMeasure`, `IsMixedWardropUE`, `existsUnique_isMixedWardropUE`,
  `expectedHDVTravelTime`, `IsMaliciousStackelbergEq`, `IsMixedFleetPureHDVNashEq`.
* Proposition 48 (`\label{Prop_boundary}`, `\label{eq_ue1}`, `\label{eq_uepk}`, `\label{eq_ue2}`):
  `IsMixedWardropUE.expectedDelay_eq`, `expectedRoute1Delay_cornerMixMeasure`,
  `expectedRoute2Delay_cornerMixMeasure`, `exists_cornerMixMeasure_strict_dominates`,
  `isMaliciousStackelbergEq_supported_on_corners`, `exists_isMaliciousStackelbergEq`.

## Formalization notes

* **Strict-convexity requirement in Proposition 48 (`\label{Prop_boundary}`)**:
  `\label{Prop_boundary}` states under convex delays `t₁, t₂` that optimal malicious Stackelberg
  strategies are supported on `{(qCRV, 0), (0, qCRV)}`, whereas its proof invokes strict convexity.
  Under `StrictConvexOn ℝ (Set.Ici 0)`, `exists_cornerMixMeasure_strict_dominates` and
  `isMaliciousStackelbergEq_supported_on_corners` hold; see
  `Papers.«arxiv-2506.22966».StackelbergSymmetric` for the smooth convex `affineBPR` sharpness
  counterexamples (`isMaliciousStackelbergEq_affineBPR_dirac_half`,
  `isPureWardropNashEq_affineBPR_half`), symmetric strict mixing
  (`isMaliciousStackelbergEq_symm_exists_prob_Ioo`), Corollary 50
  (`route_delay_oscillation_stackelberg_vs_myopic`), and mixed-fleet pure-HDV Nash existence
  (`isMixedFleetPureHDVNashEq_symm`).
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Function MeasureTheory Set WithLp
open scoped Topology ENNReal

/-! ### 1. Pure Wardrop, Nash, and Stackelberg equilibria -/
section PureEquilibria
variable {R : Type*} [Fintype R]

/-- Pure Wardrop user equilibrium for HDV demand `qHDV` given fleet route flow `f` under delay map
`t`: `h` is feasible of size `qHDV`, and no used route has larger delay than another route. -/
def IsWardropUE (qHDV : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R)
    (f h : EuclideanSpace ℝ R) : Prop :=
  h ∈ feasibleFlows R qHDV ∧ ∀ r s : R, 0 < h.ofLp r → (t (h + f)).ofLp r ≤ (t (h + f)).ofLp s
theorem isWardropUE_def (qHDV : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R)
    (f h : EuclideanSpace ℝ R) : IsWardropUE qHDV t f h = (h ∈ feasibleFlows R qHDV ∧
      ∀ r s : R, 0 < h.ofLp r → (t (h + f)).ofLp r ≤ (t (h + f)).ofLp s) := rfl
@[simp, grind =] theorem isWardropUE_iff {qHDV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {f h : EuclideanSpace ℝ R} : IsWardropUE qHDV t f h ↔ h ∈ feasibleFlows R qHDV ∧
      ∀ r s : R, 0 < h.ofLp r → (t (h + f)).ofLp r ≤ (t (h + f)).ofLp s := Iff.rfl

/-- Any two routes carrying positive HDV flow in a Wardrop user equilibrium have equal delays. -/
theorem IsWardropUE.delay_eq_of_pos {qHDV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {f h : EuclideanSpace ℝ R} (hue : IsWardropUE qHDV t f h) {r s : R}
    (hr : 0 < h.ofLp r) (hs : 0 < h.ofLp s) : (t (h + f)).ofLp r = (t (h + f)).ofLp s :=
  le_antisymm (hue.2 r s hr) (hue.2 s r hs)

/-- Pure simultaneous Wardrop–Nash equilibrium: `f` is an optimal myopic fleet response to `h`, and
`h` is a Wardrop user equilibrium given `f`. -/
def IsPureWardropNashEq (lamHDV lamCRV qHDV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h f : EuclideanSpace ℝ R) : Prop :=
  f ∈ routeFleetAssign lamHDV lamCRV qCRV t h ∧ IsWardropUE qHDV t f h
theorem isPureWardropNashEq_def (lamHDV lamCRV qHDV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h f : EuclideanSpace ℝ R) :
    IsPureWardropNashEq lamHDV lamCRV qHDV qCRV t h f =
      (f ∈ routeFleetAssign lamHDV lamCRV qCRV t h ∧ IsWardropUE qHDV t f h) := rfl
@[simp, grind =] theorem isPureWardropNashEq_iff {lamHDV lamCRV qHDV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h f : EuclideanSpace ℝ R} :
    IsPureWardropNashEq lamHDV lamCRV qHDV qCRV t h f ↔
      f ∈ routeFleetAssign lamHDV lamCRV qCRV t h ∧ IsWardropUE qHDV t f h := Iff.rfl

/-- Pure sequential Stackelberg routing equilibrium: `f` is feasible of size `qCRV`, `h` is a
Wardrop equilibrium given `f`, and `(f, h)` minimizes `fleetObj` over all feasible `f'` and induced
equilibria `h'`. -/
def IsPureStackelbergEq (lamHDV lamCRV qHDV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (f h : EuclideanSpace ℝ R) : Prop :=
  f ∈ feasibleFlows R qCRV ∧ IsWardropUE qHDV t f h ∧
    ∀ f' ∈ feasibleFlows R qCRV, ∀ h', IsWardropUE qHDV t f' h' →
      fleetObj lamHDV lamCRV t h f ≤ fleetObj lamHDV lamCRV t h' f'
theorem isPureStackelbergEq_def (lamHDV lamCRV qHDV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (f h : EuclideanSpace ℝ R) :
    IsPureStackelbergEq lamHDV lamCRV qHDV qCRV t f h =
      (f ∈ feasibleFlows R qCRV ∧ IsWardropUE qHDV t f h ∧
        ∀ f' ∈ feasibleFlows R qCRV, ∀ h', IsWardropUE qHDV t f' h' →
          fleetObj lamHDV lamCRV t h f ≤ fleetObj lamHDV lamCRV t h' f') := rfl
@[simp, grind =] theorem isPureStackelbergEq_iff {lamHDV lamCRV qHDV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {f h : EuclideanSpace ℝ R} :
    IsPureStackelbergEq lamHDV lamCRV qHDV qCRV t f h ↔
      f ∈ feasibleFlows R qCRV ∧ IsWardropUE qHDV t f h ∧
        ∀ f' ∈ feasibleFlows R qCRV, ∀ h', IsWardropUE qHDV t f' h' →
          fleetObj lamHDV lamCRV t h f ≤ fleetObj lamHDV lamCRV t h' f' := Iff.rfl
end PureEquilibria

/-! ### 2. Mixed two-route fleet measures and expected delays -/
section MixedStrategies

/-- A Borel probability measure on `ℝ` supported on `Set.Icc 0 1`, representing a mixed two-route
fleet strategy assigning `(α * qCRV, (1 - α) * qCRV)` with `α ∼ p`. -/
def IsFleetMixMeasure (p : Measure ℝ) : Prop := IsProbabilityMeasure p ∧ p (Set.Icc 0 1)ᶜ = 0
theorem isFleetMixMeasure_def (p : Measure ℝ) :
    IsFleetMixMeasure p = (IsProbabilityMeasure p ∧ p (Set.Icc 0 1)ᶜ = 0) := rfl
@[simp, grind =] theorem isFleetMixMeasure_iff {p : Measure ℝ} :
    IsFleetMixMeasure p ↔ IsProbabilityMeasure p ∧ p (Set.Icc 0 1)ᶜ = 0 := Iff.rfl

/-- Every `IsFleetMixMeasure` assigns unit mass `1` to `Set.Icc 0 1`. -/
theorem IsFleetMixMeasure.measure_Icc {p : Measure ℝ} (hp : IsFleetMixMeasure p) :
    p (Set.Icc 0 1) = 1 := by
  have hprob := hp.1
  have hadd :=
    measure_add_measure_compl (μ := p) (s := Set.Icc (0 : ℝ) 1) isClosed_Icc.measurableSet
  rwa [hp.2, add_zero, measure_univ] at hadd

/-- Every `IsFleetMixMeasure` assigns real-valued mass `1` to `Set.Icc 0 1`. -/
theorem IsFleetMixMeasure.measureReal_Icc {p : Measure ℝ} (hp : IsFleetMixMeasure p) :
    p.real (Set.Icc 0 1) = 1 := by simp [Measure.real, hp.measure_Icc]

/-- A Dirac point mass `Measure.dirac α` at `α ∈ Set.Icc 0 1` is a valid fleet mixture measure. -/
theorem isFleetMixMeasure_dirac {α : ℝ} (hα : α ∈ Set.Icc 0 1) :
    IsFleetMixMeasure (Measure.dirac α) := by
  refine ⟨inferInstance, ?_⟩
  rw [Measure.dirac_apply' α (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) 1)).measurableSet.compl]
  simp [hα]

/-- Boundary-supported two-route fleet mixture `k • δ₀ + (1 - k) • δ₁`, placing probability `k` on
`α = 0` (`(0, qCRV)`) and probability `1 - k` on `α = 1` (`(qCRV, 0)`). -/
noncomputable def cornerMixMeasure (k : ℝ) : Measure ℝ :=
  ENNReal.ofReal k • Measure.dirac 0 + ENNReal.ofReal (1 - k) • Measure.dirac 1
theorem cornerMixMeasure_def (k : ℝ) : cornerMixMeasure k =
    ENNReal.ofReal k • Measure.dirac 0 + ENNReal.ofReal (1 - k) • Measure.dirac 1 := rfl
@[simp] theorem cornerMixMeasure_zero : cornerMixMeasure 0 = Measure.dirac 1 := by
  simp [cornerMixMeasure_def]
@[simp] theorem cornerMixMeasure_one : cornerMixMeasure 1 = Measure.dirac 0 := by
  simp [cornerMixMeasure_def]

/-- For `k ∈ Set.Icc 0 1`, `cornerMixMeasure k` is a valid fleet mixture measure. -/
theorem isFleetMixMeasure_cornerMixMeasure {k : ℝ} (hk : k ∈ Set.Icc 0 1) :
    IsFleetMixMeasure (cornerMixMeasure k) := by
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [cornerMixMeasure_def, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one,
      ← ENNReal.ofReal_add hk.1 (sub_nonneg.mpr hk.2)]; norm_num
  · have hmeas := (isClosed_Icc : IsClosed (Set.Icc (0 : ℝ) 1)).measurableSet.compl
    simp [cornerMixMeasure_def, Measure.dirac_apply' _ hmeas]

/-- Every `IsFleetMixMeasure p` assigning zero mass to `Set.Ioo 0 1` coincides with
`cornerMixMeasure (p {0}).toReal`, with `(p {0}).toReal ∈ Set.Icc 0 1`. -/
theorem IsFleetMixMeasure.eq_cornerMixMeasure_of_measure_Ioo_eq_zero {p : Measure ℝ}
    (hp : IsFleetMixMeasure p) (hIoo : p (Set.Ioo 0 1) = 0) :
    (p {0}).toReal ∈ Set.Icc 0 1 ∧ p = cornerMixMeasure (p {0}).toReal := by
  have hprob := hp.1
  have hp_decomp : p = p {0} • Measure.dirac 0 + p {1} • Measure.dirac 1 := by
    ext s hs
    have hnull : p (s \ ({0} ∪ {1})) = 0 := by
      refine measure_mono_null (fun x ⟨_, hxnot⟩ ↦ ?_) (measure_union_null hp.2 hIoo)
      by_cases hxIcc : x ∈ Set.Icc (0 : ℝ) 1
      · exact Or.inr ⟨lt_of_le_of_ne hxIcc.1 (Ne.symm fun h0 ↦ hxnot (Or.inl h0)),
          lt_of_le_of_ne hxIcc.2 (fun h1 ↦ hxnot (Or.inr h1))⟩
      · exact Or.inl hxIcc
    have hs_eq : p s = p (s ∩ ({0} ∪ {1})) := by
      rw [← measure_inter_add_sdiff s ((measurableSet_singleton 0).union
        (measurableSet_singleton 1)), hnull, add_zero]
    have hdisj : Disjoint (s ∩ {(0 : ℝ)}) (s ∩ {1}) :=
      Set.disjoint_iff.mpr fun x ⟨⟨_, hx0⟩, ⟨_, hx1⟩⟩ ↦ by
        rw [mem_singleton_iff] at hx0 hx1; linarith
    rw [hs_eq, Set.inter_union_distrib_left,
      measure_union hdisj (hs.inter (measurableSet_singleton 1))]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    congr 1 <;> [by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0];
      by_cases h1 : (1 : ℝ) ∈ s <;> simp [h1]]
  have h0_ne : p {0} ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have h1_ne : p {1} ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hsum : (p {0}).toReal + (p {1}).toReal = 1 := by
    have huniv : p {0} + p {1} = 1 := by
      simpa using (congrArg (fun μ : Measure ℝ ↦ μ Set.univ) hp_decomp).symm
    rw [← ENNReal.toReal_add h0_ne h1_ne, huniv, ENNReal.toReal_one]
  refine ⟨⟨ENNReal.toReal_nonneg,
    by simpa using ENNReal.toReal_mono ENNReal.one_ne_top (prob_le_one (μ := p) (s := {0}))⟩, ?_⟩
  rw [cornerMixMeasure_def, ENNReal.ofReal_toReal h0_ne,
    show 1 - (p {0}).toReal = (p {1}).toReal by linarith, ENNReal.ofReal_toReal h1_ne]
  exact hp_decomp

/-- Expected travel time `∫ α in Set.Icc 0 1, t₁ (h₁ + α * qCRV) ∂p` on route 1. -/
noncomputable def expectedRoute1Delay (t₁ : ℝ → ℝ) (qCRV : ℝ) (p : Measure ℝ) (h₁ : ℝ) : ℝ :=
  ∫ α in Set.Icc 0 1, t₁ (h₁ + α * qCRV) ∂p
theorem expectedRoute1Delay_def (t₁ : ℝ → ℝ) (qCRV : ℝ) (p : Measure ℝ) (h₁ : ℝ) :
    expectedRoute1Delay t₁ qCRV p h₁ = ∫ α in Set.Icc 0 1, t₁ (h₁ + α * qCRV) ∂p := rfl

/-- Expected travel time `∫ α in Set.Icc 0 1, t₂ (h₂ + (1 - α) * qCRV) ∂p` on route 2. -/
noncomputable def expectedRoute2Delay (t₂ : ℝ → ℝ) (qCRV : ℝ) (p : Measure ℝ) (h₂ : ℝ) : ℝ :=
  ∫ α in Set.Icc 0 1, t₂ (h₂ + (1 - α) * qCRV) ∂p
theorem expectedRoute2Delay_def (t₂ : ℝ → ℝ) (qCRV : ℝ) (p : Measure ℝ) (h₂ : ℝ) :
    expectedRoute2Delay t₂ qCRV p h₂ = ∫ α in Set.Icc 0 1, t₂ (h₂ + (1 - α) * qCRV) ∂p := rfl

/-- Route-1 shifted delay `α ↦ t₁ (h₁ + α * qCRV)` is integrable on `Set.Icc 0 1` under any finite
measure whenever `t₁` is continuous on `Set.Ici 0`, `0 ≤ h₁`, and `0 ≤ qCRV`. -/
theorem integrableOn_route1Delay {t₁ : ℝ → ℝ} (ht₁ : ContinuousOn t₁ (Set.Ici 0))
    {h₁ qCRV : ℝ} (hh₁ : 0 ≤ h₁) (hq : 0 ≤ qCRV) (p : Measure ℝ) [IsFiniteMeasure p] :
    IntegrableOn (fun α ↦ t₁ (h₁ + α * qCRV)) (Set.Icc 0 1) p :=
  (ht₁.comp (by fun_prop : Continuous fun α : ℝ ↦ h₁ + α * qCRV).continuousOn
    fun _ (hα : _ ∈ Set.Icc 0 1) ↦
      mem_Ici.mpr (add_nonneg hh₁ (mul_nonneg hα.1 hq))).integrableOn_Icc

/-- Route-2 shifted delay `α ↦ t₂ (h₂ + (1 - α) * qCRV)` is integrable on `Set.Icc 0 1` under any
finite measure whenever `t₂` is continuous on `Set.Ici 0`, `0 ≤ h₂`, and `0 ≤ qCRV`. -/
theorem integrableOn_route2Delay {t₂ : ℝ → ℝ} (ht₂ : ContinuousOn t₂ (Set.Ici 0))
    {h₂ qCRV : ℝ} (hh₂ : 0 ≤ h₂) (hq : 0 ≤ qCRV) (p : Measure ℝ) [IsFiniteMeasure p] :
    IntegrableOn (fun α ↦ t₂ (h₂ + (1 - α) * qCRV)) (Set.Icc 0 1) p :=
  (ht₂.comp (by fun_prop : Continuous fun α : ℝ ↦ h₂ + (1 - α) * qCRV).continuousOn
    fun _ (hα : _ ∈ Set.Icc 0 1) ↦
      mem_Ici.mpr (add_nonneg hh₂ (mul_nonneg (sub_nonneg.mpr hα.2) hq))).integrableOn_Icc

@[simp] theorem expectedRoute1Delay_dirac {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (t₁ : ℝ → ℝ) (qCRV h₁ : ℝ) :
    expectedRoute1Delay t₁ qCRV (Measure.dirac α) h₁ = t₁ (h₁ + α * qCRV) := by
  classical simp [expectedRoute1Delay_def, setIntegral_dirac, hα]

@[simp] theorem expectedRoute2Delay_dirac {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (t₂ : ℝ → ℝ) (qCRV h₂ : ℝ) :
    expectedRoute2Delay t₂ qCRV (Measure.dirac α) h₂ = t₂ (h₂ + (1 - α) * qCRV) := by
  classical simp [expectedRoute2Delay_def, setIntegral_dirac, hα]

private lemma setIntegral_Icc_cornerMixMeasure {k : ℝ} (hk : k ∈ Set.Icc 0 1) (g : ℝ → ℝ) :
    ∫ α in Set.Icc 0 1, g α ∂cornerMixMeasure k = k * g 0 + (1 - k) * g 1 := by
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Set.Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  rw [cornerMixMeasure_def, Measure.restrict_add, Measure.restrict_smul, Measure.restrict_smul]
  have hi0 : Integrable g (ENNReal.ofReal k • (Measure.dirac 0).restrict (Set.Icc 0 1)) :=
    (integrable_dirac (a := 0) (f := g) eNorm_lt_top).integrableOn.smul_measure
      ENNReal.ofReal_ne_top
  have hi1 : Integrable g (ENNReal.ofReal (1 - k) • (Measure.dirac 1).restrict (Set.Icc 0 1)) :=
    (integrable_dirac (a := 1) (f := g) eNorm_lt_top).integrableOn.smul_measure
      ENNReal.ofReal_ne_top
  classical
  rw [integral_add_measure hi0 hi1, integral_smul_measure, integral_smul_measure,
    setIntegral_dirac, setIntegral_dirac, ENNReal.toReal_ofReal hk.1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hk.2)]; simp [h0, h1]

/-- Closed-form route-1 expected delay under `cornerMixMeasure k` (`k ∈ Set.Icc 0 1`). -/
@[simp] theorem expectedRoute1Delay_cornerMixMeasure {k : ℝ} (hk : k ∈ Set.Icc 0 1)
    (t₁ : ℝ → ℝ) (qCRV h₁ : ℝ) : expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) h₁ =
      k * t₁ h₁ + (1 - k) * t₁ (h₁ + qCRV) := by
  simpa [expectedRoute1Delay_def] using
    setIntegral_Icc_cornerMixMeasure hk (fun α ↦ t₁ (h₁ + α * qCRV))

/-- Closed-form route-2 expected delay under `cornerMixMeasure k` (`k ∈ Set.Icc 0 1`). -/
@[simp] theorem expectedRoute2Delay_cornerMixMeasure {k : ℝ} (hk : k ∈ Set.Icc 0 1)
    (t₂ : ℝ → ℝ) (qCRV h₂ : ℝ) : expectedRoute2Delay t₂ qCRV (cornerMixMeasure k) h₂ =
      k * t₂ (h₂ + qCRV) + (1 - k) * t₂ h₂ := by
  simpa [expectedRoute2Delay_def] using
    setIntegral_Icc_cornerMixMeasure hk (fun α ↦ t₂ (h₂ + (1 - α) * qCRV))

/-- If `g` maps `Set.Icc 0 1` into `Set.Icc A B`, its expectation under an `IsFleetMixMeasure`
lies in `Set.Icc A B`. -/
theorem setIntegral_mem_Icc_of_mapsTo {p : Measure ℝ} (hp : IsFleetMixMeasure p)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc 0 1) p) {A B : ℝ}
    (hAB : ∀ α ∈ Set.Icc (0 : ℝ) 1, g α ∈ Set.Icc A B) :
    (∫ α in Set.Icc 0 1, g α ∂p) ∈ Set.Icc A B := by
  have hprob := hp.1
  have hle1 := setIntegral_mono_on continuousOn_const.integrableOn_Icc hg
    isClosed_Icc.measurableSet fun α hα ↦ (hAB α hα).1
  have hle2 := setIntegral_mono_on hg continuousOn_const.integrableOn_Icc
    isClosed_Icc.measurableSet fun α hα ↦ (hAB α hα).2
  rw [setIntegral_const, hp.measureReal_Icc, one_smul] at hle1 hle2; exact ⟨hle1, hle2⟩

private lemma setIntegral_pos_of_pos_on_Ioo {p : Measure ℝ} [IsFiniteMeasure p]
    (hp_int : p (Set.Ioo 0 1) ≠ 0) {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Set.Icc 0 1))
    (hg_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ g α)
    (hg_pos : ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 < g α) :
    0 < ∫ α in Set.Icc 0 1, g α ∂p := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' isClosed_Icc.measurableSet).mpr (Eventually.of_forall hg_nonneg))
    hg_cont.integrableOn_Icc]
  exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hp_int)
    (measure_mono fun α hα ↦ ⟨(hg_pos α hα).ne', Ioo_subset_Icc_self hα⟩)

private lemma continuousOn_setIntegral_shift {t w : ℝ → ℝ}
    (ht : ContinuousOn t (Set.Ici 0)) (hw_cont : Continuous w)
    (hw_Icc : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w α ∧ w α ≤ 1)
    {qCRV : ℝ} (hq : 0 ≤ qCRV) (p : Measure ℝ) [IsFiniteMeasure p] :
    ContinuousOn (fun x ↦ ∫ α in Set.Icc 0 1, t (x + w α * qCRV) ∂p) (Set.Ici 0) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_iff_continuousAt.mpr fun ⟨x₀, hx₀⟩ ↦ ?_
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ht.mono fun _ (hz : _ ∈ Set.Icc 0 (x₀ + 1 + qCRV)) ↦ mem_Ici.mpr hz.1)
  have hcomp_cont : ∀ x ≥ 0, ContinuousOn (fun α ↦ t (x + w α * qCRV)) (Set.Icc 0 1) :=
    fun x hx ↦ ht.comp (by fun_prop : Continuous fun α ↦ x + w α * qCRV).continuousOn
      fun α (hα : α ∈ Set.Icc 0 1) ↦
        mem_Ici.mpr (add_nonneg hx (mul_nonneg (hw_Icc α hα).1 hq))
  refine continuousAt_of_dominated (bound := fun _ ↦ C)
    (Eventually.of_forall fun y ↦ (hcomp_cont y.1 y.2).integrableOn_Icc.aestronglyMeasurable)
    ?_ continuousOn_const.integrableOn_Icc ?_
  · filter_upwards [Metric.ball_mem_nhds (⟨x₀, hx₀⟩ : Set.Ici (0 : ℝ)) one_pos] with y hy
    have hy_le : y.1 ≤ x₀ + 1 := by
      have hlt : |y.1 - x₀| < 1 := by simpa [Subtype.dist_eq, Real.dist_eq] using hy
      linarith [abs_lt.mp hlt]
    exact (ae_restrict_iff' isClosed_Icc.measurableSet).mpr <| Eventually.of_forall fun α hα ↦
      hC _ ⟨add_nonneg y.2 (mul_nonneg (hw_Icc α hα).1 hq), by nlinarith [(hw_Icc α hα).2]⟩
  · refine (ae_restrict_iff' isClosed_Icc.measurableSet).mpr <| Eventually.of_forall fun α hα ↦ ?_
    exact (continuousOn_iff_continuous_domRestrict.mp <|
      ht.comp (by fun_prop : Continuous fun x : ℝ ↦ x + w α * qCRV).continuousOn
        fun x hx ↦ mem_Ici.mpr (add_nonneg hx (mul_nonneg (hw_Icc α hα).1 hq))).continuousAt

private lemma strictMonoOn_setIntegral_shift {t w : ℝ → ℝ}
    (ht_cont : ContinuousOn t (Set.Ici 0)) (ht_mono : StrictMonoOn t (Set.Ici 0))
    (hw_cont : Continuous w) (hw_nonneg : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w α)
    {qCRV : ℝ} (hq : 0 ≤ qCRV) {p : Measure ℝ} (hp : IsFleetMixMeasure p) :
    StrictMonoOn (fun x ↦ ∫ α in Set.Icc 0 1, t (x + w α * qCRV) ∂p) (Set.Ici 0) := by
  have hprob := hp.1; intro x hx y hy hxy
  have hcomp_cont : ∀ z ≥ 0, ContinuousOn (fun α ↦ t (z + w α * qCRV)) (Set.Icc 0 1) :=
    fun z hz ↦ ht_cont.comp (by fun_prop : Continuous fun α ↦ z + w α * qCRV).continuousOn
      fun α (hα : α ∈ Set.Icc 0 1) ↦
        mem_Ici.mpr (add_nonneg hz (mul_nonneg (hw_nonneg α hα) hq))
  have hint_x := (hcomp_cont x hx).integrableOn_Icc (μ := p)
  have hint_y := (hcomp_cont y hy).integrableOn_Icc (μ := p)
  have hpos : 0 < ∫ α in Set.Icc 0 1, (t (y + w α * qCRV) - t (x + w α * qCRV)) ∂p := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' isClosed_Icc.measurableSet).mpr <| Eventually.of_forall fun α hα ↦
        sub_nonneg.mpr <| ht_mono.monotoneOn
          (mem_Ici.mpr (add_nonneg hx (mul_nonneg (hw_nonneg α hα) hq)))
          (mem_Ici.mpr (add_nonneg hy (mul_nonneg (hw_nonneg α hα) hq))) (by linarith))
      (hint_y.sub hint_x)]
    exact lt_of_lt_of_le (by simp [hp.measure_Icc]) (measure_mono fun α hα ↦
      ⟨(sub_pos.mpr <| ht_mono (mem_Ici.mpr (add_nonneg hx (mul_nonneg (hw_nonneg α hα) hq)))
        (mem_Ici.mpr (add_nonneg hy (mul_nonneg (hw_nonneg α hα) hq))) (by linarith)).ne', hα⟩)
  rw [integral_sub hint_y hint_x] at hpos; dsimp only; linarith

/-- Induced Wardrop user equilibrium on two independent routes under mixed fleet strategy `p`: `h`
is feasible of size `qHDV` and no used route has larger expected delay than the alternative. -/
def IsMixedWardropUE (qHDV qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : Prop :=
  h ∈ feasibleFlows (Fin 2) qHDV ∧
    (0 < h.ofLp 0 → expectedRoute1Delay t₁ qCRV p (h.ofLp 0) ≤
      expectedRoute2Delay t₂ qCRV p (h.ofLp 1)) ∧
    (0 < h.ofLp 1 → expectedRoute2Delay t₂ qCRV p (h.ofLp 1) ≤
      expectedRoute1Delay t₁ qCRV p (h.ofLp 0))
theorem isMixedWardropUE_def (qHDV qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : IsMixedWardropUE qHDV qCRV t₁ t₂ p h =
      (h ∈ feasibleFlows (Fin 2) qHDV ∧
        (0 < h.ofLp 0 → expectedRoute1Delay t₁ qCRV p (h.ofLp 0) ≤
          expectedRoute2Delay t₂ qCRV p (h.ofLp 1)) ∧
        (0 < h.ofLp 1 → expectedRoute2Delay t₂ qCRV p (h.ofLp 1) ≤
          expectedRoute1Delay t₁ qCRV p (h.ofLp 0))) := rfl
@[simp, grind =] theorem isMixedWardropUE_iff {qHDV qCRV : ℝ} {t₁ t₂ : ℝ → ℝ}
    {p : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)} : IsMixedWardropUE qHDV qCRV t₁ t₂ p h ↔
      h ∈ feasibleFlows (Fin 2) qHDV ∧
        (0 < h.ofLp 0 → expectedRoute1Delay t₁ qCRV p (h.ofLp 0) ≤
          expectedRoute2Delay t₂ qCRV p (h.ofLp 1)) ∧
        (0 < h.ofLp 1 → expectedRoute2Delay t₂ qCRV p (h.ofLp 1) ≤
          expectedRoute1Delay t₁ qCRV p (h.ofLp 0)) := Iff.rfl

/-- When both routes carry positive HDV flow in a mixed Wardrop equilibrium, their expected delays
are equal. -/
theorem IsMixedWardropUE.expectedDelay_eq {qHDV qCRV : ℝ} {t₁ t₂ : ℝ → ℝ}
    {p : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)}
    (hue : IsMixedWardropUE qHDV qCRV t₁ t₂ p h) (h0 : 0 < h.ofLp 0) (h1 : 0 < h.ofLp 1) :
    expectedRoute1Delay t₁ qCRV p (h.ofLp 0) = expectedRoute2Delay t₂ qCRV p (h.ofLp 1) :=
  le_antisymm (hue.2.1 h0) (hue.2.2 h1)

/-- For `Measure.dirac α` (`α ∈ Set.Icc 0 1`), `IsMixedWardropUE` coincides with pure `IsWardropUE`
for `vec2 (α * qCRV) ((1 - α) * qCRV)` under `indepLinkDelayVec ![t₁, t₂]`. -/
theorem isMixedWardropUE_dirac_iff {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    {qHDV qCRV : ℝ} {t₁ t₂ : ℝ → ℝ} {h : EuclideanSpace ℝ (Fin 2)} :
    IsMixedWardropUE qHDV qCRV t₁ t₂ (Measure.dirac α) h ↔
      IsWardropUE qHDV (indepLinkDelayVec ![t₁, t₂])
        (vec2 (α * qCRV) ((1 - α) * qCRV)) h := by
  rw [isMixedWardropUE_iff, isWardropUE_iff, expectedRoute1Delay_dirac hα,
    expectedRoute2Delay_dirac hα]
  refine and_congr_right fun _ ↦ ?_; rw [Fin.forall_fin_two]; simp [Fin.forall_fin_two]

/-- Coordinate characterization of two-route feasible flows `h ∈ feasibleFlows (Fin 2) q`. -/
theorem feasible_fin2_eq {q : ℝ} {h : EuclideanSpace ℝ (Fin 2)}
    (hh : h ∈ feasibleFlows (Fin 2) q) :
    (0 ≤ h.ofLp 0 ∧ 0 ≤ h.ofLp 1) ∧ h.ofLp 0 + h.ofLp 1 = q ∧
      h = vec2 (h.ofLp 0) (q - h.ofLp 0) := by
  rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def,
    Fin.sum_univ_two] at hh
  exact ⟨hh.1, hh.2, by ext i; fin_cases i <;> [simp; (simp; linarith [hh.2])]⟩

private lemma isMixedWardropUE_vec2_iff {qHDV qCRV u : ℝ} {t₁ t₂ : ℝ → ℝ} {p : Measure ℝ} :
    IsMixedWardropUE qHDV qCRV t₁ t₂ p (vec2 u (qHDV - u)) ↔
      u ∈ Set.Icc 0 qHDV ∧
        u * (expectedRoute1Delay t₁ qCRV p u - expectedRoute2Delay t₂ qCRV p (qHDV - u)) ≤ 0 ∧
        (qHDV - u) * (expectedRoute2Delay t₂ qCRV p (qHDV - u) -
          expectedRoute1Delay t₁ qCRV p u) ≤ 0 := by
  rw [isMixedWardropUE_iff, mem_feasibleFlows_vec2_iff, vec2_ofLp_zero, vec2_ofLp_one]
  refine ⟨fun ⟨⟨⟨hu0, hv0⟩, _⟩, h1, h2⟩ ↦ ⟨⟨hu0, sub_nonneg.mp hv0⟩, ?_, ?_⟩,
    fun ⟨⟨hu0, huq⟩, h1, h2⟩ ↦ ⟨⟨⟨hu0, sub_nonneg.mpr huq⟩, add_sub_cancel u qHDV⟩,
      fun hp0 ↦ by nlinarith, fun hp1 ↦ by nlinarith⟩⟩
  · rcases eq_or_lt_of_le hu0 with rfl | hp0
    · simp
    · exact mul_nonpos_of_nonneg_of_nonpos hp0.le (sub_nonpos.mpr (h1 hp0))
  · rcases eq_or_lt_of_le hv0 with hv0_eq | hp1
    · simp [← hv0_eq]
    · exact mul_nonpos_of_nonneg_of_nonpos hp1.le (sub_nonpos.mpr (h2 hp1))

/-- Existence and uniqueness of the induced mixed Wardrop user equilibrium whenever `0 ≤ qHDV`,
`0 ≤ qCRV`, `t₁` and `t₂` are continuous and strictly increasing on `Set.Ici 0`, and
`IsFleetMixMeasure p`. -/
theorem existsUnique_isMixedWardropUE {qHDV qCRV : ℝ} (hqHDV : 0 ≤ qHDV) (hqCRV : 0 ≤ qCRV)
    {t₁ t₂ : ℝ → ℝ} (ht₁_cont : ContinuousOn t₁ (Set.Ici 0))
    (ht₂_cont : ContinuousOn t₂ (Set.Ici 0)) (ht₁_mono : StrictMonoOn t₁ (Set.Ici 0))
    (ht₂_mono : StrictMonoOn t₂ (Set.Ici 0)) {p : Measure ℝ} (hp : IsFleetMixMeasure p) :
    ∃! h, IsMixedWardropUE qHDV qCRV t₁ t₂ p h := by
  have hprob := hp.1
  rcases eq_or_lt_of_le hqHDV with rfl | hq_pos
  · exact ⟨0, by simp [IsMixedWardropUE], fun h' hh' ↦ by simpa using hh'.1⟩
  · let E₁ := expectedRoute1Delay t₁ qCRV p; let E₂ := expectedRoute2Delay t₂ qCRV p
    have hE₁_mono : StrictMonoOn E₁ (Set.Ici 0) :=
      strictMonoOn_setIntegral_shift ht₁_cont ht₁_mono continuous_id (fun _ hα ↦ hα.1) hqCRV hp
    have hE₂_mono : StrictMonoOn E₂ (Set.Ici 0) := strictMonoOn_setIntegral_shift ht₂_cont ht₂_mono
      (by fun_prop : Continuous fun α : ℝ ↦ 1 - α) (fun _ hα ↦ sub_nonneg.mpr hα.2) hqCRV hp
    let φ : ℝ → ℝ := fun u ↦ E₁ u - E₂ (qHDV - u)
    have hφ_mono : StrictMonoOn φ (Set.Icc 0 qHDV) := fun u hu v hv huv ↦
      sub_lt_sub (hE₁_mono (mem_Ici.mpr hu.1) (mem_Ici.mpr hv.1) huv)
        (hE₂_mono (mem_Ici.mpr (sub_nonneg.mpr hv.2))
          (mem_Ici.mpr (sub_nonneg.mpr hu.2)) (by linarith))
    have hnot_lt : ∀ h₁ h₂, IsMixedWardropUE qHDV qCRV t₁ t₂ p h₁ →
        IsMixedWardropUE qHDV qCRV t₁ t₂ p h₂ → ¬ h₁.ofLp 0 < h₂.ofLp 0 := by
      intro h₁ h₂ hu₁ hu₂ hlt
      obtain ⟨⟨h10, h11⟩, hsum1, _⟩ := feasible_fin2_eq hu₁.1
      obtain ⟨⟨h20, _⟩, hsum2, _⟩ := feasible_fin2_eq hu₂.1
      have hφ_lt := hφ_mono ⟨h10, by linarith⟩ ⟨h20, by linarith⟩ hlt
      dsimp only [φ, E₁, E₂] at hφ_lt
      rw [show qHDV - h₁.ofLp 0 = h₁.ofLp 1 by linarith,
        show qHDV - h₂.ofLp 0 = h₂.ofLp 1 by linarith] at hφ_lt
      linarith [hu₁.2.2 (by linarith), hu₂.2.1 (lt_of_le_of_lt h10 hlt)]
    have huniq : ∀ h₁ h₂, IsMixedWardropUE qHDV qCRV t₁ t₂ p h₁ →
        IsMixedWardropUE qHDV qCRV t₁ t₂ p h₂ → h₁ = h₂ := fun h₁ h₂ hu₁ hu₂ ↦ by
      rw [(feasible_fin2_eq hu₁.1).2.2, (feasible_fin2_eq hu₂.1).2.2,
        le_antisymm (not_lt.mp (hnot_lt h₂ h₁ hu₂ hu₁)) (not_lt.mp (hnot_lt h₁ h₂ hu₁ hu₂))]
    have hex : ∃ u, IsMixedWardropUE qHDV qCRV t₁ t₂ p (vec2 u (qHDV - u)) := by
      by_cases hφ0 : 0 ≤ φ 0
      · exact ⟨0, isMixedWardropUE_vec2_iff.mpr ⟨⟨le_rfl, hq_pos.le⟩, by simp,
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by dsimp [φ, E₁, E₂] at hφ0; linarith)⟩⟩
      · by_cases hφq : φ qHDV ≤ 0
        · exact ⟨qHDV, isMixedWardropUE_vec2_iff.mpr ⟨⟨hq_pos.le, le_rfl⟩,
            mul_nonpos_of_nonneg_of_nonpos hq_pos.le hφq, by simp⟩⟩
        · push Not at hφ0 hφq
          have hE₁_cont : ContinuousOn E₁ (Set.Ici 0) :=
            continuousOn_setIntegral_shift ht₁_cont continuous_id (fun _ hα ↦ hα) hqCRV p
          have hE₂_cont : ContinuousOn E₂ (Set.Ici 0) :=
            continuousOn_setIntegral_shift ht₂_cont (by fun_prop : Continuous fun α : ℝ ↦ 1 - α)
              (fun _ hα ↦ ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩) hqCRV p
          obtain ⟨u₀, hu₀, hφu₀⟩ := intermediate_value_Icc hq_pos.le
            ((hE₁_cont.mono fun _ (hu : _ ∈ Set.Icc 0 qHDV) ↦ mem_Ici.mpr hu.1).sub
              (hE₂_cont.comp (by fun_prop : Continuous fun u : ℝ ↦ qHDV - u).continuousOn
                fun _ (hu : _ ∈ Set.Icc 0 qHDV) ↦ mem_Ici.mpr (sub_nonneg.mpr hu.2)))
            ⟨hφ0.le, hφq.le⟩
          have hneg : expectedRoute2Delay t₂ qCRV p (qHDV - u₀) -
              expectedRoute1Delay t₁ qCRV p u₀ = 0 := by dsimp [φ, E₁, E₂] at hφu₀; linarith
          exact ⟨u₀, isMixedWardropUE_vec2_iff.mpr ⟨hu₀,
            by dsimp [φ, E₁, E₂] at hφu₀; rw [hφu₀, mul_zero], by rw [hneg, mul_zero]⟩⟩
    obtain ⟨u, hu⟩ := hex
    exact ⟨vec2 u (qHDV - u), hu, fun h' hh' ↦ huniq h' _ hh' hu⟩

/-- Uniqueness characterization of the induced mixed Wardrop user equilibrium under strict
monotonicity on `Set.Ici 0`. -/
theorem isMixedWardropUE_iff_eq_of_mem {qHDV qCRV : ℝ} (hqHDV : 0 ≤ qHDV) (hqCRV : 0 ≤ qCRV)
    {t₁ t₂ : ℝ → ℝ} (ht₁_cont : ContinuousOn t₁ (Set.Ici 0))
    (ht₂_cont : ContinuousOn t₂ (Set.Ici 0)) (ht₁_mono : StrictMonoOn t₁ (Set.Ici 0))
    (ht₂_mono : StrictMonoOn t₂ (Set.Ici 0)) {p : Measure ℝ} (hp : IsFleetMixMeasure p)
    {h₀ h : EuclideanSpace ℝ (Fin 2)} (hue : IsMixedWardropUE qHDV qCRV t₁ t₂ p h₀) :
    IsMixedWardropUE qHDV qCRV t₁ t₂ p h ↔ h = h₀ := by
  obtain ⟨_, _, huniq⟩ :=
    existsUnique_isMixedWardropUE hqHDV hqCRV ht₁_cont ht₂_cont ht₁_mono ht₂_mono hp
  exact ⟨fun hh ↦ (huniq h hh).trans (huniq h₀ hue).symm, fun heq ↦ heq ▸ hue⟩

/-- Expected total travel time experienced by human drivers `h` on two independent routes under
mixed fleet strategy `p`. -/
noncomputable def expectedHDVTravelTime (qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  h.ofLp 0 * expectedRoute1Delay t₁ qCRV p (h.ofLp 0) +
    h.ofLp 1 * expectedRoute2Delay t₂ qCRV p (h.ofLp 1)
theorem expectedHDVTravelTime_def (qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : expectedHDVTravelTime qCRV t₁ t₂ p h =
      h.ofLp 0 * expectedRoute1Delay t₁ qCRV p (h.ofLp 0) +
        h.ofLp 1 * expectedRoute2Delay t₂ qCRV p (h.ofLp 1) := rfl

@[simp] theorem expectedHDVTravelTime_dirac {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (qCRV : ℝ) (t₁ t₂ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    expectedHDVTravelTime qCRV t₁ t₂ (Measure.dirac α) h =
      totalTravelTime (indepLinkDelayVec ![t₁, t₂]) h
        (h + vec2 (α * qCRV) ((1 - α) * qCRV)) := by
  simp [expectedHDVTravelTime_def, hα, totalTravelTime_eq_sum, Fin.sum_univ_two]

@[simp] theorem expectedHDVTravelTime_cornerMixMeasure {k : ℝ} (hk : k ∈ Set.Icc 0 1)
    (qCRV : ℝ) (t₁ t₂ : ℝ → ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    expectedHDVTravelTime qCRV t₁ t₂ (cornerMixMeasure k) h =
      h.ofLp 0 * (k * t₁ (h.ofLp 0) + (1 - k) * t₁ (h.ofLp 0 + qCRV)) +
        h.ofLp 1 * (k * t₂ (h.ofLp 1 + qCRV) + (1 - k) * t₂ (h.ofLp 1)) := by
  simp [expectedHDVTravelTime_def, hk]

/-- Under malicious weights `(-1, 0)`, `expectedHDVTravelTime` equals the negated expected value of
`fleetObj (-1) 0`. -/
theorem expectedHDVTravelTime_eq_neg_setIntegral_fleetObj
    {t₁ t₂ : ℝ → ℝ} (ht₁ : ContinuousOn t₁ (Set.Ici 0)) (ht₂ : ContinuousOn t₂ (Set.Ici 0))
    {qCRV : ℝ} (hq : 0 ≤ qCRV) {h : EuclideanSpace ℝ (Fin 2)} (hh : IsNonnegFlow h)
    (p : Measure ℝ) [IsFiniteMeasure p] :
    expectedHDVTravelTime qCRV t₁ t₂ p h =
      -∫ α in Set.Icc 0 1, fleetObj (-1) 0 (indepLinkDelayVec ![t₁, t₂]) h
        (vec2 (α * qCRV) ((1 - α) * qCRV)) ∂p := by
  have hi1 := (integrableOn_route1Delay ht₁ (hh 0) hq p).const_mul (h.ofLp 0)
  have hi2 := (integrableOn_route2Delay ht₂ (hh 1) hq p).const_mul (h.ofLp 1)
  have heq : (fun α ↦ fleetObj (-1) 0 (indepLinkDelayVec ![t₁, t₂]) h
        (vec2 (α * qCRV) ((1 - α) * qCRV))) =
      fun α ↦ -(h.ofLp 0 * t₁ (h.ofLp 0 + α * qCRV) +
        h.ofLp 1 * t₂ (h.ofLp 1 + (1 - α) * qCRV)) := by
    ext α; simp [fleetObj_malicious, totalTravelTime_eq_sum, Fin.sum_univ_two]
  rw [heq, integral_neg, neg_neg, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    expectedHDVTravelTime_def, expectedRoute1Delay_def, expectedRoute2Delay_def]

/-- Malicious mixed Stackelberg equilibrium on two independent routes: `p` is a valid fleet mixture,
`h` is an induced mixed Wardrop equilibrium under `p`, and `(p, h)` maximizes expected HDV travel
time across all valid mixtures `p'` and induced equilibria `h'`. -/
def IsMaliciousStackelbergEq (qHDV qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsFleetMixMeasure p ∧ IsMixedWardropUE qHDV qCRV t₁ t₂ p h ∧
    ∀ p' h', IsFleetMixMeasure p' → IsMixedWardropUE qHDV qCRV t₁ t₂ p' h' →
      expectedHDVTravelTime qCRV t₁ t₂ p' h' ≤ expectedHDVTravelTime qCRV t₁ t₂ p h
theorem isMaliciousStackelbergEq_def (qHDV qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : IsMaliciousStackelbergEq qHDV qCRV t₁ t₂ p h =
      (IsFleetMixMeasure p ∧ IsMixedWardropUE qHDV qCRV t₁ t₂ p h ∧
        ∀ p' h', IsFleetMixMeasure p' → IsMixedWardropUE qHDV qCRV t₁ t₂ p' h' →
          expectedHDVTravelTime qCRV t₁ t₂ p' h' ≤ expectedHDVTravelTime qCRV t₁ t₂ p h) := rfl
@[simp, grind =] theorem isMaliciousStackelbergEq_iff {qHDV qCRV : ℝ} {t₁ t₂ : ℝ → ℝ}
    {p : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)} :
    IsMaliciousStackelbergEq qHDV qCRV t₁ t₂ p h ↔
      IsFleetMixMeasure p ∧ IsMixedWardropUE qHDV qCRV t₁ t₂ p h ∧
        ∀ p' h', IsFleetMixMeasure p' → IsMixedWardropUE qHDV qCRV t₁ t₂ p' h' →
          expectedHDVTravelTime qCRV t₁ t₂ p' h' ≤ expectedHDVTravelTime qCRV t₁ t₂ p h := Iff.rfl

/-- Simultaneous Wardrop–Nash equilibrium with mixed malicious fleet strategy `p` and pure HDV
route flow `h`: `h` is a mixed Wardrop equilibrium against `p`, and `p` maximizes expected HDV
travel time against `h` over all `IsFleetMixMeasure p'`. -/
def IsMixedFleetPureHDVNashEq (qHDV qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsFleetMixMeasure p ∧ IsMixedWardropUE qHDV qCRV t₁ t₂ p h ∧
    ∀ p', IsFleetMixMeasure p' →
      expectedHDVTravelTime qCRV t₁ t₂ p' h ≤ expectedHDVTravelTime qCRV t₁ t₂ p h
theorem isMixedFleetPureHDVNashEq_def (qHDV qCRV : ℝ) (t₁ t₂ : ℝ → ℝ)
    (p : Measure ℝ) (h : EuclideanSpace ℝ (Fin 2)) :
    IsMixedFleetPureHDVNashEq qHDV qCRV t₁ t₂ p h =
      (IsFleetMixMeasure p ∧ IsMixedWardropUE qHDV qCRV t₁ t₂ p h ∧
        ∀ p', IsFleetMixMeasure p' →
          expectedHDVTravelTime qCRV t₁ t₂ p' h ≤ expectedHDVTravelTime qCRV t₁ t₂ p h) := rfl
@[simp, grind =] theorem isMixedFleetPureHDVNashEq_iff {qHDV qCRV : ℝ} {t₁ t₂ : ℝ → ℝ}
    {p : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)} :
    IsMixedFleetPureHDVNashEq qHDV qCRV t₁ t₂ p h ↔
      IsFleetMixMeasure p ∧ IsMixedWardropUE qHDV qCRV t₁ t₂ p h ∧
        ∀ p', IsFleetMixMeasure p' →
          expectedHDVTravelTime qCRV t₁ t₂ p' h ≤ expectedHDVTravelTime qCRV t₁ t₂ p h := Iff.rfl
end MixedStrategies

/-! ### 3. Boundary support of optimal malicious Stackelberg routing -/
section BoundarySupport

private lemma strict_secant_shift_of_Ioo_ne_zero {t w : ℝ → ℝ}
    (ht_cont : ContinuousOn t (Set.Ici 0)) (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t)
    (hw_cont : Continuous w) (hw_Icc : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w α ∧ w α ≤ 1)
    (hw_Ioo : ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 < w α ∧ w α < 1)
    {a qCRV : ℝ} (ha : 0 ≤ a) (hq : 0 < qCRV)
    {p : Measure ℝ} (hp : IsFleetMixMeasure p) (hp_int : p (Set.Ioo 0 1) ≠ 0) :
    ∫ α in Set.Icc 0 1, t (a + w α * qCRV) ∂p <
      (1 - ∫ α in Set.Icc 0 1, w α ∂p) * t a + (∫ α in Set.Icc 0 1, w α ∂p) * t (a + qCRV) := by
  have hprob := hp.1
  have htw_cont : ContinuousOn (fun α ↦ t (a + w α * qCRV)) (Set.Icc 0 1) :=
    ht_cont.comp (by fun_prop : Continuous fun α ↦ a + w α * qCRV).continuousOn
      fun α (hα : α ∈ Set.Icc 0 1) ↦
        mem_Ici.mpr (add_nonneg ha (mul_nonneg (hw_Icc α hα).1 hq.le))
  have hint_tw := htw_cont.integrableOn_Icc (μ := p)
  have hint_w : IntegrableOn w (Set.Icc 0 1) p := hw_cont.integrableOn_Icc
  have hint_1w : IntegrableOn (fun α ↦ 1 - w α) (Set.Icc 0 1) p :=
    (by fun_prop : Continuous fun α ↦ 1 - w α).integrableOn_Icc
  let s : ℝ → ℝ := fun α ↦ (1 - w α) * t a + w α * t (a + qCRV)
  have hs_int : IntegrableOn s (Set.Icc 0 1) p :=
    (hint_1w.mul_const (t a)).add (hint_w.mul_const (t (a + qCRV)))
  have hs_val : ∫ α in Set.Icc 0 1, s α ∂p =
      (1 - ∫ α in Set.Icc 0 1, w α ∂p) * t a + (∫ α in Set.Icc 0 1, w α ∂p) * t (a + qCRV) := by
    dsimp only [s]
    rw [integral_add (hint_1w.mul_const _) (hint_w.mul_const _), integral_mul_const,
      integral_mul_const, integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := w)
        continuousOn_const.integrableOn_Icc hint_w, setIntegral_const, hp.measureReal_Icc, one_smul]
  have hg_pos := setIntegral_pos_of_pos_on_Ioo (g := fun α ↦ s α - t (a + w α * qCRV)) hp_int
    ((by fun_prop : Continuous s).continuousOn.sub htw_cont)
    (fun α hα ↦ by
      have hle := ht_conv.convexOn.2 (mem_Ici.mpr ha) (mem_Ici.mpr (add_nonneg ha hq.le))
        (sub_nonneg.mpr (hw_Icc α hα).2) (hw_Icc α hα).1 (sub_add_cancel 1 (w α))
      simp only [smul_eq_mul] at hle
      rw [show (1 - w α) * a + w α * (a + qCRV) = a + w α * qCRV by ring] at hle
      dsimp only [s]; linarith)
    (fun α hα ↦ by
      have hlt := ht_conv.2 (mem_Ici.mpr ha) (mem_Ici.mpr (add_nonneg ha hq.le))
        (by linarith : a ≠ a + qCRV) (sub_pos.mpr (hw_Ioo α hα).2) (hw_Ioo α hα).1
        (sub_add_cancel 1 (w α))
      simp only [smul_eq_mul] at hlt
      rw [show (1 - w α) * a + w α * (a + qCRV) = a + w α * qCRV by ring] at hlt
      dsimp only [s]; linarith)
  rw [integral_sub hs_int hint_tw, hs_val] at hg_pos; linarith

private lemma exists_corner_eq_and_gt_of_expectedDelay_eq {t₁ t₂ : ℝ → ℝ}
    (ht₁_cont : ContinuousOn t₁ (Set.Ici 0)) (ht₂_cont : ContinuousOn t₂ (Set.Ici 0))
    (ht₁_mono : StrictMonoOn t₁ (Set.Ici 0)) (ht₂_mono : StrictMonoOn t₂ (Set.Ici 0))
    (ht₁_conv : StrictConvexOn ℝ (Set.Ici 0) t₁) (ht₂_conv : StrictConvexOn ℝ (Set.Ici 0) t₂)
    {h₁ h₂ qCRV : ℝ} (hh₁ : 0 ≤ h₁) (hh₂ : 0 ≤ h₂) (hq : 0 < qCRV)
    {p : Measure ℝ} (hp : IsFleetMixMeasure p) (hp_int : p (Set.Ioo 0 1) ≠ 0)
    (heq : expectedRoute1Delay t₁ qCRV p h₁ = expectedRoute2Delay t₂ qCRV p h₂) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1,
      expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) h₁ =
        expectedRoute2Delay t₂ qCRV (cornerMixMeasure k) h₂ ∧
      expectedRoute1Delay t₁ qCRV p h₁ < expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) h₁ := by
  have hprob := hp.1; let m := ∫ α in Set.Icc 0 1, α ∂p
  have hm_pos : 0 < m := setIntegral_pos_of_pos_on_Ioo hp_int continuousOn_id
    (fun _ hα ↦ hα.1) (fun _ hα ↦ hα.1)
  have h1m_eq : ∫ α in Set.Icc 0 1, (1 - α) ∂p = 1 - m := by
    rw [integral_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun α : ℝ ↦ α)
      continuousOn_const.integrableOn_Icc continuous_id.integrableOn_Icc,
      setIntegral_const, hp.measureReal_Icc, one_smul]
  have hm_lt1 : m < 1 := by
    linarith [setIntegral_pos_of_pos_on_Ioo (g := fun α ↦ 1 - α) hp_int
      (by fun_prop : Continuous fun α : ℝ ↦ 1 - α).continuousOn
      (fun _ hα ↦ sub_nonneg.mpr hα.2) (fun _ hα ↦ sub_pos.mpr hα.2)]
  have ht1_sec := strict_secant_shift_of_Ioo_ne_zero ht₁_cont ht₁_conv
    (by fun_prop : Continuous fun α : ℝ ↦ α) (fun _ hα ↦ hα) (fun _ hα ↦ hα) hh₁ hq hp hp_int
  have ht2_sec := strict_secant_shift_of_Ioo_ne_zero ht₂_cont ht₂_conv
    (by fun_prop : Continuous fun α : ℝ ↦ 1 - α)
    (fun _ hα ↦ ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩)
    (fun _ hα ↦ ⟨sub_pos.mpr hα.2, by linarith [hα.1]⟩) hh₂ hq hp hp_int
  rw [← expectedRoute1Delay_def] at ht1_sec
  rw [← expectedRoute2Delay_def, h1m_eq, sub_sub_cancel] at ht2_sec
  have ht1_low : t₁ h₁ ≤ expectedRoute1Delay t₁ qCRV p h₁ :=
    (setIntegral_mem_Icc_of_mapsTo hp (integrableOn_route1Delay ht₁_cont hh₁ hq.le p) fun α hα ↦
      ⟨ht₁_mono.monotoneOn (mem_Ici.mpr hh₁)
        (mem_Ici.mpr (add_nonneg hh₁ (mul_nonneg hα.1 hq.le))) (by nlinarith [hα.1]),
       ht₁_mono.monotoneOn (mem_Ici.mpr (add_nonneg hh₁ (mul_nonneg hα.1 hq.le)))
        (mem_Ici.mpr (add_nonneg hh₁ hq.le)) (by nlinarith [hα.2])⟩).1
  have ht2_low : t₂ h₂ ≤ expectedRoute2Delay t₂ qCRV p h₂ :=
    (setIntegral_mem_Icc_of_mapsTo hp (integrableOn_route2Delay ht₂_cont hh₂ hq.le p) fun α hα ↦
      ⟨ht₂_mono.monotoneOn (mem_Ici.mpr hh₂)
        (mem_Ici.mpr (add_nonneg hh₂ (mul_nonneg (sub_nonneg.mpr hα.2) hq.le)))
        (by nlinarith [hα.2]),
       ht₂_mono.monotoneOn (mem_Ici.mpr (add_nonneg hh₂ (mul_nonneg (sub_nonneg.mpr hα.2) hq.le)))
        (mem_Ici.mpr (add_nonneg hh₂ hq.le)) (by nlinarith [hα.1])⟩).1
  have hinc1 := ht₁_mono (mem_Ici.mpr hh₁) (mem_Ici.mpr (by linarith)) (lt_add_of_pos_right h₁ hq)
  have hinc2 := ht₂_mono (mem_Ici.mpr hh₂) (mem_Ici.mpr (by linarith)) (lt_add_of_pos_right h₂ hq)
  have hE1_lt : expectedRoute1Delay t₁ qCRV p h₁ < t₁ (h₁ + qCRV) := ht1_sec.trans (by nlinarith)
  have hE2_lt : expectedRoute2Delay t₂ qCRV p h₂ < t₂ (h₂ + qCRV) := ht2_sec.trans (by nlinarith)
  let num := t₁ (h₁ + qCRV) - t₂ h₂
  let den := (t₁ (h₁ + qCRV) - t₁ h₁) + (t₂ (h₂ + qCRV) - t₂ h₂)
  have hden_pos : 0 < den := by dsimp only [den]; linarith
  let k := num / den
  have hk_Ioo : k ∈ Set.Ioo (0 : ℝ) 1 := ⟨div_pos (by dsimp only [num]; linarith) hden_pos,
    (div_lt_one hden_pos).mpr (by dsimp only [num, den]; linarith)⟩
  have hk_Icc := Ioo_subset_Icc_self hk_Ioo
  have hcorner_eq : expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) h₁ =
      expectedRoute2Delay t₂ qCRV (cornerMixMeasure k) h₂ := by
    rw [expectedRoute1Delay_cornerMixMeasure hk_Icc, expectedRoute2Delay_cornerMixMeasure hk_Icc]
    dsimp only [k, num, den]; field_simp [hden_pos.ne']; ring
  refine ⟨k, hk_Ioo, hcorner_eq, ?_⟩
  rcases le_total k (1 - m) with hkm | hmk
  · rw [expectedRoute1Delay_cornerMixMeasure hk_Icc]; exact ht1_sec.trans_le (by nlinarith)
  · rw [hcorner_eq, expectedRoute2Delay_cornerMixMeasure hk_Icc, heq]
    exact ht2_sec.trans_le (by nlinarith)

private lemma add_const_strict_props {t : ℝ → ℝ} (ht_cont : ContinuousOn t (Set.Ici 0))
    (ht_mono : StrictMonoOn t (Set.Ici 0)) (ht_conv : StrictConvexOn ℝ (Set.Ici 0) t) (τ : ℝ) :
    ContinuousOn (fun x ↦ t x + τ) (Set.Ici 0) ∧ StrictMonoOn (fun x ↦ t x + τ) (Set.Ici 0) ∧
      StrictConvexOn ℝ (Set.Ici 0) (fun x ↦ t x + τ) := by
  refine ⟨ht_cont.add continuousOn_const,
    fun x hx y hy hxy ↦ by dsimp only; linarith [ht_mono hx hy hxy],
    ⟨convex_Ici 0, fun x hx y hy hne a b ha hb hab ↦ ?_⟩⟩
  have hlt := ht_conv.2 hx hy hne ha hb hab
  simp only [smul_eq_mul] at hlt ⊢
  linarith [show a * τ + b * τ = τ by linear_combination τ * hab]

/-- If `0 < qHDV`, `0 < qCRV`, `t₁` and `t₂` are continuous, strictly increasing, and strictly
convex on `Set.Ici 0`, and `IsFleetMixMeasure p` assigns nonzero mass to `Set.Ioo 0 1`, then for
the induced equilibrium `h` there exists `k ∈ Set.Ioo 0 1` such that `cornerMixMeasure k` induces
the same equilibrium `h` with strictly larger expected HDV total travel time. -/
theorem exists_cornerMixMeasure_strict_dominates {qHDV qCRV : ℝ}
    (hqHDV : 0 < qHDV) (hqCRV : 0 < qCRV) {t₁ t₂ : ℝ → ℝ}
    (ht₁_cont : ContinuousOn t₁ (Set.Ici 0)) (ht₂_cont : ContinuousOn t₂ (Set.Ici 0))
    (ht₁_mono : StrictMonoOn t₁ (Set.Ici 0)) (ht₂_mono : StrictMonoOn t₂ (Set.Ici 0))
    (ht₁_conv : StrictConvexOn ℝ (Set.Ici 0) t₁) (ht₂_conv : StrictConvexOn ℝ (Set.Ici 0) t₂)
    {p : Measure ℝ} (hp : IsFleetMixMeasure p) (hp_int : p (Set.Ioo 0 1) ≠ 0)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : IsMixedWardropUE qHDV qCRV t₁ t₂ p h) :
    ∃ k ∈ Set.Ioo (0 : ℝ) 1, IsMixedWardropUE qHDV qCRV t₁ t₂ (cornerMixMeasure k) h ∧
      expectedHDVTravelTime qCRV t₁ t₂ p h <
        expectedHDVTravelTime qCRV t₁ t₂ (cornerMixMeasure k) h := by
  have hprob := hp.1; obtain ⟨⟨hh0_ge, hh1_ge⟩, hsum, _⟩ := feasible_fin2_eq hh.1
  let E₁ := expectedRoute1Delay t₁ qCRV p (h.ofLp 0)
  let E₂ := expectedRoute2Delay t₂ qCRV p (h.ofLp 1)
  let τ₁ := max 0 (E₂ - E₁); let τ₂ := max 0 (E₁ - E₂)
  obtain ⟨ht₁'_cont, ht₁'_mono, ht₁'_conv⟩ := add_const_strict_props ht₁_cont ht₁_mono ht₁_conv τ₁
  obtain ⟨ht₂'_cont, ht₂'_mono, ht₂'_conv⟩ := add_const_strict_props ht₂_cont ht₂_mono ht₂_conv τ₂
  have hs1 : expectedRoute1Delay (fun x ↦ t₁ x + τ₁) qCRV p (h.ofLp 0) = E₁ + τ₁ := by
    rw [expectedRoute1Delay_def, integral_add (integrableOn_route1Delay ht₁_cont hh0_ge hqCRV.le p)
      continuousOn_const.integrableOn_Icc, setIntegral_const, hp.measureReal_Icc, one_smul,
      ← expectedRoute1Delay_def]
  have hs2 : expectedRoute2Delay (fun x ↦ t₂ x + τ₂) qCRV p (h.ofLp 1) = E₂ + τ₂ := by
    rw [expectedRoute2Delay_def, integral_add (integrableOn_route2Delay ht₂_cont hh1_ge hqCRV.le p)
      continuousOn_const.integrableOn_Icc, setIntegral_const, hp.measureReal_Icc, one_smul,
      ← expectedRoute2Delay_def]
  have heq_shift : expectedRoute1Delay (fun x ↦ t₁ x + τ₁) qCRV p (h.ofLp 0) =
      expectedRoute2Delay (fun x ↦ t₂ x + τ₂) qCRV p (h.ofLp 1) := by
    rw [hs1, hs2]; dsimp only [τ₁, τ₂]; rcases le_total E₁ E₂ with hle | hle
    · rw [max_eq_right (sub_nonneg.mpr hle), max_eq_left (sub_nonpos.mpr hle)]; ring
    · rw [max_eq_left (sub_nonpos.mpr hle), max_eq_right (sub_nonneg.mpr hle)]; ring
  obtain ⟨k, hk_Ioo, hcorner_eq, hlt⟩ := exists_corner_eq_and_gt_of_expectedDelay_eq
    ht₁'_cont ht₂'_cont ht₁'_mono ht₂'_mono ht₁'_conv ht₂'_conv hh0_ge hh1_ge hqCRV hp hp_int
    heq_shift
  have hk_Icc := Ioo_subset_Icc_self hk_Ioo
  have hck1 : expectedRoute1Delay (fun x ↦ t₁ x + τ₁) qCRV (cornerMixMeasure k) (h.ofLp 0) =
      expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) (h.ofLp 0) + τ₁ := by
    rw [expectedRoute1Delay_cornerMixMeasure hk_Icc,
      expectedRoute1Delay_cornerMixMeasure hk_Icc]; ring
  have hck2 : expectedRoute2Delay (fun x ↦ t₂ x + τ₂) qCRV (cornerMixMeasure k) (h.ofLp 1) =
      expectedRoute2Delay t₂ qCRV (cornerMixMeasure k) (h.ofLp 1) + τ₂ := by
    rw [expectedRoute2Delay_cornerMixMeasure hk_Icc,
      expectedRoute2Delay_cornerMixMeasure hk_Icc]; ring
  have hlt1 : E₁ < expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) (h.ofLp 0) := by linarith
  have hlt2 : E₂ < expectedRoute2Delay t₂ qCRV (cornerMixMeasure k) (h.ofLp 1) := by linarith
  refine ⟨k, hk_Ioo, ⟨hh.1,
    fun hp0 ↦ by linarith [max_eq_left (sub_nonpos.mpr (hh.2.1 hp0)), le_max_left 0 (E₂ - E₁)],
    fun hp1 ↦ by linarith [max_eq_left (sub_nonpos.mpr (hh.2.2 hp1)), le_max_left 0 (E₁ - E₂)]⟩, ?_⟩
  rw [expectedHDVTravelTime_def, expectedHDVTravelTime_def]; dsimp only [E₁, E₂] at hlt1 hlt2
  rcases eq_or_lt_of_le hh0_ge with hh0_eq | hh0_pos <;> nlinarith

/-- Every optimal malicious Stackelberg routing measure on two independent routes with `0 < qHDV`,
`0 < qCRV`, and continuous, strictly increasing, strictly convex delays `t₁, t₂` assigns zero mass
to `Set.Ioo 0 1` and coincides with `cornerMixMeasure k` for some `k ∈ Set.Icc 0 1`. -/
theorem isMaliciousStackelbergEq_supported_on_corners {qHDV qCRV : ℝ}
    (hqHDV : 0 < qHDV) (hqCRV : 0 < qCRV) {t₁ t₂ : ℝ → ℝ}
    (ht₁_cont : ContinuousOn t₁ (Set.Ici 0)) (ht₂_cont : ContinuousOn t₂ (Set.Ici 0))
    (ht₁_mono : StrictMonoOn t₁ (Set.Ici 0)) (ht₂_mono : StrictMonoOn t₂ (Set.Ici 0))
    (ht₁_conv : StrictConvexOn ℝ (Set.Ici 0) t₁) (ht₂_conv : StrictConvexOn ℝ (Set.Ici 0) t₂)
    {p : Measure ℝ} {h : EuclideanSpace ℝ (Fin 2)}
    (heq : IsMaliciousStackelbergEq qHDV qCRV t₁ t₂ p h) :
    p (Set.Ioo 0 1) = 0 ∧ ∃ k ∈ Set.Icc (0 : ℝ) 1, p = cornerMixMeasure k := by
  have hIoo : p (Set.Ioo 0 1) = 0 := by
    by_contra hp_int
    obtain ⟨k, hk_Ioo, hue_k, hlt⟩ := exists_cornerMixMeasure_strict_dominates
      hqHDV hqCRV ht₁_cont ht₂_cont ht₁_mono ht₂_mono ht₁_conv ht₂_conv heq.1 hp_int heq.2.1
    exact hlt.not_ge (heq.2.2 (cornerMixMeasure k) h
      (isFleetMixMeasure_cornerMixMeasure (Ioo_subset_Icc_self hk_Ioo)) hue_k)
  obtain ⟨hk, hp_eq⟩ := heq.1.eq_cornerMixMeasure_of_measure_Ioo_eq_zero hIoo
  exact ⟨hIoo, (p {0}).toReal, hk, hp_eq⟩

/-- Existence of an optimal malicious mixed Stackelberg equilibrium on two independent routes under
`0 < qHDV`, `0 < qCRV`, and continuous, strictly increasing, strictly convex route delays. -/
theorem exists_isMaliciousStackelbergEq {qHDV qCRV : ℝ}
    (hqHDV : 0 < qHDV) (hqCRV : 0 < qCRV) {t₁ t₂ : ℝ → ℝ}
    (ht₁_cont : ContinuousOn t₁ (Set.Ici 0)) (ht₂_cont : ContinuousOn t₂ (Set.Ici 0))
    (ht₁_mono : StrictMonoOn t₁ (Set.Ici 0)) (ht₂_mono : StrictMonoOn t₂ (Set.Ici 0))
    (ht₁_conv : StrictConvexOn ℝ (Set.Ici 0) t₁) (ht₂_conv : StrictConvexOn ℝ (Set.Ici 0) t₂) :
    ∃ p h, IsMaliciousStackelbergEq qHDV qCRV t₁ t₂ p h := by
  let t₁' : ℝ → ℝ := fun z ↦ t₁ (max z 0); let t₂' : ℝ → ℝ := fun z ↦ t₂ (max z 0)
  have hc1 : Continuous t₁' := continuousOn_univ.mp <| ht₁_cont.comp
    (by fun_prop : Continuous fun z : ℝ ↦ max z 0).continuousOn fun z _ ↦ le_max_right z 0
  have hc2 : Continuous t₂' := continuousOn_univ.mp <| ht₂_cont.comp
    (by fun_prop : Continuous fun z : ℝ ↦ max z 0).continuousOn fun z _ ↦ le_max_right z 0
  let L₁ : ℝ × ℝ → ℝ := fun x ↦ x.1 * t₁' x.2 + (1 - x.1) * t₁' (x.2 + qCRV)
  let L₂ : ℝ × ℝ → ℝ := fun x ↦ x.1 * t₂' (qHDV - x.2 + qCRV) + (1 - x.1) * t₂' (qHDV - x.2)
  have hL₁_cont : Continuous L₁ := (continuous_fst.mul (hc1.comp continuous_snd)).add
    ((by fun_prop : Continuous fun x : ℝ × ℝ ↦ 1 - x.1).mul
      (hc1.comp (by fun_prop : Continuous fun x : ℝ × ℝ ↦ x.2 + qCRV)))
  have hL₂_cont : Continuous L₂ := (continuous_fst.mul
      (hc2.comp (by fun_prop : Continuous fun x : ℝ × ℝ ↦ qHDV - x.2 + qCRV))).add
    ((by fun_prop : Continuous fun x : ℝ × ℝ ↦ 1 - x.1).mul
      (hc2.comp (by fun_prop : Continuous fun x : ℝ × ℝ ↦ qHDV - x.2)))
  let B : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 qHDV
  let G : Set (ℝ × ℝ) := {x ∈ B | x.2 * (L₁ x - L₂ x) ≤ 0 ∧ (qHDV - x.2) * (L₂ x - L₁ x) ≤ 0}
  have hL_on_B : ∀ k u, (k, u) ∈ B →
      L₁ (k, u) = expectedRoute1Delay t₁ qCRV (cornerMixMeasure k) u ∧
        L₂ (k, u) = expectedRoute2Delay t₂ qCRV (cornerMixMeasure k) (qHDV - u) := by
    rintro k u ⟨hk, hu⟩; have hv : 0 ≤ qHDV - u := sub_nonneg.mpr hu.2
    rw [expectedRoute1Delay_cornerMixMeasure hk, expectedRoute2Delay_cornerMixMeasure hk]
    dsimp only [L₁, L₂, t₁', t₂']
    rw [max_eq_left hu.1, max_eq_left (add_nonneg hu.1 hqCRV.le),
      max_eq_left (add_nonneg hv hqCRV.le), max_eq_left hv]; exact ⟨rfl, rfl⟩
  have hG_iff : ∀ k u, (k, u) ∈ G ↔ k ∈ Set.Icc (0 : ℝ) 1 ∧
      IsMixedWardropUE qHDV qCRV t₁ t₂ (cornerMixMeasure k) (vec2 u (qHDV - u)) := by
    intro k u; rw [isMixedWardropUE_vec2_iff]
    refine ⟨fun ⟨hB, h1, h2⟩ ↦ ?_, fun ⟨hk, hu, h1, h2⟩ ↦ ?_⟩
    · obtain ⟨hL1, hL2⟩ := hL_on_B k u hB; exact ⟨hB.1, hB.2, hL1 ▸ hL2 ▸ h1, hL1 ▸ hL2 ▸ h2⟩
    · obtain ⟨hL1, hL2⟩ := hL_on_B k u ⟨hk, hu⟩
      exact ⟨⟨hk, hu⟩, hL1.symm ▸ hL2.symm ▸ h1, hL1.symm ▸ hL2.symm ▸ h2⟩
  have hG_compact : IsCompact G := by
    have hcl : IsClosed (B ∩ {x | x.2 * (L₁ x - L₂ x) ≤ 0} ∩
        {x | (qHDV - x.2) * (L₂ x - L₁ x) ≤ 0}) :=
      ((isClosed_Icc.prod isClosed_Icc).inter
        (isClosed_le (continuous_snd.mul (hL₁_cont.sub hL₂_cont)) continuous_const)).inter
        (isClosed_le ((by fun_prop : Continuous fun x : ℝ × ℝ ↦ qHDV - x.2).mul
          (hL₂_cont.sub hL₁_cont)) continuous_const)
    refine (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset ?_ fun _ hx ↦ hx.1
    convert hcl using 1; ext x; simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto
  obtain ⟨h₀, hh₀, _⟩ := existsUnique_isMixedWardropUE hqHDV.le hqCRV.le ht₁_cont ht₂_cont
    ht₁_mono ht₂_mono (isFleetMixMeasure_cornerMixMeasure (by norm_num : (0 : ℝ) ∈ Set.Icc 0 1))
  obtain ⟨_, _, hh₀_eq⟩ := feasible_fin2_eq hh₀.1
  let obj : ℝ × ℝ → ℝ := fun x ↦ x.2 * L₁ x + (qHDV - x.2) * L₂ x
  have hobj_cont : Continuous obj := (continuous_snd.mul hL₁_cont).add
    ((by fun_prop : Continuous fun x : ℝ × ℝ ↦ qHDV - x.2).mul hL₂_cont)
  obtain ⟨⟨k₀, u₀⟩, hk₀u₀, hmax⟩ := hG_compact.exists_isMaxOn
    ⟨(0, h₀.ofLp 0), (hG_iff 0 (h₀.ofLp 0)).mpr ⟨by norm_num, by rwa [← hh₀_eq]⟩⟩
    hobj_cont.continuousOn
  obtain ⟨hk₀, hue₀⟩ := (hG_iff k₀ u₀).mp hk₀u₀
  have hobj_eq : ∀ k u, (k, u) ∈ G →
      expectedHDVTravelTime qCRV t₁ t₂ (cornerMixMeasure k) (vec2 u (qHDV - u)) = obj (k, u) := by
    intro k u hG; obtain ⟨hL1, hL2⟩ := hL_on_B k u hG.1
    rw [expectedHDVTravelTime_def, vec2_ofLp_zero, vec2_ofLp_one, ← hL1, ← hL2]
  refine ⟨cornerMixMeasure k₀, vec2 u₀ (qHDV - u₀),
    isFleetMixMeasure_cornerMixMeasure hk₀, hue₀, fun p' h' hp' hh' ↦ ?_⟩
  obtain ⟨_, _, hh'_eq⟩ := feasible_fin2_eq hh'.1
  by_cases hp'_int : p' (Set.Ioo 0 1) = 0
  · obtain ⟨hk', hp'_eq⟩ := hp'.eq_cornerMixMeasure_of_measure_Ioo_eq_zero hp'_int
    have hG' := (hG_iff _ _).mpr ⟨hk', by rwa [← hp'_eq, ← hh'_eq]⟩
    rw [hp'_eq, hh'_eq, hobj_eq _ _ hG', hobj_eq _ _ hk₀u₀]; exact isMaxOn_iff.mp hmax _ hG'
  · obtain ⟨k', hk'_Ioo, hue_k', hlt⟩ := exists_cornerMixMeasure_strict_dominates
      hqHDV hqCRV ht₁_cont ht₂_cont ht₁_mono ht₂_mono ht₁_conv ht₂_conv hp' hp'_int hh'
    have hG' := (hG_iff k' (h'.ofLp 0)).mpr ⟨Ioo_subset_Icc_self hk'_Ioo, by rwa [← hh'_eq]⟩
    have hle := isMaxOn_iff.mp hmax _ hG'
    rw [← hobj_eq _ _ hG', ← hobj_eq _ _ hk₀u₀, ← hh'_eq] at hle; exact hlt.le.trans hle
end BoundarySupport

end Papers.arxiv_2506_22966
