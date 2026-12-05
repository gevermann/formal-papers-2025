/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Avitabile, Francesca Cavallini,
   Svetlana Dubinkina, Gabriel J. Lord, "Neural Field Equations with random data",
   arXiv:2505.16343, https://arxiv.org/abs/2505.16343. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2505_16343.Regularity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Prod

/-!
# Finite-Dimensional Noise Reduction and Parametric Problem (§5)

Formalizes Section 5 of *Neural Field Equations with random data* (`arXiv:2505.16343`,
`manuscript.tex:2248-2532` and `4950-4970`) under standard Lean axioms:

1. **Finite-dimensional noise (`def:finDimNoise`, `hyp:finDimNoise`)**: `IsFinDimNoise`,
   `IsFinDimNoiseF`, and `IsFinDimNoiseHyp` (requiring no external `[MeasurableSpace B]` on `B`).
2. **Joint parameter vector and product pushforward (`manuscript.tex:2391-2415`)**: `jointDim`,
   `jointParamEquiv`, `jointDomain`, `jointNoiseVec`, `jointNoiseCoord`, `jointNoiseMeasure`,
   `jointNoiseMeasure_eq_pi`, `iIndepFun_jointNoiseCoord`,
   `prodSubSigma_comap_eq_comap_jointNoiseVec`.
3. **Doob–Dynkin lifting and `lem:finDimNoise` (`manuscript.tex:2435-2450, 4950-4970`)**:
   `exists_stronglyMeasurable_comp_of_prodSubSigma_comap`, `finDimNoise_linear`,
   `finDimNoise_nonlinear`.
4. **Parametric problem (`prob:FiniteDimNRNF`) and `cor:uLRho` (`manuscript.tex:2491-2532`)**:
   `paramW`, `paramF`, `paramG`, `paramV`, `IsFiniteDimNRNFSolution`, `cor_uLRho_linear`,
   `cor_uLRho_nonlinear`.

## Source correspondence

* `def:finDimNoise` (`manuscript.tex:2275-2285`): `IsFinDimNoise`.
* `hyp:finDimNoise` (`manuscript.tex:2289-2362`): `IsFinDimNoiseF`, `IsFinDimNoiseHyp`.
* `lem:finDimNoise` (`manuscript.tex:2435-2449, 4950-4970`): `finDimNoise_linear`,
  `finDimNoise_nonlinear`.
* `prob:FiniteDimNRNF`, `eq:FinDimNRNFOp` (`manuscript.tex:2491-2506`): `paramW`, `paramF`,
  `paramG`, `paramV`, `IsFiniteDimNRNFSolution`.
* `cor:uLRho` (`manuscript.tex:2524-2532`): `cor_uLRho_linear`, `cor_uLRho_nonlinear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2505_16343

universe u

/-! ### Section 1: Finite-dimensional noise (`def:finDimNoise`, `hyp:finDimNoise`) -/

section FinDimNoiseDefs

/-- **`def:finDimNoise`**: `f : Ω → B` is an `m`-dimensional, `p`th-order, `B`-valued noise
with respect to independent measurable real coordinates `y : Fin m → Ω → ℝ` taking values in
`Γ k ⊆ ℝ`, when `f ∈ L^p(μ)` and `f(ω) = ftilde(y(ω))` for a strongly measurable map
`ftilde : (Fin m → ℝ) → B`. -/
def IsFinDimNoise {Ω B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup B]
    (μ : Measure Ω) (p : ℝ≥0∞) (m : ℕ) (Γ : Fin m → Set ℝ) (y : Fin m → Ω → ℝ) (f : Ω → B) :
    Prop :=
  (∀ k ω, y k ω ∈ Γ k) ∧ ProbabilityTheory.iIndepFun y μ ∧ (∀ k, Measurable (y k)) ∧ MemLp f p μ ∧
  ∃ ftilde : (Fin m → ℝ) → B, StronglyMeasurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ y k ω)

theorem isFinDimNoise_def {Ω B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup B]
    (μ : Measure Ω) (p : ℝ≥0∞) (m : ℕ) (Γ : Fin m → Set ℝ) (y : Fin m → Ω → ℝ) (f : Ω → B) :
    IsFinDimNoise μ p m Γ y f =
      ((∀ k ω, y k ω ∈ Γ k) ∧ ProbabilityTheory.iIndepFun y μ ∧ (∀ k, Measurable (y k)) ∧
       MemLp f p μ ∧ ∃ ftilde : (Fin m → ℝ) → B,
         StronglyMeasurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ y k ω)) := by rfl

@[simp, grind =] theorem isFinDimNoise_iff {Ω B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup B]
    (μ : Measure Ω) (p : ℝ≥0∞) (m : ℕ) (Γ : Fin m → Set ℝ) (y : Fin m → Ω → ℝ) (f : Ω → B) :
    IsFinDimNoise μ p m Γ y f ↔
      ((∀ k ω, y k ω ∈ Γ k) ∧ ProbabilityTheory.iIndepFun y μ ∧ (∀ k, Measurable (y k)) ∧
       MemLp f p μ ∧ ∃ ftilde : (Fin m → ℝ) → B,
         StronglyMeasurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ y k ω)) := by exact Iff.rfl

section Projections

variable {Ω B : Type*} [MeasurableSpace Ω] [NormedAddCommGroup B]
  {μ : Measure Ω} {p : ℝ≥0∞} {m : ℕ} {Γ : Fin m → Set ℝ} {y : Fin m → Ω → ℝ} {f : Ω → B}

theorem IsFinDimNoise.mem_domain (h : IsFinDimNoise μ p m Γ y f) (k : Fin m) (ω : Ω) :
    y k ω ∈ Γ k := h.1 k ω

theorem IsFinDimNoise.iIndepFun (h : IsFinDimNoise μ p m Γ y f) :
    ProbabilityTheory.iIndepFun y μ := h.2.1

theorem IsFinDimNoise.measurable_coord (h : IsFinDimNoise μ p m Γ y f) (k : Fin m) :
    Measurable (y k) := h.2.2.1 k

theorem IsFinDimNoise.measurable_vec (h : IsFinDimNoise μ p m Γ y f) :
    Measurable (fun ω k ↦ y k ω) := measurable_pi_iff.mpr h.measurable_coord

theorem IsFinDimNoise.comap_le (h : IsFinDimNoise μ p m Γ y f) :
    MeasurableSpace.comap (fun ω k ↦ y k ω) inferInstance ≤ ‹MeasurableSpace Ω› :=
  h.measurable_vec.comap_le

theorem IsFinDimNoise.memLp (h : IsFinDimNoise μ p m Γ y f) : MemLp f p μ := h.2.2.2.1

theorem IsFinDimNoise.aestronglyMeasurable (h : IsFinDimNoise μ p m Γ y f) :
    IsStrongRandomVariable μ f := h.memLp.aestronglyMeasurable

theorem IsFinDimNoise.exists_factorization (h : IsFinDimNoise μ p m Γ y f) :
    ∃ ftilde : (Fin m → ℝ) → B, StronglyMeasurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ y k ω) :=
  h.2.2.2.2

theorem IsFinDimNoise.stronglyMeasurable_comap (h : IsFinDimNoise μ p m Γ y f) :
    StronglyMeasurable[MeasurableSpace.comap (fun ω k ↦ y k ω) inferInstance] f := by
  obtain ⟨ftilde, hftilde_sm, hfeq⟩ := h.exists_factorization
  rw [hfeq]; exact hftilde_sm.comp_measurable (measurable_iff_comap_le.mpr le_rfl)

theorem IsFinDimNoise.measurable_comap_borel (h : IsFinDimNoise μ p m Γ y f) :
    @Measurable Ω B (MeasurableSpace.comap (fun ω k ↦ y k ω) inferInstance) (borel B) f := by
  obtain ⟨ftilde, hftilde_sm, hfeq⟩ := h.exists_factorization
  let _ : MeasurableSpace B := borel B; have _ : BorelSpace B := ⟨rfl⟩
  rw [hfeq]; exact hftilde_sm.measurable.comp (measurable_iff_comap_le.mpr le_rfl)

theorem IsFinDimNoise.measurable_comap [MeasurableSpace B] [BorelSpace B]
    (h : IsFinDimNoise μ p m Γ y f) :
    Measurable[MeasurableSpace.comap (fun ω k ↦ y k ω) inferInstance] f := by
  obtain ⟨ftilde, hftilde_sm, hfeq⟩ := h.exists_factorization
  rw [hfeq]; exact hftilde_sm.measurable.comp (measurable_iff_comap_le.mpr le_rfl)

theorem IsFinDimNoise.of_ae_eq (h : IsFinDimNoise μ p m Γ y f) {g : Ω → B} (hg_ae : g =ᵐ[μ] f)
    {gtilde : (Fin m → ℝ) → B} (hgtilde_sm : StronglyMeasurable gtilde)
    (hg_eq : g = fun ω ↦ gtilde (fun k ↦ y k ω)) : IsFinDimNoise μ p m Γ y g :=
  ⟨h.mem_domain, h.iIndepFun, h.measurable_coord, h.memLp.ae_eq hg_ae.symm,
    gtilde, hgtilde_sm, hg_eq⟩

theorem IsFinDimNoise.of_ae_eq_of_stronglyMeasurable_comap
    [TopologicalSpace.IsCompletelyMetrizableSpace B] (h : IsFinDimNoise μ p m Γ y f) {g : Ω → B}
    (hg_ae : g =ᵐ[μ] f)
    (hg_sm : StronglyMeasurable[MeasurableSpace.comap (fun ω k ↦ y k ω) inferInstance] g) :
    IsFinDimNoise μ p m Γ y g := by
  have : Nonempty B := ⟨0⟩
  obtain ⟨gtilde, hgtilde_sm, hg_eq⟩ := hg_sm.exists_eq_measurable_comp
  exact h.of_ae_eq hg_ae hgtilde_sm hg_eq

theorem IsFinDimNoise.comp_continuousLinearMap [NormedSpace ℝ B] {B₂ : Type*}
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] (h : IsFinDimNoise μ p m Γ y f) (L : B →L[ℝ] B₂) :
    IsFinDimNoise μ p m Γ y (fun ω ↦ L (f ω)) := by
  obtain ⟨ftilde, hftilde_sm, hfeq⟩ := h.exists_factorization
  exact ⟨h.mem_domain, h.iIndepFun, h.measurable_coord, L.comp_memLp' h.memLp,
    fun z ↦ L (ftilde z), L.continuous.comp_stronglyMeasurable hftilde_sm,
    funext fun ω ↦ congrArg L (congrFun hfeq ω)⟩

end Projections

/-- Finite-dimensional noise assumption for the firing-rate function `f : Ω_f → BC¹(ℝ)` in
`hyp:finDimNoise` (`L = 0`): `f` is strongly `μ_f`-measurable, `f.toBCF ∈ L^p(Ω_f, BC(ℝ))`, and
`f(ω_f) = ftilde(y_f(ω_f))` for a Borel-measurable map `ftilde : (Fin m_f → ℝ) → BC¹(ℝ)`. -/
def IsFinDimNoiseF {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf) (p : ℝ≥0∞) (mf : ℕ)
    (Γf : Fin mf → Set ℝ) (yf : Fin mf → Ωf → ℝ) (f : Ωf → BoundedContDiffOne) : Prop :=
  (∀ k ω, yf k ω ∈ Γf k) ∧ ProbabilityTheory.iIndepFun yf μf ∧ (∀ k, Measurable (yf k)) ∧
  IsStrongRandomVariable μf f ∧ MemLp (fun ω ↦ (f ω).toBCF) p μf ∧
  ∃ ftilde : (Fin mf → ℝ) → BoundedContDiffOne,
    Measurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ yf k ω)

theorem isFinDimNoiseF_def {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf) (p : ℝ≥0∞)
    (mf : ℕ) (Γf : Fin mf → Set ℝ) (yf : Fin mf → Ωf → ℝ) (f : Ωf → BoundedContDiffOne) :
    IsFinDimNoiseF μf p mf Γf yf f =
      ((∀ k ω, yf k ω ∈ Γf k) ∧ ProbabilityTheory.iIndepFun yf μf ∧ (∀ k, Measurable (yf k)) ∧
       IsStrongRandomVariable μf f ∧ MemLp (fun ω ↦ (f ω).toBCF) p μf ∧
       ∃ ftilde : (Fin mf → ℝ) → BoundedContDiffOne,
         Measurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ yf k ω)) := by rfl

@[simp, grind =] theorem isFinDimNoiseF_iff {Ωf : Type*} [MeasurableSpace Ωf] (μf : Measure Ωf)
    (p : ℝ≥0∞) (mf : ℕ) (Γf : Fin mf → Set ℝ) (yf : Fin mf → Ωf → ℝ)
    (f : Ωf → BoundedContDiffOne) : IsFinDimNoiseF μf p mf Γf yf f ↔
      ((∀ k ω, yf k ω ∈ Γf k) ∧ ProbabilityTheory.iIndepFun yf μf ∧ (∀ k, Measurable (yf k)) ∧
       IsStrongRandomVariable μf f ∧ MemLp (fun ω ↦ (f ω).toBCF) p μf ∧
       ∃ ftilde : (Fin mf → ℝ) → BoundedContDiffOne,
         Measurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ yf k ω)) := by exact Iff.rfl

section FinDimNoiseFProjections

variable {Ωf : Type*} [MeasurableSpace Ωf] {μf : Measure Ωf} {p : ℝ≥0∞} {mf : ℕ}
  {Γf : Fin mf → Set ℝ} {yf : Fin mf → Ωf → ℝ} {f : Ωf → BoundedContDiffOne}

theorem IsFinDimNoiseF.mem_domain (h : IsFinDimNoiseF μf p mf Γf yf f) (k : Fin mf) (ω : Ωf) :
    yf k ω ∈ Γf k := h.1 k ω

theorem IsFinDimNoiseF.iIndepFun (h : IsFinDimNoiseF μf p mf Γf yf f) :
    ProbabilityTheory.iIndepFun yf μf := h.2.1

theorem IsFinDimNoiseF.measurable_coord (h : IsFinDimNoiseF μf p mf Γf yf f) (k : Fin mf) :
    Measurable (yf k) := h.2.2.1 k

theorem IsFinDimNoiseF.measurable_vec (h : IsFinDimNoiseF μf p mf Γf yf f) :
    Measurable (fun ω k ↦ yf k ω) := measurable_pi_iff.mpr h.measurable_coord

theorem IsFinDimNoiseF.comap_le (h : IsFinDimNoiseF μf p mf Γf yf f) :
    MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance ≤ ‹MeasurableSpace Ωf› :=
  h.measurable_vec.comap_le

theorem IsFinDimNoiseF.isStrongRandomVariable (h : IsFinDimNoiseF μf p mf Γf yf f) :
    IsStrongRandomVariable μf f := h.2.2.2.1

theorem IsFinDimNoiseF.memLp_toBCF (h : IsFinDimNoiseF μf p mf Γf yf f) :
    MemLp (fun ω ↦ (f ω).toBCF) p μf := h.2.2.2.2.1

theorem IsFinDimNoiseF.exists_factorization (h : IsFinDimNoiseF μf p mf Γf yf f) :
    ∃ ftilde : (Fin mf → ℝ) → BoundedContDiffOne,
      Measurable ftilde ∧ f = fun ω ↦ ftilde (fun k ↦ yf k ω) := h.2.2.2.2.2

theorem IsFinDimNoiseF.measurable_comap (h : IsFinDimNoiseF μf p mf Γf yf f) :
    Measurable[MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance] f := by
  obtain ⟨ftilde, hftilde_meas, hfeq⟩ := h.exists_factorization
  rw [hfeq]; exact hftilde_meas.comp (measurable_iff_comap_le.mpr le_rfl)

end FinDimNoiseFProjections

/-- **`hyp:finDimNoise`** (`manuscript.tex:2289-2362`): finite-dimensional noise hypotheses on
the random input data `(w, f, g, v)` for exponent `1 ≤ p < ∞` and model selector `mode`. -/
def IsFinDimNoiseHyp {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ}
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) (p : ℝ≥0∞) {mw mf mg mv : ℕ}
    (Γw : Fin mw → Set ℝ) (Γf : Fin mf → Set ℝ) (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ)
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c) : Prop :=
  1 ≤ p ∧ p ≠ ∞ ∧ ModelMode.casesOn mode
    (IsFinDimNoise μw ∞ mw Γw yw w ∧ IsFinDimNoise μg p mg Γg yg g ∧
      IsFinDimNoise μv p mv Γv yv v)
    (IsFinDimNoise μw p mw Γw yw w ∧ IsFinDimNoiseF μf p mf Γf yf f ∧
      IsFinDimNoise μg p mg Γg yg g ∧ IsFinDimNoise μv p mv Γv yv v)

theorem isFinDimNoiseHyp_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ}
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) (p : ℝ≥0∞) {mw mf mg mv : ℕ}
    (Γw : Fin mw → Set ℝ) (Γf : Fin mf → Set ℝ) (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ)
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c) :
    IsFinDimNoiseHyp mode c μw μf μg μv p Γw Γf Γg Γv yw yf yg yv w f g v =
      (1 ≤ p ∧ p ≠ ∞ ∧ ModelMode.casesOn mode
        (IsFinDimNoise μw ∞ mw Γw yw w ∧ IsFinDimNoise μg p mg Γg yg g ∧
          IsFinDimNoise μv p mv Γv yv v)
        (IsFinDimNoise μw p mw Γw yw w ∧ IsFinDimNoiseF μf p mf Γf yf f ∧
          IsFinDimNoise μg p mg Γg yg g ∧ IsFinDimNoise μv p mv Γv yv v)) := by rfl

@[simp, grind =] theorem isFinDimNoiseHyp_linear_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) (p : ℝ≥0∞) {mw mf mg mv : ℕ}
    (Γw : Fin mw → Set ℝ) (Γf : Fin mf → Set ℝ) (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ)
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c) :
    IsFinDimNoiseHyp .linear c μw μf μg μv p Γw Γf Γg Γv yw yf yg yv w f g v ↔
      (1 ≤ p ∧ p ≠ ∞ ∧ IsFinDimNoise μw ∞ mw Γw yw w ∧
       IsFinDimNoise μg p mg Γg yg g ∧ IsFinDimNoise μv p mv Γv yv v) := by
  rw [isFinDimNoiseHyp_def]

@[simp, grind =] theorem isFinDimNoiseHyp_nonlinear_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) (p : ℝ≥0∞) {mw mf mg mv : ℕ}
    (Γw : Fin mw → Set ℝ) (Γf : Fin mf → Set ℝ) (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ)
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (w : Ωw → KernelSpace D c) (f : Ωf → BoundedContDiffOne)
    (g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (v : Ωv → PhaseSpace D c) :
    IsFinDimNoiseHyp .nonlinear c μw μf μg μv p Γw Γf Γg Γv yw yf yg yv w f g v ↔
      (1 ≤ p ∧ p ≠ ∞ ∧ IsFinDimNoise μw p mw Γw yw w ∧ IsFinDimNoiseF μf p mf Γf yf f ∧
       IsFinDimNoise μg p mg Γg yg g ∧ IsFinDimNoise μv p mv Γv yv v) := by
  rw [isFinDimNoiseHyp_def]

end FinDimNoiseDefs

/-! ### Section 2: Joint parameter vector and product pushforward (`manuscript.tex:2391-2415`) -/

section JointParameterVector

/-- Total finite-dimensional noise dimension `m = ∑_{α ∈ U} m_α`: `m_w + m_g + m_v` for
`L = 1` (`.linear`) and `m_w + m_f + m_g + m_v` for `L = 0` (`.nonlinear`). -/
def jointDim (mode : ModelMode) (mw mf mg mv : ℕ) : ℕ :=
  match mode with | .linear => mw + mg + mv | .nonlinear => mw + mf + mg + mv

theorem jointDim_def (mode : ModelMode) (mw mf mg mv : ℕ) : jointDim mode mw mf mg mv =
    match mode with | .linear => mw + mg + mv | .nonlinear => mw + mf + mg + mv := by rfl

@[simp] theorem jointDim_linear (mw mf mg mv : ℕ) :
    jointDim .linear mw mf mg mv = mw + mg + mv := by rfl

@[simp] theorem jointDim_nonlinear (mw mf mg mv : ℕ) :
    jointDim .nonlinear mw mf mg mv = mw + mf + mg + mv := by rfl

private def finCastEquiv {m n : ℕ} (h : m = n) : Fin m ≃ Fin n :=
  ⟨Fin.cast h, Fin.cast h.symm, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Sum-type index type matching the active components in `EventOmega mode`. -/
abbrev JointIndexSum (mode : ModelMode) (mw mf mg mv : ℕ) : Type :=
  ModelMode.casesOn mode
    (Fin mw ⊕ (Fin mg ⊕ Fin mv)) (Fin mw ⊕ (Fin mf ⊕ (Fin mg ⊕ Fin mv)))

/-- Equivalence between `JointIndexSum mode mw mf mg mv` and `Fin (jointDim mode mw mf mg mv)`. -/
def jointIndexEquiv (mode : ModelMode) (mw mf mg mv : ℕ) :
    JointIndexSum mode mw mf mg mv ≃ Fin (jointDim mode mw mf mg mv) :=
  match mode with
  | .linear =>
      (Equiv.sumCongr (Equiv.refl (Fin mw)) finSumFinEquiv).trans
        (finSumFinEquiv.trans (finCastEquiv (Nat.add_assoc mw mg mv).symm))
  | .nonlinear =>
      (Equiv.sumCongr (Equiv.refl (Fin mw))
        (Equiv.sumCongr (Equiv.refl (Fin mf)) finSumFinEquiv)).trans
        ((Equiv.sumCongr (Equiv.refl (Fin mw)) finSumFinEquiv).trans
          (finSumFinEquiv.trans (finCastEquiv (by dsimp only [jointDim]; omega))))

private def eventSumPiEquiv (mode : ModelMode) (mw mf mg mv : ℕ) :
    EventOmega mode (Fin mw → ℝ) (Fin mf → ℝ) (Fin mg → ℝ) (Fin mv → ℝ) ≃ᵐ
      (JointIndexSum mode mw mf mg mv → ℝ) :=
  match mode with
  | .linear =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin mw → ℝ))
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin mg ⊕ Fin mv ↦ ℝ)).symm).trans
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin mw ⊕ (Fin mg ⊕ Fin mv) ↦ ℝ)).symm
  | .nonlinear =>
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin mw → ℝ))
        ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Fin mf → ℝ))
            (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin mg ⊕ Fin mv ↦ ℝ)).symm).trans
          (MeasurableEquiv.sumPiEquivProdPi
            (fun _ : Fin mf ⊕ (Fin mg ⊕ Fin mv) ↦ ℝ)).symm)).trans
        (MeasurableEquiv.sumPiEquivProdPi
          (fun _ : Fin mw ⊕ (Fin mf ⊕ (Fin mg ⊕ Fin mv)) ↦ ℝ)).symm

/-- Canonical measurable equivalence between `EventOmega mode (Fin m_α → ℝ)` and
`Fin (jointDim mode mw mf mg mv) → ℝ`. -/
def jointParamEquiv (mode : ModelMode) (mw mf mg mv : ℕ) :
    EventOmega mode (Fin mw → ℝ) (Fin mf → ℝ) (Fin mg → ℝ) (Fin mv → ℝ) ≃ᵐ
      (Fin (jointDim mode mw mf mg mv) → ℝ) :=
  (eventSumPiEquiv mode mw mf mg mv).trans
    (MeasurableEquiv.piCongrLeft (fun _ : Fin (jointDim mode mw mf mg mv) ↦ ℝ)
      (jointIndexEquiv mode mw mf mg mv))

theorem measurable_jointParamEquiv (mode : ModelMode) (mw mf mg mv : ℕ) :
    Measurable (jointParamEquiv mode mw mf mg mv) := (jointParamEquiv mode mw mf mg mv).measurable

theorem measurable_jointParamEquiv_symm (mode : ModelMode) (mw mf mg mv : ℕ) :
    Measurable (jointParamEquiv mode mw mf mg mv).symm :=
  (jointParamEquiv mode mw mf mg mv).symm.measurable

/-- Joint parameter domain `Γ = ∏_{α ∈ U} Γ_α ⊆ ℝ^m` indexed by
`Fin (jointDim mode mw mf mg mv)`. -/
def jointDomain (mode : ModelMode) {mw mf mg mv : ℕ} (Γw : Fin mw → Set ℝ)
    (Γf : Fin mf → Set ℝ) (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ) :
    Fin (jointDim mode mw mf mg mv) → Set ℝ :=
  match mode with
  | .linear => fun k ↦ Sum.elim Γw (Sum.elim Γg Γv) ((jointIndexEquiv .linear mw mf mg mv).symm k)
  | .nonlinear => fun k ↦
      Sum.elim Γw (Sum.elim Γf (Sum.elim Γg Γv)) ((jointIndexEquiv .nonlinear mw mf mg mv).symm k)

theorem jointDomain_linear {mw mf mg mv : ℕ} (Γw : Fin mw → Set ℝ) (Γf : Fin mf → Set ℝ)
    (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ) (k : Fin (jointDim .linear mw mf mg mv)) :
    jointDomain .linear Γw Γf Γg Γv k =
      Sum.elim Γw (Sum.elim Γg Γv) ((jointIndexEquiv .linear mw mf mg mv).symm k) := by rfl

theorem jointDomain_nonlinear {mw mf mg mv : ℕ} (Γw : Fin mw → Set ℝ) (Γf : Fin mf → Set ℝ)
    (Γg : Fin mg → Set ℝ) (Γv : Fin mv → Set ℝ) (k : Fin (jointDim .nonlinear mw mf mg mv)) :
    jointDomain .nonlinear Γw Γf Γg Γv k = Sum.elim Γw (Sum.elim Γf (Sum.elim Γg Γv))
      ((jointIndexEquiv .nonlinear mw mf mg mv).symm k) := by rfl

/-- Product-valued finite-dimensional parameter map before flattening to `Fin (jointDim ...)`. -/
def rawJointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    EventOmega mode (Fin mw → ℝ) (Fin mf → ℝ) (Fin mg → ℝ) (Fin mv → ℝ) :=
  ModelMode.casesOn (motive := fun m ↦ EventOmega m Ωw Ωf Ωg Ωv →
      EventOmega m (Fin mw → ℝ) (Fin mf → ℝ) (Fin mg → ℝ) (Fin mv → ℝ)) mode
    (fun ω' ↦ (fun k ↦ yw k ω'.1, fun k ↦ yg k ω'.2.1, fun k ↦ yv k ω'.2.2))
    (fun ω' ↦ (fun k ↦ yw k ω'.1, fun k ↦ yf k ω'.2.1,
      fun k ↦ yg k ω'.2.2.1, fun k ↦ yv k ω'.2.2.2)) ω

theorem rawJointNoiseVec_linear {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega .linear Ωw Ωf Ωg Ωv) : rawJointNoiseVec .linear yw yf yg yv ω =
      (fun k ↦ yw k ω.1, fun k ↦ yg k ω.2.1, fun k ↦ yv k ω.2.2) := by rfl

theorem rawJointNoiseVec_nonlinear {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) : rawJointNoiseVec .nonlinear yw yf yg yv ω =
      (fun k ↦ yw k ω.1, fun k ↦ yf k ω.2.1, fun k ↦ yg k ω.2.2.1, fun k ↦ yv k ω.2.2.2) := by
  rfl

/-- Joint finite-dimensional parameter vector `Y(ω) ∈ ℝ^m` (`manuscript.tex:2393`). -/
def jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) : Fin (jointDim mode mw mf mg mv) → ℝ :=
  jointParamEquiv mode mw mf mg mv (rawJointNoiseVec mode yw yf yg yv ω)

theorem jointNoiseVec_def (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) : jointNoiseVec mode yw yf yg yv ω =
      jointParamEquiv mode mw mf mg mv (rawJointNoiseVec mode yw yf yg yv ω) := by rfl

/-- Individual real coordinates `k ↦ Y(ω)_k` of the joint noise vector `Y`. -/
def jointNoiseCoord (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (k : Fin (jointDim mode mw mf mg mv)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) : ℝ :=
  jointNoiseVec mode yw yf yg yv ω k

theorem jointNoiseCoord_def (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (k : Fin (jointDim mode mw mf mg mv)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    jointNoiseCoord mode yw yf yg yv k ω = jointNoiseVec mode yw yf yg yv ω k := by rfl

@[simp] theorem jointNoiseCoord_apply (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (k : Fin (jointDim mode mw mf mg mv)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    jointNoiseCoord mode yw yf yg yv k ω = jointNoiseVec mode yw yf yg yv ω k := by rfl

theorem fun_jointNoiseCoord_eq_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    {mw mf mg mv : ℕ} (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ)
    (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) :
    (fun ω k ↦ jointNoiseCoord mode yw yf yg yv k ω) = jointNoiseVec mode yw yf yg yv := by rfl

private theorem jointNoiseCoord_linear_eq_elim {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (k : Fin (jointDim .linear mw mf mg mv)) (ω : EventOmega .linear Ωw Ωf Ωg Ωv) :
    jointNoiseCoord .linear yw yf yg yv k ω = Sum.elim (fun i ↦ yw i (eventW .linear ω))
      (Sum.elim (fun i ↦ yg i (eventG .linear ω)) (fun i ↦ yv i (eventV .linear ω)))
      ((jointIndexEquiv .linear mw mf mg mv).symm k) := by
  let e := jointIndexEquiv .linear mw mf mg mv
  rw [jointNoiseCoord_apply, jointNoiseVec_def, jointParamEquiv]
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin (jointDim .linear mw mf mg mv) ↦ ℝ) e)
      (eventSumPiEquiv .linear mw mf mg mv (rawJointNoiseVec .linear yw yf yg yv ω)) k = _
  conv_lhs => rw [← e.apply_symm_apply k]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]; rcases e.symm k with i | (i | i) <;> rfl

private theorem jointNoiseCoord_nonlinear_eq_elim {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (k : Fin (jointDim .nonlinear mw mf mg mv)) (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    jointNoiseCoord .nonlinear yw yf yg yv k ω = Sum.elim (fun i ↦ yw i (eventW .nonlinear ω))
      (Sum.elim (fun i ↦ yf i (eventF ω)) (Sum.elim (fun i ↦ yg i (eventG .nonlinear ω))
        (fun i ↦ yv i (eventV .nonlinear ω))))
      ((jointIndexEquiv .nonlinear mw mf mg mv).symm k) := by
  let e := jointIndexEquiv .nonlinear mw mf mg mv
  rw [jointNoiseCoord_apply, jointNoiseVec_def, jointParamEquiv]
  change (MeasurableEquiv.piCongrLeft (fun _ : Fin (jointDim .nonlinear mw mf mg mv) ↦ ℝ) e)
      (eventSumPiEquiv .nonlinear mw mf mg mv
        (rawJointNoiseVec .nonlinear yw yf yg yv ω)) k = _
  conv_lhs => rw [← e.apply_symm_apply k]
  rw [MeasurableEquiv.piCongrLeft_apply_apply]; rcases e.symm k with i | (i | (i | i)) <;> rfl

theorem jointNoiseCoord_mem_jointDomain (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} {Γf : Fin mf → Set ℝ} {Γg : Fin mg → Set ℝ}
    {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    (hw : ∀ k ω, yw k ω ∈ Γw k) (hf : mode = .nonlinear → ∀ k ω, yf k ω ∈ Γf k)
    (hg : ∀ k ω, yg k ω ∈ Γg k) (hv : ∀ k ω, yv k ω ∈ Γv k)
    (k : Fin (jointDim mode mw mf mg mv)) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    jointNoiseCoord mode yw yf yg yv k ω ∈ jointDomain mode Γw Γf Γg Γv k := by
  cases mode with
  | linear =>
      rw [jointNoiseCoord_linear_eq_elim, jointDomain_linear]
      rcases (jointIndexEquiv .linear mw mf mg mv).symm k with i | (i | i)
      · exact hw i (eventW .linear ω)
      · exact hg i (eventG .linear ω)
      · exact hv i (eventV .linear ω)
  | nonlinear =>
      rw [jointNoiseCoord_nonlinear_eq_elim, jointDomain_nonlinear]
      rcases (jointIndexEquiv .nonlinear mw mf mg mv).symm k with i | (i | (i | i))
      · exact hw i (eventW .nonlinear ω)
      · exact hf rfl i (eventF ω)
      · exact hg i (eventG .nonlinear ω)
      · exact hv i (eventV .nonlinear ω)

theorem measurable_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    (hyw : ∀ k, Measurable (yw k)) (hyf : mode = .nonlinear → ∀ k, Measurable (yf k))
    (hyg : ∀ k, Measurable (yg k)) (hyv : ∀ k, Measurable (yv k)) :
    Measurable (jointNoiseVec mode yw yf yg yv) := by
  have hvec_w : Measurable (fun ω : Ωw ↦ fun k ↦ yw k ω) := measurable_pi_iff.mpr hyw
  have hvec_g : Measurable (fun ω : Ωg ↦ fun k ↦ yg k ω) := measurable_pi_iff.mpr hyg
  have hvec_v : Measurable (fun ω : Ωv ↦ fun k ↦ yv k ω) := measurable_pi_iff.mpr hyv
  have hraw : Measurable (rawJointNoiseVec mode yw yf yg yv) := by
    cases mode with
    | linear =>
        exact (hvec_w.comp measurable_fst).prodMk
          (((hvec_g.comp measurable_fst).comp measurable_snd).prodMk
            ((hvec_v.comp measurable_snd).comp measurable_snd))
    | nonlinear =>
        have hvec_f : Measurable (fun ω : Ωf ↦ fun k ↦ yf k ω) := measurable_pi_iff.mpr (hyf rfl)
        exact (hvec_w.comp measurable_fst).prodMk
          (((hvec_f.comp measurable_fst).comp measurable_snd).prodMk
            ((((hvec_g.comp measurable_fst).comp measurable_snd).comp measurable_snd).prodMk
              (((hvec_v.comp measurable_snd).comp measurable_snd).comp measurable_snd)))
  exact (measurable_jointParamEquiv mode mw mf mg mv).comp hraw

theorem measurable_jointNoiseCoord (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    (hyw : ∀ k, Measurable (yw k)) (hyf : mode = .nonlinear → ∀ k, Measurable (yf k))
    (hyg : ∀ k, Measurable (yg k)) (hyv : ∀ k, Measurable (yv k))
    (k : Fin (jointDim mode mw mf mg mv)) : Measurable (jointNoiseCoord mode yw yf yg yv k) :=
  (measurable_pi_apply k).comp (measurable_jointNoiseVec mode hyw hyf hyg hyv)

/-- Pushforward joint probability measure `ρ = ℙ ∘ Y⁻¹` on `Fin (jointDim ...) → ℝ`
(`manuscript.tex:2395-2396`). -/
def jointNoiseMeasure (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) :
    Measure (Fin (jointDim mode mw mf mg mv) → ℝ) :=
  (eventMeasure mode μw μf μg μv).map (jointNoiseVec mode yw yf yg yv)

theorem jointNoiseMeasure_def (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) :
    jointNoiseMeasure mode μw μf μg μv yw yf yg yv =
      (eventMeasure mode μw μf μg μv).map (jointNoiseVec mode yw yf yg yv) := by rfl

instance instIsProbabilityMeasureJointNoiseMeasure (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf] [IsProbabilityMeasure μg]
    [IsProbabilityMeasure μv] {mw mf mg mv : ℕ} (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ)
    (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) :
    IsProbabilityMeasure (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) := by
  rw [jointNoiseMeasure_def]; infer_instance

theorem measurePreserving_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) {mw mf mg mv : ℕ}
    {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ} {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    (hyw : ∀ k, Measurable (yw k)) (hyf : mode = .nonlinear → ∀ k, Measurable (yf k))
    (hyg : ∀ k, Measurable (yg k)) (hyv : ∀ k, Measurable (yv k)) :
    MeasurePreserving (jointNoiseVec mode yw yf yg yv) (eventMeasure mode μw μf μg μv)
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) :=
  ⟨measurable_jointNoiseVec mode hyw hyf hyg hyv, rfl⟩

theorem measurePreserving_jointParamEquiv (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ} {yg : Fin mg → Ωg → ℝ}
    {yv : Fin mv → Ωv → ℝ} (hyw : ∀ k, Measurable (yw k))
    (hyf : mode = .nonlinear → ∀ k, Measurable (yf k)) (hyg : ∀ k, Measurable (yg k))
    (hyv : ∀ k, Measurable (yv k)) :
    MeasurePreserving (jointParamEquiv mode mw mf mg mv)
      (eventMeasure mode (μw.map fun ω k ↦ yw k ω) (μf.map fun ω k ↦ yf k ω)
        (μg.map fun ω k ↦ yg k ω) (μv.map fun ω k ↦ yv k ω))
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) := by
  refine ⟨measurable_jointParamEquiv mode mw mf mg mv, ?_⟩
  rw [jointNoiseMeasure_def]
  have hw : Measurable (fun ω : Ωw ↦ fun k ↦ yw k ω) := measurable_pi_iff.mpr hyw
  have hg : Measurable (fun ω : Ωg ↦ fun k ↦ yg k ω) := measurable_pi_iff.mpr hyg
  have hv : Measurable (fun ω : Ωv ↦ fun k ↦ yv k ω) := measurable_pi_iff.mpr hyv
  cases mode with
  | linear =>
      change ((μw.map _).prod ((μg.map _).prod (μv.map _))).map
          (jointParamEquiv .linear mw mf mg mv) = (μw.prod (μg.prod μv)).map
            (jointParamEquiv .linear mw mf mg mv ∘ rawJointNoiseVec .linear yw yf yg yv)
      rw [Measure.map_prod_map μg μv hg hv, Measure.map_prod_map μw (μg.prod μv) hw
        (hg.prodMap hv), Measure.map_map (measurable_jointParamEquiv .linear mw mf mg mv)
        (hw.prodMap (hg.prodMap hv))]; rfl
  | nonlinear =>
      have hf : Measurable (fun ω : Ωf ↦ fun k ↦ yf k ω) := measurable_pi_iff.mpr (hyf rfl)
      change ((μw.map _).prod ((μf.map _).prod ((μg.map _).prod (μv.map _)))).map
          (jointParamEquiv .nonlinear mw mf mg mv) = (μw.prod (μf.prod (μg.prod μv))).map
            (jointParamEquiv .nonlinear mw mf mg mv ∘ rawJointNoiseVec .nonlinear yw yf yg yv)
      rw [Measure.map_prod_map μg μv hg hv,
        Measure.map_prod_map μf (μg.prod μv) hf (hg.prodMap hv),
        Measure.map_prod_map μw (μf.prod (μg.prod μv)) hw (hf.prodMap (hg.prodMap hv)),
        Measure.map_map (measurable_jointParamEquiv .nonlinear mw mf mg mv)
          (hw.prodMap (hf.prodMap (hg.prodMap hv)))]; rfl

private theorem map_comp_eq_map_of_mp {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : Measure α} {ν : Measure β} {π : α → β} (hπ : MeasurePreserving π μ ν)
    {φ : β → γ} (hφ : Measurable φ) (ψ : α → γ) (hcomp : ψ = φ ∘ π) : μ.map ψ = ν.map φ := by
  rw [hcomp, ← Measure.map_map hφ hπ.measurable, hπ.map_eq]

/-- Product structure of the joint parameter distribution `ρ = ∏_k ρ_k` (`manuscript.tex:2396`). -/
theorem jointNoiseMeasure_eq_pi (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {mw mf mg mv : ℕ} (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ)
    (yv : Fin mv → Ωv → ℝ) (hyw_indep : ProbabilityTheory.iIndepFun yw μw)
    (hyf_indep : mode = .nonlinear → ProbabilityTheory.iIndepFun yf μf)
    (hyg_indep : ProbabilityTheory.iIndepFun yg μg) (hyv_indep : ProbabilityTheory.iIndepFun yv μv)
    (hyw_meas : ∀ k, Measurable (yw k)) (hyf_meas : mode = .nonlinear → ∀ k, Measurable (yf k))
    (hyg_meas : ∀ k, Measurable (yg k)) (hyv_meas : ∀ k, Measurable (yv k)) :
    jointNoiseMeasure mode μw μf μg μv yw yf yg yv = Measure.pi
      (fun k ↦ (eventMeasure mode μw μf μg μv).map (jointNoiseCoord mode yw yf yg yv k)) := by
  let ρk : Fin (jointDim mode mw mf mg mv) → Measure ℝ :=
    fun k ↦ (eventMeasure mode μw μf μg μv).map (jointNoiseCoord mode yw yf yg yv k)
  have : ∀ k, IsProbabilityMeasure (ρk k) := fun _ ↦ inferInstance
  have hpi_w := hyw_indep.map_fun_eq_pi_map fun i ↦ (hyw_meas i).aemeasurable
  have hpi_g := hyg_indep.map_fun_eq_pi_map fun i ↦ (hyg_meas i).aemeasurable
  have hpi_v := hyv_indep.map_fun_eq_pi_map fun i ↦ (hyv_meas i).aemeasurable
  rw [← (measurePreserving_jointParamEquiv mode μw μf μg μv
    hyw_meas hyf_meas hyg_meas hyv_meas).map_eq]
  cases mode with
  | linear =>
      let e := jointIndexEquiv .linear mw mf mg mv
      have hcw : ∀ i, ρk (e (.inl i)) = μw.map (yw i) := fun i ↦ map_comp_eq_map_of_mp
        (measurePreserving_eventW .linear μw μf μg μv) (hyw_meas i) _
        (by ext ω; rw [jointNoiseCoord_linear_eq_elim, e.symm_apply_apply]; rfl)
      have hcg : ∀ i, ρk (e (.inr (.inl i))) = μg.map (yg i) := fun i ↦ map_comp_eq_map_of_mp
        (measurePreserving_eventG .linear μw μf μg μv) (hyg_meas i) _
        (by ext ω; rw [jointNoiseCoord_linear_eq_elim, e.symm_apply_apply]; rfl)
      have hcv : ∀ i, ρk (e (.inr (.inr i))) = μv.map (yv i) := fun i ↦ map_comp_eq_map_of_mp
        (measurePreserving_eventV .linear μw μf μg μv) (hyv_meas i) _
        (by ext ω; rw [jointNoiseCoord_linear_eq_elim, e.symm_apply_apply]; rfl)
      have hmp_all := (measurePreserving_piCongrLeft ρk e).comp
        ((measurePreserving_sumPiEquivProdPi_symm (fun s ↦ ρk (e s))).comp
          ((MeasurePreserving.id (Measure.pi fun i ↦ ρk (e (.inl i)))).prod
            (measurePreserving_sumPiEquivProdPi_symm (fun s : Fin mg ⊕ Fin mv ↦ ρk (e (.inr s))))))
      have hev : eventMeasure .linear (μw.map fun ω k ↦ yw k ω) (μf.map fun ω k ↦ yf k ω)
          (μg.map fun ω k ↦ yg k ω) (μv.map fun ω k ↦ yv k ω) =
            (Measure.pi fun i ↦ ρk (e (.inl i))).prod ((Measure.pi fun i ↦ ρk (e (.inr (.inl i))))
              |>.prod (Measure.pi fun i ↦ ρk (e (.inr (.inr i))))) := by
        change (μw.map _).prod ((μg.map _).prod (μv.map _)) = _
        simpa only [hcw, hcg, hcv] using
          congrArg₂ Measure.prod hpi_w (congrArg₂ Measure.prod hpi_g hpi_v)
      rw [hev]; exact hmp_all.map_eq
  | nonlinear =>
      let e := jointIndexEquiv .nonlinear mw mf mg mv
      have hpi_f := (hyf_indep rfl).map_fun_eq_pi_map fun i ↦ (hyf_meas rfl i).aemeasurable
      have hcw : ∀ i, ρk (e (.inl i)) = μw.map (yw i) := fun i ↦ map_comp_eq_map_of_mp
        (measurePreserving_eventW .nonlinear μw μf μg μv) (hyw_meas i) _
        (by ext ω; rw [jointNoiseCoord_nonlinear_eq_elim, e.symm_apply_apply]; rfl)
      have hcf : ∀ i, ρk (e (.inr (.inl i))) = μf.map (yf i) := fun i ↦ map_comp_eq_map_of_mp
        (measurePreserving_eventF μw μf μg μv) (hyf_meas rfl i) _
        (by ext ω; rw [jointNoiseCoord_nonlinear_eq_elim, e.symm_apply_apply]; rfl)
      have hcg : ∀ i, ρk (e (.inr (.inr (.inl i)))) = μg.map (yg i) := fun i ↦
        map_comp_eq_map_of_mp (measurePreserving_eventG .nonlinear μw μf μg μv) (hyg_meas i) _
          (by ext ω; rw [jointNoiseCoord_nonlinear_eq_elim, e.symm_apply_apply]; rfl)
      have hcv : ∀ i, ρk (e (.inr (.inr (.inr i)))) = μv.map (yv i) := fun i ↦
        map_comp_eq_map_of_mp (measurePreserving_eventV .nonlinear μw μf μg μv) (hyv_meas i) _
          (by ext ω; rw [jointNoiseCoord_nonlinear_eq_elim, e.symm_apply_apply]; rfl)
      have hmp_fgv := (measurePreserving_sumPiEquivProdPi_symm
        (fun s : Fin mf ⊕ (Fin mg ⊕ Fin mv) ↦ ρk (e (.inr s)))).comp
          ((MeasurePreserving.id (Measure.pi fun i ↦ ρk (e (.inr (.inl i))))).prod
            (measurePreserving_sumPiEquivProdPi_symm
              (fun s : Fin mg ⊕ Fin mv ↦ ρk (e (.inr (.inr s))))))
      have hmp_all := (measurePreserving_piCongrLeft ρk e).comp
        ((measurePreserving_sumPiEquivProdPi_symm (fun s ↦ ρk (e s))).comp
          ((MeasurePreserving.id (Measure.pi fun i ↦ ρk (e (.inl i)))).prod hmp_fgv))
      have hev : eventMeasure .nonlinear (μw.map fun ω k ↦ yw k ω) (μf.map fun ω k ↦ yf k ω)
          (μg.map fun ω k ↦ yg k ω) (μv.map fun ω k ↦ yv k ω) =
            (Measure.pi fun i ↦ ρk (e (.inl i))).prod
              ((Measure.pi fun i ↦ ρk (e (.inr (.inl i)))).prod
                ((Measure.pi fun i ↦ ρk (e (.inr (.inr (.inl i))))).prod
                  (Measure.pi fun i ↦ ρk (e (.inr (.inr (.inr i))))))) := by
        change (μw.map _).prod ((μf.map _).prod ((μg.map _).prod (μv.map _))) = _
        simpa only [hcw, hcf, hcg, hcv] using congrArg₂ Measure.prod hpi_w
          (congrArg₂ Measure.prod hpi_f (congrArg₂ Measure.prod hpi_g hpi_v))
      rw [hev]; exact hmp_all.map_eq

theorem iIndepFun_jointNoiseCoord (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {mw mf mg mv : ℕ} (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ)
    (yv : Fin mv → Ωv → ℝ) (hyw_indep : ProbabilityTheory.iIndepFun yw μw)
    (hyf_indep : mode = .nonlinear → ProbabilityTheory.iIndepFun yf μf)
    (hyg_indep : ProbabilityTheory.iIndepFun yg μg) (hyv_indep : ProbabilityTheory.iIndepFun yv μv)
    (hyw_meas : ∀ k, Measurable (yw k)) (hyf_meas : mode = .nonlinear → ∀ k, Measurable (yf k))
    (hyg_meas : ∀ k, Measurable (yg k)) (hyv_meas : ∀ k, Measurable (yv k)) :
    ProbabilityTheory.iIndepFun (jointNoiseCoord mode yw yf yg yv)
      (eventMeasure mode μw μf μg μv) := by
  refine (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map fun k ↦
    (measurable_jointNoiseCoord mode hyw_meas hyf_meas hyg_meas hyv_meas k).aemeasurable).mpr ?_
  rw [fun_jointNoiseCoord_eq_jointNoiseVec, ← jointNoiseMeasure_def]
  exact jointNoiseMeasure_eq_pi mode μw μf μg μv yw yf yg yv
    hyw_indep hyf_indep hyg_indep hyv_indep hyw_meas hyf_meas hyg_meas hyv_meas

/-- The product sub-`σ`-algebra generated by the component parameter vectors coincides with the
pullback `σ`-algebra along `jointNoiseVec`. -/
theorem prodSubSigma_comap_eq_comap_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) :
    prodSubSigma mode (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
        (MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance)
        (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
        (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance) =
      MeasurableSpace.comap (jointNoiseVec mode yw yf yg yv) inferInstance := by
  have hfun : jointNoiseVec mode yw yf yg yv =
      (jointParamEquiv mode mw mf mg mv) ∘ rawJointNoiseVec mode yw yf yg yv :=
    funext fun ω ↦ jointNoiseVec_def mode yw yf yg yv ω
  rw [hfun, ← MeasurableSpace.comap_comp,
    (jointParamEquiv mode mw mf mg mv).measurableEmbedding.comap_eq]
  cases mode with
  | linear =>
      change (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance).prod
          ((MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance).prod
            (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)) =
        MeasurableSpace.comap (Prod.map (fun ω k ↦ yw k ω)
          (Prod.map (fun ω k ↦ yg k ω) (fun ω k ↦ yv k ω)))
          (MeasurableSpace.prod inferInstance (MeasurableSpace.prod inferInstance inferInstance))
      rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_prodMap]
  | nonlinear =>
      change (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance).prod
          ((MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance).prod
            ((MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance).prod
              (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance))) =
        MeasurableSpace.comap (Prod.map (fun ω k ↦ yw k ω) (Prod.map (fun ω k ↦ yf k ω)
          (Prod.map (fun ω k ↦ yg k ω) (fun ω k ↦ yv k ω))))
          (MeasurableSpace.prod inferInstance (MeasurableSpace.prod inferInstance
            (MeasurableSpace.prod inferInstance inferInstance)))
      rw [MeasurableSpace.comap_prodMap, MeasurableSpace.comap_prodMap,
        MeasurableSpace.comap_prodMap]

end JointParameterVector

/-! ### Section 3: Doob–Dynkin lifting and `lem:finDimNoise` -/

section DoobDynkinAndLemma

/-- Reusable Doob–Dynkin factorization along `jointNoiseVec` from strong measurability with
respect to `prodSubSigma` of the parameter pullback `σ`-algebras. -/
theorem exists_stronglyMeasurable_comp_of_prodSubSigma_comap {mode : ModelMode}
    {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} {Z : Type*} [Nonempty Z] [TopologicalSpace Z]
    [TopologicalSpace.IsCompletelyMetrizableSpace Z] {u₀ : EventOmega mode Ωw Ωf Ωg Ωv → Z}
    (hu₀ : StronglyMeasurable[prodSubSigma mode
      (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)] u₀) :
    ∃ utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → Z,
      StronglyMeasurable utilde ∧ u₀ = fun ω ↦ utilde (jointNoiseVec mode yw yf yg yv ω) := by
  rw [prodSubSigma_comap_eq_comap_jointNoiseVec] at hu₀; exact hu₀.exists_eq_measurable_comp

/-- Reusable Doob–Dynkin factorization along `jointNoiseVec` from Borel measurability with
respect to `prodSubSigma` of the parameter pullback `σ`-algebras on a second-countable
completely metrizable space. -/
theorem exists_stronglyMeasurable_comp_of_measurable_prodSubSigma_comap {mode : ModelMode}
    {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} {Z : Type*} [Nonempty Z] [TopologicalSpace Z]
    [SecondCountableTopology Z] [TopologicalSpace.IsCompletelyMetrizableSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] {u₀ : EventOmega mode Ωw Ωf Ωg Ωv → Z}
    (hu₀ : @Measurable (EventOmega mode Ωw Ωf Ωg Ωv) Z (prodSubSigma mode
      (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
      (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)) _ u₀) :
    ∃ utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → Z,
      StronglyMeasurable utilde ∧ u₀ = fun ω ↦ utilde (jointNoiseVec mode yw yf yg yv ω) :=
  exists_stronglyMeasurable_comp_of_prodSubSigma_comap hu₀.stronglyMeasurable

/-- Stability of `IsNRNFSolution` under `ℙ`-almost everywhere equality. -/
theorem isNRNFSolution_congr_ae {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {hT : 0 < T} {mode : ModelMode} {c : PhaseChoice} {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    {μw : Measure Ωw} {μf : Measure Ωf} {μg : Measure Ωg} {μv : Measure Ωv}
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {u u' : EventOmega mode Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu : IsNRNFSolution hT mode c μw μf μg μv w f g v u)
    (hae : u' =ᵐ[eventMeasure mode μw μf μg μv] u) :
    IsNRNFSolution hT mode c μw μf μg μv w f g v u' := by
  refine ⟨hu.1.congr hae.symm, ?_⟩; filter_upwards [hu.2, hae] with ω hω heq; rw [heq]; exact hω

/-- **`lem:finDimNoise` (part 1, linear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞` and
`L = 1`, there exists a `C¹([0, T], X)`-valued solution `u₀` of `prob:NRNF` factoring strongly
measurably through the joint finite-dimensional noise vector `Y = (Y_w, Y_g, Y_v)`, so that
`u₀` is an `m`-dimensional `p`th-order `C¹([0, T], X)`-valued noise coinciding `ℙ`-a.s. with
`nrnfSol` and every solution of `prob:NRNF`. -/
theorem finDimNoise_linear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} (f : Ωf → BoundedContDiffOne)
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} (Γf : Fin mf → Set ℝ)
    {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} (yf : Fin mf → Ωf → ℝ)
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} (hw : IsFinDimNoise μw ∞ mw Γw yw w)
    (hg : IsFinDimNoise μg p mg Γg yg g) (hv : IsFinDimNoise μv p mv Γv yv v) :
    ∃ (u₀ : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c))
      (utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)),
      StronglyMeasurable utilde ∧ u₀ = (fun ω ↦ utilde (jointNoiseVec .linear yw yf yg yv ω)) ∧
      IsNRNFSolution hT .linear c μw μf μg μv w f g v u₀ ∧
      IsFinDimNoise (eventMeasure .linear μw μf μg μv) p (jointDim .linear mw mf mg mv)
        (jointDomain .linear Γw Γf Γg Γv) (jointNoiseCoord .linear yw yf yg yv) u₀ ∧
      u₀ =ᵐ[eventMeasure .linear μw μf μg μv] nrnfSol hT .linear c w f g v ∧
      ∀ u : EventOmega .linear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .linear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .linear μw μf μg μv] u₀ := by
  obtain ⟨_, _, u₀, hu₀_meas, _, hu₀_ae, hu₀_uniq⟩ := subSigma_linear hT c
    (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)
    μw μf μg μv hw.comap_le hg.comap_le hv.comap_le f hp1 hptop hw.memLp hg.memLp hv.memLp
    hw.measurable_comap_borel hg.measurable_comap_borel hv.measurable_comap_borel
  have : Nonempty (ContDiffOneIcc T hT (PhaseSpace D c)) := ⟨0⟩
  obtain ⟨utilde, hutilde_sm, hu₀_eq⟩ :=
    exists_stronglyMeasurable_comp_of_measurable_prodSubSigma_comap (yf := yf) hu₀_meas
  refine ⟨u₀, utilde, hutilde_sm, hu₀_eq, isNRNFSolution_congr_ae
    (isNRNFSolution_nrnfSol hT .linear c μw μf μg μv hw.aestronglyMeasurable
      (fun h ↦ by cases h) hg.aestronglyMeasurable hv.aestronglyMeasurable) hu₀_ae,
    ⟨jointNoiseCoord_mem_jointDomain .linear hw.mem_domain (fun h ↦ by cases h)
      hg.mem_domain hv.mem_domain (Γf := Γf),
     iIndepFun_jointNoiseCoord .linear μw μf μg μv yw yf yg yv hw.iIndepFun
      (fun h ↦ by cases h) hg.iIndepFun hv.iIndepFun hw.measurable_coord (fun h ↦ by cases h)
      hg.measurable_coord hv.measurable_coord,
     measurable_jointNoiseCoord .linear hw.measurable_coord (fun h ↦ by cases h)
      hg.measurable_coord hv.measurable_coord,
     (lpRegularity_linear hT c μw μf μg μv f hp1 hptop hw.memLp hg.memLp hv.memLp).1.ae_eq
      hu₀_ae.symm, utilde, hutilde_sm, hu₀_eq⟩, hu₀_ae, hu₀_uniq⟩

/-- **`lem:finDimNoise` (part 2, nonlinear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞`
and `L = 0`, there exists a `C¹([0, T], X)`-valued solution `u₀` of `prob:NRNF` factoring
strongly measurably through the joint finite-dimensional noise vector `Y = (Y_w, Y_f, Y_g, Y_v)`,
so that `u₀` is an `m`-dimensional `p`th-order `C¹([0, T], X)`-valued noise coinciding `ℙ`-a.s.
with `nrnfSol` and every solution of `prob:NRNF`. -/
theorem finDimNoise_nonlinear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} {Γf : Fin mf → Set ℝ}
    {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} (hw : IsFinDimNoise μw p mw Γw yw w)
    (hf : IsFinDimNoiseF μf p mf Γf yf f) (hg : IsFinDimNoise μg p mg Γg yg g)
    (hv : IsFinDimNoise μv p mv Γv yv v) :
    ∃ (u₀ : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c))
      (utilde :
        (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)),
      StronglyMeasurable utilde ∧ u₀ = (fun ω ↦ utilde (jointNoiseVec .nonlinear yw yf yg yv ω)) ∧
      IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u₀ ∧
      IsFinDimNoise (eventMeasure .nonlinear μw μf μg μv) p (jointDim .nonlinear mw mf mg mv)
        (jointDomain .nonlinear Γw Γf Γg Γv) (jointNoiseCoord .nonlinear yw yf yg yv) u₀ ∧
      u₀ =ᵐ[eventMeasure .nonlinear μw μf μg μv] nrnfSol hT .nonlinear c w f g v ∧
      ∀ u : EventOmega .nonlinear Ωw Ωf Ωg Ωv → ContDiffOneIcc T hT (PhaseSpace D c),
        IsNRNFSolution hT .nonlinear c μw μf μg μv w f g v u →
        u =ᵐ[eventMeasure .nonlinear μw μf μg μv] u₀ := by
  obtain ⟨_, _, u₀, hu₀_meas, _, hu₀_ae, hu₀_uniq⟩ := subSigma_nonlinear hT c
    (MeasurableSpace.comap (fun ω k ↦ yw k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yf k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yg k ω) inferInstance)
    (MeasurableSpace.comap (fun ω k ↦ yv k ω) inferInstance)
    μw μf μg μv hw.comap_le hf.comap_le hg.comap_le hv.comap_le hp1 hptop hw.memLp
    hf.isStrongRandomVariable hf.memLp_toBCF hg.memLp hv.memLp
    hw.measurable_comap_borel hf.measurable_comap hg.measurable_comap_borel
    hv.measurable_comap_borel
  have : Nonempty (ContDiffOneIcc T hT (PhaseSpace D c)) := ⟨0⟩
  obtain ⟨utilde, hutilde_sm, hu₀_eq⟩ :=
    exists_stronglyMeasurable_comp_of_measurable_prodSubSigma_comap hu₀_meas
  refine ⟨u₀, utilde, hutilde_sm, hu₀_eq, isNRNFSolution_congr_ae
    (isNRNFSolution_nrnfSol hT .nonlinear c μw μf μg μv hw.aestronglyMeasurable
      (fun _ ↦ hf.isStrongRandomVariable) hg.aestronglyMeasurable
      hv.aestronglyMeasurable) hu₀_ae,
    ⟨jointNoiseCoord_mem_jointDomain .nonlinear hw.mem_domain (fun _ ↦ hf.mem_domain)
      hg.mem_domain hv.mem_domain,
     iIndepFun_jointNoiseCoord .nonlinear μw μf μg μv yw yf yg yv hw.iIndepFun
      (fun _ ↦ hf.iIndepFun) hg.iIndepFun hv.iIndepFun hw.measurable_coord
      (fun _ ↦ hf.measurable_coord) hg.measurable_coord hv.measurable_coord,
     measurable_jointNoiseCoord .nonlinear hw.measurable_coord (fun _ ↦ hf.measurable_coord)
      hg.measurable_coord hv.measurable_coord,
     (lpRegularity_nonlinear hT c μw μf μg μv hp1 hptop hw.memLp hf.isStrongRandomVariable
      hf.memLp_toBCF hg.memLp hv.memLp).1.ae_eq hu₀_ae.symm,
     utilde, hutilde_sm, hu₀_eq⟩, hu₀_ae, hu₀_uniq⟩

end DoobDynkinAndLemma

/-! ### Section 4: Finite-dimensional parametric problem (`prob:FiniteDimNRNF`, `cor:uLRho`) -/

section FiniteDimProblemAndCor

/-- Extract the `w`-parameter block `y_w ∈ ℝ^{m_w}` from the joint parameter vector `y ∈ ℝ^m`. -/
def extractW (mode : ModelMode) {mw mf mg mv : ℕ} (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    Fin mw → ℝ := eventW mode ((jointParamEquiv mode mw mf mg mv).symm y)

theorem extractW_def (mode : ModelMode) {mw mf mg mv : ℕ}
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    extractW mode y = eventW mode ((jointParamEquiv mode mw mf mg mv).symm y) := by rfl

/-- Extract the `f`-parameter block `y_f ∈ ℝ^{m_f}` from `y ∈ ℝ^m` (nonlinear mode). -/
def extractF {mw mf mg mv : ℕ} (y : Fin (jointDim .nonlinear mw mf mg mv) → ℝ) : Fin mf → ℝ :=
  eventF ((jointParamEquiv .nonlinear mw mf mg mv).symm y)

theorem extractF_def {mw mf mg mv : ℕ} (y : Fin (jointDim .nonlinear mw mf mg mv) → ℝ) :
    extractF y = eventF ((jointParamEquiv .nonlinear mw mf mg mv).symm y) := by rfl

/-- Extract the `g`-parameter block `y_g ∈ ℝ^{m_g}` from the joint parameter vector `y ∈ ℝ^m`. -/
def extractG (mode : ModelMode) {mw mf mg mv : ℕ} (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    Fin mg → ℝ := eventG mode ((jointParamEquiv mode mw mf mg mv).symm y)

theorem extractG_def (mode : ModelMode) {mw mf mg mv : ℕ}
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    extractG mode y = eventG mode ((jointParamEquiv mode mw mf mg mv).symm y) := by rfl

/-- Extract the `v`-parameter block `y_v ∈ ℝ^{m_v}` from the joint parameter vector `y ∈ ℝ^m`. -/
def extractV (mode : ModelMode) {mw mf mg mv : ℕ} (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    Fin mv → ℝ := eventV mode ((jointParamEquiv mode mw mf mg mv).symm y)

theorem extractV_def (mode : ModelMode) {mw mf mg mv : ℕ}
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    extractV mode y = eventV mode ((jointParamEquiv mode mw mf mg mv).symm y) := by rfl

theorem measurable_extractW (mode : ModelMode) (mw mf mg mv : ℕ) :
    Measurable (extractW mode (mw := mw) (mf := mf) (mg := mg) (mv := mv)) :=
  (measurable_eventW mode).comp (measurable_jointParamEquiv_symm mode mw mf mg mv)

theorem measurable_extractF (mw mf mg mv : ℕ) :
    Measurable (extractF (mw := mw) (mf := mf) (mg := mg) (mv := mv)) :=
  measurable_eventF.comp (measurable_jointParamEquiv_symm .nonlinear mw mf mg mv)

theorem measurable_extractG (mode : ModelMode) (mw mf mg mv : ℕ) :
    Measurable (extractG mode (mw := mw) (mf := mf) (mg := mg) (mv := mv)) :=
  (measurable_eventG mode).comp (measurable_jointParamEquiv_symm mode mw mf mg mv)

theorem measurable_extractV (mode : ModelMode) (mw mf mg mv : ℕ) :
    Measurable (extractV mode (mw := mw) (mf := mf) (mg := mg) (mv := mv)) :=
  (measurable_eventV mode).comp (measurable_jointParamEquiv_symm mode mw mf mg mv)

@[simp] theorem extractW_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    extractW mode (jointNoiseVec mode yw yf yg yv ω) = fun k ↦ yw k (eventW mode ω) := by
  rw [extractW_def, jointNoiseVec_def, MeasurableEquiv.symm_apply_apply]; cases mode <;> rfl

@[simp] theorem extractF_jointNoiseVec {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    extractF (jointNoiseVec .nonlinear yw yf yg yv ω) = fun k ↦ yf k (eventF ω) := by
  rw [extractF_def, jointNoiseVec_def, MeasurableEquiv.symm_apply_apply]; rfl

@[simp] theorem extractG_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    extractG mode (jointNoiseVec mode yw yf yg yv ω) = fun k ↦ yg k (eventG mode ω) := by
  rw [extractG_def, jointNoiseVec_def, MeasurableEquiv.symm_apply_apply]; cases mode <;> rfl

@[simp] theorem extractV_jointNoiseVec (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    extractV mode (jointNoiseVec mode yw yf yg yv ω) = fun k ↦ yv k (eventV mode ω) := by
  rw [extractV_def, jointNoiseVec_def, MeasurableEquiv.symm_apply_apply]; cases mode <;> rfl

private theorem measurePreserving_extract_aux {mode : ModelMode} {Ωw Ωf Ωg Ωv Ωα : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    [MeasurableSpace Ωα] {μw : Measure Ωw} {μf : Measure Ωf} {μg : Measure Ωg} {μv : Measure Ωv}
    {μα : Measure Ωα} {mw mf mg mv mα : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} {yα : Fin mα → Ωα → ℝ}
    {ev : EventOmega mode Ωw Ωf Ωg Ωv → Ωα} (hy_meas : Measurable (jointNoiseVec mode yw yf yg yv))
    (hmp_ev : MeasurePreserving ev (eventMeasure mode μw μf μg μv) μα)
    (hyα : ∀ k, Measurable (yα k)) {ex : (Fin (jointDim mode mw mf mg mv) → ℝ) → Fin mα → ℝ}
    (hex : Measurable ex) (hcomp : ex ∘ jointNoiseVec mode yw yf yg yv = (fun ω k ↦ yα k ω) ∘ ev) :
    MeasurePreserving ex (jointNoiseMeasure mode μw μf μg μv yw yf yg yv)
      (μα.map fun ω k ↦ yα k ω) := by
  refine ⟨hex, ?_⟩; rw [jointNoiseMeasure_def, Measure.map_map hex hy_meas, hcomp,
    ← Measure.map_map (measurable_pi_iff.mpr hyα) hmp_ev.measurable, hmp_ev.map_eq]

theorem measurePreserving_extractW (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ} {yg : Fin mg → Ωg → ℝ}
    {yv : Fin mv → Ωv → ℝ} (hyw : ∀ k, Measurable (yw k))
    (hyf : mode = .nonlinear → ∀ k, Measurable (yf k)) (hyg : ∀ k, Measurable (yg k))
    (hyv : ∀ k, Measurable (yv k)) :
    MeasurePreserving (extractW mode (mw := mw) (mf := mf) (mg := mg) (mv := mv))
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) (μw.map fun ω k ↦ yw k ω) :=
  measurePreserving_extract_aux (measurable_jointNoiseVec mode hyw hyf hyg hyv)
    (measurePreserving_eventW mode μw μf μg μv) hyw (measurable_extractW mode mw mf mg mv)
    (by ext ω k; exact congrFun (extractW_jointNoiseVec mode yw yf yg yv ω) k)

theorem measurePreserving_extractF {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ} {yg : Fin mg → Ωg → ℝ}
    {yv : Fin mv → Ωv → ℝ} (hyw : ∀ k, Measurable (yw k)) (hyf : ∀ k, Measurable (yf k))
    (hyg : ∀ k, Measurable (yg k)) (hyv : ∀ k, Measurable (yv k)) :
    MeasurePreserving (extractF (mw := mw) (mf := mf) (mg := mg) (mv := mv))
      (jointNoiseMeasure .nonlinear μw μf μg μv yw yf yg yv) (μf.map fun ω k ↦ yf k ω) :=
  measurePreserving_extract_aux (measurable_jointNoiseVec .nonlinear hyw (fun _ ↦ hyf) hyg hyv)
    (measurePreserving_eventF μw μf μg μv) hyf (measurable_extractF mw mf mg mv)
    (by ext ω k; exact congrFun (extractF_jointNoiseVec yw yf yg yv ω) k)

theorem measurePreserving_extractG (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf] [IsProbabilityMeasure μg]
    [IsProbabilityMeasure μv] {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} (hyw : ∀ k, Measurable (yw k))
    (hyf : mode = .nonlinear → ∀ k, Measurable (yf k)) (hyg : ∀ k, Measurable (yg k))
    (hyv : ∀ k, Measurable (yv k)) :
    MeasurePreserving (extractG mode (mw := mw) (mf := mf) (mg := mg) (mv := mv))
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) (μg.map fun ω k ↦ yg k ω) :=
  measurePreserving_extract_aux (measurable_jointNoiseVec mode hyw hyf hyg hyv)
    (measurePreserving_eventG mode μw μf μg μv) hyg (measurable_extractG mode mw mf mg mv)
    (by ext ω k; exact congrFun (extractG_jointNoiseVec mode yw yf yg yv ω) k)

theorem measurePreserving_extractV (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u}
    [MeasurableSpace Ωw] [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv]
    (μw : Measure Ωw) (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv)
    [IsProbabilityMeasure μw] [IsProbabilityMeasure μf] [IsProbabilityMeasure μg]
    [IsProbabilityMeasure μv] {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} (hyw : ∀ k, Measurable (yw k))
    (hyf : mode = .nonlinear → ∀ k, Measurable (yf k)) (hyg : ∀ k, Measurable (yg k))
    (hyv : ∀ k, Measurable (yv k)) :
    MeasurePreserving (extractV mode (mw := mw) (mf := mf) (mg := mg) (mv := mv))
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) (μv.map fun ω k ↦ yv k ω) :=
  measurePreserving_extract_aux (measurable_jointNoiseVec mode hyw hyf hyg hyv)
    (measurePreserving_eventV mode μw μf μg μv) hyv (measurable_extractV mode mw mf mg mv)
    (by ext ω k; exact congrFun (extractV_jointNoiseVec mode yw yf yg yv ω) k)

/-- Hatted kernel parametrization `w_hat(y) = wtilde(y_w)` (`manuscript.tex:2402`). -/
def paramW {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {c : PhaseChoice}
    (mode : ModelMode) {mw mf mg mv : ℕ} (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) : KernelSpace D c := wtilde (extractW mode y)

theorem paramW_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {c : PhaseChoice}
    (mode : ModelMode) {mw mf mg mv : ℕ} (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    paramW mode wtilde y = wtilde (extractW mode y) := by rfl

@[simp] theorem paramW_jointNoiseVec {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {c : PhaseChoice} (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (wtilde : (Fin mw → ℝ) → KernelSpace D c) (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ)
    (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    paramW mode wtilde (jointNoiseVec mode yw yf yg yv ω) =
      wtilde (fun k ↦ yw k (eventW mode ω)) := by rw [paramW_def, extractW_jointNoiseVec]

/-- Hatted firing-rate parametrization `f_hat(y) = ftilde(y_f)` for `L = 0` (and `0` for `L = 1`)
(`manuscript.tex:2404`, corrected from `y_w` to `y_f`). -/
def paramF (mode : ModelMode) {mw mf mg mv : ℕ} (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) : BoundedContDiffOne :=
  match mode with | .linear => 0 | .nonlinear => ftilde (extractF y)

theorem paramF_def (mode : ModelMode) {mw mf mg mv : ℕ}
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne) (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    paramF mode ftilde y =
      match mode with | .linear => 0 | .nonlinear => ftilde (extractF y) := by rfl

@[simp] theorem paramF_linear {mw mf mg mv : ℕ} (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (y : Fin (jointDim .linear mw mf mg mv) → ℝ) : paramF .linear ftilde y = 0 := by rfl

@[simp] theorem paramF_nonlinear {mw mf mg mv : ℕ} (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (y : Fin (jointDim .nonlinear mw mf mg mv) → ℝ) :
    paramF .nonlinear ftilde y = ftilde (extractF y) := by rfl

theorem paramF_jointNoiseVec_nonlinear {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne) (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ)
    (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) (ω : EventOmega .nonlinear Ωw Ωf Ωg Ωv) :
    paramF .nonlinear ftilde (jointNoiseVec .nonlinear yw yf yg yv ω) =
      ftilde (fun k ↦ yf k (eventF ω)) := by rw [paramF_nonlinear, extractF_jointNoiseVec]

/-- Hatted forcing parametrization `g_hat(y) = gtilde(y_g)` (`manuscript.tex:2406`). -/
def paramG {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} {c : PhaseChoice}
    (mode : ModelMode) {mw mf mg mv : ℕ}
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) : C(Set.Icc (0 : ℝ) T, PhaseSpace D c) :=
  gtilde (extractG mode y)

theorem paramG_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} (mode : ModelMode) {mw mf mg mv : ℕ}
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    paramG mode gtilde y = gtilde (extractG mode y) := by rfl

@[simp] theorem paramG_jointNoiseVec {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} {c : PhaseChoice} (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)) (yw : Fin mw → Ωw → ℝ)
    (yf : Fin mf → Ωf → ℝ) (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ)
    (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    paramG mode gtilde (jointNoiseVec mode yw yf yg yv ω) =
      gtilde (fun k ↦ yg k (eventG mode ω)) := by rw [paramG_def, extractG_jointNoiseVec]

/-- Hatted initial-data parametrization `v_hat(y) = vtilde(y_v)` (`manuscript.tex:2408`,
corrected from `y_g` to `y_v`). -/
def paramV {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {c : PhaseChoice}
    (mode : ModelMode) {mw mf mg mv : ℕ} (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) : PhaseSpace D c := vtilde (extractV mode y)

theorem paramV_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} {c : PhaseChoice}
    (mode : ModelMode) {mw mf mg mv : ℕ} (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (y : Fin (jointDim mode mw mf mg mv) → ℝ) :
    paramV mode vtilde y = vtilde (extractV mode y) := by rfl

@[simp] theorem paramV_jointNoiseVec {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    {c : PhaseChoice} (mode : ModelMode) {Ωw Ωf Ωg Ωv : Type u} {mw mf mg mv : ℕ}
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c) (yw : Fin mw → Ωw → ℝ) (yf : Fin mf → Ωf → ℝ)
    (yg : Fin mg → Ωg → ℝ) (yv : Fin mv → Ωv → ℝ) (ω : EventOmega mode Ωw Ωf Ωg Ωv) :
    paramV mode vtilde (jointNoiseVec mode yw yf yg yv ω) =
      vtilde (fun k ↦ yv k (eventV mode ω)) := by rw [paramV_def, extractV_jointNoiseVec]

private theorem aestronglyMeasurable_of_ae_separable_factor {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {B : Type*} [TopologicalSpace B] [TopologicalSpace.PseudoMetrizableSpace B]
    [MeasurableSpace B] [BorelSpace B] {m : ℕ} {y : Fin m → Ω → ℝ} (hy : ∀ k, Measurable (y k))
    {f : Ω → B} {ftilde : (Fin m → ℝ) → B} (hf_strong : AEStronglyMeasurable f μ)
    (hftilde_meas : Measurable ftilde) (hf_eq : f = fun ω ↦ ftilde (fun k ↦ y k ω)) :
    AEStronglyMeasurable ftilde (μ.map (fun ω k ↦ y k ω)) := by
  obtain ⟨t, ht_sep, ht_ae⟩ := hf_strong.isSeparable_ae_range
  have hnull : (μ.map (fun ω k ↦ y k ω)) (ftilde ⁻¹' closure t)ᶜ = 0 := by
    rw [Measure.map_apply (measurable_pi_iff.mpr hy)
      (hftilde_meas isClosed_closure.measurableSet).compl]
    refine measure_mono_null (fun ω hω ↦ ?_) (ae_iff.mp ht_ae)
    change ftilde (fun k ↦ y k ω) ∉ closure t at hω
    rw [← congrFun hf_eq ω] at hω; exact fun ht ↦ hω (subset_closure ht)
  exact aestronglyMeasurable_iff_aemeasurable_separable.mpr
    ⟨hftilde_meas.aemeasurable, closure t, ht_sep.closure, ae_iff.mpr hnull⟩

/-- Solution predicate for **`prob:FiniteDimNRNF`** (`eq:FinDimNRNFOp`): `utilde` is strongly
`ρ`-measurable with values in `C¹([0, T], X)` and solves `u'(t, y) = N(t, u(t, y), y)`,
`u(0, y) = v_hat(y)` `ρ`-almost everywhere. -/
def IsFiniteDimNRNFSolution {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ)) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    Prop :=
  IsStrongRandomVariable ρ utilde ∧
  ∀ᵐ y ∂ρ, utilde y ⟨0, left_mem_Icc.mpr hT.le⟩ = paramV mode vtilde y ∧
    ∀ t : Set.Icc (0 : ℝ) T, (utilde y).derivFun t = vectorField mode c (utilde y t)
      (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t)

theorem isFiniteDimNRNFSolution_def {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ)) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsFiniteDimNRNFSolution hT mode c ρ wtilde ftilde gtilde vtilde utilde =
      (IsStrongRandomVariable ρ utilde ∧
      ∀ᵐ y ∂ρ, utilde y ⟨0, left_mem_Icc.mpr hT.le⟩ = paramV mode vtilde y ∧
        ∀ t : Set.Icc (0 : ℝ) T, (utilde y).derivFun t = vectorField mode c (utilde y t)
          (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t)) := by rfl

@[simp, grind =] theorem isFiniteDimNRNFSolution_iff {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ)) (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsFiniteDimNRNFSolution hT mode c ρ wtilde ftilde gtilde vtilde utilde ↔
      IsStrongRandomVariable ρ utilde ∧
      ∀ᵐ y ∂ρ, utilde y ⟨0, left_mem_Icc.mpr hT.le⟩ = paramV mode vtilde y ∧
        ∀ t : Set.Icc (0 : ℝ) T, (utilde y).derivFun t = vectorField mode c (utilde y t)
          (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t) := by
  exact Iff.rfl

theorem isFiniteDimNRNFSolution_linear_ftilde_congr {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))}
    [CompactSpace D] {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {mw mf mg mv : ℕ}
    (ρ : Measure (Fin (jointDim .linear mw mf mg mv) → ℝ))
    (wtilde : (Fin mw → ℝ) → KernelSpace D c) (ftilde₁ ftilde₂ : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c)
    (utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)) :
    IsFiniteDimNRNFSolution hT .linear c ρ wtilde ftilde₁ gtilde vtilde utilde ↔
      IsFiniteDimNRNFSolution hT .linear c ρ wtilde ftilde₂ gtilde vtilde utilde := by
  simp only [isFiniteDimNRNFSolution_iff, paramF_linear]

/-- Pointwise equivalence between the parametric finite-dimensional ODE condition at `y` and
`IsNRNFPathSolution` on the parameter space at `(jointParamEquiv mode mw mf mg mv).symm y`. -/
theorem isFiniteDimNRNFSolution_pointwise_iff_isNRNFPathSolution
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} (hT : 0 < T)
    (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ} (wtilde : (Fin mw → ℝ) → KernelSpace D c)
    (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    (gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c))
    (vtilde : (Fin mv → ℝ) → PhaseSpace D c) (y : Fin (jointDim mode mw mf mg mv) → ℝ)
    (u₀ : ContDiffOneIcc T hT (PhaseSpace D c)) :
    (u₀ ⟨0, left_mem_Icc.mpr hT.le⟩ = paramV mode vtilde y ∧
      ∀ t : Set.Icc (0 : ℝ) T, u₀.derivFun t = vectorField mode c (u₀ t)
        (paramW mode wtilde y) (paramF mode ftilde y) (paramG mode gtilde y t)) ↔
      IsNRNFPathSolution hT mode c wtilde ftilde gtilde vtilde
        ((jointParamEquiv mode mw mf mg mv).symm y) u₀ := by
  rw [isNRNFPathSolution_iff]
  have hv : paramV mode vtilde y =
      vtilde (eventV mode ((jointParamEquiv mode mw mf mg mv).symm y)) := by
    rw [paramV_def, extractV_def]
  have hvf : ∀ t : Set.Icc (0 : ℝ) T, vectorField mode c (u₀ t) (paramW mode wtilde y)
      (paramF mode ftilde y) (paramG mode gtilde y t) = randVectorField D mode c wtilde ftilde
        gtilde t (u₀ t) ((jointParamEquiv mode mw mf mg mv).symm y) := fun t ↦ by
    rw [randVectorField_def, paramW_def, paramG_def, extractW_def, extractG_def]
    cases mode with
    | linear => rw [paramF_linear, eventFOrZero_linear]
    | nonlinear => rw [paramF_nonlinear, eventFOrZero_nonlinear, extractF_def]
  simp only [hv, hvf]

/-- `ρ`-almost sure uniqueness of solutions to `prob:FiniteDimNRNF`. -/
theorem eq_of_isFiniteDimNRNFSolution {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (mode : ModelMode) (c : PhaseChoice) {mw mf mg mv : ℕ}
    {ρ : Measure (Fin (jointDim mode mw mf mg mv) → ℝ)} {wtilde : (Fin mw → ℝ) → KernelSpace D c}
    {ftilde : (Fin mf → ℝ) → BoundedContDiffOne}
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c}
    {u₁ u₂ : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hu₁ : IsFiniteDimNRNFSolution hT mode c ρ wtilde ftilde gtilde vtilde u₁)
    (hu₂ : IsFiniteDimNRNFSolution hT mode c ρ wtilde ftilde gtilde vtilde u₂) : u₁ =ᵐ[ρ] u₂ := by
  filter_upwards [hu₁.2, hu₂.2] with y hy₁ hy₂
  rw [isFiniteDimNRNFSolution_pointwise_iff_isNRNFPathSolution] at hy₁ hy₂
  exact eq_of_isNRNFPathSolution hT mode c wtilde ftilde gtilde vtilde hy₁ hy₂

/-- Transfer lemma: if `utilde` is strongly measurable and `utilde ∘ jointNoiseVec` solves
`prob:NRNF`, then `utilde` solves `prob:FiniteDimNRNF` with respect to `jointNoiseMeasure`. -/
theorem isFiniteDimNRNFSolution_of_isNRNFSolution_comp
    {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D] {T : ℝ} (hT : 0 < T)
    (mode : ModelMode) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {mw mf mg mv : ℕ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ} {yg : Fin mg → Ωg → ℝ}
    {yv : Fin mv → Ωv → ℝ} (hyw_meas : ∀ k, Measurable (yw k))
    (hyf_meas : mode = .nonlinear → ∀ k, Measurable (yf k)) (hyg_meas : ∀ k, Measurable (yg k))
    (hyv_meas : ∀ k, Measurable (yv k)) {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c}
    {wtilde : (Fin mw → ℝ) → KernelSpace D c} {ftilde : (Fin mf → ℝ) → BoundedContDiffOne}
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c} (hw_sm : StronglyMeasurable wtilde)
    (hw_eq : w = fun ω ↦ wtilde (fun k ↦ yw k ω))
    (hf_strong : mode = .nonlinear → IsStrongRandomVariable μf f)
    (hftilde_meas : mode = .nonlinear → Measurable ftilde)
    (hf_eq : mode = .nonlinear → f = fun ω ↦ ftilde (fun k ↦ yf k ω))
    (hg_sm : StronglyMeasurable gtilde) (hg_eq : g = fun ω ↦ gtilde (fun k ↦ yg k ω))
    (hv_sm : StronglyMeasurable vtilde) (hv_eq : v = fun ω ↦ vtilde (fun k ↦ yv k ω))
    {utilde : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c)}
    (hutilde_sm : StronglyMeasurable utilde)
    (hsol : IsNRNFSolution hT mode c μw μf μg μv w f g v
      (fun ω ↦ utilde (jointNoiseVec mode yw yf yg yv ω))) :
    IsFiniteDimNRNFSolution hT mode c
      (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) wtilde ftilde gtilde vtilde utilde := by
  let ρ := jointNoiseMeasure mode μw μf μg μv yw yf yg yv
  let Φ : (Fin (jointDim mode mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c) :=
    fun y ↦ volterraPhi hT mode c wtilde ftilde gtilde vtilde (utilde y).toFun
      ((jointParamEquiv mode mw mf mg mv).symm y)
  have hmp_param := measurePreserving_jointParamEquiv mode μw μf μg μv
    hyw_meas hyf_meas hyg_meas hyv_meas
  have hΦ_meas : AEStronglyMeasurable Φ ρ := by
    have hcomp_meas := aestronglyMeasurable_volterraPhi_comp_contDiffOne hT mode c
      (μw.map fun ω k ↦ yw k ω) (μf.map fun ω k ↦ yf k ω)
      (μg.map fun ω k ↦ yg k ω) (μv.map fun ω k ↦ yv k ω) hw_sm.aestronglyMeasurable
      (fun hm ↦ aestronglyMeasurable_of_ae_separable_factor (hyf_meas hm) (hf_strong hm)
        (hftilde_meas hm) (hf_eq hm)) hg_sm.aestronglyMeasurable hv_sm.aestronglyMeasurable
      (hutilde_sm.comp_measurable
        (measurable_jointParamEquiv mode mw mf mg mv)).aestronglyMeasurable
    rw [show Φ = (fun ξ ↦ volterraPhi hT mode c wtilde ftilde gtilde vtilde
        (utilde (jointParamEquiv mode mw mf mg mv ξ)).toFun ξ) ∘
        (jointParamEquiv mode mw mf mg mv).symm from by
      ext y; simp only [Φ, Function.comp_apply, MeasurableEquiv.apply_symm_apply]]
    exact hcomp_meas.comp_quasiMeasurePreserving hmp_param.symm.quasiMeasurePreserving
  have hΦ_pullback : ∀ ω, Φ (jointNoiseVec mode yw yf yg yv ω) =
      volterraPhi hT mode c w f g v (utilde (jointNoiseVec mode yw yf yg yv ω)).toFun ω :=
    fun ω ↦ by
      dsimp only [Φ]; ext t; rw [volterraPhi_apply, volterraPhi_apply]
      rw [show vtilde (eventV mode ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω))) = v (eventV mode ω) from by
        change paramV mode vtilde (jointNoiseVec mode yw yf yg yv ω) = _
        rw [paramV_jointNoiseVec, congrFun hv_eq (eventV mode ω)]]
      congr 1; refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [randVectorField_def, randVectorField_def]
      have hw_pt : wtilde (eventW mode ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω))) = w (eventW mode ω) := by
        change paramW mode wtilde (jointNoiseVec mode yw yf yg yv ω) = _
        rw [paramW_jointNoiseVec, congrFun hw_eq (eventW mode ω)]
      have hg_pt : gtilde (eventG mode ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω))) = g (eventG mode ω) := by
        change paramG mode gtilde (jointNoiseVec mode yw yf yg yv ω) = _
        rw [paramG_jointNoiseVec, congrFun hg_eq (eventG mode ω)]
      have hf_pt : eventFOrZero mode ftilde ((jointParamEquiv mode mw mf mg mv).symm
          (jointNoiseVec mode yw yf yg yv ω)) = eventFOrZero mode f ω := by
        cases mode with
        | linear => rfl
        | nonlinear =>
            change ftilde (extractF (jointNoiseVec .nonlinear yw yf yg yv ω)) = f (eventF ω)
            rw [extractF_jointNoiseVec, congrFun (hf_eq rfl) (eventF ω)]
      rw [hw_pt, hg_pt, hf_pt]
  have hsol_vol := (isNRNFSolution_iff_ae_eq_volterraPhi hT mode c μw μf μg μv w f g v _).mp hsol
  have hdiff_ae_zero :
      (fun ω ↦ (utilde - Φ) (jointNoiseVec mode yw yf yg yv ω)) =ᵐ[eventMeasure mode μw μf μg μv]
        0 := by
    filter_upwards [hsol_vol.2] with ω hω
    change utilde (jointNoiseVec mode yw yf yg yv ω) - Φ (jointNoiseVec mode yw yf yg yv ω) = 0
    rw [hΦ_pullback ω, ← hω, sub_self]
  have hnorm_zero : eLpNorm (utilde - Φ) 1 ρ = 0 := by
    dsimp only [ρ]
    rw [jointNoiseMeasure_def, eLpNorm_map_measure (hutilde_sm.aestronglyMeasurable.sub hΦ_meas)
      (measurable_jointNoiseVec mode hyw_meas hyf_meas hyg_meas hyv_meas).aemeasurable]
    exact eLpNorm_eq_zero_of_ae_zero hdiff_ae_zero
  refine ⟨hutilde_sm.aestronglyMeasurable, ?_⟩
  filter_upwards [((eLpNorm_eq_zero_iff (μ := ρ) (f := utilde - Φ) one_ne_zero).mp hnorm_zero).mono
    fun _ hy ↦ sub_eq_zero.mp hy] with y hy
  rw [isFiniteDimNRNFSolution_pointwise_iff_isNRNFPathSolution]
  exact (isNRNFPathSolution_iff_eq_volterraPhi hT mode c wtilde ftilde gtilde vtilde
    ((jointParamEquiv mode mw mf mg mv).symm y) (utilde y)).mpr hy

private theorem memLp_param_of_extract {mode : ModelMode} {Ωw Ωf Ωg Ωv Ωα : Type u}
    {B : Type*} [NormedAddCommGroup B] [MeasurableSpace Ωw] [MeasurableSpace Ωf]
    [MeasurableSpace Ωg] [MeasurableSpace Ωv] [MeasurableSpace Ωα]
    {μw : Measure Ωw} {μf : Measure Ωf} {μg : Measure Ωg} {μv : Measure Ωv} {μα : Measure Ωα}
    {mw mf mg mv mα : ℕ} {p : ℝ≥0∞} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    (hy_aem : AEMeasurable (jointNoiseVec mode yw yf yg yv) (eventMeasure mode μw μf μg μv))
    {ev : EventOmega mode Ωw Ωf Ωg Ωv → Ωα}
    (hmp_ev : MeasurePreserving ev (eventMeasure mode μw μf μg μv) μα)
    {ex : (Fin (jointDim mode mw mf mg mv) → ℝ) → Fin mα → ℝ} (hex : Measurable ex)
    {φtil : (Fin mα → ℝ) → B} (hφtil_sm : StronglyMeasurable φtil) {g : Ωα → B}
    (hg_mem : MemLp g p μα) {yα : Fin mα → Ωα → ℝ}
    (hex_eq : ∀ ω, ex (jointNoiseVec mode yw yf yg yv ω) = fun k ↦ yα k (ev ω))
    (hg_eq : g = fun ω ↦ φtil (fun k ↦ yα k ω)) :
    MemLp (φtil ∘ ex) p (jointNoiseMeasure mode μw μf μg μv yw yf yg yv) := by
  rw [jointNoiseMeasure_def, memLp_map_measure_iff
    (hφtil_sm.comp_measurable hex).aestronglyMeasurable hy_aem,
    show (φtil ∘ ex) ∘ jointNoiseVec mode yw yf yg yv = g ∘ ev from funext fun ω ↦ by
      simp only [Function.comp_apply, hex_eq, congrFun hg_eq (ev ω)]]
  exact hg_mem.comp_measurePreserving hmp_ev

/-- **`cor:uLRho` (part 1, linear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞` and `L = 1`,
the hatted parametric inputs satisfy `w_hat ∈ L^∞_ρ(Γ, W)`, `g_hat ∈ L^p_ρ(Γ, C⁰(J, X))`, and
`v_hat ∈ L^p_ρ(Γ, X)`, and `prob:FiniteDimNRNF` admits a unique solution
`u_tilde ∈ L^p_ρ(Γ, C¹(J, X))` (with `(u_tilde ·).toFun ∈ L^p_ρ(Γ, C⁰(J, X))`). -/
theorem cor_uLRho_linear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ}
    {Γw : Fin mw → Set ℝ} {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ}
    (yf : Fin mf → Ωf → ℝ) {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ}
    {wtilde : (Fin mw → ℝ) → KernelSpace D c} (ftilde : (Fin mf → ℝ) → BoundedContDiffOne)
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c}
    (hw_dom : ∀ k ω, yw k ω ∈ Γw k) (hw_indep : ProbabilityTheory.iIndepFun yw μw)
    (hw_meas : ∀ k, Measurable (yw k)) (hw_mem : MemLp w ∞ μw) (hw_sm : StronglyMeasurable wtilde)
    (hw_eq : w = fun ω ↦ wtilde (fun k ↦ yw k ω))
    (hg_dom : ∀ k ω, yg k ω ∈ Γg k) (hg_indep : ProbabilityTheory.iIndepFun yg μg)
    (hg_meas : ∀ k, Measurable (yg k)) (hg_mem : MemLp g p μg) (hg_sm : StronglyMeasurable gtilde)
    (hg_eq : g = fun ω ↦ gtilde (fun k ↦ yg k ω))
    (hv_dom : ∀ k ω, yv k ω ∈ Γv k) (hv_indep : ProbabilityTheory.iIndepFun yv μv)
    (hv_meas : ∀ k, Measurable (yv k)) (hv_mem : MemLp v p μv) (hv_sm : StronglyMeasurable vtilde)
    (hv_eq : v = fun ω ↦ vtilde (fun k ↦ yv k ω)) :
    let ρ := jointNoiseMeasure .linear μw μf μg μv yw yf yg yv
    MemLp (paramW .linear wtilde) ∞ ρ ∧ MemLp (paramG .linear gtilde) p ρ ∧
    MemLp (paramV .linear vtilde) p ρ ∧
    ∃ utilde : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
      IsFiniteDimNRNFSolution hT .linear c ρ wtilde ftilde gtilde vtilde utilde ∧
      MemLp utilde p ρ ∧ MemLp (fun y ↦ (utilde y).toFun) p ρ ∧
      ∀ uhat : (Fin (jointDim .linear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
        IsFiniteDimNRNFSolution hT .linear c ρ wtilde ftilde gtilde vtilde uhat →
        uhat =ᵐ[ρ] utilde := by
  let ρ := jointNoiseMeasure .linear μw μf μg μv yw yf yg yv
  have hjoint_aem : AEMeasurable (jointNoiseVec .linear yw yf yg yv)
      (eventMeasure .linear μw μf μg μv) :=
    (measurable_jointNoiseVec .linear hw_meas (fun h ↦ by cases h) hg_meas hv_meas).aemeasurable
  obtain ⟨u₀, utilde, hutilde_sm, hu₀_eq, hu₀_sol, hu₀_fin, _, _⟩ :=
    finDimNoise_linear hT c μw μf μg μv (fun _ ↦ 0) hp1 hptop (fun _ ↦ Set.univ) yf
      ⟨hw_dom, hw_indep, hw_meas, hw_mem, wtilde, hw_sm, hw_eq⟩
      ⟨hg_dom, hg_indep, hg_meas, hg_mem, gtilde, hg_sm, hg_eq⟩
      ⟨hv_dom, hv_indep, hv_meas, hv_mem, vtilde, hv_sm, hv_eq⟩
  rw [hu₀_eq] at hu₀_sol
  have hfd_sol := isFiniteDimNRNFSolution_of_isNRNFSolution_comp (ftilde := ftilde) hT .linear c
    μw μf μg μv hw_meas (fun h ↦ by cases h) hg_meas hv_meas hw_sm hw_eq (fun h ↦ by cases h)
    (fun h ↦ by cases h) (fun h ↦ by cases h) hg_sm hg_eq hv_sm hv_eq hutilde_sm hu₀_sol
  have hutilde_mem : MemLp utilde p ρ := by
    dsimp only [ρ]
    rw [jointNoiseMeasure_def, memLp_map_measure_iff hutilde_sm.aestronglyMeasurable hjoint_aem]
    simpa only [Function.comp_def, ← hu₀_eq] using hu₀_fin.memLp
  exact ⟨memLp_param_of_extract hjoint_aem (measurePreserving_eventW .linear μw μf μg μv)
      (measurable_extractW .linear mw mf mg mv) hw_sm hw_mem
      (extractW_jointNoiseVec .linear yw yf yg yv) hw_eq,
    memLp_param_of_extract hjoint_aem (measurePreserving_eventG .linear μw μf μg μv)
      (measurable_extractG .linear mw mf mg mv) hg_sm hg_mem
      (extractG_jointNoiseVec .linear yw yf yg yv) hg_eq,
    memLp_param_of_extract hjoint_aem (measurePreserving_eventV .linear μw μf μg μv)
      (measurable_extractV .linear mw mf mg mv) hv_sm hv_mem
      (extractV_jointNoiseVec .linear yw yf yg yv) hv_eq,
    utilde, hfd_sol, hutilde_mem,
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := PhaseSpace D c)).comp_memLp' hutilde_mem,
    fun _ huhat ↦ eq_of_isFiniteDimNRNFSolution hT .linear c huhat hfd_sol⟩

/-- **`cor:uLRho` (part 2, nonlinear case)**: under `hyp:finDimNoise` with `1 ≤ p < ∞` and
`L = 0`, the hatted parametric inputs satisfy `w_hat ∈ L^p_ρ(Γ, W)`, `f_hat.toBCF ∈ L^p_ρ(Γ, BC)`,
`g_hat ∈ L^p_ρ(Γ, C⁰(J, X))`, and `v_hat ∈ L^p_ρ(Γ, X)`, and `prob:FiniteDimNRNF` admits a unique
solution `u_tilde ∈ L^p_ρ(Γ, C¹(J, X))` (with `(u_tilde ·).toFun ∈ L^p_ρ(Γ, C⁰(J, X))`). -/
theorem cor_uLRho_nonlinear {d : ℕ} {D : Set (EuclideanSpace ℝ (Fin d))} [CompactSpace D]
    {T : ℝ} (hT : 0 < T) (c : PhaseChoice) {Ωw Ωf Ωg Ωv : Type u} [MeasurableSpace Ωw]
    [MeasurableSpace Ωf] [MeasurableSpace Ωg] [MeasurableSpace Ωv] (μw : Measure Ωw)
    (μf : Measure Ωf) (μg : Measure Ωg) (μv : Measure Ωv) [IsProbabilityMeasure μw]
    [IsProbabilityMeasure μf] [IsProbabilityMeasure μg] [IsProbabilityMeasure μv]
    {w : Ωw → KernelSpace D c} {f : Ωf → BoundedContDiffOne}
    {g : Ωg → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)} {v : Ωv → PhaseSpace D c} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ∞) {mw mf mg mv : ℕ} {Γw : Fin mw → Set ℝ} {Γf : Fin mf → Set ℝ}
    {Γg : Fin mg → Set ℝ} {Γv : Fin mv → Set ℝ} {yw : Fin mw → Ωw → ℝ} {yf : Fin mf → Ωf → ℝ}
    {yg : Fin mg → Ωg → ℝ} {yv : Fin mv → Ωv → ℝ} {wtilde : (Fin mw → ℝ) → KernelSpace D c}
    {ftilde : (Fin mf → ℝ) → BoundedContDiffOne}
    {gtilde : (Fin mg → ℝ) → C(Set.Icc (0 : ℝ) T, PhaseSpace D c)}
    {vtilde : (Fin mv → ℝ) → PhaseSpace D c}
    (hw_dom : ∀ k ω, yw k ω ∈ Γw k) (hw_indep : ProbabilityTheory.iIndepFun yw μw)
    (hw_meas : ∀ k, Measurable (yw k)) (hw_mem : MemLp w p μw) (hw_sm : StronglyMeasurable wtilde)
    (hw_eq : w = fun ω ↦ wtilde (fun k ↦ yw k ω))
    (hf_dom : ∀ k ω, yf k ω ∈ Γf k) (hf_indep : ProbabilityTheory.iIndepFun yf μf)
    (hf_meas : ∀ k, Measurable (yf k)) (hf_strong : IsStrongRandomVariable μf f)
    (hf_bcf : MemLp (fun ω ↦ (f ω).toBCF) p μf) (hftilde_meas : Measurable ftilde)
    (hf_eq : f = fun ω ↦ ftilde (fun k ↦ yf k ω))
    (hg_dom : ∀ k ω, yg k ω ∈ Γg k) (hg_indep : ProbabilityTheory.iIndepFun yg μg)
    (hg_meas : ∀ k, Measurable (yg k)) (hg_mem : MemLp g p μg) (hg_sm : StronglyMeasurable gtilde)
    (hg_eq : g = fun ω ↦ gtilde (fun k ↦ yg k ω))
    (hv_dom : ∀ k ω, yv k ω ∈ Γv k) (hv_indep : ProbabilityTheory.iIndepFun yv μv)
    (hv_meas : ∀ k, Measurable (yv k)) (hv_mem : MemLp v p μv) (hv_sm : StronglyMeasurable vtilde)
    (hv_eq : v = fun ω ↦ vtilde (fun k ↦ yv k ω)) :
    let ρ := jointNoiseMeasure .nonlinear μw μf μg μv yw yf yg yv
    MemLp (paramW .nonlinear wtilde) p ρ ∧
    MemLp (fun y ↦ (paramF .nonlinear ftilde y).toBCF) p ρ ∧
    MemLp (paramG .nonlinear gtilde) p ρ ∧ MemLp (paramV .nonlinear vtilde) p ρ ∧
    ∃ utilde : (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
      IsFiniteDimNRNFSolution hT .nonlinear c ρ wtilde ftilde gtilde vtilde utilde ∧
      MemLp utilde p ρ ∧ MemLp (fun y ↦ (utilde y).toFun) p ρ ∧
      ∀ uhat : (Fin (jointDim .nonlinear mw mf mg mv) → ℝ) → ContDiffOneIcc T hT (PhaseSpace D c),
        IsFiniteDimNRNFSolution hT .nonlinear c ρ wtilde ftilde gtilde vtilde uhat →
        uhat =ᵐ[ρ] utilde := by
  let ρ := jointNoiseMeasure .nonlinear μw μf μg μv yw yf yg yv
  have hjoint_aem : AEMeasurable (jointNoiseVec .nonlinear yw yf yg yv)
      (eventMeasure .nonlinear μw μf μg μv) :=
    (measurable_jointNoiseVec .nonlinear hw_meas (fun _ ↦ hf_meas) hg_meas hv_meas).aemeasurable
  have hf_param : MemLp (fun y ↦ (paramF .nonlinear ftilde y).toBCF) p ρ := by
    have hftilde_sm := aestronglyMeasurable_of_ae_separable_factor hf_meas hf_strong
      hftilde_meas hf_eq
    have hmp_f := measurePreserving_extractF μw μf μg μv hw_meas hf_meas hg_meas hv_meas
    have hsm : AEStronglyMeasurable (fun y ↦ (paramF .nonlinear ftilde y).toBCF) ρ :=
      BoundedContDiffOne.toBCFCLM.continuous.comp_aestronglyMeasurable
        (hftilde_sm.comp_quasiMeasurePreserving hmp_f.quasiMeasurePreserving)
    dsimp only [ρ] at hsm ⊢
    rw [jointNoiseMeasure_def] at hsm ⊢
    rw [memLp_map_measure_iff hsm hjoint_aem]
    have hcomp : (fun y ↦ (paramF .nonlinear ftilde y).toBCF) ∘
        jointNoiseVec .nonlinear yw yf yg yv = (fun ω ↦ (f ω).toBCF) ∘ eventF :=
      funext fun ω ↦ by
        simp only [Function.comp_apply, paramF_jointNoiseVec_nonlinear, congrFun hf_eq (eventF ω)]
    rw [hcomp]; exact hf_bcf.comp_measurePreserving (measurePreserving_eventF μw μf μg μv)
  obtain ⟨u₀, utilde, hutilde_sm, hu₀_eq, hu₀_sol, hu₀_fin, _, _⟩ :=
    finDimNoise_nonlinear hT c μw μf μg μv hp1 hptop
      ⟨hw_dom, hw_indep, hw_meas, hw_mem, wtilde, hw_sm, hw_eq⟩
      ⟨hf_dom, hf_indep, hf_meas, hf_strong, hf_bcf, ftilde, hftilde_meas, hf_eq⟩
      ⟨hg_dom, hg_indep, hg_meas, hg_mem, gtilde, hg_sm, hg_eq⟩
      ⟨hv_dom, hv_indep, hv_meas, hv_mem, vtilde, hv_sm, hv_eq⟩
  rw [hu₀_eq] at hu₀_sol
  have hfd_sol := isFiniteDimNRNFSolution_of_isNRNFSolution_comp hT .nonlinear c μw μf μg μv
    hw_meas (fun _ ↦ hf_meas) hg_meas hv_meas hw_sm hw_eq (fun _ ↦ hf_strong)
    (fun _ ↦ hftilde_meas) (fun _ ↦ hf_eq) hg_sm hg_eq hv_sm hv_eq hutilde_sm hu₀_sol
  have hutilde_mem : MemLp utilde p ρ := by
    dsimp only [ρ]
    rw [jointNoiseMeasure_def, memLp_map_measure_iff hutilde_sm.aestronglyMeasurable hjoint_aem]
    simpa only [Function.comp_def, ← hu₀_eq] using hu₀_fin.memLp
  exact ⟨memLp_param_of_extract hjoint_aem (measurePreserving_eventW .nonlinear μw μf μg μv)
      (measurable_extractW .nonlinear mw mf mg mv) hw_sm hw_mem
      (extractW_jointNoiseVec .nonlinear yw yf yg yv) hw_eq,
    hf_param,
    memLp_param_of_extract hjoint_aem (measurePreserving_eventG .nonlinear μw μf μg μv)
      (measurable_extractG .nonlinear mw mf mg mv) hg_sm hg_mem
      (extractG_jointNoiseVec .nonlinear yw yf yg yv) hg_eq,
    memLp_param_of_extract hjoint_aem (measurePreserving_eventV .nonlinear μw μf μg μv)
      (measurable_extractV .nonlinear mw mf mg mv) hv_sm hv_mem
      (extractV_jointNoiseVec .nonlinear yw yf yg yv) hv_eq,
    utilde, hfd_sol, hutilde_mem,
    (ContDiffOneIcc.toC0CLM (T := T) (hT := hT) (Y := PhaseSpace D c)).comp_memLp' hutilde_mem,
    fun _ huhat ↦ eq_of_isFiniteDimNRNFSolution hT .nonlinear c huhat hfd_sol⟩

end FiniteDimProblemAndCor

end Papers.arxiv_2505_16343
