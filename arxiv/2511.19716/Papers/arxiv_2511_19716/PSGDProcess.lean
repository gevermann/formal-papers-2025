module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Scott, Tianshi Xu, Ziyuan Tang,
   Alexandra Pichette-Emmons, Qiang Ye, Yousef Saad, Yuanzhe Xi, "Design Criteria for SGD
   Preconditioners: Local Conditioning, Noise Floors, and Basin Stability", arXiv:2511.19716,
   https://arxiv.org/abs/2511.19716. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.WeightedGMRES
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Process.Adapted
public import Papers.arxiv_2511_19716.StochasticVariance

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Probability.Independence.Basic
import TauCeti.Probability.Independence.CondExp

/-!
# Preconditioned SGD Iterate Process, Natural Sample Filtration, and Moment Bounds

This module formalizes the stochastic process infrastructure, natural sample filtration, and
`M⁻¹`-weighted stochastic gradient moment bounds for preconditioned stochastic gradient descent
(PSGD) on `EuclideanSpace ℝ ι`:

1. **PSGD iterate process (`psgdIterates`)**: inductive iterate sequence anchored at `w₁` for
   indices `0` and `1` and updated via `w_{k+1} = w_k - α_k M⁻¹ g(w_k, ξ_k)` for `k ≥ 1`,
   joint measurability of `psgdStep` and `psgdIterates`, and independence of `w_k` from the
   current sample `ξ_k`.
2. **Natural sample filtration (`sampleFiltration`)**: filtration
   `ℱ_k = σ(ξ_1, ..., ξ_{k-1})` (`⊥` for `k ≤ 1`), `Adapted` and `StronglyAdapted` properties
   of `psgdIterates`, independence of `ξ_k` from `ℱ_k`, and conditional expectation evaluation
   for `f(X, ξ_k)` when `X` is `ℱ_k`-measurable.
3. **Preconditioned moment bounds (`HasMMomentBounds`)**: first-moment alignment, first-moment
   norm bound, affine `M⁻¹`-weighted variance growth, Euclidean (`M = 1`) specialization, and the
   implied quadratic second-moment bound.

All declarations are proved in Lean with standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2511.19716».psgdIterates`, `Papers.«arxiv-2511.19716».psgdIterates_zero`,
  `Papers.«arxiv-2511.19716».psgdIterates_one`, `Papers.«arxiv-2511.19716».psgdIterates_succ`,
  `Papers.«arxiv-2511.19716».isPSGDSequence_psgdIterates`,
  `Papers.«arxiv-2511.19716».measurable_psgdStep`,
  `Papers.«arxiv-2511.19716».measurable_psgdIterates`,
  `Papers.«arxiv-2511.19716».indepFun_psgdIterates_sample`.
- `Papers.«arxiv-2511.19716».sampleFiltration`,
  `Papers.«arxiv-2511.19716».sampleFiltration_apply`,
  `Papers.«arxiv-2511.19716».sampleFiltration_zero`,
  `Papers.«arxiv-2511.19716».sampleFiltration_one`,
  `Papers.«arxiv-2511.19716».measurable_sample_of_lt`,
  `Papers.«arxiv-2511.19716».adapted_psgdIterates`,
  `Papers.«arxiv-2511.19716».stronglyAdapted_psgdIterates`,
  `Papers.«arxiv-2511.19716».indep_sample_sampleFiltration`,
  `Papers.«arxiv-2511.19716».condExp_comp_sampleFiltration_ae_eq`.
- `Papers.«arxiv-2511.19716».HasMMomentBounds`,
  `Papers.«arxiv-2511.19716».hasMMomentBounds_def`,
  `Papers.«arxiv-2511.19716».hasMMomentBounds_iff`,
  `Papers.«arxiv-2511.19716».HasMMomentBounds.of_forall`,
  `Papers.«arxiv-2511.19716».hasMMomentBounds_one_iff`,
  `Papers.«arxiv-2511.19716».second_moment_le_of_hasMMomentBounds`.

## Source correspondence

Read against `main.tex` (`arXiv:2511.19716`):
- `\label{alg:PSGD}`: `psgdIterates`, `psgdIterates_succ`, `isPSGDSequence_psgdIterates`,
  `measurable_psgdIterates`, `indepFun_psgdIterates_sample`.
- `\label{sec:local}` (natural filtration `ℱ_k`): `sampleFiltration`, `adapted_psgdIterates`,
  `stronglyAdapted_psgdIterates`, `indep_sample_sampleFiltration`,
  `condExp_comp_sampleFiltration_ae_eq`.
- `\label{assumption:66}`, `\label{ass:3}`, `\label{eq:9}`: `HasMMomentBounds`,
  `hasMMomentBounds_def`, `hasMMomentBounds_iff`, `HasMMomentBounds.of_forall`,
  `hasMMomentBounds_one_iff`, `second_moment_le_of_hasMMomentBounds`.

-/

public section

namespace Papers.arxiv_2511_19716

open Filter MeasureTheory ProbabilityTheory
open scoped InnerProductSpace MatrixOrder RealInnerProductSpace Topology

/-! ### Section 1: Preconditioned SGD Iterate Process -/

section PSGDIterates

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]

/-- Global preconditioned SGD iterate process `w_k(ω)` on `EuclideanSpace ℝ ι`, anchored at `w₁`
for indices `0` and `1` and updated via
`w_{k+1}(ω) = psgdStep M (α k) (w_k(ω)) (g (w_k(ω)) (ξ k ω))` for `1 ≤ k`. -/
noncomputable def psgdIterates (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ) :
    ℕ → Ω → EuclideanSpace ℝ ι
  | 0, _ => w₁
  | 1, _ => w₁
  | k + 2, ω =>
      let prev := psgdIterates M α w₁ g ξ (k + 1) ω
      psgdStep M (α (k + 1)) prev (g prev (ξ (k + 1) ω))

@[simp, grind =]
theorem psgdIterates_zero (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    psgdIterates M α w₁ g ξ 0 ω = w₁ := by rfl

@[simp, grind =]
theorem psgdIterates_one (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    psgdIterates M α w₁ g ξ 1 ω = w₁ := by rfl

/-- Step recurrence for `psgdIterates` at every index `k ≥ 1`. -/
theorem psgdIterates_succ (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ)
    {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    psgdIterates M α w₁ g ξ (k + 1) ω =
      psgdStep M (α k) (psgdIterates M α w₁ g ξ k ω)
        (g (psgdIterates M α w₁ g ξ k ω) (ξ k ω)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rfl

/-- Samplewise verification that `psgdIterates` satisfies `IsPSGDSequence`. -/
theorem isPSGDSequence_psgdIterates (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ) (ω : Ω) :
    IsPSGDSequence M α (fun k ↦ psgdIterates M α w₁ g ξ k ω)
      (fun k ↦ g (psgdIterates M α w₁ g ξ k ω) (ξ k ω)) := by
  rw [isPSGDSequence_iff]
  intro k hk
  exact psgdIterates_succ M α w₁ g ξ hk ω

/-- Joint measurability of `psgdStep M α` as a map on `EuclideanSpace ℝ ι × EuclideanSpace ℝ ι`. -/
theorem measurable_psgdStep (M : Matrix ι ι ℝ) (α : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ psgdStep M α p.1 p.2) := by
  have hlin : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹) := ContinuousLinearMap.continuous _
  have hfn : (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ psgdStep M α p.1 p.2) =
      fun p ↦ p.1 - α • Matrix.toEuclideanCLM (𝕜 := ℝ) M⁻¹ p.2 := by
    ext1 p; rw [psgdStep_def, Matrix.toEuclideanCLM_apply]
  rw [hfn]
  exact (continuous_fst.sub
    (((continuous_id.const_smul α).comp hlin).comp continuous_snd)).measurable

section MeasurabilityAndIndependence

private noncomputable def psgdRollout (M : Matrix ι ι ℝ) (α : ℕ → ℝ)
    (w₁ : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) :
    (k : ℕ) → (Finset.Icc 1 (k - 1) → Ξ) → EuclideanSpace ℝ ι
  | 0, _ => w₁
  | 1, _ => w₁
  | k + 2, x =>
      let prev := psgdRollout M α w₁ g (k + 1) (fun j ↦ x ⟨j.1, by
        have hj := Finset.mem_Icc.mp j.2
        exact Finset.mem_Icc.mpr ⟨hj.1, by omega⟩⟩)
      let xk := x ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      psgdStep M (α (k + 1)) prev (g prev xk)

private lemma psgdIterates_eq_psgdRollout (M : Matrix ι ι ℝ) (α : ℕ → ℝ)
    (w₁ : EuclideanSpace ℝ ι) (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι)
    (ξ : ℕ → Ω → Ξ) :
    ∀ k : ℕ, ∀ ω : Ω,
      psgdIterates M α w₁ g ξ k ω =
        psgdRollout M α w₁ g k (fun j : Finset.Icc 1 (k - 1) ↦ ξ j.1 ω)
  | 0, _ => rfl
  | 1, _ => rfl
  | k + 2, ω => by
      change psgdStep M (α (k + 1)) (psgdIterates M α w₁ g ξ (k + 1) ω)
          (g (psgdIterates M α w₁ g ξ (k + 1) ω) (ξ (k + 1) ω)) =
        psgdStep M (α (k + 1))
          (psgdRollout M α w₁ g (k + 1) (fun j ↦ ξ j.1 ω))
          (g (psgdRollout M α w₁ g (k + 1) (fun j ↦ ξ j.1 ω)) (ξ (k + 1) ω))
      rw [psgdIterates_eq_psgdRollout M α w₁ g ξ (k + 1) ω]

variable [MeasurableSpace Ω] [MeasurableSpace Ξ]

private lemma measurable_psgdRollout (M : Matrix ι ι ℝ) (α : ℕ → ℝ)
    (w₁ : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    (hg : Measurable (Function.uncurry g)) :
    ∀ k : ℕ, Measurable (psgdRollout M α w₁ g k)
  | 0 => measurable_const
  | 1 => measurable_const
  | k + 2 => by
      have hres : Measurable (fun x : Finset.Icc 1 (k + 2 - 1) → Ξ ↦
          (fun j : Finset.Icc 1 (k + 1 - 1) ↦ x ⟨j.1, by
            have hj := Finset.mem_Icc.mp j.2
            exact Finset.mem_Icc.mpr ⟨hj.1, by omega⟩⟩)) :=
        Measurable.of_eval fun j ↦ measurable_pi_apply _
      have hprev := (measurable_psgdRollout M α w₁ hg (k + 1)).comp hres
      have hxk : Measurable (fun x : Finset.Icc 1 (k + 2 - 1) → Ξ ↦
          x ⟨k + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩) := measurable_pi_apply _
      exact (measurable_psgdStep M (α (k + 1))).comp
        (hprev.prodMk (hg.comp (hprev.prodMk hxk)))

/-- Measurability of every `psgdIterates ... k` when `g` is jointly measurable and each sample
`ξ j` is measurable. -/
theorem measurable_psgdIterates (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (h_meas_g : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j)) (k : ℕ) :
    Measurable (psgdIterates M α w₁ g ξ k) := by
  have hfn : psgdIterates M α w₁ g ξ k =
      fun ω ↦ psgdRollout M α w₁ g k (fun j : Finset.Icc 1 (k - 1) ↦ ξ j.1 ω) :=
    funext (psgdIterates_eq_psgdRollout M α w₁ g ξ k)
  rw [hfn]
  exact (measurable_psgdRollout M α w₁ h_meas_g k).comp
    (Measurable.of_eval fun j ↦ hξ_meas j.1)

/-- Independence of the `k`-th PSGD iterate `w_k` from the current sample `ξ_k` for every `k ≥ 1`
under mutually independent sampling `iIndepFun ξ P`. -/
theorem indepFun_psgdIterates_sample {P : Measure Ω} (M : Matrix ι ι ℝ) (α : ℕ → ℝ)
    (w₁ : EuclideanSpace ℝ ι) {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (h_meas_g : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j))
    (hξ_indep : iIndepFun ξ P) {k : ℕ} (hk : 1 ≤ k) :
    IndepFun (psgdIterates M α w₁ g ξ k) (ξ k) P := by
  have hdisj : Disjoint (Finset.Icc 1 (k - 1)) ({k} : Finset ℕ) := by
    rw [Finset.disjoint_singleton_right, Finset.mem_Icc]
    omega
  have hind_fin := hξ_indep.indepFun_finset (Finset.Icc 1 (k - 1)) {k} hdisj hξ_meas
  let φ : (Finset.Icc 1 (k - 1) → Ξ) → EuclideanSpace ℝ ι := psgdRollout M α w₁ g k
  let ψ : (({k} : Finset ℕ) → Ξ) → Ξ := fun y ↦ y ⟨k, Finset.mem_singleton_self k⟩
  have hφ_meas : Measurable φ := measurable_psgdRollout M α w₁ h_meas_g k
  have hψ_meas : Measurable ψ := measurable_pi_apply _
  have hcomp := hind_fin.comp hφ_meas hψ_meas
  have hlhs : φ ∘ (fun a (i : Finset.Icc 1 (k - 1)) ↦ ξ i.1 a) = psgdIterates M α w₁ g ξ k := by
    ext1 a; exact (psgdIterates_eq_psgdRollout M α w₁ g ξ k a).symm
  have hrhs : ψ ∘ (fun a (i : ({k} : Finset ℕ)) ↦ ξ i.1 a) = ξ k := rfl
  rwa [hlhs, hrhs] at hcomp

end MeasurabilityAndIndependence

end PSGDIterates

/-! ### Section 2: Natural Sample Filtration and Conditional Independence -/

section SampleFiltration

/-- Natural filtration `ℱ_k = σ(ξ_1, ..., ξ_{k-1})` generated by samples strictly before step `k`,
with `ℱ_0 = ℱ_1 = ⊥`. -/
def sampleFiltration {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ_meas : ∀ j, Measurable (ξ j)) : Filtration ℕ mΩ where
  seq k := ⨆ j ∈ Finset.Icc 1 (k - 1), MeasurableSpace.comap (ξ j) inferInstance
  mono' _ j hij := by
    refine iSup₂_le fun r hr ↦ ?_
    have hr' : r ∈ Finset.Icc 1 (j - 1) := by
      rw [Finset.mem_Icc] at hr ⊢
      exact ⟨hr.1, hr.2.trans (Nat.sub_le_sub_right hij 1)⟩
    exact le_iSup₂_of_le r hr' le_rfl
  le' _ := iSup₂_le fun j _ ↦ (hξ_meas j).comap_le

/-- Unfolded formula for `sampleFiltration` at step `k`. -/
theorem sampleFiltration_apply {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ_meas : ∀ j, Measurable (ξ j)) (k : ℕ) :
    sampleFiltration ξ hξ_meas k =
      ⨆ j ∈ Finset.Icc 1 (k - 1), MeasurableSpace.comap (ξ j) inferInstance := by
  rfl

@[simp, grind =]
theorem sampleFiltration_zero {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ_meas : ∀ j, Measurable (ξ j)) :
    sampleFiltration ξ hξ_meas 0 = ⊥ := by
  rw [sampleFiltration_apply]
  simp

@[simp, grind =]
theorem sampleFiltration_one {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (ξ : ℕ → Ω → Ξ) (hξ_meas : ∀ j, Measurable (ξ j)) :
    sampleFiltration ξ hξ_meas 1 = ⊥ := by
  rw [sampleFiltration_apply]
  simp

/-- Any sample `ξ j` with `1 ≤ j < k` is measurable with respect to
`sampleFiltration ξ hξ_meas k`. -/
theorem measurable_sample_of_lt {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    {ξ : ℕ → Ω → Ξ} (hξ_meas : ∀ j, Measurable (ξ j)) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    Measurable[sampleFiltration ξ hξ_meas k] (ξ j) := by
  have hjmem : j ∈ Finset.Icc 1 (k - 1) := Finset.mem_Icc.mpr ⟨hj, Nat.le_sub_one_of_lt hjk⟩
  have hle : MeasurableSpace.comap (ξ j) inferInstance ≤ sampleFiltration ξ hξ_meas k := by
    rw [sampleFiltration_apply]
    exact le_iSup₂_of_le j hjmem le_rfl
  exact measurable_iff_comap_le.mpr hle

/-- The PSGD iterate process `psgdIterates M α w₁ g ξ` is adapted to
`sampleFiltration ξ hξ_meas`. -/
theorem adapted_psgdIterates {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (h_meas_g : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j)) :
    Adapted (sampleFiltration ξ hξ_meas) (psgdIterates M α w₁ g ξ) := by
  intro k
  induction k with
  | zero =>
      have h0 : psgdIterates M α w₁ g ξ 0 = fun _ ↦ w₁ :=
        funext (psgdIterates_zero M α w₁ g ξ)
      rw [h0]
      exact measurable_const
  | succ m ih =>
      cases m with
      | zero =>
          have h1 : psgdIterates M α w₁ g ξ 1 = fun _ ↦ w₁ :=
            funext (psgdIterates_one M α w₁ g ξ)
          rw [h1]
          exact measurable_const
      | succ n =>
          have hsucc : psgdIterates M α w₁ g ξ (n + 1 + 1) =
              fun ω ↦ psgdStep M (α (n + 1)) (psgdIterates M α w₁ g ξ (n + 1) ω)
                (g (psgdIterates M α w₁ g ξ (n + 1) ω) (ξ (n + 1) ω)) :=
            funext (psgdIterates_succ M α w₁ g ξ (by omega))
          have hprev : Measurable[sampleFiltration ξ hξ_meas (n + 2)]
              (psgdIterates M α w₁ g ξ (n + 1)) :=
            ih.mono ((sampleFiltration ξ hξ_meas).mono (by omega)) le_rfl
          have hξn : Measurable[sampleFiltration ξ hξ_meas (n + 2)] (ξ (n + 1)) :=
            measurable_sample_of_lt hξ_meas (by omega) (by omega)
          rw [hsucc]
          exact (measurable_psgdStep M (α (n + 1))).comp
            (hprev.prodMk (h_meas_g.comp (hprev.prodMk hξn)))

/-- The PSGD iterate process `psgdIterates M α w₁ g ξ` is strongly adapted to
`sampleFiltration ξ hξ_meas`. -/
theorem stronglyAdapted_psgdIterates {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} [MeasurableSpace Ξ]
    (M : Matrix ι ι ℝ) (α : ℕ → ℝ) (w₁ : EuclideanSpace ℝ ι)
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (h_meas_g : Measurable (Function.uncurry g)) (hξ_meas : ∀ j, Measurable (ξ j)) :
    StronglyAdapted (sampleFiltration ξ hξ_meas) (psgdIterates M α w₁ g ξ) :=
  (adapted_psgdIterates M α w₁ h_meas_g hξ_meas).stronglyAdapted

/-- Under mutually independent sampling `iIndepFun ξ P`, the `k`-th sample `ξ k` (`1 ≤ k`) is
independent of the past σ-algebra `sampleFiltration ξ hξ_meas k`. -/
theorem indep_sample_sampleFiltration {Ω Ξ : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace Ξ] {P : Measure Ω} {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P) {k : ℕ} (hk : 1 ≤ k) :
    Indep (MeasurableSpace.comap (ξ k) inferInstance) (sampleFiltration ξ hξ_meas k) P := by
  have hdisj : Disjoint ({k} : Set ℕ) (Finset.Icc 1 (k - 1) : Set ℕ) := by
    rw [Set.disjoint_singleton_left, Finset.mem_coe, Finset.mem_Icc]
    omega
  have hind := ProbabilityTheory.indep_iSup_of_disjoint
    (fun j ↦ (hξ_meas j).comap_le) hξ_indep.iIndep hdisj
  have hlhs : (⨆ j ∈ ({k} : Set ℕ), MeasurableSpace.comap (ξ j) inferInstance) =
      MeasurableSpace.comap (ξ k) inferInstance := by
    simp
  have hrhs : (⨆ j ∈ (Finset.Icc 1 (k - 1) : Set ℕ),
      MeasurableSpace.comap (ξ j) inferInstance) = sampleFiltration ξ hξ_meas k := by
    rw [sampleFiltration_apply]
    simp_rw [Finset.mem_coe]
  rwa [hlhs, hrhs] at hind

/-- Conditional expectation evaluation for `f (X ω, ξ k ω)` given `sampleFiltration ξ hξ_meas k`:
when `X` is `ℱ_k`-measurable and `1 ≤ k`, `ξ k` is integrated out against `P`. -/
theorem condExp_comp_sampleFiltration_ae_eq {Ω α Ξ E : Type*} {mΩ : MeasurableSpace Ω}
    [MeasurableSpace α] [MeasurableSpace Ξ] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {P : Measure Ω} [IsProbabilityMeasure P] {ξ : ℕ → Ω → Ξ}
    (hξ_meas : ∀ j, Measurable (ξ j)) (hξ_indep : iIndepFun ξ P) {k : ℕ} (hk : 1 ≤ k)
    {X : Ω → α} (hX : Measurable[sampleFiltration ξ hξ_meas k] X) {f : α × Ξ → E}
    (hf : StronglyMeasurable f) (hint : Integrable (fun ω ↦ f (X ω, ξ k ω)) P) :
    P[fun ω ↦ f (X ω, ξ k ω) | sampleFiltration ξ hξ_meas k] =ᵐ[P]
      fun ω ↦ ∫ ω', f (X ω, ξ k ω') ∂P := by
  have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    ((sampleFiltration ξ hξ_meas).le k) hX (hξ_meas k)
    (indep_sample_sampleFiltration hξ_meas hξ_indep hk) hf hint
  have hmap (ω : Ω) :
      ∫ y, f (X ω, y) ∂(P.map (ξ k)) = ∫ ω', f (X ω, ξ k ω') ∂P :=
    integral_map (hξ_meas k).aemeasurable
      (hf.comp_measurable (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  filter_upwards [hce] with ω hω
  exact hω.trans (hmap ω)

end SampleFiltration

/-! ### Section 3: Preconditioned Gradient Moment Bounds -/

section MomentBounds

variable {ι Ω Ξ : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω] [MeasurableSpace Ξ]

/-- First- and second-moment bounds on stochastic gradients `g (w k ω) (ξ k ω')` along an iterate
sequence `w` in the `M⁻¹`-weighted geometry, together with joint measurability of `g` and `L²`
integrability of `ω' ↦ g (w k ω) (ξ k ω')`. -/
def HasMMomentBounds (P : Measure Ω) (M : Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ)
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (μ μG K KV : ℝ) : Prop :=
  0 < μ ∧ μ ≤ μG ∧ 0 ≤ K ∧ 0 ≤ KV ∧ Measurable (Function.uncurry g) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ ω : Ω, MemLp (fun ω' ↦ g (w k ω) (ξ k ω')) 2 P) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
      μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
        Matrix.weightedInner M⁻¹ (gradient F (w k ω)) (∫ ω', g (w k ω) (ξ k ω') ∂P) ∧
      Matrix.weightedNorm M⁻¹ (∫ ω', g (w k ω) (ξ k ω') ∂P) ≤
        μG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ∧
      weightedVariance P M⁻¹ (fun ω' ↦ g (w k ω) (ξ k ω')) ≤
        K + KV * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2

/-- Unfolded definition of `HasMMomentBounds`. -/
theorem hasMMomentBounds_def (P : Measure Ω) (M : Matrix ι ι ℝ) (F : EuclideanSpace ℝ ι → ℝ)
    (g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι) (ξ : ℕ → Ω → Ξ)
    (w : ℕ → Ω → EuclideanSpace ℝ ι) (μ μG K KV : ℝ) :
    HasMMomentBounds P M F g ξ w μ μG K KV =
      (0 < μ ∧ μ ≤ μG ∧ 0 ≤ K ∧ 0 ≤ KV ∧ Measurable (Function.uncurry g) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ ω : Ω, MemLp (fun ω' ↦ g (w k ω) (ξ k ω')) 2 P) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
          μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
            Matrix.weightedInner M⁻¹ (gradient F (w k ω)) (∫ ω', g (w k ω) (ξ k ω') ∂P) ∧
          Matrix.weightedNorm M⁻¹ (∫ ω', g (w k ω) (ξ k ω') ∂P) ≤
            μG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ∧
          weightedVariance P M⁻¹ (fun ω' ↦ g (w k ω) (ξ k ω')) ≤
            K + KV * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2) := by rfl

/-- Characterization of `HasMMomentBounds` as an equivalence. -/
@[grind =]
theorem hasMMomentBounds_iff {P : Measure Ω} {M : Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {μ μG K KV : ℝ} :
    HasMMomentBounds P M F g ξ w μ μG K KV ↔
      0 < μ ∧ μ ≤ μG ∧ 0 ≤ K ∧ 0 ≤ KV ∧ Measurable (Function.uncurry g) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ ω : Ω, MemLp (fun ω' ↦ g (w k ω) (ξ k ω')) 2 P) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
          μ * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 ≤
            Matrix.weightedInner M⁻¹ (gradient F (w k ω)) (∫ ω', g (w k ω) (ξ k ω') ∂P) ∧
          Matrix.weightedNorm M⁻¹ (∫ ω', g (w k ω) (ξ k ω') ∂P) ≤
            μG * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ∧
          weightedVariance P M⁻¹ (fun ω' ↦ g (w k ω) (ξ k ω')) ≤
            K + KV * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 := by
  rw [hasMMomentBounds_def]

/-- Constructor for `HasMMomentBounds` from global-in-`x` stochastic gradient moment bounds. -/
theorem HasMMomentBounds.of_forall {P : Measure Ω} {M : Matrix ι ι ℝ} {F : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    (w : ℕ → Ω → EuclideanSpace ℝ ι) {μ μG K KV : ℝ}
    (hμ : 0 < μ) (hμG : μ ≤ μG) (hK : 0 ≤ K) (hKV : 0 ≤ KV)
    (hg : Measurable (Function.uncurry g))
    (hmem : ∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ ι, MemLp (fun ω' ↦ g x (ξ k ω')) 2 P)
    (hinner : ∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ ι,
      μ * Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2 ≤
        Matrix.weightedInner M⁻¹ (gradient F x) (∫ ω', g x (ξ k ω') ∂P))
    (hnorm : ∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ ι,
      Matrix.weightedNorm M⁻¹ (∫ ω', g x (ξ k ω') ∂P) ≤
        μG * Matrix.weightedNorm M⁻¹ (gradient F x))
    (hvar : ∀ k : ℕ, 1 ≤ k → ∀ x : EuclideanSpace ℝ ι,
      weightedVariance P M⁻¹ (fun ω' ↦ g x (ξ k ω')) ≤
        K + KV * Matrix.weightedNorm M⁻¹ (gradient F x) ^ 2) :
    HasMMomentBounds P M F g ξ w μ μG K KV :=
  hasMMomentBounds_iff.mpr
    ⟨hμ, hμG, hK, hKV, hg, fun k hk ω ↦ hmem k hk (w k ω),
      fun k hk ω ↦ ⟨hinner k hk (w k ω), hnorm k hk (w k ω), hvar k hk (w k ω)⟩⟩

/-- Euclidean (`M = 1`) characterization of `HasMMomentBounds`. -/
theorem hasMMomentBounds_one_iff {P : Measure Ω} {F : EuclideanSpace ℝ ι → ℝ}
    {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι} {ξ : ℕ → Ω → Ξ}
    {w : ℕ → Ω → EuclideanSpace ℝ ι} {μ μG K KV : ℝ} :
    HasMMomentBounds P (1 : Matrix ι ι ℝ) F g ξ w μ μG K KV ↔
      0 < μ ∧ μ ≤ μG ∧ 0 ≤ K ∧ 0 ≤ KV ∧ Measurable (Function.uncurry g) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ ω : Ω, MemLp (fun ω' ↦ g (w k ω) (ξ k ω')) 2 P) ∧
        ∀ k : ℕ, 1 ≤ k → ∀ ω : Ω,
          μ * ‖gradient F (w k ω)‖ ^ 2 ≤
            ⟪gradient F (w k ω), ∫ ω', g (w k ω) (ξ k ω') ∂P⟫_ℝ ∧
          ‖∫ ω', g (w k ω) (ξ k ω') ∂P‖ ≤ μG * ‖gradient F (w k ω)‖ ∧
          weightedVariance P (1 : Matrix ι ι ℝ) (fun ω' ↦ g (w k ω) (ξ k ω')) ≤
            K + KV * ‖gradient F (w k ω)‖ ^ 2 := by
  simp only [hasMMomentBounds_iff, inv_one, Matrix.weightedNorm_one, Matrix.weightedInner_one]

/-- Second-moment upper bound implied by `HasMMomentBounds`:
`0 < μ ^ 2`, `μ ^ 2 ≤ KV + μG ^ 2`, and
`∫ ω', weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P ≤`
`(KV + μG ^ 2) * weightedNorm M⁻¹ (∇F(w k ω)) ^ 2 + K`. -/
theorem second_moment_le_of_hasMMomentBounds {P : Measure Ω} {M : Matrix ι ι ℝ}
    {F : EuclideanSpace ℝ ι → ℝ} {g : EuclideanSpace ℝ ι → Ξ → EuclideanSpace ℝ ι}
    {ξ : ℕ → Ω → Ξ} {w : ℕ → Ω → EuclideanSpace ℝ ι} {μ μG K KV : ℝ}
    (hmom : HasMMomentBounds P M F g ξ w μ μG K KV) {k : ℕ} (hk : 1 ≤ k) (ω : Ω) :
    0 < μ ^ 2 ∧ μ ^ 2 ≤ KV + μG ^ 2 ∧
      ∫ ω', Matrix.weightedNorm M⁻¹ (g (w k ω) (ξ k ω')) ^ 2 ∂P ≤
        (KV + μG ^ 2) * Matrix.weightedNorm M⁻¹ (gradient F (w k ω)) ^ 2 + K := by
  rcases hasMMomentBounds_iff.mp hmom with ⟨hμ, hμG, _, hKV, _, _, hbd⟩
  obtain ⟨_, hmean, hvar⟩ := hbd k hk ω
  refine ⟨sq_pos_of_pos hμ, ?_, second_moment_le_of_weightedVariance_le hmean hvar⟩
  have hsq : μ ^ 2 ≤ μG ^ 2 := pow_le_pow_left₀ hμ.le hμG 2
  linarith

end MomentBounds

end Papers.arxiv_2511_19716
