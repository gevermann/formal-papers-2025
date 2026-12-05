module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Beatriz Dias, Robert Koenig, "On the
   sampling complexity of coherent superpositions", arXiv:2501.17071,
   https://arxiv.org/abs/2501.17071. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.POVM
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.Complex.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Core Definitions for Sampling Coherent Superpositions

This module defines the fundamental Hilbert-space and measure-theoretic objects for
arXiv:2501.17071 (*On the sampling complexity of coherent superpositions*):

## Main definitions

* `Papers.arxiv_2501_17071.POVM`: a positive operator-valued measure on a measurable space
  `(Ω, Σ)` valued in bounded linear operators on a complex Hilbert space `H`
  (Appendix A, `main.tex:316-323`).
* `Papers.arxiv_2501_17071.POVM.outcomeMeasure`: Born's rule measurement outcome measure
  `μ^M_ψ(X) = ⟨ψ, M(X) ψ⟩` (`eq:bornsrule`, `main.tex:95`).
* `Papers.arxiv_2501_17071.DecomposablePOVM`: a POVM satisfying the Radon-Nikodym property
  `M(X) = ∫_X Q(x) dλ(x)` with respect to a `σ`-finite base measure `λ`
  (`main.tex:123-131`, Appendix A `main.tex:326-334`).
* `Papers.arxiv_2501_17071.DecomposablePOVM.outcomeDensity`: the probability density
  `f^M_ψ(x) = ⟨ψ, Q(x) ψ⟩` (`eq:rnderiv`, `main.tex:130`).
* `Papers.arxiv_2501_17071.amplitudeWeight`, `amplitudePMF`, `mixtureMeasure`,
  `mixtureDensity`, and `jointIndexOutcomeMeasure`: normalized amplitude weights
  `p(j) = |c_j|^2 / ‖c‖_2^2`, incoherent mixture measure `μ̄ = ∑_j p(j) μ^M_{ψ_j}`,
  mixture density (`eq:radonnlmubar`, `main.tex:223`), and joint distribution of `(J, X)`
  (`eq:marginaljrxr`, `main.tex:119`).
* `Papers.arxiv_2501_17071.decomposablePOVMOfCslib`: canonical embedding of finite-outcome
  finite-dimensional POVMs `Cslib.Quantum.POVM` into `DecomposablePOVM`.
-/

public section

namespace Papers.arxiv_2501_17071

open MeasureTheory
open scoped InnerProductSpace ENNReal

/-- A positive operator-valued measure (POVM) `M : Σ → B(H)` on a measurable space `(Ω, Σ)`
valued in bounded linear operators on a complex Hilbert space `H` (Appendix A,
`main.tex:316-323`). Weak operator topology `σ`-additivity holds on pairwise disjoint measurable
sequences. -/
structure POVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Ω : Type*) [MeasurableSpace Ω] where
  /-- The bounded operator `M(X)` assigned to a subset `X ⊆ Ω`. -/
  effect : Set Ω → (H →L[ℂ] H)
  /-- Each measurable set is assigned a positive operator `M(X) ≥ 0`. -/
  effect_isPositive : ∀ X, MeasurableSet X → (effect X).IsPositive
  /-- The empty set is assigned the zero operator `M(∅) = 0`. -/
  effect_empty : effect ∅ = 0
  /-- The whole space is assigned the identity operator `M(Ω) = I_H`. -/
  effect_univ : effect Set.univ = 1
  /-- Weak operator topology `σ`-additivity on pairwise disjoint measurable sequences. -/
  effect_iUnion :
    ∀ (f : ℕ → Set Ω), (∀ n, MeasurableSet (f n)) → Pairwise (Function.onFun Disjoint f) →
      ∀ ψ φ : H, HasSum (fun n ↦ ⟪ψ, effect (f n) φ⟫_ℂ) ⟪ψ, effect (⋃ n, f n) φ⟫_ℂ

section POVMDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace POVM

/-- For a measurable set `X`, the expectation `⟨ψ, M(X) ψ⟩` is real and nonnegative. -/
lemma inner_effect_nonneg (M : POVM H Ω) {X : Set Ω} (hX : MeasurableSet X) (ψ : H) :
    0 ≤ (⟪ψ, M.effect X ψ⟫_ℂ).re :=
  (M.effect_isPositive X hX).re_inner_nonneg_right ψ

/-- For a measurable set `X`, the expectation `⟨ψ, M(X) ψ⟩` equals its cast real part. -/
lemma ofReal_re_inner_effect (M : POVM H Ω) {X : Set Ω} (hX : MeasurableSet X) (ψ : H) :
    ((⟪ψ, M.effect X ψ⟫_ℂ).re : ℂ) = ⟪ψ, M.effect X ψ⟫_ℂ := by
  have h := (ContinuousLinearMap.isPositive_iff_complex (M.effect X)).mp
    (M.effect_isPositive X hX) ψ
  have hsym := (M.effect_isPositive X hX).inner_left_eq_inner_right ψ ψ
  rw [← hsym]
  exact h.1

/-- Finite additivity of `M` on two disjoint measurable sets. -/
lemma effect_union_of_disjoint (M : POVM H Ω) {X Y : Set Ω} (hX : MeasurableSet X)
    (hY : MeasurableSet Y) (hXY : Disjoint X Y) :
    M.effect (X ∪ Y) = M.effect X + M.effect Y := by
  let f : ℕ → Set Ω := fun n ↦ match n with
    | 0 => X
    | 1 => Y
    | _ + 2 => ∅
  have hf_meas : ∀ n, MeasurableSet (f n) := by
    rintro (_ | _ | n)
    · exact hX
    · exact hY
    · exact MeasurableSet.empty
  have hf_disj : Pairwise (Function.onFun Disjoint f) := by
    intro i j hij
    match i, j with
    | 0, 1 => exact hXY
    | 1, 0 => exact hXY.symm
    | 0, n + 2 => exact Set.disjoint_empty _
    | n + 2, 0 => exact Set.empty_disjoint _
    | 1, n + 2 => exact Set.disjoint_empty _
    | n + 2, 1 => exact Set.empty_disjoint _
    | m + 2, n + 2 => exact Set.empty_disjoint _
  have hf_union : (⋃ n, f n) = X ∪ Y := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨n, hn⟩
      match n with
      | 0 => exact Or.inl hn
      | 1 => exact Or.inr hn
      | _ + 2 => exact False.elim hn
    · rintro (hx | hy)
      · exact ⟨0, hx⟩
      · exact ⟨1, hy⟩
  apply ContinuousLinearMap.ext
  intro φ
  apply ext_inner_left ℂ
  intro ψ
  have hsum := M.effect_iUnion f hf_meas hf_disj ψ φ
  rw [hf_union] at hsum
  have hfin : HasSum (fun n ↦ ⟪ψ, M.effect (f n) φ⟫_ℂ)
      (∑ n ∈ ({0, 1} : Finset ℕ), ⟪ψ, M.effect (f n) φ⟫_ℂ) := by
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    match n with
    | 0 => simp at hn
    | 1 => simp at hn
    | m + 2 => simp [f, M.effect_empty]
  have heq := hsum.unique hfin
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), f, add_apply, inner_add_right] at heq ⊢
  exact heq

/-- Every measurable POVM effect satisfies `M(X) ≤ I_H` in the Loewner order. -/
lemma effect_le_one (M : POVM H Ω) {X : Set Ω} (hX : MeasurableSet X) :
    M.effect X ≤ 1 := by
  rw [ContinuousLinearMap.le_def]
  have hsum : M.effect X + M.effect Xᶜ = 1 := by
    rw [← M.effect_union_of_disjoint hX hX.compl disjoint_compl_right,
      Set.union_compl_self, M.effect_univ]
  have hsub : (1 : H →L[ℂ] H) - M.effect X = M.effect Xᶜ := by
    rw [← hsum, add_sub_cancel_left]
  rw [hsub]
  exact M.effect_isPositive Xᶜ hX.compl

/-- Every measurable POVM effect has operator norm at most `1`. -/
lemma norm_effect_le_one (M : POVM H Ω) {X : Set Ω} (hX : MeasurableSet X) :
    ‖M.effect X‖ ≤ 1 := by
  have hpos := M.effect_isPositive X hX
  have hle := M.effect_le_one hX
  have hre_le : ∀ u : H, (⟪u, M.effect X u⟫_ℂ).re ≤ ‖u‖ ^ 2 := by
    intro u
    have h1 := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right u
    change 0 ≤ (⟪u, ((1 : H →L[ℂ] H) - M.effect X) u⟫_ℂ).re at h1
    rw [sub_apply, one_apply_eq_self, inner_sub_right, Complex.sub_re] at h1
    have hu : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) u
    linarith
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
  rw [one_mul]
  set v : H := M.effect X u
  have hquad : 0 ≤ (⟪u - v, M.effect X (u - v)⟫_ℂ).re := hpos.re_inner_nonneg_right (u - v)
  have hsym : ⟪u, M.effect X v⟫_ℂ = ⟪v, v⟫_ℂ := by
    simpa [v] using (hpos.inner_left_eq_inner_right u v).symm
  have hexp : (⟪u - v, M.effect X (u - v)⟫_ℂ).re =
      (⟪u, v⟫_ℂ).re - 2 * ‖v‖ ^ 2 + (⟪v, M.effect X v⟫_ℂ).re := by
    have hv_sq : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      simpa using inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsym]
    change ((⟪u, v⟫_ℂ - ⟪v, v⟫_ℂ) - (⟪v, v⟫_ℂ - ⟪v, M.effect X v⟫_ℂ)).re = _
    simp only [Complex.sub_re, hv_sq]
    ring
  have hv_le : (⟪v, M.effect X v⟫_ℂ).re ≤ ‖v‖ ^ 2 := hre_le v
  have hsq : ‖v‖ ^ 2 ≤ (⟪u, v⟫_ℂ).re := by linarith
  have hcs : (⟪u, v⟫_ℂ).re ≤ ‖u‖ * ‖v‖ :=
    (Complex.re_le_norm _).trans (norm_inner_le_norm u v)
  have hmul : ‖v‖ * ‖v‖ ≤ ‖u‖ * ‖v‖ := by nlinarith
  by_cases hv0 : ‖v‖ = 0
  · rw [hv0]; exact norm_nonneg u
  · exact le_of_mul_le_mul_right hmul (lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0))

/-- Born's rule measurement outcome measure `μ^M_ψ(X) = ⟨ψ, M(X) ψ⟩` (`eq:bornsrule`,
`main.tex:95`). -/
noncomputable def outcomeMeasure (M : POVM H Ω) (ψ : H) : Measure Ω :=
  Measure.ofMeasurable
    (fun X _ ↦ ENNReal.ofReal (⟪ψ, M.effect X ψ⟫_ℂ).re)
    (by simp [M.effect_empty])
    (fun f hf hdisj ↦ by
      have hsum := M.effect_iUnion f hf hdisj ψ ψ
      have hre : HasSum (fun n ↦ (⟪ψ, M.effect (f n) ψ⟫_ℂ).re)
          (⟪ψ, M.effect (⋃ n, f n) ψ⟫_ℂ).re :=
        Complex.reCLM.hasSum hsum
      have htsum : ∑' n, (⟪ψ, M.effect (f n) ψ⟫_ℂ).re =
          (⟪ψ, M.effect (⋃ n, f n) ψ⟫_ℂ).re := hre.tsum_eq
      rw [← htsum, ENNReal.ofReal_tsum_of_nonneg (fun n ↦ M.inner_effect_nonneg (hf n) ψ)
        hre.summable])

/-- Evaluation of `M.outcomeMeasure ψ` on a measurable set `X` (`eq:bornsrule`, `main.tex:95`). -/
@[simp]
theorem outcomeMeasure_apply (M : POVM H Ω) (ψ : H) {X : Set Ω} (hX : MeasurableSet X) :
    M.outcomeMeasure ψ X = ENNReal.ofReal (⟪ψ, M.effect X ψ⟫_ℂ).re :=
  Measure.ofMeasurable_apply X hX

/-- The total mass of `M.outcomeMeasure ψ` is `‖ψ‖^2`. -/
theorem outcomeMeasure_univ (M : POVM H Ω) (ψ : H) :
    M.outcomeMeasure ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [M.outcomeMeasure_apply ψ MeasurableSet.univ, M.effect_univ, one_apply_eq_self]
  have hψ : (⟪ψ, ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    simpa using inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  rw [hψ]

/-- For a unit state `‖ψ‖ = 1`, `M.outcomeMeasure ψ` is a probability measure. -/
theorem outcomeMeasure_isProbabilityMeasure (M : POVM H Ω) {ψ : H} (hψ : ‖ψ‖ = 1) :
    IsProbabilityMeasure (M.outcomeMeasure ψ) :=
  ⟨by rw [M.outcomeMeasure_univ, hψ, one_pow, ENNReal.ofReal_one]⟩

/-- For any vector `ψ`, `M.outcomeMeasure ψ` is a finite measure. -/
instance outcomeMeasure_isFiniteMeasure (M : POVM H Ω) (ψ : H) :
    IsFiniteMeasure (M.outcomeMeasure ψ) :=
  ⟨by rw [M.outcomeMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Expansion of Born's rule on a coherent superposition `Ψ = ∑_j c_j ψ_j` (`main.tex:115`). -/
theorem outcomeMeasure_superposition (M : POVM H Ω) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H)
    {X : Set Ω} (hX : MeasurableSet X) :
    M.outcomeMeasure (∑ j : Fin χ, c j • ψ j) X =
      ENNReal.ofReal
        (∑ j : Fin χ, ∑ k : Fin χ, (star (c j) * c k * ⟪ψ j, M.effect X (ψ k)⟫_ℂ).re) := by
  rw [M.outcomeMeasure_apply _ hX]
  congr 1
  simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.star_def, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ring

end POVM

end POVMDefs

/-- A POVM `M` satisfying the Radon-Nikodym property (decomposable POVM) with respect to a
`σ`-finite base measure `λ`: there is a weakly `λ`-measurable positive-operator-valued map
`Q : Ω → B(H)` such that `M(X) = ∫_X Q(x) dλ(x)` weakly for every measurable set `X`
(`main.tex:123-131`, Appendix A `main.tex:326-334`). -/
structure DecomposablePOVM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (Ω : Type*) [MeasurableSpace Ω] (lam : Measure Ω)
    [SigmaFinite lam] extends POVM H Ω where
  /-- The positive-operator-valued Radon-Nikodym density `Q : Ω → B(H)`. -/
  density : Ω → (H →L[ℂ] H)
  /-- `Q(x) ≥ 0` for all `x ∈ Ω`. -/
  density_isPositive : ∀ x, (density x).IsPositive
  /-- Weak `λ`-measurability: `x ↦ ⟨ψ, Q(x) φ⟩` is measurable for all `ψ, φ ∈ H`. -/
  density_weaklyMeasurable : ∀ ψ φ : H, Measurable (fun x ↦ ⟪ψ, density x φ⟫_ℂ)
  /-- Weak Pettis integral representation `⟨ψ, M(X) φ⟩ = ∫_X ⟨ψ, Q(x) φ⟩ dλ(x)`. -/
  effect_eq_integral :
    ∀ X, MeasurableSet X → ∀ ψ φ : H,
      IntegrableOn (fun x ↦ ⟪ψ, density x φ⟫_ℂ) X lam ∧
      ⟪ψ, effect X φ⟫_ℂ = ∫ x in X, ⟪ψ, density x φ⟫_ℂ ∂lam

section DecomposablePOVMDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

namespace DecomposablePOVM

variable {lam : Measure Ω} [SigmaFinite lam]

/-- The Radon-Nikodym probability density `f^M_ψ(x) = ⟨ψ, Q(x) ψ⟩` (`eq:rnderiv`,
`main.tex:130`). -/
noncomputable def outcomeDensity (M : DecomposablePOVM H Ω lam) (ψ : H) (x : Ω) : ℝ :=
  (⟪ψ, M.density x ψ⟫_ℂ).re

/-- Evaluation of `M.outcomeDensity ψ x`. -/
lemma outcomeDensity_eq (M : DecomposablePOVM H Ω lam) (ψ : H) (x : Ω) :
    M.outcomeDensity ψ x = (⟪ψ, M.density x ψ⟫_ℂ).re := by rfl

/-- `f^M_ψ(x) ≥ 0` for all `x ∈ Ω`. -/
lemma outcomeDensity_nonneg (M : DecomposablePOVM H Ω lam) (ψ : H) (x : Ω) :
    0 ≤ M.outcomeDensity ψ x :=
  (M.density_isPositive x).re_inner_nonneg_right ψ

/-- `f^M_ψ(x)` viewed in `ℂ` equals `⟨ψ, Q(x) ψ⟩`. -/
lemma ofReal_outcomeDensity (M : DecomposablePOVM H Ω lam) (ψ : H) (x : Ω) :
    (M.outcomeDensity ψ x : ℂ) = ⟪ψ, M.density x ψ⟫_ℂ := by
  have h := (ContinuousLinearMap.isPositive_iff_complex (M.density x)).mp
    (M.density_isPositive x) ψ
  have hsym := (M.density_isPositive x).inner_left_eq_inner_right ψ ψ
  rw [outcomeDensity, ← hsym]
  exact h.1

/-- `f^M_ψ` is measurable. -/
@[fun_prop]
lemma measurable_outcomeDensity (M : DecomposablePOVM H Ω lam) (ψ : H) :
    Measurable (M.outcomeDensity ψ) :=
  Complex.continuous_re.measurable.comp (M.density_weaklyMeasurable ψ ψ)

/-- `f^M_ψ` is integrable with respect to `lam`. -/
lemma integrable_outcomeDensity (M : DecomposablePOVM H Ω lam) (ψ : H) :
    Integrable (M.outcomeDensity ψ) lam := by
  have h := (M.effect_eq_integral Set.univ MeasurableSet.univ ψ ψ).1
  rw [integrableOn_univ] at h
  exact Complex.reCLM.integrable_comp h

/-- Integral of `f^M_ψ` over any measurable set `X` equals `Re ⟨ψ, M(X) ψ⟩`. -/
theorem setIntegral_outcomeDensity (M : DecomposablePOVM H Ω lam) (ψ : H) {X : Set Ω}
    (hX : MeasurableSet X) :
    ∫ x in X, M.outcomeDensity ψ x ∂lam = (⟪ψ, M.effect X ψ⟫_ℂ).re := by
  obtain ⟨hint, heq⟩ := M.effect_eq_integral X hX ψ ψ
  have hre := Complex.reCLM.integral_comp_comm hint
  simpa [outcomeDensity, heq] using hre

/-- `M.outcomeMeasure ψ` has density `ENNReal.ofReal ∘ f^M_ψ` with respect to `lam`. -/
theorem outcomeMeasure_eq_withDensity (M : DecomposablePOVM H Ω lam) (ψ : H) :
    M.toPOVM.outcomeMeasure ψ =
      lam.withDensity (fun x ↦ ENNReal.ofReal (M.outcomeDensity ψ x)) := by
  ext X hX
  rw [M.toPOVM.outcomeMeasure_apply ψ hX,
    withDensity_apply _ hX,
    ← ofReal_integral_eq_lintegral_ofReal
      ((M.integrable_outcomeDensity ψ).integrableOn)
      (ae_of_all _ fun x ↦ M.outcomeDensity_nonneg ψ x),
    M.setIntegral_outcomeDensity ψ hX]

/-- `M.outcomeMeasure ψ` is absolutely continuous with respect to `lam`. -/
theorem outcomeMeasure_absolutelyContinuous (M : DecomposablePOVM H Ω lam) (ψ : H) :
    M.toPOVM.outcomeMeasure ψ ≪ lam := by
  rw [M.outcomeMeasure_eq_withDensity ψ]
  exact withDensity_absolutelyContinuous lam _

/-- Radon-Nikodym derivative `dμ^M_ψ / dλ = f^M_ψ` `λ`-a.e. (`eq:rnderiv`, `main.tex:130`). -/
theorem rnDeriv_outcomeMeasure (M : DecomposablePOVM H Ω lam) (ψ : H) :
    (M.toPOVM.outcomeMeasure ψ).rnDeriv lam =ᵐ[lam]
      fun x ↦ ENNReal.ofReal (M.outcomeDensity ψ x) := by
  rw [M.outcomeMeasure_eq_withDensity ψ]
  exact Measure.rnDeriv_withDensity lam
    (ENNReal.measurable_ofReal.comp (M.measurable_outcomeDensity ψ))

/-- Expansion of `f^M_Ψ(x)` on a superposition `Ψ = ∑_j c_j ψ_j`. -/
theorem outcomeDensity_superposition (M : DecomposablePOVM H Ω lam) {χ : ℕ}
    (c : Fin χ → ℂ) (ψ : Fin χ → H) (x : Ω) :
    M.outcomeDensity (∑ j : Fin χ, c j • ψ j) x =
      ∑ j : Fin χ, ∑ k : Fin χ, (star (c j) * c k * ⟪ψ j, M.density x (ψ k)⟫_ℂ).re := by
  simp only [outcomeDensity, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.star_def, Finset.mul_sum, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  ring

end DecomposablePOVM

end DecomposablePOVMDefs

section SuperpositionWeights

/-- The squared `ℓ₂`-norm `‖c‖₂^2 = ∑_j |c_j|^2` of superposition coefficients `c : Fin χ → ℂ`. -/
noncomputable def coeffNormSq {χ : ℕ} (c : Fin χ → ℂ) : ℝ :=
  ∑ j : Fin χ, ‖c j‖ ^ 2

/-- Sum formula for `coeffNormSq`. -/
lemma coeffNormSq_eq_sum {χ : ℕ} (c : Fin χ → ℂ) :
    coeffNormSq c = ∑ j : Fin χ, ‖c j‖ ^ 2 := by rfl

lemma coeffNormSq_nonneg {χ : ℕ} (c : Fin χ → ℂ) : 0 ≤ coeffNormSq c :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma coeffNormSq_pos_of_ne_zero {χ : ℕ} {c : Fin χ → ℂ} (hc : c ≠ 0) :
    0 < coeffNormSq c := by
  have ⟨j, hj⟩ : ∃ j, c j ≠ 0 := Function.ne_iff.mp hc
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j, Finset.mem_univ j, by positivity⟩

/-- If `Ψ = ∑_j c_j ψ_j` has unit norm, then `c ≠ 0`. -/
lemma coeff_ne_zero_of_norm_superposition_eq_one {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H}
    (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) : c ≠ 0 := by
  intro hc
  rw [hc] at hΨ
  simp at hΨ

/-- Cauchy-Schwarz lower bound `1 ≤ χ * ‖c‖₂^2` for any normalized superposition of unit states. -/
theorem one_le_chi_mul_coeffNormSq {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H}
    (hψ : ∀ j, ‖ψ j‖ = 1) (hΨ : ‖∑ j : Fin χ, c j • ψ j‖ = 1) :
    1 ≤ (χ : ℝ) * coeffNormSq c := by
  have h1 : (1 : ℝ) ≤ ∑ j : Fin χ, ‖c j‖ := by
    calc (1 : ℝ) = ‖∑ j : Fin χ, c j • ψ j‖ := hΨ.symm
      _ ≤ ∑ j : Fin χ, ‖c j • ψ j‖ := norm_sum_le _ _
      _ = ∑ j : Fin χ, ‖c j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, hψ j, mul_one]
  have hcs : (∑ j : Fin χ, ‖c j‖) ^ 2 ≤ (χ : ℝ) * coeffNormSq c := by
    have hnonneg : (0 : ℝ) ≤ ∑ i : Fin χ, ∑ j : Fin χ, (‖c i‖ - ‖c j‖) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : ∑ i : Fin χ, ∑ j : Fin χ, (‖c i‖ - ‖c j‖) ^ 2 =
        2 * (χ : ℝ) * coeffNormSq c - 2 * (∑ j : Fin χ, ‖c j‖) ^ 2 := by
      simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul,
        coeffNormSq]
      have h2 : ∑ i : Fin χ, 2 * ‖c i‖ = 2 * ∑ i : Fin χ, ‖c i‖ :=
        (Finset.mul_sum Finset.univ (fun i ↦ ‖c i‖) 2).symm
      rw [h2]
      ring
    linarith
  have hsq : (1 : ℝ) ≤ (∑ j : Fin χ, ‖c j‖) ^ 2 := by nlinarith
  exact hsq.trans hcs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {Ω : Type*} [MeasurableSpace Ω]

/-- The normalized amplitude probability weight `p(j) = |c_j|^2 / ‖c‖₂^2` (`main.tex:121`). -/
noncomputable def amplitudeWeight {χ : ℕ} (c : Fin χ → ℂ) (j : Fin χ) : ℝ :=
  ‖c j‖ ^ 2 / coeffNormSq c

/-- Ratio formula for `amplitudeWeight`. -/
lemma amplitudeWeight_eq_div {χ : ℕ} (c : Fin χ → ℂ) (j : Fin χ) :
    amplitudeWeight c j = ‖c j‖ ^ 2 / coeffNormSq c := by rfl

lemma amplitudeWeight_nonneg {χ : ℕ} (c : Fin χ → ℂ) (j : Fin χ) :
    0 ≤ amplitudeWeight c j :=
  div_nonneg (sq_nonneg _) (coeffNormSq_nonneg c)

lemma sum_amplitudeWeight {χ : ℕ} {c : Fin χ → ℂ} (hc : c ≠ 0) :
    ∑ j : Fin χ, amplitudeWeight c j = 1 := by
  simp only [amplitudeWeight, ← Finset.sum_div]
  exact div_self (coeffNormSq_pos_of_ne_zero hc).ne'

/-- `amplitudeWeight c` as a Mathlib `PMF (Fin χ)` when `c ≠ 0`. -/
noncomputable def amplitudePMF {χ : ℕ} (c : Fin χ → ℂ) (hc : c ≠ 0) : PMF (Fin χ) :=
  PMF.ofFintype (fun j ↦ ENNReal.ofReal (amplitudeWeight c j)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ amplitudeWeight_nonneg c j),
      sum_amplitudeWeight hc, ENNReal.ofReal_one]

@[simp]
lemma amplitudePMF_apply {χ : ℕ} (c : Fin χ → ℂ) (hc : c ≠ 0) (j : Fin χ) :
    amplitudePMF c hc j = ENNReal.ofReal (amplitudeWeight c j) := by
  simp [amplitudePMF]

/-- The incoherent mixture outcome measure `μ̄ = ∑_{j=0}^{χ-1} p(j) μ^M_{ψ_j}`
(`lem:upperbound-dist`, `main.tex:220,236`). -/
noncomputable def mixtureMeasure (M : POVM H Ω) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) :
    Measure Ω :=
  ∑ j : Fin χ, ENNReal.ofReal (amplitudeWeight c j) • M.outcomeMeasure (ψ j)

theorem mixtureMeasure_apply (M : POVM H Ω) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H)
    {X : Set Ω} (hX : MeasurableSet X) :
    mixtureMeasure M c ψ X =
      ∑ j : Fin χ, ENNReal.ofReal (amplitudeWeight c j) * M.outcomeMeasure (ψ j) X := by
  simp [mixtureMeasure, hX]

/-- `mixtureMeasure M c ψ` is a probability measure when `c ≠ 0` and each `ψ j` is unit norm. -/
theorem mixtureMeasure_isProbabilityMeasure (M : POVM H Ω) {χ : ℕ} {c : Fin χ → ℂ}
    {ψ : Fin χ → H} (hc : c ≠ 0) (hψ : ∀ j, ‖ψ j‖ = 1) :
    IsProbabilityMeasure (mixtureMeasure M c ψ) := by
  refine ⟨?_⟩
  rw [mixtureMeasure_apply M c ψ MeasurableSet.univ]
  have h1 : ∀ j : Fin χ, M.outcomeMeasure (ψ j) Set.univ = 1 := fun j ↦ by
    rw [M.outcomeMeasure_univ, hψ j, one_pow, ENNReal.ofReal_one]
  simp_rw [h1, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ amplitudeWeight_nonneg c j),
    sum_amplitudeWeight hc, ENNReal.ofReal_one]

/-- The Radon-Nikodym density `dμ̄/dλ(x) = ∑_{j=0}^{χ-1} p(j) f^M_{ψ_j}(x)`
(`eq:radonnlmubar`, `main.tex:223`). -/
noncomputable def mixtureDensity {lam : Measure Ω} [SigmaFinite lam]
    (M : DecomposablePOVM H Ω lam) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) (x : Ω) : ℝ :=
  ∑ j : Fin χ, amplitudeWeight c j * M.outcomeDensity (ψ j) x

/-- Sum formula for `mixtureDensity`. -/
lemma mixtureDensity_eq_sum {lam : Measure Ω} [SigmaFinite lam]
    (M : DecomposablePOVM H Ω lam) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) (x : Ω) :
    mixtureDensity M c ψ x = ∑ j : Fin χ, amplitudeWeight c j * M.outcomeDensity (ψ j) x := by rfl

lemma mixtureDensity_nonneg {lam : Measure Ω} [SigmaFinite lam]
    (M : DecomposablePOVM H Ω lam) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) (x : Ω) :
    0 ≤ mixtureDensity M c ψ x :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (amplitudeWeight_nonneg c j) (M.outcomeDensity_nonneg _ x)

@[fun_prop]
lemma measurable_mixtureDensity {lam : Measure Ω} [SigmaFinite lam]
    (M : DecomposablePOVM H Ω lam) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) :
    Measurable (mixtureDensity M c ψ) :=
  Finset.measurable_sum _ fun j _ ↦
    (M.measurable_outcomeDensity (ψ j)).const_mul (amplitudeWeight c j)

/-- `mixtureMeasure M.toPOVM c ψ` has density `ENNReal.ofReal ∘ mixtureDensity M c ψ` with
respect to `lam` (`eq:radonnlmubar`, `main.tex:223`). -/
theorem mixtureMeasure_eq_withDensity {lam : Measure Ω} [SigmaFinite lam]
    (M : DecomposablePOVM H Ω lam) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) :
    mixtureMeasure M.toPOVM c ψ =
      lam.withDensity (fun x ↦ ENNReal.ofReal (mixtureDensity M c ψ x)) := by
  ext X hX
  rw [mixtureMeasure_apply M.toPOVM c ψ hX, withDensity_apply _ hX]
  have hterm : ∀ j : Fin χ,
      ENNReal.ofReal (amplitudeWeight c j) * M.toPOVM.outcomeMeasure (ψ j) X =
        ∫⁻ x in X, ENNReal.ofReal (amplitudeWeight c j) *
          ENNReal.ofReal (M.outcomeDensity (ψ j) x) ∂lam := by
    intro j
    rw [M.outcomeMeasure_eq_withDensity, withDensity_apply _ hX,
      ← lintegral_const_mul _ (by fun_prop)]
  simp_rw [hterm]
  have hsum_lintegral : ∀ (s : Finset (Fin χ)),
      ∑ j ∈ s, ∫⁻ x in X, ENNReal.ofReal (amplitudeWeight c j) *
          ENNReal.ofReal (M.outcomeDensity (ψ j) x) ∂lam =
        ∫⁻ x in X, ∑ j ∈ s, ENNReal.ofReal (amplitudeWeight c j) *
          ENNReal.ofReal (M.outcomeDensity (ψ j) x) ∂lam := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [ih, lintegral_add_left (by fun_prop)]
  rw [hsum_lintegral]
  refine setLIntegral_congr_fun hX fun x _ ↦ ?_
  simp only [mixtureDensity]
  rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦
    mul_nonneg (amplitudeWeight_nonneg c j) (M.outcomeDensity_nonneg _ x)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [ENNReal.ofReal_mul (amplitudeWeight_nonneg c j)]

/-- Radon-Nikodym derivative `dμ̄/dλ = ∑_j p(j) f^M_{ψ_j}` `λ`-a.e. (`eq:radonnlmubar`,
`main.tex:223`). -/
theorem rnDeriv_mixtureMeasure {lam : Measure Ω} [SigmaFinite lam]
    (M : DecomposablePOVM H Ω lam) {χ : ℕ} (c : Fin χ → ℂ) (ψ : Fin χ → H) :
    (mixtureMeasure M.toPOVM c ψ).rnDeriv lam =ᵐ[lam]
      fun x ↦ ENNReal.ofReal (mixtureDensity M c ψ x) := by
  rw [mixtureMeasure_eq_withDensity]
  exact Measure.rnDeriv_withDensity lam
    (ENNReal.measurable_ofReal.comp (measurable_mixtureDensity M c ψ))

/-- The joint distribution of `(J, X)` where `J ~ p` and `X | (J = j) ~ μ^M_{ψ_j}`
(`eq:marginaljrxr`, `main.tex:119`). -/
noncomputable def jointIndexOutcomeMeasure (M : POVM H Ω) {χ : ℕ} (c : Fin χ → ℂ)
    (ψ : Fin χ → H) : Measure (Fin χ × Ω) :=
  ∑ j : Fin χ,
    ENNReal.ofReal (amplitudeWeight c j) • ((Measure.dirac j).prod (M.outcomeMeasure (ψ j)))

/-- Evaluation of a finite sum of measures on a measurable set. -/
lemma finset_sum_measure_apply {α ι : Type*} [MeasurableSpace α] (s : Finset ι)
    (μ : ι → Measure α) {A : Set α} (_hA : MeasurableSet A) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.sum_insert ha]

/-- Measure domination `μ ≤ c • ν` implies `μ.rnDeriv ν ≤ c` `ν`-a.e. -/
lemma rnDeriv_le_of_le_smul {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    [SigmaFinite μ] [SigmaFinite ν] {c : ℝ≥0∞} (h : μ ≤ c • ν) :
    ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ c := by
  have habs : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul h
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν) fun s hs _ ↦ ?_
  rw [← withDensity_apply _ hs, Measure.withDensity_rnDeriv_eq μ ν habs, setLIntegral_const]
  simpa [FunLike.coe_smul, smul_eq_mul, mul_comm] using h s

/-- The joint distribution `(J, X)` is a probability measure when `c ≠ 0` and each `ψ j` has
unit norm. -/
theorem jointIndexOutcomeMeasure_isProbabilityMeasure (M : POVM H Ω) {χ : ℕ} {c : Fin χ → ℂ}
    {ψ : Fin χ → H} (hc : c ≠ 0) (hψ : ∀ j, ‖ψ j‖ = 1) :
    IsProbabilityMeasure (jointIndexOutcomeMeasure M c ψ) := by
  refine ⟨?_⟩
  rw [jointIndexOutcomeMeasure, finset_sum_measure_apply _ _ MeasurableSet.univ]
  have h1 : ∀ j : Fin χ,
      (ENNReal.ofReal (amplitudeWeight c j) •
        ((Measure.dirac j).prod (M.outcomeMeasure (ψ j)))) Set.univ =
        ENNReal.ofReal (amplitudeWeight c j) := by
    intro j
    have : IsProbabilityMeasure (M.outcomeMeasure (ψ j)) :=
      M.outcomeMeasure_isProbabilityMeasure (hψ j)
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, measure_univ, mul_one]
  simp_rw [h1]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ ↦ amplitudeWeight_nonneg c j),
    sum_amplitudeWeight hc, ENNReal.ofReal_one]

/-- The first marginal of `(J, X)` is the normalized amplitude distribution `p`. -/
theorem map_fst_jointIndexOutcomeMeasure (M : POVM H Ω) {χ : ℕ} {c : Fin χ → ℂ} {ψ : Fin χ → H}
    (hc : c ≠ 0) (hψ : ∀ j, ‖ψ j‖ = 1) :
    (jointIndexOutcomeMeasure M c ψ).map Prod.fst = (amplitudePMF c hc).toMeasure := by
  ext s hs
  rw [Measure.map_apply measurable_fst hs, PMF.toMeasure_apply_fintype,
    jointIndexOutcomeMeasure, finset_sum_measure_apply _ _ (hs.preimage measurable_fst)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpre : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Ω) := by ext ⟨a, b⟩; simp
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpre, Measure.prod_prod,
    Measure.dirac_apply' j hs, M.outcomeMeasure_univ, hψ j, one_pow, ENNReal.ofReal_one, mul_one]
  by_cases hj : j ∈ s <;> simp [hj]

/-- The second marginal of `(J, X)` is the incoherent mixture `μ̄ = ∑_j p(j) μ^M_{ψ_j}`
(`main.tex:220`). -/
theorem map_snd_jointIndexOutcomeMeasure (M : POVM H Ω) {χ : ℕ} (c : Fin χ → ℂ)
    (ψ : Fin χ → H) :
    (jointIndexOutcomeMeasure M c ψ).map Prod.snd = mixtureMeasure M c ψ := by
  ext X hX
  rw [Measure.map_apply measurable_snd hX, mixtureMeasure_apply M c ψ hX,
    jointIndexOutcomeMeasure, finset_sum_measure_apply _ _ (hX.preimage measurable_snd)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hpre : Prod.snd ⁻¹' X = (Set.univ : Set (Fin χ)) ×ˢ X := by ext ⟨a, b⟩; simp
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hpre, Measure.prod_prod,
    Measure.dirac_apply' j MeasurableSet.univ,
    Set.indicator_of_mem (Set.mem_univ j), Pi.one_apply, one_mul]

end SuperpositionWeights

section CslibBridge

/-- Canonical embedding of a finite-outcome finite-dimensional `Cslib.Quantum.POVM` into
`DecomposablePOVM` with respect to counting measure. -/
noncomputable def decomposablePOVMOfCslib {A ι : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [Fintype ι] [DecidableEq ι] (M : Cslib.Quantum.POVM A ι) :
    DecomposablePOVM (EuclideanSpace ℂ ι) A Measure.count where
  effect X := ∑ a : A,
    X.indicator (fun a ↦ (Matrix.toEuclideanLin (M.effect a)).toContinuousLinearMap) a
  effect_isPositive X _ := by
    refine ContinuousLinearMap.isPositive_sum _ fun a _ ↦ ?_
    by_cases ha : a ∈ X
    · rw [Set.indicator_of_mem ha, LinearMap.isPositive_toContinuousLinearMap_iff,
        Matrix.isPositive_toEuclideanLin_iff]
      exact M.posSemidef a
    · rw [Set.indicator_of_notMem ha]
      exact ContinuousLinearMap.isPositive_zero
  effect_empty := by simp
  effect_univ := by
    simp only [Set.indicator_univ]
    ext v i
    simp only [FunLike.coe_sum, Finset.sum_apply, LinearMap.coe_toContinuousLinearMap',
      one_apply_eq_self]
    have hsum : ∑ a : A, Matrix.toEuclideanLin (M.effect a) v =
        Matrix.toEuclideanLin (∑ a : A, M.effect a) v := by
      simp [map_sum]
    rw [hsum, M.sum_effect]
    simp
  effect_iUnion f _ hdisj ψ φ := by
    classical
    let g : A → ℕ := fun a ↦ if h : ∃ n, a ∈ f n then Classical.choose h else 0
    let S : Finset ℕ := Finset.univ.image g
    have hzero : ∀ n ∉ S, ⟪ψ, (∑ a : A,
        (f n).indicator (fun a ↦ (Matrix.toEuclideanLin (M.effect a)).toContinuousLinearMap) a)
        φ⟫_ℂ = 0 := by
      intro n hn
      have hall : ∀ a : A, a ∉ f n := by
        intro a han
        apply hn
        have hex : ∃ m, a ∈ f m := ⟨n, han⟩
        have hch : a ∈ f (Classical.choose hex) := Classical.choose_spec hex
        have heq : Classical.choose hex = n := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hne) hch han
        refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
        simp only [g, hex, ↓reduceDIte, heq]
      have hsum0 : (∑ a : A,
          (f n).indicator
            (fun a ↦ (Matrix.toEuclideanLin (M.effect a)).toContinuousLinearMap) a) = 0 :=
        Finset.sum_eq_zero fun a _ ↦ Set.indicator_of_notMem (hall a) _
      rw [hsum0, zero_apply, inner_zero_right]
    have hsum_eq : ∑ n ∈ S, ⟪ψ, (∑ a : A,
        (f n).indicator (fun a ↦ (Matrix.toEuclideanLin (M.effect a)).toContinuousLinearMap) a)
        φ⟫_ℂ =
        ⟪ψ, (∑ a : A, (⋃ n, f n).indicator
          (fun a ↦ (Matrix.toEuclideanLin (M.effect a)).toContinuousLinearMap) a) φ⟫_ℂ := by
      simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      by_cases hex : ∃ n, a ∈ f n
      · obtain ⟨n, han⟩ := hex
        have hnS : n ∈ S := by
          have hex' : ∃ m, a ∈ f m := ⟨n, han⟩
          have hch : a ∈ f (Classical.choose hex') := Classical.choose_spec hex'
          have heq : Classical.choose hex' = n := by
            by_contra hne
            exact Set.disjoint_left.mp (hdisj hne) hch han
          refine Finset.mem_image.mpr ⟨a, Finset.mem_univ a, ?_⟩
          simp only [g, hex', ↓reduceDIte, heq]
        rw [Finset.sum_eq_single n]
        · rw [Set.indicator_of_mem han, Set.indicator_of_mem (Set.mem_iUnion.mpr ⟨n, han⟩)]
        · intro m _ hmn
          have ham : a ∉ f m := fun h ↦ Set.disjoint_left.mp (hdisj hmn) h han
          rw [Set.indicator_of_notMem ham, zero_apply, inner_zero_right]
        · intro hn'; exact False.elim (hn' hnS)
      · rw [Set.indicator_of_notMem (by simpa [Set.mem_iUnion] using hex),
          zero_apply, inner_zero_right]
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        have ham : a ∉ f m := fun h ↦ hex ⟨m, h⟩
        rw [Set.indicator_of_notMem ham, zero_apply, inner_zero_right]
    rw [← hsum_eq]
    exact hasSum_sum_of_ne_finset_zero hzero
  density a := (Matrix.toEuclideanLin (M.effect a)).toContinuousLinearMap
  density_isPositive a := by
    rw [LinearMap.isPositive_toContinuousLinearMap_iff, Matrix.isPositive_toEuclideanLin_iff]
    exact M.posSemidef a
  density_weaklyMeasurable _ _ := measurable_of_countable _
  effect_eq_integral X hX ψ φ := by
    refine ⟨IntegrableOn.of_finite (Set.toFinite X), ?_⟩
    rw [← integral_indicator hX, integral_fintype (Integrable.of_finite)]
    simp only [FunLike.coe_sum, Finset.sum_apply, inner_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hcount : Measure.real (Measure.count : Measure A) {a} = 1 := by
      simp [Measure.real]
    rw [hcount, one_smul]
    by_cases ha : a ∈ X
    · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha,
        zero_apply, inner_zero_right]

/-- The outcome density of `decomposablePOVMOfCslib M` agrees with `Cslib.Quantum.POVM.prob`. -/
theorem decomposablePOVMOfCslib_outcomeDensity {A ι : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [Fintype ι] [DecidableEq ι] (M : Cslib.Quantum.POVM A ι)
    (ψ : EuclideanSpace ℂ ι) (a : A) :
    (decomposablePOVMOfCslib M).outcomeDensity ψ a = M.prob ψ a := by
  simp only [DecomposablePOVM.outcomeDensity, decomposablePOVMOfCslib, Cslib.Quantum.POVM.prob,
    LinearMap.coe_toContinuousLinearMap']
  congr 1
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmul : ((Matrix.toEuclideanLin (M.effect a)) ψ).ofLp i =
      ∑ j, M.effect a i j * ψ.ofLp j := rfl
  rw [hmul, mul_comm]

/-- The outcome measure of `decomposablePOVMOfCslib M` on a unit state `ψ` agrees with
`(M.measure ψ hψ).toMeasure`. -/
theorem decomposablePOVMOfCslib_outcomeMeasure {A ι : Type*} [Fintype A] [MeasurableSpace A]
    [DiscreteMeasurableSpace A] [Fintype ι] [DecidableEq ι] (M : Cslib.Quantum.POVM A ι)
    (ψ : EuclideanSpace ℂ ι) (hψ : ‖ψ‖ = 1) :
    (decomposablePOVMOfCslib M).toPOVM.outcomeMeasure ψ = (M.measure ψ hψ).toMeasure := by
  ext s hs
  rw [(decomposablePOVMOfCslib M).outcomeMeasure_eq_withDensity, withDensity_apply _ hs,
    PMF.toMeasure_apply_fintype, ← lintegral_indicator hs, lintegral_count, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Set.indicator_of_mem ha,
      decomposablePOVMOfCslib_outcomeDensity, Cslib.Quantum.POVM.measure_apply]
  · rw [Set.indicator_of_notMem ha, Set.indicator_of_notMem ha]

end CslibBridge

end Papers.arxiv_2501_17071
