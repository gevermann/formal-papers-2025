module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anik Burman, Elizabeth L. Ogburn, Abhirup
   Datta, "Robust Spatial Confounding Adjustment via Basis Voting", arXiv:2510.22464 (v2),
   https://arxiv.org/abs/2510.22464. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.KernelDensity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spatial Confounding Basis Setup, Identification, and Plurality Mode Definitions

Core spatial measure definitions, fourth-moment orthonormal basis expansions, identification
assumptions, confounder-to-exposure projection ratios, kernel density smoothing, and modal
basis-voting estimator definitions.

## Main declarations

* `Papers.arxiv_2510_22464.samplingMeasure`: spatial sampling measure on a domain
  `D ⊆ EuclideanSpace ℝ (Fin dim)` with density `f_S`.
* `Papers.arxiv_2510_22464.IsSpatialL4Basis`: countable orthonormal basis in `L²(μ)` whose
  elements are measurable and belong to `L⁴(μ)`.
* `Papers.arxiv_2510_22464.basisCoeff`, `Papers.arxiv_2510_22464.basisTrunc`,
  `Papers.arxiv_2510_22464.basisTail`: basis projection coefficients, finite-rank truncations,
  and orthogonal tail residuals, together with Parseval and `L²` tail-decay lemmas.
* `Papers.arxiv_2510_22464.sharedSupportSet`, `Papers.arxiv_2510_22464.exposureOnlySupportSet`,
  `Papers.arxiv_2510_22464.confounderOnlySupportSet`: disjoint basis support partition into
  shared, exposure-specific, and confounder-specific directions.
* `Papers.arxiv_2510_22464.unconfoundedIndices`,
  `Papers.arxiv_2510_22464.HasDirectionOfNoConfounding`: direction-of-no-confounding
  identification condition.
* `Papers.arxiv_2510_22464.exposureSupportIndices`,
  `Papers.arxiv_2510_22464.confounderExposureRatio`,
  `Papers.arxiv_2510_22464.ratioCluster`,
  `Papers.arxiv_2510_22464.SatisfiesPluralityRule`: confounder-to-exposure projection ratios,
  level clusters, and the plurality rule assumption.
* `Papers.arxiv_2510_22464.kernelDensity`, `Papers.arxiv_2510_22464.kdeMode`,
  `Papers.arxiv_2510_22464.basisVotingModeEst`: kernel density on a finite family of real
  points and the modal basis-voting estimator.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{sec:problem-setup}`, `\label{asm:identify}`:
  `samplingMeasure`, `IsSpatialL4Basis`, `basisCoeff`, `basisTrunc`, `basisTail`,
  `IsSpatialL4Basis.hasSum_sq_basisCoeff`, `IsSpatialL4Basis.exists_truncation_tail_lt`,
  `sharedSupportSet`, `exposureOnlySupportSet`, `confounderOnlySupportSet`,
  `unconfoundedIndices`, `HasDirectionOfNoConfounding`.
* `\label{sec:plurality-estimator}`, `\label{eq:mode_est}`: `exposureSupportIndices`,
  `confounderExposureRatio`, `ratioCluster`, `SatisfiesPluralityRule`, `kernelDensity`,
  `kdeMode`, `basisVotingModeEst`.

## Formalization notes

None in this module; see `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`) for
downstream theorem notes.
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Spatial Sampling Measure and Fourth-Moment Orthonormal Bases -/

section SpatialSampling

/-- Spatial sampling measure on `D ⊆ EuclideanSpace ℝ (Fin dim)` with density `f_S` against
Lebesgue volume restricted to `D`. -/
noncomputable def samplingMeasure {dim : ℕ} (D : Set (EuclideanSpace ℝ (Fin dim)))
    (f_S : EuclideanSpace ℝ (Fin dim) → ℝ) : Measure (EuclideanSpace ℝ (Fin dim)) :=
  (volume.restrict D).withDensity fun s ↦ ENNReal.ofReal (f_S s)

/-- Unfolding identity for `samplingMeasure`. -/
theorem samplingMeasure_def {dim : ℕ} (D : Set (EuclideanSpace ℝ (Fin dim)))
    (f_S : EuclideanSpace ℝ (Fin dim) → ℝ) :
    samplingMeasure D f_S =
      (volume.restrict D).withDensity fun s ↦ ENNReal.ofReal (f_S s) := by rfl

/-- Bochner integral with respect to `samplingMeasure D f_S` expressed as a weighted Lebesgue set
integral over `D` when `f_S` is non-negative on `D`. -/
theorem integral_samplingMeasure {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    (hD : MeasurableSet D) {f_S : EuclideanSpace ℝ (Fin dim) → ℝ}
    (hf_meas : AEMeasurable f_S (volume.restrict D)) (hf_nonneg : ∀ s ∈ D, 0 ≤ f_S s)
    (g : EuclideanSpace ℝ (Fin dim) → ℝ) :
    ∫ s, g s ∂samplingMeasure D f_S = ∫ s in D, g s * f_S s := by
  have hae : ∀ᵐ s ∂volume.restrict D, ENNReal.ofReal (f_S s) < ⊤ :=
    ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top
  rw [samplingMeasure_def, integral_withDensity_eq_integral_toReal_smul₀ hf_meas.ennreal_ofReal hae]
  refine setIntegral_congr_ae hD (ae_of_all _ fun s hs ↦ ?_)
  rw [ENNReal.toReal_ofReal (hf_nonneg s hs), smul_eq_mul, mul_comm]

end SpatialSampling

section SpatialBasis

variable {α : Type*} [MeasurableSpace α]

private lemma memLp_finset_sum_fun {ι : Type*} {μ : Measure α} {p : ℝ≥0∞} (t : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ t, MemLp (f i) p μ) :
    MemLp (fun s ↦ ∑ i ∈ t, f i s) p μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' hat ih =>
    have h1 : MemLp (f a) p μ := hf a (Finset.mem_insert_self a t')
    have h2 : MemLp (fun s ↦ ∑ i ∈ t', f i s) p μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : MemLp (f a + fun s ↦ ∑ i ∈ t', f i s) p μ := h1.add h2
    have heq : (f a + fun s ↦ ∑ i ∈ t', f i s) = fun s ↦ ∑ i ∈ insert a t', f i s := by
      ext s; simp [Finset.sum_insert hat]
    rwa [heq] at hsum

private lemma integrable_finset_sum_fun {ι : Type*} {μ : Measure α} (t : Finset ι)
    {f : ι → α → ℝ} (hf : ∀ i ∈ t, Integrable (f i) μ) :
    Integrable (fun s ↦ ∑ i ∈ t, f i s) μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' hat ih =>
    have h1 := hf a (Finset.mem_insert_self a t')
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : Integrable (f a + fun s ↦ ∑ i ∈ t', f i s) μ := h1.add h2
    have heq : (f a + fun s ↦ ∑ i ∈ t', f i s) = fun s ↦ ∑ i ∈ insert a t', f i s := by
      ext s; simp [Finset.sum_insert hat]
    rwa [heq] at hsum

private lemma integral_finset_sum_fun {ι : Type*} {μ : Measure α} (t : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ t, Integrable (f i) μ) :
    ∫ s, (∑ i ∈ t, f i s) ∂μ = ∑ i ∈ t, ∫ s, f i s ∂μ := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t' hat ih =>
    have h1 := hf a (Finset.mem_insert_self a t')
    have h2 : Integrable (fun s ↦ ∑ i ∈ t', f i s) μ :=
      integrable_finset_sum_fun t' fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hat]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- A countable family `h : ℕ → α → ℝ` is an orthonormal basis in `L⁴(μ)` if each `h k` is
measurable and fourth-power integrable, the family is orthonormal with respect to the `L²(μ)`
inner product, and its equivalence classes form a complete `HilbertBasis` of `Lp ℝ 2 μ`. -/
structure IsSpatialL4Basis (μ : Measure α) (h : ℕ → α → ℝ) : Prop where
  /-- Pointwise measurability of each basis function. -/
  measurable : ∀ k, Measurable (h k)
  /-- Fourth-moment integrability `h k ∈ L⁴(μ)` of each basis function. -/
  memLp_four : ∀ k, MemLp (h k) 4 μ
  /-- Orthonormality `∫ h j * h l dμ = δ_{j,l}` with respect to `μ`. -/
  integral_mul : ∀ j l, ∫ s, h j s * h l s ∂μ = if j = l then 1 else 0
  /-- Completeness of `{h k}` as a Hilbert basis of `Lp ℝ 2 μ`. -/
  exists_hilbertBasis : ∃ b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ), ∀ k, (⇑(b k) : α → ℝ) =ᵐ[μ] h k

/-- Every element of an `IsSpatialL4Basis` on a finite-measure space belongs to `L²(μ)`. -/
theorem IsSpatialL4Basis.memLp_two {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) (k : ℕ) : MemLp (h k) 2 μ :=
  (hb.memLp_four k).mono_exponent (by norm_num)

/-- The pointwise product of two `L⁴(μ)` functions belongs to `L²(μ)` by Hölder's inequality. -/
theorem memLp_two_mul_of_memLp_four {μ : Measure α} {f g : α → ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) : MemLp (fun s ↦ f s * g s) 2 μ := by
  have h42 : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top), ← mul_add,
      ENNReal.inv_two_add_inv_two, mul_one]
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨h42⟩
  have hfg : MemLp (f * g) 2 μ := hf.mul (r := 2) hg
  have heq : (f * g) = fun s ↦ f s * g s := by ext s; simp
  rwa [heq] at hfg

/-- Inner-product projection coefficient `α_g^(k) = ∫ g(s) h_k(s) dμ(s)` of `g` on `h k`. -/
noncomputable def basisCoeff (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (k : ℕ) : ℝ :=
  ∫ s, g s * h k s ∂μ

/-- Unfolding identity for `basisCoeff`. -/
theorem basisCoeff_def (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (k : ℕ) :
    basisCoeff μ h g k = ∫ s, g s * h k s ∂μ := by rfl

@[simp, grind =]
theorem basisCoeff_apply (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (k : ℕ) :
    basisCoeff μ h g k = ∫ s, g s * h k s ∂μ := by rfl

/-- Finite-rank projection truncation `g_{≤ d}(s) = ∑_{k < d} α_g^(k) h_k(s)` on the first `d`
basis functions. -/
noncomputable def basisTrunc (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) (s : α) : ℝ :=
  ∑ k ∈ Finset.range d, basisCoeff μ h g k * h k s

/-- Unfolding identity for `basisTrunc`. -/
theorem basisTrunc_def (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) :
    basisTrunc μ h g d = fun s ↦ ∑ k ∈ Finset.range d, basisCoeff μ h g k * h k s := by rfl

@[simp, grind =]
theorem basisTrunc_apply (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) (s : α) :
    basisTrunc μ h g d s = ∑ k ∈ Finset.range d, basisCoeff μ h g k * h k s := by rfl

/-- Orthogonal projection tail residual `g_{> d}(s) = g(s) - g_{≤ d}(s)` beyond index `d`. -/
noncomputable def basisTail (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) (s : α) : ℝ :=
  g s - basisTrunc μ h g d s

/-- Unfolding identity for `basisTail`. -/
theorem basisTail_def (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) :
    basisTail μ h g d = fun s ↦ g s - basisTrunc μ h g d s := by rfl

@[simp, grind =]
theorem basisTail_apply (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) (s : α) :
    basisTail μ h g d s = g s - basisTrunc μ h g d s := by rfl

/-- Pointwise decomposition `g(s) = g_{≤ d}(s) + g_{> d}(s)`. -/
theorem basisTrunc_add_basisTail (μ : Measure α) (h : ℕ → α → ℝ) (g : α → ℝ) (d : ℕ) (s : α) :
    basisTrunc μ h g d s + basisTail μ h g d s = g s := by
  simp [basisTail_apply]

/-- Measurability of `basisTrunc μ h g d` when `h` is measurable. -/
theorem measurable_basisTrunc {μ : Measure α} {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k))
    (g : α → ℝ) (d : ℕ) : Measurable (basisTrunc μ h g d) := by
  rw [basisTrunc_def]
  exact Finset.measurable_sum (Finset.range d) fun k _ ↦ measurable_const.mul (hh k)

/-- Measurability of `basisTail μ h g d` when `g` and `h` are measurable. -/
theorem measurable_basisTail {μ : Measure α} {h : ℕ → α → ℝ} (hh : ∀ k, Measurable (h k))
    {g : α → ℝ} (hg : Measurable g) (d : ℕ) : Measurable (basisTail μ h g d) :=
  hg.sub (measurable_basisTrunc hh g d)

/-- `basisTrunc μ h g d` belongs to `L⁴(μ)` for any `IsSpatialL4Basis`. -/
theorem IsSpatialL4Basis.memLp_four_basisTrunc {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) (g : α → ℝ) (d : ℕ) : MemLp (basisTrunc μ h g d) 4 μ := by
  rw [basisTrunc_def]
  exact memLp_finset_sum_fun (Finset.range d) fun k _ ↦ (hb.memLp_four k).const_mul _

/-- `basisTail μ h g d` belongs to `L⁴(μ)` whenever `g ∈ L⁴(μ)`. -/
theorem IsSpatialL4Basis.memLp_four_basisTail {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 4 μ) (d : ℕ) :
    MemLp (basisTail μ h g d) 4 μ :=
  hg.sub (hb.memLp_four_basisTrunc g d)

/-- `basisTail μ h g d` belongs to `L²(μ)` whenever `g ∈ L²(μ)` on a finite-measure space. -/
theorem IsSpatialL4Basis.memLp_two_basisTail {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ) (d : ℕ) :
    MemLp (basisTail μ h g d) 2 μ := by
  refine hg.sub ?_
  rw [basisTrunc_def]
  exact memLp_finset_sum_fun (Finset.range d) fun k _ ↦ (hb.memLp_two k).const_mul _

/-- Identification of `basisCoeff μ h g k` with the `k`-th `HilbertBasis` coordinate in
`Lp ℝ 2 μ`. -/
theorem basisCoeff_eq_hilbertBasis_repr {μ : Measure α} {h : ℕ → α → ℝ}
    {b : HilbertBasis ℕ ℝ (Lp ℝ 2 μ)} (hb : ∀ k, (⇑(b k) : α → ℝ) =ᵐ[μ] h k)
    {g : α → ℝ} (hg : MemLp g 2 μ) (k : ℕ) :
    basisCoeff μ h g k = b.repr (hg.toLp g) k := by
  rw [b.repr_apply_apply, L2.inner_def, basisCoeff_def]
  refine integral_congr_ae ?_
  filter_upwards [hb k, hg.coeFn_toLp] with s hbk hgk
  simp [hbk, hgk, mul_comm]

/-- Parseval series identity `∑_{k ≥ 0} (α_g^(k))² = ∫ g² dμ` for any `g ∈ L²(μ)` under an
`IsSpatialL4Basis`. -/
theorem IsSpatialL4Basis.hasSum_sq_basisCoeff {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ) :
    HasSum (fun k ↦ (basisCoeff μ h g k) ^ 2) (∫ s, (g s) ^ 2 ∂μ) := by
  obtain ⟨b, hbk⟩ := hb.exists_hilbertBasis
  have hsum := b.hasSum_inner_mul_inner (hg.toLp g) (hg.toLp g)
  have hinner : inner ℝ (hg.toLp g) (hg.toLp g) = ∫ s, (g s) ^ 2 ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hg.coeFn_toLp] with s hgs
    simp [hgs, sq]
  rw [hinner] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hcoord : inner ℝ (b k) (hg.toLp g) = basisCoeff μ h g k := by
    rw [basisCoeff_eq_hilbertBasis_repr hbk hg k, b.repr_apply_apply]
  have hcoord' : inner ℝ (hg.toLp g) (b k) = basisCoeff μ h g k := by
    rw [real_inner_comm, hcoord]
  simp [hcoord, hcoord', sq]

/-- Summability of squared basis projection coefficients `∑ (α_g^(k))² < ∞` for `g ∈ L²(μ)`. -/
theorem IsSpatialL4Basis.summable_sq_basisCoeff {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ) :
    Summable fun k ↦ (basisCoeff μ h g k) ^ 2 :=
  (hb.hasSum_sq_basisCoeff hg).summable

/-- Inner-product Parseval series `∑_{k ≥ 0} α_f^(k) α_g^(k) = ∫ f * g dμ` for `f, g ∈ L²(μ)`. -/
theorem IsSpatialL4Basis.hasSum_mul_basisCoeff {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {f g : α → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    HasSum (fun k ↦ basisCoeff μ h f k * basisCoeff μ h g k) (∫ s, f s * g s ∂μ) := by
  obtain ⟨b, hbk⟩ := hb.exists_hilbertBasis
  have hsum := b.hasSum_inner_mul_inner (hf.toLp f) (hg.toLp g)
  have hinner : inner ℝ (hf.toLp f) (hg.toLp g) = ∫ s, f s * g s ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with s hfs hgs
    simp [hfs, hgs, mul_comm]
  rw [hinner] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  have hcf : inner ℝ (hf.toLp f) (b k) = basisCoeff μ h f k := by
    rw [real_inner_comm, basisCoeff_eq_hilbertBasis_repr hbk hf k, b.repr_apply_apply]
  have hcg : inner ℝ (b k) (hg.toLp g) = basisCoeff μ h g k := by
    rw [basisCoeff_eq_hilbertBasis_repr hbk hg k, b.repr_apply_apply]
  simp [hcf, hcg]

/-- Orthogonality `∫ h_j(s) g_{> d}(s) dμ(s) = 0` between any retained basis function `j < d`
and the tail residual `g_{> d}`. -/
theorem IsSpatialL4Basis.integral_mul_basisTail_eq_zero {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ)
    {j d : ℕ} (hj : j < d) :
    ∫ s, h j s * basisTail μ h g d s ∂μ = 0 := by
  have hint_gh : Integrable (fun s ↦ h j s * g s) μ := (hb.memLp_two j).integrable_mul hg
  have hint_hh : ∀ k, Integrable (fun s ↦ h j s * (basisCoeff μ h g k * h k s)) μ := fun k ↦ by
    have hmul : Integrable (fun s ↦ h j s * h k s) μ :=
      (hb.memLp_two j).integrable_mul (hb.memLp_two k)
    simpa [mul_left_comm] using hmul.const_mul (basisCoeff μ h g k)
  have hsub : (fun s ↦ h j s * basisTail μ h g d s) =
      fun s ↦ h j s * g s - ∑ k ∈ Finset.range d, h j s * (basisCoeff μ h g k * h k s) := by
    ext s; simp [basisTail_apply, basisTrunc_apply, mul_sub, Finset.mul_sum]
  rw [hsub, integral_sub hint_gh (integrable_finset_sum_fun _ fun k _ ↦ hint_hh k),
    integral_finset_sum_fun (Finset.range d) (fun k s ↦ h j s * (basisCoeff μ h g k * h k s))
      fun k _ ↦ hint_hh k]
  have hterm : ∀ k, ∫ s, h j s * (basisCoeff μ h g k * h k s) ∂μ =
      basisCoeff μ h g k * (if j = k then 1 else 0) := fun k ↦ by
    have heq : (fun s ↦ h j s * (basisCoeff μ h g k * h k s)) =
        fun s ↦ basisCoeff μ h g k * (h j s * h k s) := by ext s; ring
    rw [heq, integral_const_mul, hb.integral_mul j k]
  simp_rw [hterm, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.mem_range.mpr hj, ↓reduceIte]
  have hcomm : ∫ s, h j s * g s ∂μ = basisCoeff μ h g j := by
    rw [basisCoeff_def]; exact integral_congr_ae (ae_of_all _ fun s ↦ mul_comm _ _)
  rw [hcomm, sub_self]

/-- Exact `L²(μ)` norm-squared identity `∫ (g_{> d})² dμ = ∫ g² dμ - ∑_{k < d} (α_g^(k))²`. -/
theorem IsSpatialL4Basis.integral_sq_basisTail {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {g : α → ℝ} (hg : MemLp g 2 μ) (d : ℕ) :
    ∫ s, (basisTail μ h g d s) ^ 2 ∂μ =
      (∫ s, (g s) ^ 2 ∂μ) - ∑ k ∈ Finset.range d, (basisCoeff μ h g k) ^ 2 := by
  have htrunc_sq : ∀ n, ∫ s, (basisTrunc μ h g n s) ^ 2 ∂μ =
      ∑ k ∈ Finset.range n, (basisCoeff μ h g k) ^ 2 := fun n ↦ by
    induction n with
    | zero => simp [basisTrunc_apply]
    | succ m ih =>
      have hTm : MemLp (basisTrunc μ h g m) 2 μ := by
        rw [basisTrunc_def]; exact memLp_finset_sum_fun _ fun k _ ↦ (hb.memLp_two k).const_mul _
      have hcross : ∫ s, basisTrunc μ h g m s * h m s ∂μ = 0 := by
        have hs : (fun s ↦ basisTrunc μ h g m s * h m s) =
            fun s ↦ ∑ k ∈ Finset.range m, basisCoeff μ h g k * (h k s * h m s) := by
          ext s; simp [basisTrunc_apply, Finset.sum_mul, mul_assoc]
        rw [hs, integral_finset_sum_fun (Finset.range m)
          (fun k s ↦ basisCoeff μ h g k * (h k s * h m s)) fun k _ ↦
          ((hb.memLp_two k).integrable_mul (hb.memLp_two m)).const_mul _]
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkm : k ≠ m := ne_of_lt (Finset.mem_range.mp hk)
        simp [integral_const_mul, hb.integral_mul k m, hkm]
      have hi1 : Integrable (fun s ↦ (basisTrunc μ h g m s) ^ 2) μ := hTm.integrable_sq
      have hi2 : Integrable (fun s ↦ (basisCoeff μ h g m) ^ 2 * (h m s * h m s)) μ :=
        ((hb.memLp_two m).integrable_mul (hb.memLp_two m)).const_mul _
      have hi12 : Integrable
          (fun s ↦ (basisTrunc μ h g m s) ^ 2 + (basisCoeff μ h g m) ^ 2 * (h m s * h m s)) μ :=
        hi1.add hi2
      have hi3 : Integrable
          (fun s ↦ 2 * (basisCoeff μ h g m * (basisTrunc μ h g m s * h m s))) μ :=
        ((hTm.integrable_mul (hb.memLp_two m)).const_mul _).const_mul 2
      have hstep : (fun s ↦ (basisTrunc μ h g (m + 1) s) ^ 2) = fun s ↦
          ((basisTrunc μ h g m s) ^ 2 + (basisCoeff μ h g m) ^ 2 * (h m s * h m s)) +
            2 * (basisCoeff μ h g m * (basisTrunc μ h g m s * h m s)) := by
        ext s; simp only [basisTrunc_apply, Finset.sum_range_succ]; ring
      rw [hstep, integral_add hi12 hi3, integral_add hi1 hi2, integral_const_mul,
        integral_const_mul, hb.integral_mul m m]
      simp only [↓reduceIte, mul_one, integral_const_mul, hcross, mul_zero, add_zero, ih,
        Finset.sum_range_succ]
  have hT : MemLp (basisTrunc μ h g d) 2 μ := by
    rw [basisTrunc_def]; exact memLp_finset_sum_fun _ fun k _ ↦ (hb.memLp_two k).const_mul _
  have hR : MemLp (basisTail μ h g d) 2 μ := hb.memLp_two_basisTail hg d
  have horth : ∫ s, basisTrunc μ h g d s * basisTail μ h g d s ∂μ = 0 := by
    have hsum : (fun s ↦ basisTrunc μ h g d s * basisTail μ h g d s) =
        fun s ↦ ∑ k ∈ Finset.range d, basisCoeff μ h g k * (h k s * basisTail μ h g d s) := by
      ext s; simp [basisTrunc_apply, Finset.sum_mul, mul_assoc]
    rw [hsum, integral_finset_sum_fun (Finset.range d)
      (fun k s ↦ basisCoeff μ h g k * (h k s * basisTail μ h g d s)) fun k _ ↦
      ((hb.memLp_two k).integrable_mul hR).const_mul (basisCoeff μ h g k)]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [integral_const_mul, hb.integral_mul_basisTail_eq_zero hg (Finset.mem_range.mp hk), mul_zero]
  have hiT : Integrable (fun s ↦ (basisTrunc μ h g d s) ^ 2) μ := hT.integrable_sq
  have hiR : Integrable (fun s ↦ (basisTail μ h g d s) ^ 2) μ := hR.integrable_sq
  have hiTR_sum : Integrable (fun s ↦ (basisTrunc μ h g d s) ^ 2 + (basisTail μ h g d s) ^ 2) μ :=
    hiT.add hiR
  have hiTR : Integrable (fun s ↦ 2 * (basisTrunc μ h g d s * basisTail μ h g d s)) μ :=
    (hT.integrable_mul hR).const_mul 2
  have hdecomp : (fun s ↦ (g s) ^ 2) = fun s ↦
      ((basisTrunc μ h g d s) ^ 2 + (basisTail μ h g d s) ^ 2) +
        2 * (basisTrunc μ h g d s * basisTail μ h g d s) := by
    ext s; rw [← basisTrunc_add_basisTail μ h g d s]; ring
  have hpyth : ∫ s, (g s) ^ 2 ∂μ =
      (∫ s, (basisTrunc μ h g d s) ^ 2 ∂μ) + ∫ s, (basisTail μ h g d s) ^ 2 ∂μ := by
    rw [hdecomp, integral_add hiTR_sum hiTR, integral_add hiT hiR, integral_const_mul, horth,
      mul_zero, add_zero]
  linarith [htrunc_sq d]

/-- Simultaneous finite-basis approximation: for any `X, U ∈ L²(μ)` and `ε > 0`, there exists
`d ∈ ℕ` such that `max (∫ (X_{> d})² dμ) (∫ (U_{> d})² dμ) < ε`. -/
theorem IsSpatialL4Basis.exists_truncation_tail_lt {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {X U : α → ℝ}
    (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℕ, max (∫ s, (basisTail μ h X d s) ^ 2 ∂μ) (∫ s, (basisTail μ h U d s) ^ 2 ∂μ) < ε := by
  have htX : Tendsto (fun d ↦ ∫ s, (basisTail μ h X d s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun d ↦ (∫ s, (X s) ^ 2 ∂μ) -
        ∑ k ∈ Finset.range d, (basisCoeff μ h X k) ^ 2) atTop
        (𝓝 ((∫ s, (X s) ^ 2 ∂μ) - ∫ s, (X s) ^ 2 ∂μ)) :=
      tendsto_const_nhds.sub (hb.hasSum_sq_basisCoeff hX).tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim.congr fun d ↦ (hb.integral_sq_basisTail hX d).symm
  have htU : Tendsto (fun d ↦ ∫ s, (basisTail μ h U d s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun d ↦ (∫ s, (U s) ^ 2 ∂μ) -
        ∑ k ∈ Finset.range d, (basisCoeff μ h U k) ^ 2) atTop
        (𝓝 ((∫ s, (U s) ^ 2 ∂μ) - ∫ s, (U s) ^ 2 ∂μ)) :=
      tendsto_const_nhds.sub (hb.hasSum_sq_basisCoeff hU).tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim.congr fun d ↦ (hb.integral_sq_basisTail hU d).symm
  exact (((htX.max htU).eventually (gt_mem_nhds (by simpa using hε)))).exists

end SpatialBasis

/-! ### 2. Basis Support Partition and Direction of No Confounding -/

section Identification

variable {α : Type*} [MeasurableSpace α]

/-- Active basis index set `{k | α_X^(k) ≠ 0 ∨ α_U^(k) ≠ 0}` supporting `X` or `U`. -/
def activeSupportSet (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) : Set ℕ :=
  {k : ℕ | basisCoeff μ h X k ≠ 0 ∨ basisCoeff μ h U k ≠ 0}

/-- Shared confounding basis indices `H_{UX} = {k | α_X^(k) ≠ 0 ∧ α_U^(k) ≠ 0}`. -/
def sharedSupportSet (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) : Set ℕ :=
  {k : ℕ | basisCoeff μ h X k ≠ 0 ∧ basisCoeff μ h U k ≠ 0}

/-- Exposure-specific basis indices `H_X = {k | α_X^(k) ≠ 0 ∧ α_U^(k) = 0}`. -/
def exposureOnlySupportSet (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) : Set ℕ :=
  {k : ℕ | basisCoeff μ h X k ≠ 0 ∧ basisCoeff μ h U k = 0}

/-- Confounder-specific basis indices `H_U = {k | α_X^(k) = 0 ∧ α_U^(k) ≠ 0}`. -/
def confounderOnlySupportSet (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) : Set ℕ :=
  {k : ℕ | basisCoeff μ h X k = 0 ∧ basisCoeff μ h U k ≠ 0}

@[simp, grind =]
theorem mem_activeSupportSet_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {k : ℕ} :
    k ∈ activeSupportSet μ h X U ↔ basisCoeff μ h X k ≠ 0 ∨ basisCoeff μ h U k ≠ 0 := by rfl

@[simp, grind =]
theorem mem_sharedSupportSet_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {k : ℕ} :
    k ∈ sharedSupportSet μ h X U ↔ basisCoeff μ h X k ≠ 0 ∧ basisCoeff μ h U k ≠ 0 := by rfl

@[simp, grind =]
theorem mem_exposureOnlySupportSet_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {k : ℕ} :
    k ∈ exposureOnlySupportSet μ h X U ↔ basisCoeff μ h X k ≠ 0 ∧ basisCoeff μ h U k = 0 := by rfl

@[simp, grind =]
theorem mem_confounderOnlySupportSet_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {k : ℕ} :
    k ∈ confounderOnlySupportSet μ h X U ↔
      basisCoeff μ h X k = 0 ∧ basisCoeff μ h U k ≠ 0 := by rfl

/-- The active basis index set partitions into pairwise-disjoint sets `H_{UX} ⊔ H_X ⊔ H_U`. -/
theorem activeSupportSet_partition (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) :
    activeSupportSet μ h X U =
      sharedSupportSet μ h X U ∪ exposureOnlySupportSet μ h X U ∪
        confounderOnlySupportSet μ h X U ∧
    Disjoint (sharedSupportSet μ h X U) (exposureOnlySupportSet μ h X U) ∧
    Disjoint (sharedSupportSet μ h X U) (confounderOnlySupportSet μ h X U) ∧
    Disjoint (exposureOnlySupportSet μ h X U) (confounderOnlySupportSet μ h X U) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k
    simp only [Set.mem_union, mem_activeSupportSet_iff, mem_sharedSupportSet_iff,
      mem_exposureOnlySupportSet_iff, mem_confounderOnlySupportSet_iff]
    by_cases hX : basisCoeff μ h X k = 0 <;> by_cases hU : basisCoeff μ h U k = 0 <;> tauto
  · exact Set.disjoint_left.mpr fun k hk1 hk2 ↦ hk1.2 hk2.2
  · exact Set.disjoint_left.mpr fun k hk1 hk2 ↦ hk1.1 hk2.1
  · exact Set.disjoint_left.mpr fun k hk1 hk2 ↦ hk1.1 hk2.1

/-- When the shared support `H_{UX}` is empty, `X` and `U` are orthogonal in `L²(μ)`. -/
theorem IsSpatialL4Basis.integral_mul_eq_zero_of_sharedSupportSet_empty {μ : Measure α}
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {X U : α → ℝ}
    (hX : MemLp X 2 μ) (hU : MemLp U 2 μ) (hempty : sharedSupportSet μ h X U = ∅) :
    ∫ s, X s * U s ∂μ = 0 := by
  have hsum := hb.hasSum_mul_basisCoeff hX hU
  have hzero : (fun k ↦ basisCoeff μ h X k * basisCoeff μ h U k) = 0 := by
    ext k
    by_contra hne
    have hk : k ∈ sharedSupportSet μ h X U :=
      ⟨left_ne_zero_of_mul hne, right_ne_zero_of_mul hne⟩
    rw [hempty] at hk
    exact hk
  rw [hzero] at hsum
  exact hasSum_zero.unique hsum |>.symm

/-- Unconfounded exposure basis indices `O_X = {j : Fin d | α_X^(j) ≠ 0 ∧ α_U^(j) = 0}` among the
first `d` basis functions. -/
noncomputable def unconfoundedIndices (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ)
    (d : ℕ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun j ↦ basisCoeff μ h X j ≠ 0 ∧ basisCoeff μ h U j = 0)
    (fun j ↦ Classical.propDecidable (basisCoeff μ h X j ≠ 0 ∧ basisCoeff μ h U j = 0)) Finset.univ

/-- Unfolding identity for `unconfoundedIndices`. -/
theorem unconfoundedIndices_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (d : ℕ) :
    unconfoundedIndices μ h X U d =
      @Finset.filter (Fin d) (fun j ↦ basisCoeff μ h X j ≠ 0 ∧ basisCoeff μ h U j = 0)
        (fun j ↦ Classical.propDecidable (basisCoeff μ h X j ≠ 0 ∧ basisCoeff μ h U j = 0))
        Finset.univ := by rfl

@[simp, grind =]
theorem mem_unconfoundedIndices_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    {j : Fin d} :
    j ∈ unconfoundedIndices μ h X U d ↔ basisCoeff μ h X j ≠ 0 ∧ basisCoeff μ h U j = 0 := by
  simp [unconfoundedIndices_def]

/-- Oracle identification assumption (Assumption 1): there exists a
non-empty subset `O_X ⊆ ℕ` such that for all `j ∈ O_X`, `α_U^(j) = 0` and `α_X^(j) ≠ 0`. -/
def HasDirectionOfNoConfounding (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) : Prop :=
  ∃ O_X : Set ℕ, O_X.Nonempty ∧ ∀ j ∈ O_X, basisCoeff μ h U j = 0 ∧ basisCoeff μ h X j ≠ 0

/-- Unfolding identity for `HasDirectionOfNoConfounding`. -/
theorem hasDirectionOfNoConfounding_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) :
    HasDirectionOfNoConfounding μ h X U =
      (∃ O_X : Set ℕ, O_X.Nonempty ∧
        ∀ j ∈ O_X, basisCoeff μ h U j = 0 ∧ basisCoeff μ h X j ≠ 0) := by rfl

/-- Characterization of `HasDirectionOfNoConfounding` via existence of a single unconfounded
exposure-supporting basis index `j : ℕ`. -/
theorem hasDirectionOfNoConfounding_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} :
    HasDirectionOfNoConfounding μ h X U ↔
      ∃ j : ℕ, basisCoeff μ h X j ≠ 0 ∧ basisCoeff μ h U j = 0 := by
  constructor
  · rintro ⟨O_X, ⟨j, hj⟩, hO⟩
    exact ⟨j, (hO j hj).2, (hO j hj).1⟩
  · rintro ⟨j, hjX, hjU⟩
    exact ⟨{j}, Set.singleton_nonempty j, fun k hk ↦ by
      rw [Set.mem_singleton_iff.mp hk]
      exact ⟨hjU, hjX⟩⟩

/-- Characterization of `HasDirectionOfNoConfounding` as non-emptiness of the exposure-specific
support set `H_X = {k | α_X^(k) ≠ 0 ∧ α_U^(k) = 0}`. -/
theorem hasDirectionOfNoConfounding_iff_nonempty_exposureOnlySupportSet {μ : Measure α}
    {h : ℕ → α → ℝ} {X U : α → ℝ} :
    HasDirectionOfNoConfounding μ h X U ↔ (exposureOnlySupportSet μ h X U).Nonempty := by
  rw [hasDirectionOfNoConfounding_iff]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, mem_exposureOnlySupportSet_iff.mpr hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨j, mem_exposureOnlySupportSet_iff.mp hj⟩⟩

/-- Under `HasDirectionOfNoConfounding`, the truncated unconfounded index set `O_{X,d}` is
non-empty for all sufficiently large truncation levels `d ≥ d₀`. -/
theorem HasDirectionOfNoConfounding.exists_unconfoundedIndices_nonempty {μ : Measure α}
    {h : ℕ → α → ℝ} {X U : α → ℝ} (hdnc : HasDirectionOfNoConfounding μ h X U) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, (unconfoundedIndices μ h X U d).Nonempty := by
  obtain ⟨j, hjX, hjU⟩ := hasDirectionOfNoConfounding_iff.mp hdnc
  refine ⟨j + 1, fun d hd ↦ ?_⟩
  refine ⟨⟨j, by omega⟩, ?_⟩
  exact mem_unconfoundedIndices_iff.mpr ⟨hjX, hjU⟩

end Identification

/-! ### 3. Plurality Rule and Kernel-Density Mode Estimator -/

section PluralityRule

variable {α : Type*} [MeasurableSpace α]

/-- Exposure support index set `S_{X,d} = {k : Fin d | α_X^(k) ≠ 0}` among the first `d` basis
functions. -/
noncomputable def exposureSupportIndices (μ : Measure α) (h : ℕ → α → ℝ) (X : α → ℝ)
    (d : ℕ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun k ↦ basisCoeff μ h X k ≠ 0)
    (fun k ↦ Classical.propDecidable (basisCoeff μ h X k ≠ 0)) Finset.univ

/-- Unfolding identity for `exposureSupportIndices`. -/
theorem exposureSupportIndices_def (μ : Measure α) (h : ℕ → α → ℝ) (X : α → ℝ) (d : ℕ) :
    exposureSupportIndices μ h X d =
      @Finset.filter (Fin d) (fun k ↦ basisCoeff μ h X k ≠ 0)
        (fun k ↦ Classical.propDecidable (basisCoeff μ h X k ≠ 0)) Finset.univ := by rfl

@[simp, grind =]
theorem mem_exposureSupportIndices_iff {μ : Measure α} {h : ℕ → α → ℝ} {X : α → ℝ}
    {d : ℕ} {k : Fin d} :
    k ∈ exposureSupportIndices μ h X d ↔ basisCoeff μ h X k ≠ 0 := by
  simp [exposureSupportIndices_def]

/-- Confounder-to-exposure projection ratio `r_{k,d} = α_U^(k) / α_X^(k)` for `k : Fin d`. -/
noncomputable def confounderExposureRatio (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ)
    {d : ℕ} (k : Fin d) : ℝ :=
  basisCoeff μ h U k / basisCoeff μ h X k

/-- Unfolding identity for `confounderExposureRatio`. -/
theorem confounderExposureRatio_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ)
    {d : ℕ} (k : Fin d) :
    confounderExposureRatio μ h X U k = basisCoeff μ h U k / basisCoeff μ h X k := by rfl

@[simp, grind =]
theorem confounderExposureRatio_apply (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ)
    {d : ℕ} (k : Fin d) :
    confounderExposureRatio μ h X U k = basisCoeff μ h U k / basisCoeff μ h X k := by rfl

/-- Ratio cluster `I_ν = {k ∈ S_{X,d} | r_{k,d} = ν}` of exposure-supporting basis indices whose
confounder-to-exposure ratio equals `ν`. -/
noncomputable def ratioCluster (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ)
    (d : ℕ) (ν : ℝ) : Finset (Fin d) :=
  @Finset.filter (Fin d) (fun k ↦ confounderExposureRatio μ h X U k = ν)
    (fun k ↦ Classical.propDecidable (confounderExposureRatio μ h X U k = ν))
    (exposureSupportIndices μ h X d)

/-- Unfolding identity for `ratioCluster`. -/
theorem ratioCluster_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (d : ℕ) (ν : ℝ) :
    ratioCluster μ h X U d ν =
      @Finset.filter (Fin d) (fun k ↦ confounderExposureRatio μ h X U k = ν)
        (fun k ↦ Classical.propDecidable (confounderExposureRatio μ h X U k = ν))
        (exposureSupportIndices μ h X d) := by rfl

@[simp, grind =]
theorem mem_ratioCluster_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ}
    {d : ℕ} {ν : ℝ} {k : Fin d} :
    k ∈ ratioCluster μ h X U d ν ↔
      k ∈ exposureSupportIndices μ h X d ∧ confounderExposureRatio μ h X U k = ν := by
  simp [ratioCluster_def]

/-- Exact equality `I_0 = O_X` between the zero-ratio cluster and the unconfounded exposure
indices. -/
theorem ratioCluster_zero_eq_unconfoundedIndices (μ : Measure α) (h : ℕ → α → ℝ)
    (X U : α → ℝ) (d : ℕ) :
    ratioCluster μ h X U d 0 = unconfoundedIndices μ h X U d := by
  ext k
  simp only [mem_ratioCluster_iff, mem_exposureSupportIndices_iff, confounderExposureRatio_apply,
    div_eq_zero_iff, mem_unconfoundedIndices_iff]
  tauto

/-- Plurality rule assumption `|I_0| > max_{ν ≠ 0} |I_ν|`: the cluster of projection ratios at
`0` is strictly larger than the cluster at every nonzero invalidity level `ν ≠ 0`. -/
def SatisfiesPluralityRule (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (d : ℕ) : Prop :=
  ∀ ν : ℝ, ν ≠ 0 → (ratioCluster μ h X U d ν).card < (ratioCluster μ h X U d 0).card

/-- Unfolding identity for `SatisfiesPluralityRule`. -/
theorem satisfiesPluralityRule_def (μ : Measure α) (h : ℕ → α → ℝ) (X U : α → ℝ) (d : ℕ) :
    SatisfiesPluralityRule μ h X U d =
      ∀ ν : ℝ, ν ≠ 0 → (ratioCluster μ h X U d ν).card < (ratioCluster μ h X U d 0).card := by rfl

@[simp, grind =]
theorem satisfiesPluralityRule_iff {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ} :
    SatisfiesPluralityRule μ h X U d ↔
      ∀ ν : ℝ, ν ≠ 0 → (ratioCluster μ h X U d ν).card < (ratioCluster μ h X U d 0).card := by rfl

/-- Under `SatisfiesPluralityRule`, the unconfounded index set `O_X` is non-empty. -/
theorem SatisfiesPluralityRule.unconfoundedIndices_nonempty {μ : Measure α} {h : ℕ → α → ℝ}
    {X U : α → ℝ} {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d) :
    (unconfoundedIndices μ h X U d).Nonempty := by
  rw [← ratioCluster_zero_eq_unconfoundedIndices]
  exact Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt (hpl 1 one_ne_zero))

/-- Under `SatisfiesPluralityRule` at truncation level `d`, the oracle identification assumption
`HasDirectionOfNoConfounding` holds. -/
theorem SatisfiesPluralityRule.hasDirectionOfNoConfounding {μ : Measure α} {h : ℕ → α → ℝ}
    {X U : α → ℝ} {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d) :
    HasDirectionOfNoConfounding μ h X U := by
  obtain ⟨k, hk⟩ := hpl.unconfoundedIndices_nonempty
  exact hasDirectionOfNoConfounding_iff.mpr ⟨k, mem_unconfoundedIndices_iff.mp hk⟩

/-- Under `SatisfiesPluralityRule`, the exposure support `S_{X,d}` is non-empty. -/
theorem SatisfiesPluralityRule.exposureSupportIndices_nonempty {μ : Measure α} {h : ℕ → α → ℝ}
    {X U : α → ℝ} {d : ℕ} (hpl : SatisfiesPluralityRule μ h X U d) :
    (exposureSupportIndices μ h X d).Nonempty := by
  obtain ⟨k, hk⟩ := hpl.unconfoundedIndices_nonempty
  exact ⟨k, mem_exposureSupportIndices_iff.mpr (mem_unconfoundedIndices_iff.mp hk).1⟩

/-- Majority rule (`2 * |O_X| > |S_{X,d}|`, more than half of candidate directions valid) implies
`SatisfiesPluralityRule`. -/
theorem satisfiesPluralityRule_of_majority {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ}
    (hmaj : (exposureSupportIndices μ h X d).card < 2 * (unconfoundedIndices μ h X U d).card) :
    SatisfiesPluralityRule μ h X U d := by
  classical
  intro ν hν
  rw [ratioCluster_zero_eq_unconfoundedIndices]
  have hdisj : Disjoint (ratioCluster μ h X U d ν) (ratioCluster μ h X U d 0) :=
    Finset.disjoint_left.mpr fun k hkν hk0 ↦
      hν ((mem_ratioCluster_iff.mp hkν).2.symm.trans (mem_ratioCluster_iff.mp hk0).2)
  have hsub : ratioCluster μ h X U d ν ∪ ratioCluster μ h X U d 0 ⊆
      exposureSupportIndices μ h X d := fun k hk ↦ by
    rcases Finset.mem_union.mp hk with hkν | hk0
    · exact (mem_ratioCluster_iff.mp hkν).1
    · exact (mem_ratioCluster_iff.mp hk0).1
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, ratioCluster_zero_eq_unconfoundedIndices] at hle
  omega

end PluralityRule

section KernelMode

/-- Kernel density `KD(a, K, h, x) = (m * h)⁻¹ * ∑_i K((x - a_i) / h)` on a finite family
`a : ι → ℝ`, defined directly via `ProbabilityTheory.parzenRosenblattKDE`. -/
noncomputable def kernelDensity {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ℝ → ℝ)
    (bandwidth x : ℝ) : ℝ :=
  ProbabilityTheory.parzenRosenblattKDE K bandwidth a x

/-- Unfolding identity for `kernelDensity`. -/
theorem kernelDensity_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ℝ → ℝ)
    (bandwidth x : ℝ) :
    kernelDensity a K bandwidth x = ProbabilityTheory.parzenRosenblattKDE K bandwidth a x := by rfl

@[simp, grind =]
theorem kernelDensity_apply {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ℝ → ℝ)
    (bandwidth x : ℝ) :
    kernelDensity a K bandwidth x =
      ((Fintype.card ι : ℝ) * bandwidth)⁻¹ * ∑ i : ι, K ((x - a i) / bandwidth) := by
  simp only [kernelDensity_def, parzenRosenblattKDE_apply, scaledKernel_apply, Finset.mul_sum,
    mul_inv_rev]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Canonical global maximizer `argmax_{x ∈ ℝ} KD(a, K, h, x)` (taking the infimum of the set of
global maximizers on `ℝ`). -/
noncomputable def kdeMode {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ℝ → ℝ)
    (bandwidth : ℝ) : ℝ :=
  sInf {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x}

/-- Unfolding identity for `kdeMode`. -/
theorem kdeMode_def {ι : Type*} [Fintype ι] (a : ι → ℝ) (K : ℝ → ℝ) (bandwidth : ℝ) :
    kdeMode a K bandwidth =
      sInf {x : ℝ | IsMaxOn (kernelDensity a K bandwidth) Set.univ x} := by rfl

/-- Basis-voting ensemble mode estimator combining a family of candidate estimators
`C n : exposureSupportIndices μ h X d → Ω → ℝ` at sample size `n`. -/
noncomputable def basisVotingModeEst {α Ω : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : ℕ → α → ℝ) (X : α → ℝ) (d : ℕ)
    (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ) (K : ℝ → ℝ)
    (bandwidth : ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  kdeMode (fun k ↦ C n k ω) K bandwidth

/-- Unfolding identity for `basisVotingModeEst`. -/
theorem basisVotingModeEst_def {α Ω : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : ℕ → α → ℝ) (X : α → ℝ) (d : ℕ)
    (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ) (K : ℝ → ℝ)
    (bandwidth : ℝ) (n : ℕ) (ω : Ω) :
    basisVotingModeEst μ h X d C K bandwidth n ω = kdeMode (fun k ↦ C n k ω) K bandwidth := by rfl

@[simp, grind =]
theorem basisVotingModeEst_apply {α Ω : Type*} [MeasurableSpace α] (μ : Measure α)
    (h : ℕ → α → ℝ) (X : α → ℝ) (d : ℕ)
    (C : ∀ _n : ℕ, exposureSupportIndices μ h X d → Ω → ℝ) (K : ℝ → ℝ)
    (bandwidth : ℝ) (n : ℕ) (ω : Ω) :
    basisVotingModeEst μ h X d C K bandwidth n ω = kdeMode (fun k ↦ C n k ω) K bandwidth := by rfl

end KernelMode

end Papers.arxiv_2510_22464
