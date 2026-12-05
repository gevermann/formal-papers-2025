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

public import Papers.arxiv_2510_22464.CandidateDefs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Truncated Tail Cross-Moment Bound and Drop-One vs. Projection Variance Comparison

Strict positivity of the leave-one-out basis cross-moment infimum `c_*` (Lemma 5, Section S3),
strict reduction of the tail residual cross-moment
`∫ (h_j U_{> d})² dμ < ∫ (h_j U)² dμ` under `L²` tail truncation (Lemma 6, Section S3), and
strict asymptotic efficiency of the drop-one candidate
estimator relative to the projection candidate estimator in both the finite-support (`λ_d = 1`)
and infinite-expansion (`λ_d = 0`) regimes (Theorem 4).

## Main declarations

* `Papers.arxiv_2510_22464.ae_ne_zero_of_measure_zero`,
  `Papers.arxiv_2510_22464.ae_sq_pos_iff_measure_zero`: measure-zero support equivalences.
* `Papers.arxiv_2510_22464.dropOneUnitSphere_eq_empty_of_le_one`,
  `Papers.arxiv_2510_22464.basisCrossQuadInf_eq_zero_of_one`,
  `Papers.arxiv_2510_22464.minBasisCrossQuadForm_eq_zero_of_le_one`: degenerate `d ≤ 1` behavior
  where the leave-one-out unit sphere is empty.
* `Papers.arxiv_2510_22464.basisCrossQuadInf_pos`,
  `Papers.arxiv_2510_22464.minBasisCrossQuadForm_pos`: strict positivity `0 < c_j` and
  `0 < c_*` for `2 ≤ d` together with the quadratic lower bound on `dropOneSubspace`.
* `Papers.arxiv_2510_22464.basisTrunc_mem_dropOneSubspace_of_basisCoeff_eq_zero`,
  `Papers.arxiv_2510_22464.integral_sq_basisTrunc_eq`,
  `Papers.arxiv_2510_22464.integral_sq_mul_basisTail_lt_of_truncation`,
  `Papers.arxiv_2510_22464.tailResidualVar_lt_basisProductVar_of_truncation`: Lemma 6 (Section S3)
  strict inequality `∫ (h_j U_{> d})² dμ < ∫ (h_j U)² dμ` for `α_u^(j) = 0`.
* `Papers.arxiv_2510_22464.integral_sq_mul_pos_of_not_ae_zero`,
  `Papers.arxiv_2510_22464.dropOneAsympVar_lt_projAsympVar_of_tailResidualVar_lt`,
  `Papers.arxiv_2510_22464.dropOneAsympVar_lt_projAsympVar_of_finiteSupport`,
  `Papers.arxiv_2510_22464.dropOneAsympVar_lt_projAsympVar_of_finiteSupport_of_not_ae_zero`,
  `Papers.arxiv_2510_22464.dropOneAsympVar_lt_projAsympVar`,
  `Papers.arxiv_2510_22464.integral_sq_mul_basisTail_lt_of_truncation_samplingMeasure`,
  `Papers.arxiv_2510_22464.dropOneAsympVar_lt_projAsympVar_samplingMeasure`: strict asymptotic
  variance comparison `dropOneAsympVar < projAsympVar` for `j ∈ O_{X,d}` in both `λ_d = 1` and
  `λ_d = 0`.
* `dropOneAsympVar_lt_projAsympVar_eventually`,
  `dropOneAsympVar_lt_projAsympVar_eventually_samplingMeasure`,
  `exists_eventually_dropOneAsympVar_lt_projAsympVar_of_hasDirectionOfNoConfounding`,
  `dropOneAsympVar_eq_projAsympVar_of_ae_zero` (in `namespace Papers.arxiv_2510_22464`):
  eventual-in-`d` fixed-`j` Theorem 4 variance dominance for bounded `h_j` and the degenerate
  `U =ᵐ[μ] 0` boundary equality.

## Source correspondence

From `arxiv.tex` (`arXiv:2510.22464v2`):
* `\label{lem:non-zero-proj}` (Lemma 5, Section S3): `ae_ne_zero_of_measure_zero`,
  `ae_sq_pos_iff_measure_zero`, `basisCrossQuadInf_pos`, `minBasisCrossQuadForm_pos` (with the
  implicit `2 ≤ d` requirement for a non-empty leave-one-out sphere `S^{d - 2}`).
* `\label{lem:truncated-variance}` (Lemma 6, Section S3), `\label{asm:c-star}`:
  `integral_sq_mul_basisTail_lt_of_truncation`, `tailResidualVar_lt_basisProductVar_of_truncation`,
  `integral_sq_mul_basisTail_lt_of_truncation_samplingMeasure`.
* `\label{sec:drop-one-vs-proj-sd}`, `\label{thm:asm-var-comparison}` (Theorem 4):
  `integral_sq_mul_pos_of_not_ae_zero`, `dropOneAsympVar_lt_projAsympVar_of_finiteSupport`,
  `dropOneAsympVar_lt_projAsympVar_of_finiteSupport_of_not_ae_zero`,
  `dropOneAsympVar_lt_projAsympVar`, `dropOneAsympVar_lt_projAsympVar_samplingMeasure`,
  `dropOneAsympVar_lt_projAsympVar_eventually`,
  `dropOneAsympVar_lt_projAsympVar_eventually_samplingMeasure`,
  `exists_eventually_dropOneAsympVar_lt_projAsympVar_of_hasDirectionOfNoConfounding`,
  `dropOneAsympVar_eq_projAsympVar_of_ae_zero`.

## Formalization notes

See `Papers/arxiv_2510_22464/README.md` (`## Formalization Notes`) regarding the `2 ≤ d` boundary
condition in Lemma 5 (Section S3, `lem:non-zero-proj`) and the `¬ U =ᵐ[μ] 0` nontriviality
boundary together with fixed-`j` eventual-in-`d` vs. uniform-in-`j` truncation thresholds in
Theorem 4 (`thm:asm-var-comparison`).
-/

public section

namespace Papers.arxiv_2510_22464

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

/-! ### 1. Leave-One-Out Span Parameterization and Cross-Moment Positivity (Lemma 5) -/

section NonZeroProj

private def dropOneCombo {α : Type*} (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d)
    (a : EuclideanSpace ℝ {u : Fin d // u ≠ j}) (s : α) : ℝ :=
  ∑ u : {u : Fin d // u ≠ j}, a u * h u.1 s

private lemma dropOneCombo_smul {α : Type*} (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) (c : ℝ)
    (a : EuclideanSpace ℝ {u : Fin d // u ≠ j}) (s : α) :
    dropOneCombo h d j (c • a) s = c * dropOneCombo h d j a s := by
  simp only [dropOneCombo, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  ring

private lemma dropOneSubspace_eq_range {α : Type*} (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d)
    (v : α → ℝ) :
    v ∈ dropOneSubspace h d j ↔
      ∃ a : EuclideanSpace ℝ {u : Fin d // u ≠ j}, v = dropOneCombo h d j a := by
  constructor
  · intro hv
    rw [dropOneSubspace_def, Finsupp.mem_span_range_iff_exists_finsupp] at hv
    obtain ⟨c, hc⟩ := hv
    refine ⟨WithLp.toLp 2 (fun u ↦ c u), ?_⟩
    ext s
    rw [← hc]
    simp only [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, dropOneCombo]
    change ∑ u ∈ c.support, c u * h u.1 s = ∑ u : {u : Fin d // u ≠ j}, c u * h u.1 s
    refine Finset.sum_subset (Finset.subset_univ c.support) fun u _ hu ↦ ?_
    rw [Finsupp.notMem_support_iff.mp hu, zero_mul]
  · rintro ⟨a, rfl⟩
    have heq : dropOneCombo h d j a =
        ∑ u : {u : Fin d // u ≠ j}, a u • h u.1 := by
      ext s
      simp [dropOneCombo, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [heq, dropOneSubspace_def]
    exact Submodule.sum_mem _ fun u _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, rfl⟩)

variable {α : Type*} [MeasurableSpace α]

/-- A real function has zero-set of measure zero iff it is almost everywhere nonzero. -/
theorem ae_ne_zero_of_measure_zero {μ : Measure α} (f : α → ℝ) :
    μ {s | f s = 0} = 0 ↔ ∀ᵐ s ∂μ, f s ≠ 0 := by
  simp [ae_iff]

/-- A real function has zero-set of measure zero if and only if its square is almost everywhere
strictly positive. -/
theorem ae_sq_pos_iff_measure_zero {μ : Measure α} (f : α → ℝ) :
    μ {s | f s = 0} = 0 ↔ ∀ᵐ s ∂μ, 0 < (f s) ^ 2 := by
  simp [ae_iff, sq_pos_iff]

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
      ext s
      simp [Finset.sum_insert hat]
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
      ext s
      simp [Finset.sum_insert hat]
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

private lemma memLp_four_dropOneCombo {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {d : ℕ} {j : Fin d}
    (a : EuclideanSpace ℝ {u : Fin d // u ≠ j}) :
    MemLp (dropOneCombo h d j a) 4 μ :=
  memLp_finset_sum_fun Finset.univ fun u _ ↦ (hb.memLp_four u.1).const_mul (a u)

private lemma integral_sq_dropOneCombo {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {d : ℕ} {j : Fin d}
    (a : EuclideanSpace ℝ {u : Fin d // u ≠ j}) :
    ∫ s, (dropOneCombo h d j a s) ^ 2 ∂μ = ‖a‖ ^ 2 := by
  have hsq : (fun s ↦ (dropOneCombo h d j a s) ^ 2) =
      fun s ↦ ∑ u : {u : Fin d // u ≠ j}, ∑ v : {u : Fin d // u ≠ j},
        (a u * a v) * (h u.1 s * h v.1 s) := by
    ext s
    simp only [dropOneCombo, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have hint_uv : ∀ u v : {u : Fin d // u ≠ j},
      Integrable (fun s ↦ (a u * a v) * (h u.1 s * h v.1 s)) μ := fun u v ↦
    ((hb.memLp_two u.1).integrable_mul (hb.memLp_two v.1)).const_mul (a u * a v)
  have hint_u : ∀ u : {u : Fin d // u ≠ j},
      Integrable (fun s ↦ ∑ v : {u : Fin d // u ≠ j},
        (a u * a v) * (h u.1 s * h v.1 s)) μ := fun u ↦
    integrable_finset_sum_fun Finset.univ fun v _ ↦ hint_uv u v
  rw [hsq, integral_finset_sum_fun Finset.univ _ fun u _ ↦ hint_u u]
  have hrow : ∀ u : {u : Fin d // u ≠ j},
      ∫ s, (∑ v : {u : Fin d // u ≠ j}, (a u * a v) * (h u.1 s * h v.1 s)) ∂μ =
        (a u) ^ 2 := fun u ↦ by
    rw [integral_finset_sum_fun Finset.univ _ fun v _ ↦ hint_uv u v]
    have hterm : ∀ v : {u : Fin d // u ≠ j},
        ∫ s, (a u * a v) * (h u.1 s * h v.1 s) ∂μ =
          if u = v then (a u) ^ 2 else 0 := fun v ↦ by
      rw [integral_const_mul, hb.integral_mul u.1 v.1]
      by_cases huv : u = v
      · subst huv
        simp [sq]
      · have hne : (u.1 : ℕ) ≠ (v.1 : ℕ) := fun hval ↦ huv (Subtype.ext (Fin.ext hval))
        simp [huv, hne]
    simp_rw [hterm]
    simp
  simp_rw [hrow]
  exact (EuclideanSpace.real_norm_sq_eq a).symm

private lemma dropOneUnitSphere_eq_image_sphere {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {d : ℕ} {j : Fin d} (v : α → ℝ) :
    v ∈ dropOneUnitSphere μ h d j ↔
      ∃ a ∈ Metric.sphere (0 : EuclideanSpace ℝ {u : Fin d // u ≠ j}) 1,
        v = dropOneCombo h d j a := by
  rw [dropOneUnitSphere_def, Set.mem_ofPred_eq, dropOneSubspace_eq_range]
  constructor
  · rintro ⟨⟨a, rfl⟩, hnorm⟩
    rw [integral_sq_dropOneCombo hb a] at hnorm
    refine ⟨a, mem_sphere_zero_iff_norm.mpr ?_, rfl⟩
    nlinarith [norm_nonneg a]
  · rintro ⟨a, ha, rfl⟩
    refine ⟨⟨a, rfl⟩, ?_⟩
    rw [integral_sq_dropOneCombo hb a, mem_sphere_zero_iff_norm.mp ha, one_pow]

private noncomputable def dropOneCrossQuad (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d)
    (a : EuclideanSpace ℝ {u : Fin d // u ≠ j}) : ℝ :=
  ∫ s, (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2 ∂μ

private lemma continuous_dropOneCrossQuad {μ : Measure α} {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) (d : ℕ) (j : Fin d) :
    Continuous (dropOneCrossQuad μ h d j) := by
  have hint_uv : ∀ u v : {u : Fin d // u ≠ j},
      Integrable (fun s ↦ (h j s * h u.1 s) * (h j s * h v.1 s)) μ := fun u v ↦
    (memLp_two_mul_of_memLp_four (hb.memLp_four j) (hb.memLp_four u.1)).integrable_mul
      (memLp_two_mul_of_memLp_four (hb.memLp_four j) (hb.memLp_four v.1))
  have hform : ∀ a : EuclideanSpace ℝ {u : Fin d // u ≠ j},
      dropOneCrossQuad μ h d j a =
        ∑ u : {u : Fin d // u ≠ j}, ∑ v : {u : Fin d // u ≠ j},
          (a u * a v) * ∫ s, (h j s * h u.1 s) * (h j s * h v.1 s) ∂μ := fun a ↦ by
    have hpt : (fun s ↦ (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2) =
        fun s ↦ ∑ u : {u : Fin d // u ≠ j}, ∑ v : {u : Fin d // u ≠ j},
          (a u * a v) * ((h j s * h u.1 s) * (h j s * h v.1 s)) := by
      ext s
      simp only [dropOneCombo, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
      ring
    have hint_u : ∀ u : {u : Fin d // u ≠ j},
        Integrable (fun s ↦ ∑ v : {u : Fin d // u ≠ j},
          (a u * a v) * ((h j s * h u.1 s) * (h j s * h v.1 s))) μ := fun u ↦
      integrable_finset_sum_fun Finset.univ fun v _ ↦ (hint_uv u v).const_mul (a u * a v)
    rw [dropOneCrossQuad, hpt, integral_finset_sum_fun Finset.univ _ fun u _ ↦ hint_u u]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [integral_finset_sum_fun Finset.univ _ fun v _ ↦ (hint_uv u v).const_mul (a u * a v)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    exact integral_const_mul (a u * a v) _
  simp_rw [funext hform]
  refine continuous_finsetSum Finset.univ fun u _ ↦
    continuous_finsetSum Finset.univ fun v _ ↦ ?_
  exact ((PiLp.continuous_apply 2 (fun _ : {u : Fin d // u ≠ j} ↦ ℝ) u).mul
    (PiLp.continuous_apply 2 (fun _ : {u : Fin d // u ≠ j} ↦ ℝ) v)).mul continuous_const

private lemma dropOneCrossQuad_pos_of_mem_sphere {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {d : ℕ} {j : Fin d}
    (hpos : μ {s | h j s = 0} = 0)
    {a : EuclideanSpace ℝ {u : Fin d // u ≠ j}}
    (ha : a ∈ Metric.sphere (0 : EuclideanSpace ℝ {u : Fin d // u ≠ j}) 1) :
    0 < dropOneCrossQuad μ h d j a := by
  have hint_prod : Integrable (fun s ↦ (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2) μ := by
    have hmul : MemLp (fun s ↦ h j s * dropOneCombo h d j a s) 2 μ :=
      memLp_two_mul_of_memLp_four (hb.memLp_four j) (memLp_four_dropOneCombo hb a)
    have heq : (fun s ↦ (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2) =
        fun s ↦ (h j s * dropOneCombo h d j a s) ^ 2 := by
      ext s
      ring
    rw [heq]
    exact hmul.integrable_sq
  have hnn : 0 ≤ dropOneCrossQuad μ h d j a :=
    integral_nonneg fun s ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
  refine lt_of_le_of_ne hnn ?_
  intro heq0
  have hae0 : (fun s ↦ (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))
      hint_prod).mp heq0.symm
  have hae_ne : ∀ᵐ s ∂μ, h j s ≠ 0 := (ae_ne_zero_of_measure_zero (h j)).mp hpos
  have hae_T : (fun s ↦ (dropOneCombo h d j a s) ^ 2) =ᵐ[μ] 0 := by
    filter_upwards [hae0, hae_ne] with s hs_prod hs_hj
    have hsq_ne : (h j s) ^ 2 ≠ 0 := pow_ne_zero 2 hs_hj
    exact (mul_eq_zero.mp hs_prod).resolve_left hsq_ne
  have hint_T : ∫ s, (dropOneCombo h d j a s) ^ 2 ∂μ = 0 := by
    rw [integral_congr_ae hae_T]
    simp
  rw [integral_sq_dropOneCombo hb a, mem_sphere_zero_iff_norm.mp ha, one_pow] at hint_T
  exact one_ne_zero hint_T

/-- For `d ≤ 1`, the leave-one-out unit sphere `dropOneUnitSphere μ h d j` is empty because there
is no index `u : Fin d` distinct from `j`. -/
theorem dropOneUnitSphere_eq_empty_of_le_one (μ : Measure α) (h : ℕ → α → ℝ) {d : ℕ}
    (hd : d ≤ 1) (j : Fin d) :
    dropOneUnitSphere μ h d j = ∅ := by
  have hempty_idx : IsEmpty {u : Fin d // u ≠ j} :=
    ⟨fun u ↦ u.2 (Fin.ext (by omega))⟩
  ext v
  simp only [dropOneUnitSphere_def, dropOneSubspace_def, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false, not_and]
  intro hv
  have hrange : (Set.range fun u : {u : Fin d // u ≠ j} ↦ h u.1) = ∅ :=
    Set.range_eq_empty _
  rw [hrange, Submodule.span_empty, Submodule.mem_bot] at hv
  subst hv
  simp

/-- At `d = 1`, `basisCrossQuadInf μ h 1 j = 0` because `dropOneUnitSphere μ h 1 j` is empty.
This explains why `2 ≤ d` is necessary for strict positivity in Lemma 5 (Section S3,
`lem:non-zero-proj`). -/
theorem basisCrossQuadInf_eq_zero_of_one (μ : Measure α) (h : ℕ → α → ℝ) (j : Fin 1) :
    basisCrossQuadInf μ h 1 j = 0 := by
  rw [basisCrossQuadInf_def, dropOneUnitSphere_eq_empty_of_le_one μ h (le_refl 1) j,
    Set.image_empty, Real.sInf_empty]

/-- For `d ≤ 1`, `minBasisCrossQuadForm μ h d = 0`. -/
theorem minBasisCrossQuadForm_eq_zero_of_le_one (μ : Measure α) (h : ℕ → α → ℝ) {d : ℕ}
    (hd : d ≤ 1) :
    minBasisCrossQuadForm μ h d = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hd with rfl | rfl
  · have hempty : (Set.range (basisCrossQuadInf μ h 0) : Set ℝ) = ∅ := Set.range_eq_empty _
    rw [minBasisCrossQuadForm_def, hempty, Real.sInf_empty]
  · have hrange : Set.range (basisCrossQuadInf μ h 1) = {0} := by
      ext x
      simp only [Set.mem_range, Set.mem_singleton_iff]
      constructor
      · rintro ⟨j, rfl⟩
        exact basisCrossQuadInf_eq_zero_of_one μ h j
      · intro hx
        exact ⟨0, hx ▸ basisCrossQuadInf_eq_zero_of_one μ h 0⟩
    rw [minBasisCrossQuadForm_def, hrange, csInf_singleton]

/-- Non-negativity `0 ≤ basisCrossQuadInf μ h d j` of each leave-one-out cross-moment infimum. -/
theorem basisCrossQuadInf_nonneg (μ : Measure α) (h : ℕ → α → ℝ) (d : ℕ) (j : Fin d) :
    0 ≤ basisCrossQuadInf μ h d j := by
  rw [basisCrossQuadInf_def]
  refine Real.sInf_nonneg ?_
  rintro y ⟨v, _, rfl⟩
  exact integral_nonneg fun s ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- **Lemma 5 (Section S3, per-direction statement, `lem:non-zero-proj`)**: when `2 ≤ d` and every
basis function `h k` (`k : Fin d`) has zero-set of `μ`-measure zero,
`0 < basisCrossQuadInf μ h d j` and `basisCrossQuadInf μ h d j * ∫ v² dμ ≤ ∫ h_j² v² dμ` for
every `v ∈ dropOneSubspace h d j`. -/
theorem basisCrossQuadInf_pos {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {d : ℕ} (hd : 2 ≤ d)
    (hpos : ∀ k : Fin d, μ {s | h k s = 0} = 0) (j : Fin d) :
    0 < basisCrossQuadInf μ h d j ∧
      ∀ v ∈ dropOneSubspace h d j,
        basisCrossQuadInf μ h d j * (∫ s, (v s) ^ 2 ∂μ) ≤
          ∫ s, (h j s) ^ 2 * (v s) ^ 2 ∂μ := by
  have hne_idx : Nonempty {u : Fin d // u ≠ j} := by
    by_cases hj0 : (⟨0, by omega⟩ : Fin d) = j
    · refine ⟨⟨⟨1, by omega⟩, fun h1 ↦ ?_⟩⟩
      have hval := congrArg Fin.val (h1.trans hj0.symm)
      dsimp at hval
      omega
    · exact ⟨⟨⟨0, by omega⟩, hj0⟩⟩
  obtain ⟨u₀⟩ := hne_idx
  let a₀ : EuclideanSpace ℝ {u : Fin d // u ≠ j} :=
    WithLp.toLp 2 (fun u ↦ if u = u₀ then 1 else 0)
  have ha₀_norm : ‖a₀‖ = 1 := by
    have hsq : ‖a₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [a₀]
    nlinarith [norm_nonneg a₀]
  have hsphere_ne :
      (Metric.sphere (0 : EuclideanSpace ℝ {u : Fin d // u ≠ j}) 1).Nonempty :=
    ⟨a₀, mem_sphere_zero_iff_norm.mpr ha₀_norm⟩
  have hcont := continuous_dropOneCrossQuad hb d j
  obtain ⟨a_min, ha_min_mem, ha_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ {u : Fin d // u ≠ j}) 1).exists_isMinOn
      hsphere_ne hcont.continuousOn
  let S_img : Set ℝ :=
    (fun v : α → ℝ ↦ ∫ s, (h j s) ^ 2 * (v s) ^ 2 ∂μ) '' dropOneUnitSphere μ h d j
  have hS_eq : S_img =
      (dropOneCrossQuad μ h d j) ''
        Metric.sphere (0 : EuclideanSpace ℝ {u : Fin d // u ≠ j}) 1 := by
    ext y
    simp only [S_img, Set.mem_image, dropOneUnitSphere_eq_image_sphere hb]
    constructor
    · rintro ⟨v, ⟨a, ha, rfl⟩, rfl⟩
      exact ⟨a, ha, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨dropOneCombo h d j a, ⟨a, ha, rfl⟩, rfl⟩
  have hS_ne : S_img.Nonempty := by
    rw [hS_eq]
    exact hsphere_ne.image _
  have hS_lb : ∀ y ∈ S_img, dropOneCrossQuad μ h d j a_min ≤ y := by
    intro y hy
    rw [hS_eq] at hy
    obtain ⟨a, ha, rfl⟩ := hy
    exact ha_min ha
  have hinf_eq : basisCrossQuadInf μ h d j = dropOneCrossQuad μ h d j a_min := by
    rw [basisCrossQuadInf_def]
    refine le_antisymm ?_ (le_csInf hS_ne hS_lb)
    refine csInf_le ⟨dropOneCrossQuad μ h d j a_min, hS_lb⟩ ?_
    change dropOneCrossQuad μ h d j a_min ∈ S_img
    rw [hS_eq]
    exact ⟨a_min, ha_min_mem, rfl⟩
  have hc_pos : 0 < basisCrossQuadInf μ h d j := by
    rw [hinf_eq]
    exact dropOneCrossQuad_pos_of_mem_sphere hb (hpos j) ha_min_mem
  refine ⟨hc_pos, ?_⟩
  intro v hv
  obtain ⟨a, rfl⟩ := (dropOneSubspace_eq_range h d j v).mp hv
  by_cases ha0 : ‖a‖ = 0
  · have ha_zero : a = 0 := norm_eq_zero.mp ha0
    subst ha_zero
    have hT0 : ∀ s, dropOneCombo h d j 0 s = 0 := fun s ↦ by
      simp [dropOneCombo]
    simp [hT0]
  · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg a) (Ne.symm ha0)
    let u : EuclideanSpace ℝ {u : Fin d // u ≠ j} := (‖a‖⁻¹) • a
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le)]
      exact inv_mul_cancel₀ ha0
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ {u : Fin d // u ≠ j}) 1 :=
      mem_sphere_zero_iff_norm.mpr hu_norm
    have hscale : ∀ s, dropOneCombo h d j a s = ‖a‖ * dropOneCombo h d j u s := fun s ↦ by
      have hau : a = ‖a‖ • u := by
        simp only [u, smul_smul, mul_inv_cancel₀ ha0, one_smul]
      conv_lhs => rw [hau, dropOneCombo_smul]
    have hinf_le_u : basisCrossQuadInf μ h d j ≤ dropOneCrossQuad μ h d j u := by
      rw [hinf_eq]
      exact ha_min hu_mem
    have hint_scale :
        ∫ s, (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2 ∂μ =
          ‖a‖ ^ 2 * dropOneCrossQuad μ h d j u := by
      have hpt : (fun s ↦ (h j s) ^ 2 * (dropOneCombo h d j a s) ^ 2) =
          fun s ↦ ‖a‖ ^ 2 * ((h j s) ^ 2 * (dropOneCombo h d j u s) ^ 2) := by
        ext s
        rw [hscale s]
        ring
      rw [hpt, integral_const_mul, dropOneCrossQuad]
    rw [integral_sq_dropOneCombo hb a, hint_scale, mul_comm (‖a‖ ^ 2)]
    exact mul_le_mul_of_nonneg_right hinf_le_u (sq_nonneg ‖a‖)

/-- **Lemma 5 (Section S3, `lem:non-zero-proj`)**: when `2 ≤ d` and every `h k` (`k : Fin d`)
has zero-set of `μ`-measure zero, `c_* = minBasisCrossQuadForm μ h d > 0`, and for every
`j : Fin d` and `v ∈ dropOneSubspace h d j`, `c_* * ∫ v² dμ ≤ ∫ h_j² v² dμ`. -/
theorem minBasisCrossQuadForm_pos {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) {d : ℕ} (hd : 2 ≤ d)
    (hpos : ∀ k : Fin d, μ {s | h k s = 0} = 0) :
    0 < minBasisCrossQuadForm μ h d ∧
      ∀ (j : Fin d), ∀ v ∈ dropOneSubspace h d j,
        minBasisCrossQuadForm μ h d * (∫ s, (v s) ^ 2 ∂μ) ≤
          ∫ s, (h j s) ^ 2 * (v s) ^ 2 ∂μ := by
  let S : Finset ℝ := Finset.univ.image (basisCrossQuadInf μ h d)
  have hS_ne : S.Nonempty := by
    have hj0 : (⟨0, by omega⟩ : Fin d) ∈ Finset.univ := Finset.mem_univ _
    exact ⟨basisCrossQuadInf μ h d ⟨0, by omega⟩, Finset.mem_image_of_mem _ hj0⟩
  have hS_coe : (S : Set ℝ) = Set.range (basisCrossQuadInf μ h d) := by
    ext x
    simp [S]
  have hmin_eq : minBasisCrossQuadForm μ h d = S.min' hS_ne := by
    rw [minBasisCrossQuadForm_def, ← hS_coe]
    refine le_antisymm ?_ ?_
    · exact csInf_le S.bddBelow (Finset.min'_mem S hS_ne)
    · exact le_csInf hS_ne fun y hy ↦ S.min'_le y hy
  obtain ⟨j₀, _, hj₀⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  have hc_pos : 0 < minBasisCrossQuadForm μ h d := by
    rw [hmin_eq, ← hj₀]
    exact (basisCrossQuadInf_pos hb hd hpos j₀).1
  refine ⟨hc_pos, ?_⟩
  intro j v hv
  have hle_j : minBasisCrossQuadForm μ h d ≤ basisCrossQuadInf μ h d j := by
    rw [hmin_eq]
    exact S.min'_le _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hmul_le :
      minBasisCrossQuadForm μ h d * (∫ s, (v s) ^ 2 ∂μ) ≤
        basisCrossQuadInf μ h d j * (∫ s, (v s) ^ 2 ∂μ) :=
    mul_le_mul_of_nonneg_right hle_j (integral_nonneg fun s ↦ sq_nonneg (v s))
  exact hmul_le.trans ((basisCrossQuadInf_pos hb hd hpos j).2 v hv)

end NonZeroProj

/-! ### 2. Truncated Tail Cross-Moment Strict Inequality (Lemma 6, Section S3) -/

section TruncatedVariance

variable {α : Type*} [MeasurableSpace α]

/-- When `basisCoeff μ h g j = 0`, the `d`-term basis truncation `basisTrunc μ h g d` belongs to
the leave-one-out subspace `dropOneSubspace h d j`. -/
theorem basisTrunc_mem_dropOneSubspace_of_basisCoeff_eq_zero (μ : Measure α) (h : ℕ → α → ℝ)
    (g : α → ℝ) {d : ℕ} {j : Fin d} (hj : basisCoeff μ h g j = 0) :
    basisTrunc μ h g d ∈ dropOneSubspace h d j := by
  let a : EuclideanSpace ℝ {u : Fin d // u ≠ j} :=
    WithLp.toLp 2 (fun u ↦ basisCoeff μ h g u.1)
  refine (dropOneSubspace_eq_range h d j (basisTrunc μ h g d)).mpr ⟨a, ?_⟩
  ext s
  rw [basisTrunc_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ basisCoeff μ h g k * h k s) d]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun k : Fin d ↦ basisCoeff μ h g k * h k s) (Finset.mem_univ j)
  rw [hj, zero_mul, zero_add] at hsplit
  have hcoeff : ∀ u : {u : Fin d // u ≠ j}, a u = basisCoeff μ h g u.1 := fun _ ↦ rfl
  simp only [dropOneCombo]
  simp_rw [hcoeff]
  rw [← hsplit]
  exact Finset.sum_subtype (Finset.univ.erase j) (fun k ↦ by simp)
    (fun k ↦ basisCoeff μ h g k * h k s)

/-- Exact `L²(μ)` norm-squared identity `∫ (g_{≤ d})² dμ = ∑_{k : Fin d} (α_g^(k))²` for the
`d`-term basis truncation under `IsSpatialL4Basis`. -/
theorem integral_sq_basisTrunc_eq {μ : Measure α} [IsFiniteMeasure μ] {h : ℕ → α → ℝ}
    (hb : IsSpatialL4Basis μ h) (g : α → ℝ) (d : ℕ) :
    ∫ s, (basisTrunc μ h g d s) ^ 2 ∂μ = ∑ k : Fin d, (basisCoeff μ h g k) ^ 2 := by
  have hsq : (fun s ↦ (basisTrunc μ h g d s) ^ 2) =
      fun s ↦ ∑ u : Fin d, ∑ v : Fin d,
        (basisCoeff μ h g u * basisCoeff μ h g v) * (h u s * h v s) := by
    ext s
    rw [basisTrunc_apply, ← Fin.sum_univ_eq_sum_range (fun k ↦ basisCoeff μ h g k * h k s) d]
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    ring
  have hint_uv : ∀ u v : Fin d,
      Integrable (fun s ↦ (basisCoeff μ h g u * basisCoeff μ h g v) * (h u s * h v s)) μ :=
    fun u v ↦ ((hb.memLp_two u).integrable_mul (hb.memLp_two v)).const_mul _
  have hint_u : ∀ u : Fin d,
      Integrable (fun s ↦ ∑ v : Fin d,
        (basisCoeff μ h g u * basisCoeff μ h g v) * (h u s * h v s)) μ :=
    fun u ↦ integrable_finset_sum_fun Finset.univ fun v _ ↦ hint_uv u v
  rw [hsq, integral_finset_sum_fun Finset.univ _ fun u _ ↦ hint_u u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [integral_finset_sum_fun Finset.univ _ fun v _ ↦ hint_uv u v]
  have hterm : ∀ v : Fin d,
      ∫ s, (basisCoeff μ h g u * basisCoeff μ h g v) * (h u s * h v s) ∂μ =
        if u = v then (basisCoeff μ h g u) ^ 2 else 0 := fun v ↦ by
    rw [integral_const_mul, hb.integral_mul u v]
    by_cases huv : u = v
    · subst huv
      simp [sq]
    · have hne : (u : ℕ) ≠ (v : ℕ) := fun hval ↦ huv (Fin.ext hval)
      simp [huv, hne]
  simp_rw [hterm]
  simp

/-- **Lemma 6 (Section S3, `lem:truncated-variance`)**: under `L⁴` orthonormal basis `h`, `L∞`
bound `M` on the first `d` basis functions, measure-zero zero sets for `h k` (`k : Fin d`), and
truncation error `∫ (U_{> d})² dμ ≤ ε < (c_* / (4 M²)) * ∑_{k < d} (α_u^(k))²`, every
unconfounded direction `j : Fin d` with `α_u^(j) = 0` satisfies
`∫ (h_j U_{> d})² dμ < ∫ (h_j U)² dμ`. -/
theorem integral_sq_mul_basisTail_lt_of_truncation {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {U : α → ℝ} (hU : MemLp U 4 μ)
    {d : ℕ} {M ε : ℝ} (hM : ∀ k : Fin d, ∀ᵐ s ∂μ, |h k s| ≤ M)
    (hpos : ∀ k : Fin d, μ {s | h k s = 0} = 0)
    (hε_le : ∫ s, (basisTail μ h U d s) ^ 2 ∂μ ≤ ε)
    (hε_lt :
      ε < (minBasisCrossQuadForm μ h d / (4 * M ^ 2)) *
        (∑ k : Fin d, (basisCoeff μ h U k) ^ 2))
    {j : Fin d} (hαu_j : basisCoeff μ h U j = 0) :
    ∫ s, (h j s * basisTail μ h U d s) ^ 2 ∂μ < ∫ s, (h j s * U s) ^ 2 ∂μ := by
  let S_in : ℝ := ∑ k : Fin d, (basisCoeff μ h U k) ^ 2
  have hε_nonneg : 0 ≤ ε :=
    le_trans (integral_nonneg fun s ↦ sq_nonneg _) hε_le
  have hrhs_pos : 0 < (minBasisCrossQuadForm μ h d / (4 * M ^ 2)) * S_in :=
    lt_of_le_of_lt hε_nonneg hε_lt
  have hSin_ne : S_in ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hrhs_pos
    exact lt_irrefl 0 hrhs_pos
  have hd : 2 ≤ d := by
    by_contra hd_lt
    have hd1 : d = 1 := by
      have hj_lt : (j : ℕ) < d := j.isLt
      omega
    have hSin0 : S_in = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hkj : k = j := Fin.ext (by omega)
      rw [hkj, hαu_j, sq, zero_mul]
    exact hSin_ne hSin0
  obtain ⟨hc_pos, hc_bound⟩ := minBasisCrossQuadForm_pos hb hd hpos
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨s, hs⟩ := (hM j).exists
    exact le_trans (abs_nonneg (h j s)) hs
  have hM_ne : M ≠ 0 := by
    intro h0
    rw [h0] at hrhs_pos
    norm_num at hrhs_pos
  have hM_pos : 0 < M := lt_of_le_of_ne hM_nonneg (Ne.symm hM_ne)
  have h4M2_pos : 0 < 4 * M ^ 2 := by positivity
  have hSin_pos : 0 < S_in :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ ↦ sq_nonneg _) (Ne.symm hSin_ne)
  let R : α → ℝ := basisTrunc μ h U d
  let T : α → ℝ := basisTail μ h U d
  let A_j : ℝ := ∫ s, (h j s) ^ 2 * (R s) ^ 2 ∂μ
  let B_j : ℝ := ∫ s, (h j s) ^ 2 * (T s) ^ 2 ∂μ
  let C_j : ℝ := ∫ s, (h j s) ^ 2 * (R s * T s) ∂μ
  have hR4 : MemLp R 4 μ := hb.memLp_four_basisTrunc U d
  have hT4 : MemLp T 4 μ := hb.memLp_four_basisTail hU d
  have hhR2 : MemLp (fun s ↦ h j s * R s) 2 μ :=
    memLp_two_mul_of_memLp_four (hb.memLp_four j) hR4
  have hhT2 : MemLp (fun s ↦ h j s * T s) 2 μ :=
    memLp_two_mul_of_memLp_four (hb.memLp_four j) hT4
  have hint_A : Integrable (fun s ↦ (h j s) ^ 2 * (R s) ^ 2) μ := by
    simpa only [mul_pow] using hhR2.integrable_sq
  have hint_B : Integrable (fun s ↦ (h j s) ^ 2 * (T s) ^ 2) μ := by
    simpa only [mul_pow] using hhT2.integrable_sq
  have hint_C : Integrable (fun s ↦ (h j s) ^ 2 * (R s * T s)) μ := by
    have heq : (fun s ↦ (h j s) ^ 2 * (R s * T s)) =
        fun s ↦ (h j s * R s) * (h j s * T s) := by ext s; ring
    rw [heq]
    exact hhR2.integrable_mul hhT2
  have hR_mem : R ∈ dropOneSubspace h d j :=
    basisTrunc_mem_dropOneSubspace_of_basisCoeff_eq_zero μ h U hαu_j
  have hR_sq : ∫ s, (R s) ^ 2 ∂μ = S_in := integral_sq_basisTrunc_eq hb U d
  have hA_lb : minBasisCrossQuadForm μ h d * S_in ≤ A_j := by
    have hle := hc_bound j R hR_mem
    rwa [hR_sq] at hle
  have hA_pos : 0 < A_j := lt_of_lt_of_le (mul_pos hc_pos hSin_pos) hA_lb
  have hT_sq_int : Integrable (fun s ↦ (T s) ^ 2) μ := by
    simpa only [sq] using (memLp_two_mul_of_memLp_four hT4 hT4).integrable (by norm_num)
  have hB_ub : B_j ≤ M ^ 2 * ε := by
    have hae_le : (fun s ↦ (h j s) ^ 2 * (T s) ^ 2) ≤ᵐ[μ] fun s ↦ M ^ 2 * (T s) ^ 2 := by
      filter_upwards [hM j] with s hs
      have hsq : (h j s) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nonneg])
      exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    have h1 : B_j ≤ ∫ s, M ^ 2 * (T s) ^ 2 ∂μ :=
      integral_mono_ae hint_B (hT_sq_int.const_mul (M ^ 2)) hae_le
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hε_le (sq_nonneg M))
  have h4B_lt_A : 4 * B_j < A_j := by
    have hmul := mul_lt_mul_of_pos_left hε_lt h4M2_pos
    have heq : 4 * M ^ 2 * (minBasisCrossQuadForm μ h d / (4 * M ^ 2) * S_in) =
        minBasisCrossQuadForm μ h d * S_in := by
      field_simp [h4M2_pos.ne']
    linarith
  have hcs : C_j ^ 2 ≤ A_j * B_j := by
    let t : ℝ := -C_j / A_j
    have hquad_nn : 0 ≤ ∫ s, (h j s) ^ 2 * (t * R s + T s) ^ 2 ∂μ :=
      integral_nonneg fun s ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hquad_eq :
        ∫ s, (h j s) ^ 2 * (t * R s + T s) ^ 2 ∂μ =
          t ^ 2 * A_j + 2 * t * C_j + B_j := by
      have hpt : (fun s ↦ (h j s) ^ 2 * (t * R s + T s) ^ 2) =
          fun s ↦ (t ^ 2 * ((h j s) ^ 2 * (R s) ^ 2) +
            (2 * t) * ((h j s) ^ 2 * (R s * T s))) +
              (h j s) ^ 2 * (T s) ^ 2 := by
        ext s; ring
      have hint1 : Integrable (fun s ↦ t ^ 2 * ((h j s) ^ 2 * (R s) ^ 2) +
          (2 * t) * ((h j s) ^ 2 * (R s * T s))) μ :=
        (hint_A.const_mul (t ^ 2)).add (hint_C.const_mul (2 * t))
      rw [hpt, integral_add hint1 hint_B,
        integral_add (hint_A.const_mul (t ^ 2)) (hint_C.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [hquad_eq] at hquad_nn
    have hcalc : t ^ 2 * A_j + 2 * t * C_j + B_j = B_j - C_j ^ 2 / A_j := by
      dsimp [t]; field_simp [hA_pos.ne']; ring
    rw [hcalc, sub_nonneg, div_le_iff₀ hA_pos, mul_comm] at hquad_nn
    exact hquad_nn
  have hdiff_pos : 0 < A_j + 2 * C_j := by
    by_contra hle
    push Not at hle
    have hsq : A_j ^ 2 ≤ (-2 * C_j) ^ 2 := pow_le_pow_left₀ hA_pos.le (by linarith) 2
    nlinarith [hsq, hcs, h4B_lt_A]
  have hdecomp :
      (∫ s, (h j s * U s) ^ 2 ∂μ) - (∫ s, (h j s * T s) ^ 2 ∂μ) = A_j + 2 * C_j := by
    have hpt : (fun s ↦ (h j s * U s) ^ 2) =
        fun s ↦ ((h j s) ^ 2 * (R s) ^ 2 + 2 * ((h j s) ^ 2 * (R s * T s))) +
          (h j s) ^ 2 * (T s) ^ 2 := by
      ext s
      have hU_eq : U s = R s + T s := (basisTrunc_add_basisTail μ h U d s).symm
      rw [hU_eq]
      ring
    have hB_eq : ∫ s, (h j s * T s) ^ 2 ∂μ = B_j := by
      refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      ring
    have hint1 : Integrable (fun s ↦ (h j s) ^ 2 * (R s) ^ 2 +
        2 * ((h j s) ^ 2 * (R s * T s))) μ :=
      hint_A.add (hint_C.const_mul 2)
    rw [hpt, integral_add hint1 hint_B, integral_add hint_A (hint_C.const_mul 2),
      integral_const_mul, hB_eq]
    ring
  linarith

/-- Corollary of Lemma 6 (Section S3, `lem:truncated-variance`) stated in terms of
`tailResidualVar` and `basisProductVar`: for any `j : Fin d` with `α_u^(j) = 0`,
`tailResidualVar μ h U d j < basisProductVar μ h U j` (`σ²_{U,j,>d} < σ²_{U,j}`). -/
theorem tailResidualVar_lt_basisProductVar_of_truncation {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {U : α → ℝ} (hU : MemLp U 4 μ)
    {d : ℕ} {M ε : ℝ} (hM : ∀ k : Fin d, ∀ᵐ s ∂μ, |h k s| ≤ M)
    (hpos : ∀ k : Fin d, μ {s | h k s = 0} = 0)
    (hε_le : ∫ s, (basisTail μ h U d s) ^ 2 ∂μ ≤ ε)
    (hε_lt :
      ε < (minBasisCrossQuadForm μ h d / (4 * M ^ 2)) *
        (∑ k : Fin d, (basisCoeff μ h U k) ^ 2))
    {j : Fin d} (hαu_j : basisCoeff μ h U j = 0) :
    tailResidualVar μ h U d j < basisProductVar μ h U j := by
  rw [tailResidualVar_def, basisProductVar_def, hαu_j, sq, zero_mul, sub_zero]
  exact integral_sq_mul_basisTail_lt_of_truncation hb hU hM hpos hε_le hε_lt hαu_j

end TruncatedVariance

/-! ### 3. Drop-One vs. Projection Asymptotic Variance Comparison (Theorem 4) -/

section VarianceComparison

variable {α : Type*} [MeasurableSpace α]

/-- Non-pathological positivity `0 < ∫ (h_j U)² dμ` whenever `h_j` has zero-set of measure zero
and `U` is not almost-everywhere zero. -/
theorem integral_sq_mul_pos_of_not_ae_zero {μ : Measure α} {h : ℕ → α → ℝ} {U : α → ℝ} {j : ℕ}
    (hh : MemLp (h j) 4 μ) (hU : MemLp U 4 μ) (hpos : μ {s | h j s = 0} = 0)
    (hU_ne : ¬ U =ᵐ[μ] 0) :
    0 < ∫ s, (h j s * U s) ^ 2 ∂μ := by
  have hint : Integrable (fun s ↦ (h j s * U s) ^ 2) μ :=
    (memLp_two_mul_of_memLp_four hh hU).integrable_sq
  have hnn : 0 ≤ ∫ s, (h j s * U s) ^ 2 ∂μ :=
    integral_nonneg fun s ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro heq0
  have hae0 : (fun s ↦ (h j s * U s) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg _) hint).mp heq0.symm
  have hae_ne : ∀ᵐ s ∂μ, h j s ≠ 0 := (ae_ne_zero_of_measure_zero (h j)).mp hpos
  have hae_U : U =ᵐ[μ] 0 := by
    filter_upwards [hae0, hae_ne] with s hs_sq hs_hj
    have hmul0 : h j s * U s = 0 := sq_eq_zero_iff.mp hs_sq
    exact (mul_eq_zero.mp hmul0).resolve_left hs_hj
  exact hU_ne hae_U

private lemma projAsympVar_eq_of_unconfounded {μ : Measure α} {h : ℕ → α → ℝ} {X U : α → ℝ}
    (σ_ε : ℝ) {d : ℕ} {j : Fin d} (hj : j ∈ unconfoundedIndices μ h X U d) :
    projAsympVar μ h X U σ_ε j =
      ((∫ s, (h j s * U s) ^ 2 ∂μ) + σ_ε ^ 2) / (basisCoeff μ h X j) ^ 2 := by
  have hαu : basisCoeff μ h U j = 0 := (mem_unconfoundedIndices_iff.mp hj).2
  rw [projAsympVar_def, basisProductVar_def, hαu]
  simp

private lemma one_sub_finiteSupportIndicator_le_one (μ : Measure α) (h : ℕ → α → ℝ)
    (U : α → ℝ) (d : ℕ) :
    1 - finiteSupportIndicator μ h U d ≤ 1 := by
  classical
  by_cases h0 : basisTail μ h U d =ᵐ[μ] 0
  · rw [finiteSupportIndicator_eq_one_iff.mpr h0, sub_self]
    norm_num
  · rw [finiteSupportIndicator_eq_zero_iff.mpr h0, sub_zero]

/-- General asymptotic variance dominance `dropOneAsympVar < projAsympVar` for any valid
unconfounded index `j ∈ unconfoundedIndices μ h X U d` satisfying `σ²_{U,j,>d} < ∫ (h_j U)² dμ`.
Covers both finite-support (`λ_d = 1`) and infinite-expansion (`λ_d = 0`) cases uniformly. -/
theorem dropOneAsympVar_lt_projAsympVar_of_tailResidualVar_lt {μ : Measure α} {h : ℕ → α → ℝ}
    {X U : α → ℝ} (σ_ε : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices μ h X U d)
    (htail : tailResidualVar μ h U d j < ∫ s, (h j s * U s) ^ 2 ∂μ) :
    dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j := by
  have hαx_ne : basisCoeff μ h X j ≠ 0 := (mem_unconfoundedIndices_iff.mp hj).1
  have hαx_sq_pos : 0 < (basisCoeff μ h X j) ^ 2 := sq_pos_iff.mpr hαx_ne
  rw [dropOneAsympVar_def, projAsympVar_eq_of_unconfounded σ_ε hj]
  have htail_nn : 0 ≤ tailResidualVar μ h U d j := by
    rw [tailResidualVar_def]
    exact integral_nonneg fun s ↦ sq_nonneg _
  have hmul_le :
      (1 - finiteSupportIndicator μ h U d) * tailResidualVar μ h U d j ≤
        tailResidualVar μ h U d j := by
    calc (1 - finiteSupportIndicator μ h U d) * tailResidualVar μ h U d j
        ≤ 1 * tailResidualVar μ h U d j :=
          mul_le_mul_of_nonneg_right (one_sub_finiteSupportIndicator_le_one μ h U d) htail_nn
      _ = tailResidualVar μ h U d j := one_mul _
  have hnum_lt :
      (1 - finiteSupportIndicator μ h U d) * tailResidualVar μ h U d j + σ_ε ^ 2 <
        (∫ s, (h j s * U s) ^ 2 ∂μ) + σ_ε ^ 2 := by
    linarith
  exact div_lt_div_of_pos_right hnum_lt hαx_sq_pos

/-- **Theorem 4 (`thm:asm-var-comparison`, `λ_d = 1` case)**: when `U` has finite support on the
first `d` basis functions (`finiteSupportIndicator μ h U d = 1`) and `0 < ∫ (h_j U)² dμ`, the
drop-one asymptotic variance is strictly smaller than the projection asymptotic variance for
`j ∈ O_{X,d}`. -/
theorem dropOneAsympVar_lt_projAsympVar_of_finiteSupport {μ : Measure α} {h : ℕ → α → ℝ}
    {X U : α → ℝ} (σ_ε : ℝ) {d : ℕ} {j : Fin d}
    (hj : j ∈ unconfoundedIndices μ h X U d)
    (hfin : finiteSupportIndicator μ h U d = 1)
    (hU_var_pos : 0 < ∫ s, (h j s * U s) ^ 2 ∂μ) :
    dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j := by
  have hαx_ne : basisCoeff μ h X j ≠ 0 := (mem_unconfoundedIndices_iff.mp hj).1
  have hαx_sq_pos : 0 < (basisCoeff μ h X j) ^ 2 := sq_pos_iff.mpr hαx_ne
  rw [dropOneAsympVar_def, projAsympVar_eq_of_unconfounded σ_ε hj, hfin, sub_self, zero_mul,
    zero_add]
  exact div_lt_div_of_pos_right (lt_add_of_pos_left (σ_ε ^ 2) hU_var_pos) hαx_sq_pos

/-- **Theorem 4 (`thm:asm-var-comparison`, `λ_d = 1` case from `U ≠ᵐ 0`)**: when `U` has finite
support on the first `d` basis functions (`λ_d = 1`), `h_j` has measure-zero zero set, and
`¬ (U =ᵐ[μ] 0)`, the drop-one asymptotic variance is strictly smaller than the projection asymptotic
variance for `j ∈ O_{X,d}`. -/
theorem dropOneAsympVar_lt_projAsympVar_of_finiteSupport_of_not_ae_zero {μ : Measure α}
    {h : ℕ → α → ℝ} {X U : α → ℝ} {d : ℕ} {j : Fin d}
    (hh : MemLp (h j) 4 μ) (hU : MemLp U 4 μ) (hpos : μ {s | h j s = 0} = 0)
    (hU_ne : ¬ U =ᵐ[μ] 0) (σ_ε : ℝ)
    (hj : j ∈ unconfoundedIndices μ h X U d)
    (hfin : finiteSupportIndicator μ h U d = 1) :
    dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j :=
  dropOneAsympVar_lt_projAsympVar_of_finiteSupport σ_ε hj hfin
    (integral_sq_mul_pos_of_not_ae_zero hh hU hpos hU_ne)

/-- **Theorem 4 (`thm:asm-var-comparison`, unifying `λ_d = 1` and `λ_d = 0`)**: under the
hypotheses of Lemma 6 (Section S3, `lem:truncated-variance`), for every unconfounded direction
`j ∈ unconfoundedIndices μ h X U d`, the drop-one candidate estimator has strictly smaller
asymptotic variance than the projection candidate estimator:
`dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j`. -/
theorem dropOneAsympVar_lt_projAsympVar {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {X U : α → ℝ} (hU : MemLp U 4 μ)
    {d : ℕ} {M ε : ℝ} (hM : ∀ k : Fin d, ∀ᵐ s ∂μ, |h k s| ≤ M)
    (hpos : ∀ k : Fin d, μ {s | h k s = 0} = 0)
    (hε_le : ∫ s, (basisTail μ h U d s) ^ 2 ∂μ ≤ ε)
    (hε_lt :
      ε < (minBasisCrossQuadForm μ h d / (4 * M ^ 2)) *
        (∑ k : Fin d, (basisCoeff μ h U k) ^ 2))
    {j : Fin d} (hj : j ∈ unconfoundedIndices μ h X U d) (σ_ε : ℝ) :
    dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j := by
  have hαu_j : basisCoeff μ h U j = 0 := (mem_unconfoundedIndices_iff.mp hj).2
  have htail : tailResidualVar μ h U d j < ∫ s, (h j s * U s) ^ 2 ∂μ := by
    rw [tailResidualVar_def]
    exact integral_sq_mul_basisTail_lt_of_truncation hb hU hM hpos hε_le hε_lt hαu_j
  exact dropOneAsympVar_lt_projAsympVar_of_tailResidualVar_lt σ_ε hj htail

private lemma ae_mem_of_samplingMeasure {dim : ℕ} {D : Set (EuclideanSpace ℝ (Fin dim))}
    (hD : MeasurableSet D) (f_S : EuclideanSpace ℝ (Fin dim) → ℝ) :
    ∀ᵐ s ∂samplingMeasure D f_S, s ∈ D := by
  rw [samplingMeasure_def]
  exact (withDensity_absolutelyContinuous (volume.restrict D) _).ae_le (ae_restrict_mem hD)

/-- Specialization of **Lemma 6 (Section S3, `lem:truncated-variance`)** to the spatial sampling
measure `samplingMeasure D f_S` with pointwise supremum bound `∀ s ∈ D, |h k s| ≤ M`. -/
theorem integral_sq_mul_basisTail_lt_of_truncation_samplingMeasure {dim : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin dim))} (hD : IsCompact D)
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {U : EuclideanSpace ℝ (Fin dim) → ℝ} (hU : MemLp U 4 (samplingMeasure D f_S))
    {d : ℕ} {M ε : ℝ} (hM : ∀ k : Fin d, ∀ s ∈ D, |h k s| ≤ M)
    (hpos : ∀ k : Fin d, samplingMeasure D f_S {s | h k s = 0} = 0)
    (hε_le : ∫ s, (basisTail (samplingMeasure D f_S) h U d s) ^ 2 ∂samplingMeasure D f_S ≤ ε)
    (hε_lt :
      ε < (minBasisCrossQuadForm (samplingMeasure D f_S) h d / (4 * M ^ 2)) *
        (∑ k : Fin d, (basisCoeff (samplingMeasure D f_S) h U k) ^ 2))
    {j : Fin d} (hαu_j : basisCoeff (samplingMeasure D f_S) h U j = 0) :
    ∫ s, (h j s * basisTail (samplingMeasure D f_S) h U d s) ^ 2 ∂samplingMeasure D f_S <
      ∫ s, (h j s * U s) ^ 2 ∂samplingMeasure D f_S := by
  have hM_ae : ∀ k : Fin d, ∀ᵐ s ∂samplingMeasure D f_S, |h k s| ≤ M := fun k ↦
    (ae_mem_of_samplingMeasure hD.measurableSet f_S).mono fun s hs ↦ hM k s hs
  exact integral_sq_mul_basisTail_lt_of_truncation hb hU hM_ae hpos hε_le hε_lt hαu_j

/-- Specialization of **Theorem 4 (`thm:asm-var-comparison`)** to the spatial sampling
measure `samplingMeasure D f_S` with pointwise supremum bound `∀ s ∈ D, |h k s| ≤ M`. -/
theorem dropOneAsympVar_lt_projAsympVar_samplingMeasure {dim : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin dim))} (hD : IsCompact D)
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ} (hU : MemLp U 4 (samplingMeasure D f_S))
    {d : ℕ} {M ε : ℝ} (hM : ∀ k : Fin d, ∀ s ∈ D, |h k s| ≤ M)
    (hpos : ∀ k : Fin d, samplingMeasure D f_S {s | h k s = 0} = 0)
    (hε_le : ∫ s, (basisTail (samplingMeasure D f_S) h U d s) ^ 2 ∂samplingMeasure D f_S ≤ ε)
    (hε_lt :
      ε < (minBasisCrossQuadForm (samplingMeasure D f_S) h d / (4 * M ^ 2)) *
        (∑ k : Fin d, (basisCoeff (samplingMeasure D f_S) h U k) ^ 2))
    {j : Fin d} (hj : j ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d) (σ_ε : ℝ) :
    dropOneAsympVar (samplingMeasure D f_S) h X U σ_ε d j <
      projAsympVar (samplingMeasure D f_S) h X U σ_ε j := by
  have hM_ae : ∀ k : Fin d, ∀ᵐ s ∂samplingMeasure D f_S, |h k s| ≤ M := fun k ↦
    (ae_mem_of_samplingMeasure hD.measurableSet f_S).mono fun s hs ↦ hM k s hs
  exact dropOneAsympVar_lt_projAsympVar hb hU hM_ae hpos hε_le hε_lt hj σ_ε

private lemma integral_sq_mul_pos_of_memLp_two_of_bound {μ : Measure α} {h : ℕ → α → ℝ}
    {U : α → ℝ} {j : ℕ} {M : ℝ} (hh_meas : Measurable (h j)) (hU : MemLp U 2 μ)
    (hM : ∀ᵐ s ∂μ, |h j s| ≤ M) (hpos : μ {s | h j s = 0} = 0)
    (hU_ne : ¬ U =ᵐ[μ] 0) :
    0 < ∫ s, (h j s * U s) ^ 2 ∂μ := by
  have haesm : AEStronglyMeasurable (fun s ↦ (h j s * U s) ^ 2) μ :=
    (hh_meas.aestronglyMeasurable.mul hU.aestronglyMeasurable).pow 2
  have hae_le : (fun s ↦ (h j s * U s) ^ 2) ≤ᵐ[μ] fun s ↦ M ^ 2 * (U s) ^ 2 := by
    filter_upwards [hM] with s hs
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (h j s)) hs
    have hsq : (h j s) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nonneg])
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hint : Integrable (fun s ↦ (h j s * U s) ^ 2) μ := by
    refine (hU.integrable_sq.const_mul (M ^ 2)).mono' haesm ?_
    filter_upwards [hae_le] with s hs
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hs
  have hnn : 0 ≤ ∫ s, (h j s * U s) ^ 2 ∂μ := integral_nonneg fun s ↦ sq_nonneg _
  refine lt_of_le_of_ne hnn ?_
  intro heq0
  have hae0 : (fun s ↦ (h j s * U s) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg _) hint).mp heq0.symm
  have hae_ne : ∀ᵐ s ∂μ, h j s ≠ 0 := (ae_ne_zero_of_measure_zero (h j)).mp hpos
  have hae_U : U =ᵐ[μ] 0 := by
    filter_upwards [hae0, hae_ne] with s hs_sq hs_hj
    exact (mul_eq_zero.mp (sq_eq_zero_iff.mp hs_sq)).resolve_left hs_hj
  exact hU_ne hae_U

private lemma integral_sq_mul_basisTail_le_mul_sq {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {U : α → ℝ} (hU : MemLp U 2 μ) (d j : ℕ)
    {M : ℝ} (hM : ∀ᵐ s ∂μ, |h j s| ≤ M) :
    ∫ s, (h j s * basisTail μ h U d s) ^ 2 ∂μ ≤
      M ^ 2 * ∫ s, (basisTail μ h U d s) ^ 2 ∂μ := by
  let T : α → ℝ := basisTail μ h U d
  have hT2 : MemLp T 2 μ := hb.memLp_two_basisTail hU d
  have hT_sq_int : Integrable (fun s ↦ (T s) ^ 2) μ := hT2.integrable_sq
  have haesm : AEStronglyMeasurable (fun s ↦ (h j s * T s) ^ 2) μ :=
    ((hb.measurable j).aestronglyMeasurable.mul hT2.aestronglyMeasurable).pow 2
  have hae_le : (fun s ↦ (h j s * T s) ^ 2) ≤ᵐ[μ] fun s ↦ M ^ 2 * (T s) ^ 2 := by
    filter_upwards [hM] with s hs
    have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (h j s)) hs
    have hsq : (h j s) ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM_nonneg])
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  have hint_prod : Integrable (fun s ↦ (h j s * T s) ^ 2) μ := by
    refine (hT_sq_int.const_mul (M ^ 2)).mono' haesm ?_
    filter_upwards [hae_le] with s hs
    simpa [Real.norm_of_nonneg (sq_nonneg _)] using hs
  have h1 : ∫ s, (h j s * T s) ^ 2 ∂μ ≤ ∫ s, M ^ 2 * (T s) ^ 2 ∂μ :=
    integral_mono_ae hint_prod (hT_sq_int.const_mul (M ^ 2)) hae_le
  rwa [integral_const_mul] at h1

/-- **Theorem 4 (`thm:asm-var-comparison`, eventual-in-`d` fixed-`j` statement)**: for any fixed
exposure-only basis index `j ∈ exposureOnlySupportSet μ h X U` such that `h j` is `μ`-a.e.
bounded and has measure-zero zero set, and any nontrivial confounder `¬ U =ᵐ[μ] 0` in `L²(μ)`,
there exists `d₀ > j` such that for every `d ≥ d₀`, `⟨j, _⟩ ∈ unconfoundedIndices μ h X U d` and
`dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j`. -/
theorem dropOneAsympVar_lt_projAsympVar_eventually {μ : Measure α} [IsProbabilityMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) {X U : α → ℝ} (hU : MemLp U 2 μ)
    (hU_ne : ¬ U =ᵐ[μ] 0) {j : ℕ} (hj : j ∈ exposureOnlySupportSet μ h X U)
    {M : ℝ} (hM : ∀ᵐ s ∂μ, |h j s| ≤ M) (hpos : μ {s | h j s = 0} = 0) (σ_ε : ℝ) :
    ∃ d₀ : ℕ, j < d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ hj_lt : j < d,
      (⟨j, hj_lt⟩ : Fin d) ∈ unconfoundedIndices μ h X U d ∧
        dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j := by
  let I_j : ℝ := ∫ s, (h j s * U s) ^ 2 ∂μ
  have hI_pos : 0 < I_j :=
    integral_sq_mul_pos_of_memLp_two_of_bound (hb.measurable j) hU hM hpos hU_ne
  have hM1_pos : 0 < M ^ 2 + 1 := by positivity
  have hδ_pos : 0 < I_j / (M ^ 2 + 1) := div_pos hI_pos hM1_pos
  have htU : Tendsto (fun d ↦ ∫ s, (basisTail μ h U d s) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hlim : Tendsto (fun d ↦ (∫ s, (U s) ^ 2 ∂μ) -
        ∑ k ∈ Finset.range d, (basisCoeff μ h U k) ^ 2) atTop
        (𝓝 ((∫ s, (U s) ^ 2 ∂μ) - ∫ s, (U s) ^ 2 ∂μ)) :=
      tendsto_const_nhds.sub (hb.hasSum_sq_basisCoeff hU).tendsto_sum_nat
    rw [sub_self] at hlim
    exact hlim.congr fun d ↦ (hb.integral_sq_basisTail hU d).symm
  obtain ⟨d₁, hd₁⟩ := eventually_atTop.mp (htU.eventually (gt_mem_nhds hδ_pos))
  refine ⟨max d₁ (j + 1), by omega, fun d hd hj_lt ↦ ?_⟩
  have hj_mem : (⟨j, hj_lt⟩ : Fin d) ∈ unconfoundedIndices μ h X U d :=
    mem_unconfoundedIndices_iff.mpr (mem_exposureOnlySupportSet_iff.mp hj)
  refine ⟨hj_mem, ?_⟩
  have htail_lt : tailResidualVar μ h U d j < I_j := by
    have htail_nn : 0 ≤ ∫ s, (basisTail μ h U d s) ^ 2 ∂μ :=
      integral_nonneg fun s ↦ sq_nonneg _
    have hle1 : tailResidualVar μ h U d j ≤ M ^ 2 * ∫ s, (basisTail μ h U d s) ^ 2 ∂μ := by
      rw [tailResidualVar_def]
      exact integral_sq_mul_basisTail_le_mul_sq hb hU d j hM
    have hle2 :
        M ^ 2 * ∫ s, (basisTail μ h U d s) ^ 2 ∂μ ≤
          (M ^ 2 + 1) * ∫ s, (basisTail μ h U d s) ^ 2 ∂μ :=
      mul_le_mul_of_nonneg_right (by linarith) htail_nn
    have hlt3 : (M ^ 2 + 1) * ∫ s, (basisTail μ h U d s) ^ 2 ∂μ < I_j := by
      have hd_ge : d₁ ≤ d := le_trans (le_max_left _ _) hd
      have htail_small : ∫ s, (basisTail μ h U d s) ^ 2 ∂μ < I_j / (M ^ 2 + 1) := hd₁ d hd_ge
      calc (M ^ 2 + 1) * ∫ s, (basisTail μ h U d s) ^ 2 ∂μ
          < (M ^ 2 + 1) * (I_j / (M ^ 2 + 1)) := mul_lt_mul_of_pos_left htail_small hM1_pos
        _ = I_j := mul_div_cancel₀ I_j hM1_pos.ne'
    linarith
  exact dropOneAsympVar_lt_projAsympVar_of_tailResidualVar_lt (j := ⟨j, hj_lt⟩) σ_ε hj_mem htail_lt

/-- **Theorem 4 (`thm:asm-var-comparison`, eventual-in-`d` sampling-measure specialization)**: for
continuous basis functions `h k` on a compact domain `D` with measure-zero zero sets under
`samplingMeasure D f_S`, any `j ∈ exposureOnlySupportSet (samplingMeasure D f_S) h X U`, and any
nontrivial `L²` confounder `¬ U =ᵐ[samplingMeasure D f_S] 0`, `dropOneAsympVar < projAsympVar`
holds for all sufficiently large truncation levels `d ≥ d₀`. -/
theorem dropOneAsympVar_lt_projAsympVar_eventually_samplingMeasure {dim : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin dim))} (hD : IsCompact D)
    {f_S : EuclideanSpace ℝ (Fin dim) → ℝ} [IsProbabilityMeasure (samplingMeasure D f_S)]
    {h : ℕ → EuclideanSpace ℝ (Fin dim) → ℝ} (hb : IsSpatialL4Basis (samplingMeasure D f_S) h)
    {X U : EuclideanSpace ℝ (Fin dim) → ℝ} (hU : MemLp U 2 (samplingMeasure D f_S))
    (hU_ne : ¬ U =ᵐ[samplingMeasure D f_S] 0) (hh_cont : ∀ k, ContinuousOn (h k) D)
    (hpos : ∀ k, samplingMeasure D f_S {s | h k s = 0} = 0)
    {j : ℕ} (hj : j ∈ exposureOnlySupportSet (samplingMeasure D f_S) h X U) (σ_ε : ℝ) :
    ∃ d₀ : ℕ, j < d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ hj_lt : j < d,
      (⟨j, hj_lt⟩ : Fin d) ∈ unconfoundedIndices (samplingMeasure D f_S) h X U d ∧
        dropOneAsympVar (samplingMeasure D f_S) h X U σ_ε d j <
          projAsympVar (samplingMeasure D f_S) h X U σ_ε j := by
  obtain ⟨M, hM⟩ := (hD.image_of_continuousOn (hh_cont j).abs).bddAbove
  have hM_ae : ∀ᵐ s ∂samplingMeasure D f_S, |h j s| ≤ M :=
    (ae_mem_of_samplingMeasure hD.measurableSet f_S).mono fun s hs ↦ hM ⟨s, hs, rfl⟩
  exact dropOneAsympVar_lt_projAsympVar_eventually hb hU hU_ne hj hM_ae (hpos j) σ_ε

/-- **Theorem 4 (`thm:asm-var-comparison`, from `HasDirectionOfNoConfounding`)**: under
Assumption 1 (`asm:identify`), `L²(μ)` nontriviality of `U`, and `μ`-a.e. boundedness and
measure-zero zero sets for every basis function `h k`, there exists a non-empty unconfounded
direction set `O_X ⊆ ℕ` each element `j ∈ O_X` of which satisfies `j ∈ O_{X,d}` and
`dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j` for all sufficiently large `d`. -/
theorem exists_eventually_dropOneAsympVar_lt_projAsympVar_of_hasDirectionOfNoConfounding
    {μ : Measure α} [IsProbabilityMeasure μ] {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h)
    {X U : α → ℝ} (hdnc : HasDirectionOfNoConfounding μ h X U) (hU : MemLp U 2 μ)
    (hU_ne : ¬ U =ᵐ[μ] 0) (hM : ∀ k, ∃ M : ℝ, ∀ᵐ s ∂μ, |h k s| ≤ M)
    (hpos : ∀ k, μ {s | h k s = 0} = 0) (σ_ε : ℝ) :
    ∃ O_X : Set ℕ, O_X.Nonempty ∧
      (∀ j ∈ O_X, basisCoeff μ h U j = 0 ∧ basisCoeff μ h X j ≠ 0) ∧
      ∀ j ∈ O_X, ∃ d₀ : ℕ, j < d₀ ∧ ∀ d : ℕ, d₀ ≤ d → ∀ hj_lt : j < d,
        (⟨j, hj_lt⟩ : Fin d) ∈ unconfoundedIndices μ h X U d ∧
          dropOneAsympVar μ h X U σ_ε d j < projAsympVar μ h X U σ_ε j := by
  obtain ⟨O_X, hO_ne, hO_spec⟩ := (hasDirectionOfNoConfounding_def μ h X U).mp hdnc
  refine ⟨O_X, hO_ne, hO_spec, fun j hj ↦ ?_⟩
  obtain ⟨hjU, hjX⟩ := hO_spec j hj
  have hj_mem : j ∈ exposureOnlySupportSet μ h X U :=
    mem_exposureOnlySupportSet_iff.mpr ⟨hjX, hjU⟩
  obtain ⟨M, hMj⟩ := hM j
  exact dropOneAsympVar_lt_projAsympVar_eventually hb hU hU_ne hj_mem hMj (hpos j) σ_ε

/-- **Degenerate `U =ᵐ[μ] 0` boundary of Theorem 4 (`thm:asm-var-comparison`)**: when the
unmeasured confounder vanishes almost everywhere, both `dropOneAsympVar` and `projAsympVar` equal
`σ_ε² / (α_X^(j))²`, demonstrating that strict variance reduction requires `¬ U =ᵐ[μ] 0`. -/
theorem dropOneAsympVar_eq_projAsympVar_of_ae_zero {μ : Measure α} [IsFiniteMeasure μ]
    {h : ℕ → α → ℝ} (hb : IsSpatialL4Basis μ h) (X : α → ℝ) {U : α → ℝ} (hU0 : U =ᵐ[μ] 0)
    (σ_ε : ℝ) (d j : ℕ) :
    dropOneAsympVar μ h X U σ_ε d j = projAsympVar μ h X U σ_ε j := by
  have hU2 : MemLp U 2 μ := (MemLp.zero (p := 2) (μ := μ)).ae_eq hU0.symm
  have hcoeff0 : ∀ k, basisCoeff μ h U k = 0 := fun k ↦ by
    rw [basisCoeff_def]
    have hae : (fun s ↦ U s * h k s) =ᵐ[μ] 0 := hU0.mono fun s hs ↦ by simp [hs]
    rw [integral_congr_ae hae]
    simp
  have hU_sq0 : ∫ s, (U s) ^ 2 ∂μ = 0 := by
    have hae : (fun s ↦ (U s) ^ 2) =ᵐ[μ] 0 := hU0.mono fun s hs ↦ by simp [hs]
    rw [integral_congr_ae hae]
    simp
  have hsum0 : ∑ k ∈ Finset.range d, (basisCoeff μ h U k) ^ 2 = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hcoeff0 k, sq, mul_zero]
  have htail_sq0 : ∫ s, (basisTail μ h U d s) ^ 2 ∂μ = 0 := by
    rw [hb.integral_sq_basisTail hU2 d, hU_sq0, hsum0, sub_self]
  have htail_sq_ae0 : (fun s ↦ (basisTail μ h U d s) ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun s ↦ sq_nonneg _)
      (hb.memLp_two_basisTail hU2 d).integrable_sq).mp htail_sq0
  have htail0 : basisTail μ h U d =ᵐ[μ] 0 :=
    htail_sq_ae0.mono fun s hs ↦ sq_eq_zero_iff.mp hs
  have hfin1 : finiteSupportIndicator μ h U d = 1 := finiteSupportIndicator_eq_one_iff.mpr htail0
  have hprod_sq0 : ∫ s, (h j s * U s) ^ 2 ∂μ = 0 := by
    have hae : (fun s ↦ (h j s * U s) ^ 2) =ᵐ[μ] 0 := hU0.mono fun s hs ↦ by simp [hs]
    rw [integral_congr_ae hae]
    simp
  rw [dropOneAsympVar_def, hfin1, sub_self, zero_mul, zero_add, projAsympVar_def,
    basisProductVar_def, hcoeff0 j, hprod_sq0]
  simp

end VarianceComparison

end Papers.arxiv_2510_22464
