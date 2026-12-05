module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anand Chavan, "Rigidity of Kobayashi
   isometries of a class of 2-dimensional Lempert manifolds", arXiv:2509.05480,
   https://arxiv.org/abs/2509.05480, DOI: https://doi.org/10.1007/s00013-026-02259-6. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05480.BoundaryFaces
public import Papers.arxiv_2509_05480.LinearRigidity

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Complex Slab Intersections, Boundary Faces, and Gauge-Isometry Rigidity

This module formalizes the boundary-face and Minkowski-gauge rigidity theory for finite
intersections of complex slabs `{X : E | ‖T i X‖ < 1}` and `{X : E | ‖T i X‖ ≤ 1}` in
two-dimensional complex normed spaces from Anand Chavan, *Rigidity of Kobayashi isometries of a
class of 2-dimensional Lempert manifolds* (`arXiv:2509.05480`), proved in Lean with standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2509_05480.closure_iInter_norm_lt_one`,
  `Papers.arxiv_2509_05480.isBounded_iInter_norm_le_one_iff_iInf_ker_eq_bot`,
  `Papers.arxiv_2509_05480.minimal_iInter_norm_le_one_iff`,
  `Papers.arxiv_2509_05480.ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one`:
  closure, boundedness, and minimality criteria for finite intersections of complex slabs.
- `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_iInter_norm_le_one`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_iInter_norm_le_one_iff`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_prod_iInter_norm_le_one`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_finTwo_iInter_norm_le_one`,
  `Papers.arxiv_2509_05480.isBounded_iInter_norm_le_one_of_minimal`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_mk'_bot_of_two_le_ncard`,
  `Papers.arxiv_2509_05480.setOf_isLinearBoundaryFace_ne_bot_eq`: boundary face
  characterization at smooth and multi-active boundary points and complete enumeration of nonzero
  linear boundary faces as `ker (T i)`.
- `Papers.arxiv_2509_05480.gauge_iInter_norm_lt_one_eq_sup'`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_isBounded_of_gauge_iInter_lt_one_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_gauge_iInter_lt_one_eq`: Minkowski gauge formula
  and `ℂ`-linear or conjugate-linear rigidity of `ℝ`-linear gauge isometries between minimal
  intersections of at least three open complex slabs.
- `Papers.arxiv_2509_05480.exists_three_slab_minimal_indicatrix_prod`: non-vacuity witness on
  `ℂ × ℂ` with `k = 3` minimal and three nonzero linear boundary faces.

## Source correspondence

- `\label{6}` (and supporting slab-indicatrix results):
  `Papers.arxiv_2509_05480.closure_iInter_norm_lt_one`,
  `Papers.arxiv_2509_05480.minimal_iInter_norm_le_one_iff`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_iInter_norm_le_one`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_iInter_norm_le_one_iff`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_prod_iInter_norm_le_one`,
  `Papers.arxiv_2509_05480.isProperBoundaryAffineFace_finTwo_iInter_norm_le_one`,
  `Papers.arxiv_2509_05480.setOf_isLinearBoundaryFace_ne_bot_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_isBounded_of_gauge_iInter_lt_one_eq`,
  `Papers.arxiv_2509_05480.map_smul_or_conj_of_gauge_iInter_lt_one_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_05480

open scoped Topology
open Complex

/-! ### Intersections of complex slabs and linear boundary faces -/

section ComplexSlabs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

private lemma iInter_norm_lt_one_subset_le_one {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    (⋂ i : Fin k, {X : E | ‖T i X‖ < 1}) ⊆ ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1} :=
  Set.iInter_mono fun i _ (hx : ‖T i _‖ < 1) ↦ show ‖T i _‖ ≤ 1 from hx.le

private lemma not_mem_interior_iInter_norm_le_one_of_norm_eq_one
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) {x : E} {i : Fin k} (hxi : ‖T i x‖ = 1) :
    x ∉ interior (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}) := by
  intro hx
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hxi
  let δ : ℝ := (ε / 2) / ‖x‖
  have hδ : 0 < δ := div_pos (half_pos hε) hx_pos
  have hy_mem : ((1 + δ : ℝ) • x) ∈ Metric.ball x ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_smul, one_smul, add_sub_cancel_left,
      norm_smul, Real.norm_of_nonneg hδ.le, div_mul_cancel₀ _ hx_pos.ne']; linarith
  have hyI : ‖T i ((1 + δ : ℝ) • x)‖ ≤ 1 := Set.mem_iInter.mp (hball hy_mem) i
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (by linarith), hxi, mul_one] at hyI; linarith

private lemma finrank_range_eq_one_of_norm_eq_one {f : E →ₗ[ℂ] ℂ} {q : E} (hq : ‖f q‖ = 1) :
    Module.finrank ℂ (LinearMap.range f) = 1 := by
  have hne : f q ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hq; exact zero_ne_one hq
  have htop : LinearMap.range f = ⊤ := LinearMap.range_eq_top.mpr fun z ↦
    ⟨(z / f q) • q, by rw [map_smul, smul_eq_mul, div_mul_cancel₀ z hne]⟩
  rw [htop, finrank_top, Module.finrank_self]

private lemma normSq_add_normSq_sub (z w : ℂ) :
    Complex.normSq (z + w) + Complex.normSq (z - w) =
      2 * Complex.normSq z + 2 * Complex.normSq w := by
  simp only [Complex.normSq_apply, add_re, add_im, sub_re, sub_im]; ring

section FiniteDimensionalSlabs

variable [FiniteDimensional ℂ E]

private lemma isClosed_iInter_norm_le_one {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    IsClosed (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) :=
  isClosed_iInter fun i ↦
    isClosed_le (continuous_norm.comp (T i).continuous_of_finiteDimensional) continuous_const

private lemma isOpen_iInter_norm_lt_one {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    IsOpen (⋂ i : Fin k, {X : E | ‖T i X‖ < 1}) :=
  isOpen_iInter_of_finite fun i ↦
    isOpen_lt (continuous_norm.comp (T i).continuous_of_finiteDimensional) continuous_const

/-- The closure of a finite intersection of open complex slabs `{X | ‖T i X‖ < 1}` equals the
intersection of the corresponding closed slabs `{X | ‖T i X‖ ≤ 1}`. -/
theorem closure_iInter_norm_lt_one {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    closure (⋂ i : Fin k, {X : E | ‖T i X‖ < 1}) =
      ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1} := by
  refine Set.Subset.antisymm
    (closure_minimal (iInter_norm_lt_one_subset_le_one T) (isClosed_iInter_norm_le_one T))
    fun X hX ↦ ?_
  have htend : Filter.Tendsto (fun r : ℝ ↦ r • X) (𝓝[<] (1 : ℝ)) (𝓝 X) := by
    have h1 : Filter.Tendsto (fun r : ℝ ↦ r • X) (𝓝 (1 : ℝ)) (𝓝 ((1 : ℝ) • X)) :=
      ((continuous_id : Continuous (fun r : ℝ ↦ r)).smul continuous_const).tendsto 1
    rw [one_smul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
  refine Set.mem_iInter.mpr fun i ↦ ?_
  change ‖T i (r • X)‖ < 1
  rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
  have hXi : ‖T i X‖ ≤ 1 := Set.mem_iInter.mp hX i
  nlinarith

private lemma exists_norm_eq_one_of_mem_frontier_iInter_norm_le_one
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) {q : E}
    (hq : q ∈ frontier (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1})) :
    (∀ j : Fin k, ‖T j q‖ ≤ 1) ∧ ∃ i : Fin k, ‖T i q‖ = 1 := by
  have hqI : q ∈ ⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1} := by
    simpa [(isClosed_iInter_norm_le_one T).closure_eq] using hq.1
  have hle : ∀ j : Fin k, ‖T j q‖ ≤ 1 := fun j ↦ Set.mem_iInter.mp hqI j
  refine ⟨hle, ?_⟩
  by_contra hno; push Not at hno
  exact hq.2 (mem_interior.mpr ⟨_, iInter_norm_lt_one_subset_le_one T,
    isOpen_iInter_norm_lt_one T, Set.mem_iInter.mpr fun j ↦ lt_of_le_of_ne (hle j) (hno j)⟩)

private lemma le_mk'_ker_of_isLocalBoundaryAffineSubspace_of_norm_eq_one
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) {q : E} {V : AffineSubspace ℝ E}
    (hV : IsLocalBoundaryAffineSubspace (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}) q V)
    {i : Fin k} (hi : ‖T i q‖ = 1) :
    V ≤ AffineSubspace.mk' q ((LinearMap.ker (T i)).restrictScalars ℝ) := by
  obtain ⟨_, U, hU_open, hqU, hqV, hUV⟩ := (isLocalBoundaryAffineSubspace_def _ _ _).mp hV
  have hclosed := isClosed_iInter_norm_le_one T
  intro x hxV
  change T i (x - q) = 0
  let v : E := x - q
  have hcont : Continuous (fun t : ℝ ↦ t • v + q) := by fun_prop
  have hnhds : (fun t : ℝ ↦ t • v + q) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hU_open.mem_nhds hqU)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hδ_lt : δ < ε := half_lt_self hε
  have hmemI : ∀ t : ℝ, |t| < ε → ‖T i (t • v + q)‖ ≤ 1 := fun t ht ↦ by
    have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by simpa [Real.dist_eq] using ht
    have htF := hUV ⟨hball ht_ball, V.smul_vsub_vadd_mem t hxV hqV hqV⟩
    have htI : t • v + q ∈ ⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1} := by
      simpa [hclosed.closure_eq] using htF.1
    exact Set.mem_iInter.mp htI i
  have hpos_sq : Complex.normSq (T i (δ • v + q)) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hmemI δ (by rw [abs_of_pos hδ]; exact hδ_lt), norm_nonneg (T i (δ • v + q))]
  have hneg_sq : Complex.normSq (T i ((-δ) • v + q)) ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [hmemI (-δ) (by rw [abs_neg, abs_of_pos hδ]; exact hδ_lt),
      norm_nonneg (T i ((-δ) • v + q))]
  have hq_sq : Complex.normSq (T i q) = 1 := by rw [Complex.normSq_eq_norm_sq, hi, one_pow]
  have heq_pos : T i (δ • v + q) = T i q + (δ : ℂ) * T i v := by
    rw [(T i).map_add, ← Complex.coe_smul, (T i).map_smul, smul_eq_mul, add_comm]
  have heq_neg : T i ((-δ) • v + q) = T i q - (δ : ℂ) * T i v := by
    rw [neg_smul, (T i).map_add, (T i).map_neg, ← Complex.coe_smul, (T i).map_smul,
      smul_eq_mul, add_comm, sub_eq_add_neg]
  have hpar := normSq_add_normSq_sub (T i q) ((δ : ℂ) * T i v)
  rw [← heq_pos, ← heq_neg, map_mul, Complex.normSq_ofReal, hq_sq] at hpar
  have hle0 : δ * δ * Complex.normSq (T i v) ≤ 0 := by linarith
  exact Complex.normSq_eq_zero.mp
    (le_antisymm (nonpos_of_mul_nonpos_right hle0 (mul_pos hδ hδ)) (Complex.normSq_nonneg _))

private lemma isLocalBoundaryAffineSubspace_mk'_ker_of_unique_norm_eq_one
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) {q : E}
    (hq : q ∈ frontier (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}))
    {i : Fin k} (hi : ‖T i q‖ = 1) (hj : ∀ j : Fin k, j ≠ i → ‖T j q‖ ≠ 1) :
    IsLocalBoundaryAffineSubspace (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}) q
      (AffineSubspace.mk' q ((LinearMap.ker (T i)).restrictScalars ℝ)) := by
  have hq_le := (exists_norm_eq_one_of_mem_frontier_iInter_norm_le_one T hq).1
  rw [isLocalBoundaryAffineSubspace_def]
  refine ⟨?_, ⋂ (j : Fin k) (_ : j ≠ i), {X : E | ‖T j X‖ < 1},
    isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_norm.comp (T j).continuous_of_finiteDimensional) continuous_const,
    Set.mem_iInter₂.mpr fun j hji ↦ lt_of_le_of_ne (hq_le j) (hj j hji),
    AffineSubspace.self_mem_mk' q _, ?_⟩
  · intro huniv
    have h0 : T i ((0 : E) - q) = 0 := SetLike.mem_coe.mp (huniv ▸ Set.mem_univ (0 : E))
    rw [zero_sub, map_neg, neg_eq_zero] at h0; rw [h0, norm_zero] at hi; exact zero_ne_one hi
  · rintro x ⟨hxU, hxF⟩
    have hxF' : T i (x - q) = 0 := hxF
    rw [map_sub, sub_eq_zero] at hxF'
    have hxi : ‖T i x‖ = 1 := hxF' ▸ hi
    have hxI : x ∈ ⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1} := Set.mem_iInter.mpr fun j ↦ by
      change ‖T j x‖ ≤ 1
      by_cases hji : j = i
      · exact hji ▸ hxi.le
      · exact le_of_lt (Set.mem_iInter₂.mp hxU j hji)
    exact ⟨subset_closure hxI, not_mem_interior_iInter_norm_le_one_of_norm_eq_one T hxi⟩

/-- Characterization of the unique proper boundary affine face of
`I = ⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}` at a boundary point `q ∈ frontier I` where `‖T i q‖ = 1`
for a unique index `i`. -/
theorem isProperBoundaryAffineFace_iInter_norm_le_one_iff
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ))
    {q : E} (hq : q ∈ frontier (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}))
    {i : Fin k} (hi : ‖T i q‖ = 1) (hj : ∀ j : Fin k, j ≠ i → ‖T j q‖ ≠ 1)
    (F : AffineSubspace ℝ E) :
    IsProperBoundaryAffineFace (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}) q F ↔
      F = AffineSubspace.mk' q ((LinearMap.ker (T i)).restrictScalars ℝ) :=
  IsProperBoundaryAffineFace.eq_iff <|
    (isProperBoundaryAffineFace_def _ _ _).mpr
      ⟨isLocalBoundaryAffineSubspace_mk'_ker_of_unique_norm_eq_one T hq hi hj,
        fun _ hV ↦ le_mk'_ker_of_isLocalBoundaryAffineSubspace_of_norm_eq_one T hV hi⟩

/-- In a finite-dimensional complex normed space `E`, `⋂ i : Fin k, {X | ‖T i X‖ ≤ 1}` is bounded
if and only if the joint kernel `⨅ i, ker (T i)` is trivial. -/
theorem isBounded_iInter_norm_le_one_iff_iInf_ker_eq_bot
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    Bornology.IsBounded (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) ↔
      (⨅ i : Fin k, LinearMap.ker (T i)) = ⊥ := by
  constructor
  · intro hbdd; rw [Submodule.eq_bot_iff]; intro x hx; by_contra hx0
    obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hbdd
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    let r : ℝ := (max M 0 + 1) / ‖x‖
    have hr_pos : 0 < r := div_pos (by positivity) hx_pos
    have hrI : r • x ∈ ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1} := Set.mem_iInter.mpr fun i ↦ by
      have hxi : T i x = 0 := LinearMap.mem_ker.mp ((Submodule.mem_iInf _).mp hx i)
      change ‖T i (r • x)‖ ≤ 1
      rw [← Complex.coe_smul, map_smul, hxi, smul_zero, norm_zero]; exact zero_le_one
    have hle := hM (r • x) hrI
    rw [norm_smul, Real.norm_of_nonneg hr_pos.le, div_mul_cancel₀ _ hx_pos.ne'] at hle
    linarith [le_max_left M 0]
  · intro hker
    rcases subsingleton_or_nontrivial E with hsub | hnontriv
    · exact (Set.toFinite _).isBounded
    have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
    let Φ : E →ₗ[ℂ] (Fin k → ℂ) := LinearMap.pi T
    have hΦ_inj : Function.Injective Φ := by
      rw [← LinearMap.ker_eq_bot]; simpa [Φ, LinearMap.ker_pi] using hker
    obtain ⟨x₀, hx₀S, hx₀_min⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
      (continuous_norm.comp Φ.continuous_of_finiteDimensional).continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by simp [h0] at hx₀S
    have hδ_pos : 0 < ‖Φ x₀‖ := norm_pos_iff.mpr fun h0 ↦ hx₀_ne (hΦ_inj (by simpa using h0))
    refine isBounded_iff_forall_norm_le.mpr ⟨(‖Φ x₀‖)⁻¹, fun x hx ↦ ?_⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [inv_nonneg.mpr hδ_pos.le]
    have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hmin : ‖Φ x₀‖ ≤ ‖Φ (‖x‖⁻¹ • x)‖ :=
      hx₀_min (by simp [norm_smul, inv_mul_cancel₀ hx_pos.ne'])
    rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hx_pos.le)] at hmin
    have hΦx_le : ‖Φ x‖ ≤ 1 :=
      (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ Set.mem_iInter.mp hx i
    have h1 : ‖Φ x₀‖ * ‖x‖ ≤ ‖Φ x‖ := calc
      ‖Φ x₀‖ * ‖x‖ ≤ (‖x‖⁻¹ * ‖Φ x‖) * ‖x‖ := mul_le_mul_of_nonneg_right hmin hx_pos.le
      _ = ‖Φ x‖ := by rw [mul_right_comm, inv_mul_cancel₀ hx_pos.ne', one_mul]
    rw [← mul_one (‖Φ x₀‖)⁻¹]; exact (le_inv_mul_iff₀ hδ_pos).mpr (h1.trans hΦx_le)

omit [FiniteDimensional ℂ E] in
private lemma ker_ne_ker_of_witnesses {f g : E →ₗ[ℂ] ℂ} {q₁ q₂ : E}
    (hf1 : ‖f q₁‖ = 1) (hg_lt : ‖g q₁‖ < 1) (hg2 : ‖g q₂‖ = 1) (hf_lt : ‖f q₂‖ < 1) :
    LinearMap.ker f ≠ LinearMap.ker g := by
  intro hker
  have hf_ne : f q₁ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf1; exact zero_ne_one hf1
  have hmem : q₂ - (f q₂ / f q₁) • q₁ ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hf_ne, sub_self]
  rw [hker, LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, sub_eq_zero] at hmem
  have hnorm := congrArg norm hmem
  rw [hg2, norm_mul, norm_div, hf1, div_one] at hnorm
  nlinarith [norm_nonneg (f q₂), norm_nonneg (g q₁)]

/-- Exact characterization of minimality of `k` defining `I = ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}`:
`k` is minimal among all representations by `ℂ`-linear functionals if and only if for every index
`i : Fin k` there exists `q : E` with `‖T i q‖ = 1` and `‖T j q‖ < 1` for all `j ≠ i`. -/
theorem minimal_iInter_norm_le_one_iff {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    (∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) → k ≤ m) ↔
      ∀ i : Fin k, ∃ q : E, ‖T i q‖ = 1 ∧ ∀ j : Fin k, j ≠ i → ‖T j q‖ < 1 := by
  let I : Set E := ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}
  constructor
  · intro hmin i
    have hk_pos : 0 < k := Fin.pos i
    have hcard : Fintype.card {j : Fin k // j ≠ i} = k - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
    let e : Fin (k - 1) ≃ {j : Fin k // j ≠ i} :=
      Fintype.equivOfCardEq (by rw [Fintype.card_fin, hcard])
    let S : Fin (k - 1) → (E →ₗ[ℂ] ℂ) := fun l ↦ T (e l).1
    have hnot_sub : ¬ ((⋂ l : Fin (k - 1), {X : E | ‖S l X‖ ≤ 1}) ⊆ I) := fun h ↦ by
      have heq := Set.Subset.antisymm h fun x hx ↦
        Set.mem_iInter.mpr fun l ↦ Set.mem_iInter.mp hx (e l).1
      have hle := hmin (k - 1) S heq; omega
    obtain ⟨X₀, hX₀S, hX₀I⟩ := Set.not_subset.mp hnot_sub
    have hX₀_other : ∀ j : Fin k, j ≠ i → ‖T j X₀‖ ≤ 1 := fun j hji ↦ by
      let l := e.symm ⟨j, hji⟩
      have hl : (e l).1 = j := congrArg Subtype.val (e.apply_symm_apply ⟨j, hji⟩)
      simpa [S, hl] using Set.mem_iInter.mp hX₀S l
    have hX₀_i : 1 < ‖T i X₀‖ := by
      by_contra hle; push Not at hle
      exact hX₀I (Set.mem_iInter.mpr fun j ↦
        if hji : j = i then hji ▸ hle else hX₀_other j hji)
    have hpos : 0 < ‖T i X₀‖ := zero_lt_one.trans hX₀_i
    let r : ℝ := (‖T i X₀‖)⁻¹
    have hr_pos : 0 < r := inv_pos.mpr hpos
    refine ⟨r • X₀, ?_, fun j hji ↦ ?_⟩
    · rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, inv_mul_cancel₀ hpos.ne']
    · rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le]
      exact (mul_le_of_le_one_right hr_pos.le (hX₀_other j hji)).trans_lt
        (inv_lt_one_of_one_lt₀ hX₀_i)
  · intro hq m S hSI
    have hker_inj : Function.Injective (fun i : Fin k ↦ LinearMap.ker (T i)) :=
      fun i₁ i₂ hker ↦ by
        by_contra hne
        obtain ⟨q₁, hq₁1, hq₁_lt⟩ := hq i₁
        obtain ⟨q₂, hq₂1, hq₂_lt⟩ := hq i₂
        exact ker_ne_ker_of_witnesses hq₁1 (hq₁_lt i₂ (Ne.symm hne)) hq₂1 (hq₂_lt i₁ hne) hker
    have hex_l : ∀ i : Fin k, ∃ l : Fin m, LinearMap.ker (T i) = LinearMap.ker (S l) := fun i ↦ by
      obtain ⟨qi, hqi1, hqi_lt⟩ := hq i
      have hqi_I : qi ∈ I := Set.mem_iInter.mpr fun j ↦
        if hji : j = i then hji ▸ hqi1.le else (hqi_lt j hji).le
      have hqi_front : qi ∈ frontier I :=
        ⟨subset_closure hqi_I, not_mem_interior_iInter_norm_le_one_of_norm_eq_one T hqi1⟩
      have hloc_I := isLocalBoundaryAffineSubspace_mk'_ker_of_unique_norm_eq_one T hqi_front hqi1
        (fun j hji ↦ (hqi_lt j hji).ne)
      obtain ⟨_, l, hSl1⟩ := exists_norm_eq_one_of_mem_frontier_iInter_norm_le_one S
        (hSI.symm ▸ hloc_I.mem_frontier)
      have hle_dir := AffineSubspace.direction_le
        (le_mk'_ker_of_isLocalBoundaryAffineSubspace_of_norm_eq_one S (hSI.symm ▸ hloc_I) hSl1)
      rw [AffineSubspace.direction_mk', AffineSubspace.direction_mk'] at hle_dir
      have hle_ker : LinearMap.ker (T i) ≤ LinearMap.ker (S l) := fun x hx ↦ hle_dir hx
      have hrk1 := LinearMap.finrank_range_add_finrank_ker (T i)
      have hrk2 := LinearMap.finrank_range_add_finrank_ker (S l)
      rw [finrank_range_eq_one_of_norm_eq_one hqi1] at hrk1
      rw [finrank_range_eq_one_of_norm_eq_one hSl1] at hrk2
      exact ⟨l, Submodule.eq_of_le_of_finrank_eq hle_ker (by omega)⟩
    choose f hf using hex_l
    have hf_inj : Function.Injective f := fun i₁ i₂ hfi ↦
      hker_inj ((hf i₁).trans (hfi ▸ (hf i₂).symm))
    simpa using Fintype.card_le_of_injective f hf_inj

/-- Under minimality of `k` defining `I = ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}`, every `T i` is
nonzero, pairwise distinct indices have distinct kernels, and every index `i` admits a boundary
point `q ∈ frontier I` with `‖T i q‖ = 1` and `‖T j q‖ < 1` for all `j ≠ i`. -/
theorem ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one
    {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ))
    (hmin : ∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) → k ≤ m) :
    (∀ i : Fin k, T i ≠ 0) ∧
      (∀ ⦃i j : Fin k⦄, i ≠ j → LinearMap.ker (T i) ≠ LinearMap.ker (T j)) ∧
      (∀ i : Fin k, ∃ q ∈ frontier (⋂ l : Fin k, {X : E | ‖T l X‖ ≤ 1}),
        ‖T i q‖ = 1 ∧ ∀ j : Fin k, j ≠ i → ‖T j q‖ < 1) := by
  have hq := (minimal_iInter_norm_le_one_iff T).mp hmin
  refine ⟨fun i h0 ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · obtain ⟨q, hq1, _⟩ := hq i; simp [h0] at hq1
  · obtain ⟨q₁, hq₁1, hq₁_lt⟩ := hq i
    obtain ⟨q₂, hq₂1, hq₂_lt⟩ := hq j
    exact ker_ne_ker_of_witnesses hq₁1 (hq₁_lt j hij.symm) hq₂1 (hq₂_lt i hij)
  · obtain ⟨q, hq1, hq_lt⟩ := hq i
    have hqI : q ∈ ⋂ l : Fin k, {X : E | ‖T l X‖ ≤ 1} := Set.mem_iInter.mpr fun j ↦
      if hji : j = i then hji ▸ hq1.le else (hq_lt j hji).le
    exact ⟨q, ⟨subset_closure hqI, not_mem_interior_iInter_norm_le_one_of_norm_eq_one T hq1⟩,
      hq1, hq_lt⟩

end FiniteDimensionalSlabs

/-- In a `2`-dimensional complex normed space `E`, if `q` is a boundary point of
`I = ⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}` such that `‖T i q‖ = 1` for `i` and `‖T j q‖ ≠ 1` for
all `j ≠ i`, then `q + ker (T i)` is the unique proper boundary affine face of `I` through `q`,
and `ker (T i)` is a complex line (`finrank ℂ (ker (T i)) = 1`). -/
theorem isProperBoundaryAffineFace_iInter_norm_le_one
    (hdim : Module.finrank ℂ E = 2) {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ))
    {q : E} (hq : q ∈ frontier (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}))
    {i : Fin k} (hi : ‖T i q‖ = 1) (hj : ∀ j : Fin k, j ≠ i → ‖T j q‖ ≠ 1) :
    IsProperBoundaryAffineFace (⋂ j : Fin k, {X : E | ‖T j X‖ ≤ 1}) q
      (AffineSubspace.mk' q ((LinearMap.ker (T i)).restrictScalars ℝ)) ∧
      Module.finrank ℂ (LinearMap.ker (T i)) = 1 := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  refine ⟨(isProperBoundaryAffineFace_iInter_norm_le_one_iff T hq hi hj _).mpr rfl, ?_⟩
  have hrk := LinearMap.finrank_range_add_finrank_ker (T i)
  rw [finrank_range_eq_one_of_norm_eq_one hi, hdim] at hrk; omega

private lemma finrank_ker_eq_one_of_minimal
    (hdim : Module.finrank ℂ E = 2) {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ))
    (hmin : ∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) → k ≤ m)
    (i : Fin k) : Module.finrank ℂ (LinearMap.ker (T i)) = 1 := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨q, hq1, _⟩ := (minimal_iInter_norm_le_one_iff T).mp hmin i
  have hrk := LinearMap.finrank_range_add_finrank_ker (T i)
  rw [finrank_range_eq_one_of_norm_eq_one hq1, hdim] at hrk; omega

/-- In a `2`-dimensional complex normed space `E`, any minimal intersection of `k ≥ 2` closed
complex slabs `{X | ‖T i X‖ ≤ 1}` has trivial joint kernel and is therefore bounded. -/
theorem isBounded_iInter_norm_le_one_of_minimal
    (hdim : Module.finrank ℂ E = 2) {k : ℕ} (hk : 2 ≤ k) (T : Fin k → (E →ₗ[ℂ] ℂ))
    (hmin : ∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) → k ≤ m) :
    Bornology.IsBounded (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  rw [isBounded_iInter_norm_le_one_iff_iInf_ker_eq_bot]
  obtain ⟨_, hker_ne, _⟩ := ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one T hmin
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have hinf01 : LinearMap.ker (T i₀) ⊓ LinearMap.ker (T i₁) = ⊥ :=
    inf_eq_bot_of_finrank_one_of_ne (finrank_ker_eq_one_of_minimal hdim T hmin i₀)
      (finrank_ker_eq_one_of_minimal hdim T hmin i₁) (hker_ne (by simp [i₀, i₁]))
  exact le_bot_iff.mp (le_trans (le_inf (iInf_le _ i₀) (iInf_le _ i₁)) hinf01.le)

/-- At any boundary point `q ∈ frontier I` where at least two functionals satisfy `‖T i q‖ = 1`
under minimal `k` in complex dimension `2`, the unique proper boundary affine face is the
`0`-dimensional point subspace `AffineSubspace.mk' q ⊥`. -/
theorem isProperBoundaryAffineFace_mk'_bot_of_two_le_ncard
    (hdim : Module.finrank ℂ E = 2) {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ))
    (hmin : ∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) → k ≤ m)
    {q : E} (hq : q ∈ frontier (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}))
    (hcard : 2 ≤ {i : Fin k | ‖T i q‖ = 1}.ncard) :
    IsProperBoundaryAffineFace (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) q
      (AffineSubspace.mk' q (⊥ : Submodule ℝ E)) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) (by omega)
  obtain ⟨_, hker_ne, _⟩ := ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one T hmin
  rw [isProperBoundaryAffineFace_def, isLocalBoundaryAffineSubspace_def]
  refine ⟨⟨fun huniv ↦ ?_, Set.univ, isOpen_univ, trivial, AffineSubspace.self_mem_mk' q ⊥,
      fun x ⟨_, hx⟩ ↦ ?_⟩, fun V hV ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne q
    have hx_mem : x ∈ AffineSubspace.mk' q (⊥ : Submodule ℝ E) :=
      SetLike.mem_coe.mp (huniv ▸ Set.mem_univ x)
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub, sub_eq_zero] at hx_mem
    exact hx hx_mem
  · rw [SetLike.mem_coe, AffineSubspace.mem_mk', Submodule.mem_bot,
      vsub_eq_sub, sub_eq_zero] at hx; exact hx ▸ hq
  · have h1lt : 1 < {i : Fin k | ‖T i q‖ = 1}.ncard := by omega
    obtain ⟨i₁, i₂, hi₁, hi₂, hi₁₂⟩ :=
      (Set.one_lt_ncard_iff (Set.toFinite {i : Fin k | ‖T i q‖ = 1})).mp h1lt
    have hle₁ := le_mk'_ker_of_isLocalBoundaryAffineSubspace_of_norm_eq_one T hV hi₁
    have hle₂ := le_mk'_ker_of_isLocalBoundaryAffineSubspace_of_norm_eq_one T hV hi₂
    have hinf : LinearMap.ker (T i₁) ⊓ LinearMap.ker (T i₂) = ⊥ :=
      inf_eq_bot_of_finrank_one_of_ne (finrank_ker_eq_one_of_minimal hdim T hmin i₁)
        (finrank_ker_eq_one_of_minimal hdim T hmin i₂) (hker_ne hi₁₂)
    intro x hxV
    have hx_bot : x - q ∈ (⊥ : Submodule ℂ E) := hinf ▸ ⟨hle₁ hxV, hle₂ hxV⟩
    rw [Submodule.mem_bot] at hx_bot
    rw [AffineSubspace.mem_mk', Submodule.mem_bot, vsub_eq_sub]; exact hx_bot

/-- Complete enumeration of nonzero linear boundary faces of
`I = ⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}` in complex dimension `2` when `k` is minimal: the nonzero
linear boundary faces of `I` are precisely the `k` pairwise distinct complex lines
`(ker (T i)).restrictScalars ℝ`. -/
theorem setOf_isLinearBoundaryFace_ne_bot_eq
    (hdim : Module.finrank ℂ E = 2) {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ))
    (hmin : ∀ (m : ℕ) (S : Fin m → (E →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E | ‖S l X‖ ≤ 1}) = (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) → k ≤ m) :
    {L : Submodule ℝ E |
        IsLinearBoundaryFace (⋂ i : Fin k, {X : E | ‖T i X‖ ≤ 1}) L ∧ L ≠ ⊥} =
      Set.range (fun i : Fin k ↦ (LinearMap.ker (T i)).restrictScalars ℝ) := by
  have : FiniteDimensional ℂ E := Module.finite_of_finrank_pos (by omega)
  obtain ⟨_, _, hq_ex⟩ := ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one T hmin
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_range, isLinearBoundaryFace_def]
  constructor
  · rintro ⟨⟨p, hp_front, F, hF, rfl⟩, hdir_ne⟩
    let S_act : Set (Fin k) := {i : Fin k | ‖T i p‖ = 1}
    by_cases hcard2 : 2 ≤ S_act.ncard
    · exfalso
      have hEq := hF.unique
        (isProperBoundaryAffineFace_mk'_bot_of_two_le_ncard hdim T hmin hp_front hcard2)
      rw [hEq, AffineSubspace.direction_mk'] at hdir_ne; exact hdir_ne rfl
    · obtain ⟨_, i, hi1⟩ := exists_norm_eq_one_of_mem_frontier_iInter_norm_le_one T hp_front
      have hj_ne : ∀ j : Fin k, j ≠ i → ‖T j p‖ ≠ 1 := fun j hji hjp ↦ by
        have h1lt : 1 < S_act.ncard :=
          (Set.one_lt_ncard_iff (Set.toFinite S_act)).mpr ⟨j, i, hjp, hi1, hji⟩
        omega
      have hF_eq :=
        (isProperBoundaryAffineFace_iInter_norm_le_one_iff T hp_front hi1 hj_ne F).mp hF
      exact ⟨i, by rw [hF_eq, AffineSubspace.direction_mk']⟩
  · rintro ⟨i, rfl⟩
    obtain ⟨q, hq_front, hq1, hq_lt⟩ := hq_ex i
    obtain ⟨hface, hrk⟩ := isProperBoundaryAffineFace_iInter_norm_le_one hdim T hq_front hq1
      (fun j hji ↦ (hq_lt j hji).ne)
    refine ⟨⟨q, hq_front, _, hface, AffineSubspace.direction_mk' q _⟩, fun hbot ↦ ?_⟩
    obtain ⟨v, hv0, hv_span⟩ := exists_ne_zero_span_eq_of_finrank_one hrk
    have hv_mem : v ∈ (LinearMap.ker (T i)).restrictScalars ℝ :=
      hv_span ▸ Submodule.mem_span_singleton_self v
    rw [hbot, Submodule.mem_bot] at hv_mem; exact hv0 hv_mem

/-- Minkowski gauge formula for a nonempty finite intersection of open complex slabs
`D = ⋂ i : Fin k, {Y : E | ‖T i Y‖ < 1}`: `gauge D X = sup'_i ‖T i X‖`. -/
theorem gauge_iInter_norm_lt_one_eq_sup' {k : ℕ} (hk : 0 < k) (T : Fin k → (E →ₗ[ℂ] ℂ)) (X : E) :
    gauge (⋂ i : Fin k, {Y : E | ‖T i Y‖ < 1}) X =
      Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk))
        (fun i ↦ ‖T i X‖) := by
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hk)
  let M : ℝ := Finset.univ.sup' hne (fun i ↦ ‖T i X‖)
  change gauge (⋂ i : Fin k, {Y : E | ‖T i Y‖ < 1}) X = M
  have i₀ : Fin k := ⟨0, hk⟩
  have hM_nonneg : 0 ≤ M :=
    le_trans (norm_nonneg (T i₀ X)) (Finset.le_sup' (fun i ↦ ‖T i X‖) (Finset.mem_univ i₀))
  rw [gauge_def']
  rcases hM_nonneg.eq_or_lt with hM0 | hM_pos
  · rw [← hM0]
    have hzero : ∀ i : Fin k, ‖T i X‖ = 0 := fun i ↦
      le_antisymm ((Finset.le_sup' (fun j ↦ ‖T j X‖) (Finset.mem_univ i)).trans hM0.symm.le)
        (norm_nonneg _)
    have hset : {r ∈ Set.Ioi (0 : ℝ) | r⁻¹ • X ∈ ⋂ i : Fin k, {Y : E | ‖T i Y‖ < 1}} =
        Set.Ioi (0 : ℝ) := by
      ext r; simp only [Set.mem_Ioi, Set.mem_iInter, Set.mem_ofPred_eq, and_iff_left_iff_imp]
      intro _ i
      rw [← Complex.coe_smul, map_smul, norm_smul, hzero i, mul_zero]; exact zero_lt_one
    rw [hset, csInf_Ioi]
  · have hset : {r ∈ Set.Ioi (0 : ℝ) | r⁻¹ • X ∈ ⋂ i : Fin k, {Y : E | ‖T i Y‖ < 1}} =
        Set.Ioi M := by
      ext r; simp only [Set.mem_Ioi, Set.mem_iInter, Set.mem_ofPred_eq]
      refine ⟨fun ⟨hr, hall⟩ ↦ (Finset.sup'_lt_iff hne).mpr fun i _ ↦ ?_, fun hMr ↦ ?_⟩
      · have hi := hall i
        rwa [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one] at hi
      · have hr : 0 < r := hM_pos.trans hMr
        refine ⟨hr, fun i ↦ ?_⟩
        rw [← Complex.coe_smul, map_smul, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
        exact (Finset.sup'_lt_iff hne).mp hMr i (Finset.mem_univ i)
    rw [hset, csInf_Ioi]

private lemma balanced_and_convex_iInter_norm_lt_one {k : ℕ} (T : Fin k → (E →ₗ[ℂ] ℂ)) :
    Balanced ℂ (⋂ i : Fin k, {X : E | ‖T i X‖ < 1}) ∧
      Convex ℝ (⋂ i : Fin k, {X : E | ‖T i X‖ < 1}) := by
  refine ⟨balanced_iInter fun i c hc ↦ ?_, convex_iInter fun i ↦ ?_⟩
  · rintro _ ⟨x, hx, rfl⟩; change ‖T i (c • x)‖ < 1; rw [map_smul, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans_lt hx
  · have hpre : {X : E | ‖T i X‖ < 1} = ((T i).restrictScalars ℝ) ⁻¹' Metric.ball (0 : ℂ) 1 := by
      ext x; simp
    rw [hpre]; exact (convex_ball (0 : ℂ) 1).linear_preimage ((T i).restrictScalars ℝ)

end ComplexSlabs

/-- Specialization of `isProperBoundaryAffineFace_iInter_norm_le_one` to `ℂ × ℂ`. -/
theorem isProperBoundaryAffineFace_prod_iInter_norm_le_one
    {k : ℕ} (T : Fin k → ((ℂ × ℂ) →ₗ[ℂ] ℂ))
    {q : ℂ × ℂ} (hq : q ∈ frontier (⋂ j : Fin k, {X : ℂ × ℂ | ‖T j X‖ ≤ 1}))
    {i : Fin k} (hi : ‖T i q‖ = 1) (hj : ∀ j : Fin k, j ≠ i → ‖T j q‖ ≠ 1) :
    IsProperBoundaryAffineFace (⋂ j : Fin k, {X : ℂ × ℂ | ‖T j X‖ ≤ 1}) q
      (AffineSubspace.mk' q ((LinearMap.ker (T i)).restrictScalars ℝ)) ∧
      Module.finrank ℂ (LinearMap.ker (T i)) = 1 :=
  isProperBoundaryAffineFace_iInter_norm_le_one (by simp) T hq hi hj

/-- Specialization of `isProperBoundaryAffineFace_iInter_norm_le_one` to `Fin 2 → ℂ`. -/
theorem isProperBoundaryAffineFace_finTwo_iInter_norm_le_one
    {k : ℕ} (T : Fin k → ((Fin 2 → ℂ) →ₗ[ℂ] ℂ))
    {q : Fin 2 → ℂ} (hq : q ∈ frontier (⋂ j : Fin k, {X : Fin 2 → ℂ | ‖T j X‖ ≤ 1}))
    {i : Fin k} (hi : ‖T i q‖ = 1) (hj : ∀ j : Fin k, j ≠ i → ‖T j q‖ ≠ 1) :
    IsProperBoundaryAffineFace (⋂ j : Fin k, {X : Fin 2 → ℂ | ‖T j X‖ ≤ 1}) q
      (AffineSubspace.mk' q ((LinearMap.ker (T i)).restrictScalars ℝ)) ∧
      Module.finrank ℂ (LinearMap.ker (T i)) = 1 :=
  isProperBoundaryAffineFace_iInter_norm_le_one (by simp) T hq hi hj

section SlabGaugeRigidity

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]

/-- Gauge-isometry rigidity for minimal intersections of open complex slabs: if
`D₁ = ⋂ i : Fin k₁, {X : E₁ | ‖T₁ i X‖ < 1}` and `D₂ = ⋂ j : Fin k₂, {Y : E₂ | ‖T₂ j Y‖ < 1}`
are bounded in `2`-dimensional complex normed spaces `E₁, E₂`, with `k₁ ≥ 3` minimal for
`closure D₁` and `k₂ ≥ 3` minimal for `closure D₂`, then every `ℝ`-linear Minkowski gauge
isometry `Φ : E₁ →ₗ[ℝ] E₂` (`∀ X, gauge D₁ X = gauge D₂ (Φ X)`) is `ℂ`-linear or
conjugate-linear. -/
theorem map_smul_or_conj_of_isBounded_of_gauge_iInter_lt_one_eq
    (hdim₁ : Module.finrank ℂ E₁ = 2) (hdim₂ : Module.finrank ℂ E₂ = 2)
    {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (_hk₂ : 3 ≤ k₂)
    {T₁ : Fin k₁ → (E₁ →ₗ[ℂ] ℂ)} {T₂ : Fin k₂ → (E₂ →ₗ[ℂ] ℂ)}
    (hD₁_bdd : Bornology.IsBounded (⋂ i : Fin k₁, {X : E₁ | ‖T₁ i X‖ < 1}))
    (hD₂_bdd : Bornology.IsBounded (⋂ j : Fin k₂, {Y : E₂ | ‖T₂ j Y‖ < 1}))
    (hmin₁ : ∀ (m : ℕ) (S : Fin m → (E₁ →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E₁ | ‖S l X‖ ≤ 1}) =
        closure (⋂ i : Fin k₁, {X : E₁ | ‖T₁ i X‖ < 1}) → k₁ ≤ m)
    (hmin₂ : ∀ (m : ℕ) (S : Fin m → (E₂ →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {Y : E₂ | ‖S l Y‖ ≤ 1}) =
        closure (⋂ j : Fin k₂, {Y : E₂ | ‖T₂ j Y‖ < 1}) → k₂ ≤ m)
    {Φ : E₁ →ₗ[ℝ] E₂}
    (hΦ : ∀ X : E₁,
      gauge (⋂ i : Fin k₁, {Y : E₁ | ‖T₁ i Y‖ < 1}) X =
        gauge (⋂ j : Fin k₂, {Z : E₂ | ‖T₂ j Z‖ < 1}) (Φ X)) :
    (∀ (c : ℂ) (X : E₁), Φ (c • X) = c • Φ X) ∨
      (∀ (c : ℂ) (X : E₁), Φ (c • X) = starRingEnd ℂ c • Φ X) := by
  have : FiniteDimensional ℂ E₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ E₂ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℝ E₁ := Module.Finite.trans ℂ E₁
  have : FiniteDimensional ℝ E₂ := Module.Finite.trans ℂ E₂
  let D₁ : Set E₁ := ⋂ i : Fin k₁, {X : E₁ | ‖T₁ i X‖ < 1}
  let D₂ : Set E₂ := ⋂ j : Fin k₂, {Y : E₂ | ‖T₂ j Y‖ < 1}
  let I₁ : Set E₁ := ⋂ i : Fin k₁, {X : E₁ | ‖T₁ i X‖ ≤ 1}
  let I₂ : Set E₂ := ⋂ j : Fin k₂, {Y : E₂ | ‖T₂ j Y‖ ≤ 1}
  have hcl₁ : closure D₁ = I₁ := closure_iInter_norm_lt_one T₁
  have hcl₂ : closure D₂ = I₂ := closure_iInter_norm_lt_one T₂
  have hmin₁' : ∀ (m : ℕ) (S : Fin m → (E₁ →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E₁ | ‖S l X‖ ≤ 1}) = I₁ → k₁ ≤ m := by
    simpa [D₁, I₁, hcl₁] using hmin₁
  have hmin₂' : ∀ (m : ℕ) (S : Fin m → (E₂ →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {Y : E₂ | ‖S l Y‖ ≤ 1}) = I₂ → k₂ ≤ m := by
    simpa [D₂, I₂, hcl₂] using hmin₂
  have hD₁_open : IsOpen D₁ := isOpen_iInter_norm_lt_one T₁
  have hD₂_open : IsOpen D₂ := isOpen_iInter_norm_lt_one T₂
  have hD₁_zero : (0 : E₁) ∈ D₁ := Set.mem_iInter.mpr fun _ ↦ by simp
  have hD₂_zero : (0 : E₂) ∈ D₂ := Set.mem_iInter.mpr fun _ ↦ by simp
  obtain ⟨hD₁_bal, hD₁_conv⟩ : Balanced ℂ D₁ ∧ Convex ℝ D₁ :=
    balanced_and_convex_iInter_norm_lt_one T₁
  obtain ⟨hD₂_bal, hD₂_conv⟩ : Balanced ℂ D₂ ∧ Convex ℝ D₂ :=
    balanced_and_convex_iInter_norm_lt_one T₂
  have hΦ_bij := bijective_of_gauge_eq (hdim₁.trans hdim₂.symm)
    hD₁_open ⟨0, hD₁_zero⟩ hD₁_bdd hD₁_bal hΦ
  let eΦ : E₁ ≃L[ℝ] E₂ := (LinearEquiv.ofBijective Φ hΦ_bij).toContinuousLinearEquiv
  have heΦ_D : eΦ '' D₁ = D₂ := by
    have h1 := setOfPred_gauge_lt_one_eq_self_of_isOpen hD₁_conv hD₁_zero hD₁_open
    have h2 := setOfPred_gauge_lt_one_eq_self_of_isOpen hD₂_conv hD₂_zero hD₂_open
    rw [← h1, ← h2]; ext y
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by change gauge D₂ (Φ x) < 1; rwa [← hΦ x], fun hy ↦ ?_⟩
    refine ⟨eΦ.symm y, ?_, eΦ.apply_symm_apply y⟩
    have hΦs : Φ (eΦ.symm y) = y := eΦ.apply_symm_apply y
    change gauge D₁ (eΦ.symm y) < 1; rwa [hΦ (eΦ.symm y), hΦs]
  have heΦ_I : eΦ '' I₁ = I₂ := by
    have himg_cl : eΦ '' closure D₁ = closure (eΦ '' D₁) := by
      simpa only [ContinuousLinearEquiv.coe_toHomeomorph] using eΦ.toHomeomorph.image_closure D₁
    rw [← hcl₁, himg_cl, heΦ_D, hcl₂]
  have hfaces₁ := setOf_isLinearBoundaryFace_ne_bot_eq hdim₁ T₁ hmin₁'
  have hfaces₂ := setOf_isLinearBoundaryFace_ne_bot_eq hdim₂ T₂ hmin₂'
  obtain ⟨_, hker₁_ne, _⟩ := ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one T₁ hmin₁'
  obtain ⟨_, hker₂_ne, _⟩ := ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one T₂ hmin₂'
  have hmap_ker : ∀ i : Fin k₁, ∃ j : Fin k₂,
      (((LinearMap.ker (T₁ i)).restrictScalars ℝ).map Φ) =
        (LinearMap.ker (T₂ j)).restrictScalars ℝ := fun i ↦ by
    have hmem₁ : (LinearMap.ker (T₁ i)).restrictScalars ℝ ∈
        {L : Submodule ℝ E₁ | IsLinearBoundaryFace I₁ L ∧ L ≠ ⊥} := by
      rw [hfaces₁]; exact ⟨i, rfl⟩
    have hmem₂ : (((LinearMap.ker (T₁ i)).restrictScalars ℝ).map (eΦ : E₁ →ₗ[ℝ] E₂)) ∈
        {M : Submodule ℝ E₂ | IsLinearBoundaryFace I₂ M ∧ M ≠ ⊥} := by
      refine ⟨(isLinearBoundaryFace_map_iff eΦ heΦ_I _).mpr hmem₁.1, fun hbot ↦ hmem₁.2 ?_⟩
      rw [Submodule.eq_bot_iff] at hbot ⊢
      exact fun x hx ↦ eΦ.injective (by simpa using hbot (eΦ x) (Submodule.mem_map_of_mem hx))
    rw [hfaces₂] at hmem₂; rcases hmem₂ with ⟨j, hj⟩; exact ⟨j, hj.symm⟩
  choose g hg using hmap_ker
  have hg_inj : Function.Injective g := fun i₁ i₂ hgi ↦ by
    by_contra hne
    have hmap_eq : (((LinearMap.ker (T₁ i₁)).restrictScalars ℝ).map Φ) =
        (((LinearMap.ker (T₁ i₂)).restrictScalars ℝ).map Φ) := by rw [hg i₁, hgi, ← hg i₂]
    have hset_eq : Φ '' (LinearMap.ker (T₁ i₁) : Set E₁) =
        Φ '' (LinearMap.ker (T₁ i₂) : Set E₁) := by
      simpa [Submodule.map_coe] using congrArg (fun W : Submodule ℝ E₂ ↦ (W : Set E₂)) hmap_eq
    exact hker₁_ne hne (SetLike.coe_injective (hΦ_bij.injective.image_injective hset_eq))
  let emb₁ : Fin 3 ↪ Fin k₁ :=
    ⟨fun m ↦ ⟨m.val, by omega⟩, fun m₁ m₂ h ↦ Fin.ext (by simpa using h)⟩
  let L₁ : Fin 3 → Submodule ℂ E₁ := fun m ↦ LinearMap.ker (T₁ (emb₁ m))
  let L₂ : Fin 3 → Submodule ℂ E₂ := fun m ↦ LinearMap.ker (T₂ (g (emb₁ m)))
  have hL₁_dim : ∀ m : Fin 3, Module.finrank ℂ (L₁ m) = 1 :=
    fun m ↦ finrank_ker_eq_one_of_minimal hdim₁ T₁ hmin₁' (emb₁ m)
  have hL₂_dim : ∀ m : Fin 3, Module.finrank ℂ (L₂ m) = 1 :=
    fun m ↦ finrank_ker_eq_one_of_minimal hdim₂ T₂ hmin₂' (g (emb₁ m))
  have hL₁_inj : Function.Injective L₁ := fun m₁ m₂ hm ↦ by
    by_contra hne; exact hker₁_ne (emb₁.injective.ne hne) hm
  have hL₂_inj : Function.Injective L₂ := fun m₁ m₂ hm ↦ by
    by_contra hne; exact hker₂_ne (hg_inj.ne (emb₁.injective.ne hne)) hm
  have hΦ_union : Φ '' (⋃ m : Fin 3, (L₁ m : Set E₁)) = ⋃ m : Fin 3, (L₂ m : Set E₂) := by
    rw [Set.image_iUnion]; refine Set.iUnion_congr fun m ↦ ?_
    simpa [L₁, L₂, Submodule.map_coe] using
      congrArg (fun W : Submodule ℝ E₂ ↦ (W : Set E₂)) (hg (emb₁ m))
  exact map_smul_or_conj_of_gauge_eq_of_image_three_lines_eq hdim₁ hdim₂
    hD₁_open ⟨0, hD₁_zero⟩ hD₁_bdd hD₁_bal hD₂_open ⟨0, hD₂_zero⟩ hD₂_bdd hD₂_bal
    hΦ hL₁_dim hL₁_inj hL₂_dim hL₂_inj hΦ_union

/-- Unconditional form of `map_smul_or_conj_of_isBounded_of_gauge_iInter_lt_one_eq` deducing
boundedness automatically from `k₁ ≥ 3`, `k₂ ≥ 3` and minimality in complex dimension `2`. -/
theorem map_smul_or_conj_of_gauge_iInter_lt_one_eq
    (hdim₁ : Module.finrank ℂ E₁ = 2) (hdim₂ : Module.finrank ℂ E₂ = 2)
    {k₁ k₂ : ℕ} (hk₁ : 3 ≤ k₁) (hk₂ : 3 ≤ k₂)
    {T₁ : Fin k₁ → (E₁ →ₗ[ℂ] ℂ)} {T₂ : Fin k₂ → (E₂ →ₗ[ℂ] ℂ)}
    (hmin₁ : ∀ (m : ℕ) (S : Fin m → (E₁ →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : E₁ | ‖S l X‖ ≤ 1}) =
        (⋂ i : Fin k₁, {X : E₁ | ‖T₁ i X‖ ≤ 1}) → k₁ ≤ m)
    (hmin₂ : ∀ (m : ℕ) (S : Fin m → (E₂ →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {Y : E₂ | ‖S l Y‖ ≤ 1}) =
        (⋂ j : Fin k₂, {Y : E₂ | ‖T₂ j Y‖ ≤ 1}) → k₂ ≤ m)
    {Φ : E₁ →ₗ[ℝ] E₂}
    (hΦ : ∀ X : E₁,
      gauge (⋂ i : Fin k₁, {Y : E₁ | ‖T₁ i Y‖ < 1}) X =
        gauge (⋂ j : Fin k₂, {Z : E₂ | ‖T₂ j Z‖ < 1}) (Φ X)) :
    (∀ (c : ℂ) (X : E₁), Φ (c • X) = c • Φ X) ∨
      (∀ (c : ℂ) (X : E₁), Φ (c • X) = starRingEnd ℂ c • Φ X) := by
  have : FiniteDimensional ℂ E₁ := Module.finite_of_finrank_pos (by omega)
  have : FiniteDimensional ℂ E₂ := Module.finite_of_finrank_pos (by omega)
  have hI₁_bdd := isBounded_iInter_norm_le_one_of_minimal hdim₁ (by omega) T₁ hmin₁
  have hI₂_bdd := isBounded_iInter_norm_le_one_of_minimal hdim₂ (by omega) T₂ hmin₂
  exact map_smul_or_conj_of_isBounded_of_gauge_iInter_lt_one_eq hdim₁ hdim₂ hk₁ hk₂
    (hI₁_bdd.subset (iInter_norm_lt_one_subset_le_one T₁))
    (hI₂_bdd.subset (iInter_norm_lt_one_subset_le_one T₂))
    (by rwa [closure_iInter_norm_lt_one]) (by rwa [closure_iInter_norm_lt_one]) hΦ

end SlabGaugeRigidity

/-! ### Intended-domain non-vacuity check on `ℂ × ℂ` -/

/-- Concrete `k = 3` non-vacuity benchmark on `ℂ × ℂ` (modeling the tangent indicatrix of
`D_{a,b}` at the origin): the three functionals `(z, w) ↦ z`, `(z, w) ↦ w`, and
`(z, w) ↦ z + w` define a bounded balanced domain whose closed indicatrix has `k = 3` minimal
and exactly three nonzero linear boundary faces. -/
theorem exists_three_slab_minimal_indicatrix_prod :
    ∃ T : Fin 3 → ((ℂ × ℂ) →ₗ[ℂ] ℂ),
      Bornology.IsBounded (⋂ i : Fin 3, {X : ℂ × ℂ | ‖T i X‖ ≤ 1}) ∧
      (∀ (m : ℕ) (S : Fin m → ((ℂ × ℂ) →ₗ[ℂ] ℂ)),
        (⋂ l : Fin m, {X : ℂ × ℂ | ‖S l X‖ ≤ 1}) =
          (⋂ i : Fin 3, {X : ℂ × ℂ | ‖T i X‖ ≤ 1}) → 3 ≤ m) ∧
      {L : Submodule ℝ (ℂ × ℂ) |
        IsLinearBoundaryFace (⋂ i : Fin 3, {X : ℂ × ℂ | ‖T i X‖ ≤ 1}) L ∧ L ≠ ⊥}.ncard = 3 := by
  let T : Fin 3 → ((ℂ × ℂ) →ₗ[ℂ] ℂ) :=
    ![LinearMap.fst ℂ ℂ ℂ, LinearMap.snd ℂ ℂ ℂ, LinearMap.fst ℂ ℂ ℂ + LinearMap.snd ℂ ℂ ℂ]
  have hmin : ∀ (m : ℕ) (S : Fin m → ((ℂ × ℂ) →ₗ[ℂ] ℂ)),
      (⋂ l : Fin m, {X : ℂ × ℂ | ‖S l X‖ ≤ 1}) =
        (⋂ i : Fin 3, {X : ℂ × ℂ | ‖T i X‖ ≤ 1}) → 3 ≤ m := by
    rw [minimal_iInter_norm_le_one_iff]; intro i; fin_cases i
    · refine ⟨(1, -(2⁻¹ : ℂ)), by simp [T], fun j hj ↦ ?_⟩
      fin_cases j
      · contradiction
      · simp [T]; norm_num
      · change ‖(1 : ℂ) + -(2⁻¹ : ℂ)‖ < 1; norm_num
    · refine ⟨(-(2⁻¹ : ℂ), 1), by simp [T], fun j hj ↦ ?_⟩
      fin_cases j
      · simp [T]; norm_num
      · contradiction
      · change ‖-(2⁻¹ : ℂ) + (1 : ℂ)‖ < 1; norm_num
    · refine ⟨((2⁻¹ : ℂ), (2⁻¹ : ℂ)), ?_, fun j hj ↦ ?_⟩
      · change ‖(2⁻¹ : ℂ) + (2⁻¹ : ℂ)‖ = 1; norm_num
      · fin_cases j
        · simp [T]; norm_num
        · simp [T]; norm_num
        · contradiction
  have hbdd := isBounded_iInter_norm_le_one_of_minimal (by simp) (by decide) T hmin
  have hfaces := setOf_isLinearBoundaryFace_ne_bot_eq (by simp) T hmin
  obtain ⟨_, hker_ne, _⟩ := ker_ne_and_exists_frontier_of_minimal_iInter_norm_le_one T hmin
  have hinj : Function.Injective (fun i : Fin 3 ↦ (LinearMap.ker (T i)).restrictScalars ℝ) :=
    fun i₁ i₂ heq ↦ by
      by_contra hne
      exact hker_ne hne (Submodule.ext fun x ↦ SetLike.ext_iff.mp heq x)
  refine ⟨T, hbdd, hmin, ?_⟩
  rw [hfaces, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_fin]

end Papers.arxiv_2509_05480
