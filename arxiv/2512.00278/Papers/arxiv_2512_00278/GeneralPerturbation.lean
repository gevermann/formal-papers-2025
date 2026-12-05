module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oluyinka Lindblad, Ezra Guerrero, "Simple
   Eigenvalues and Non-vanishing Eigenvectors of the Anderson Model", arXiv:2512.00278 (v1),
   https://arxiv.org/abs/2512.00278v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Papers.arxiv_2512_00278.Defs
public import Papers.arxiv_2512_00278.KatoRellich

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.RingTheory.AlgebraicIndependent.Basic

/-!
# General Perturbations, Analytic Zero Dichotomy, and Perturbative Support Bounds

This module formalizes Section 2.1 of Lindblad and Guerrero (`arXiv:2512.00278v1`):

1. **Proposition 2.3 and Remark**:
   - Compact-interval `[-1, 1]` zero-set dichotomy for globally real-analytic functions
     `g : ℝ → ℝ` (`analyticOnNhd_Icc_zero_dichotomy`, `analyticOnNhd_eq_zero_or_Icc_finite`).
   - Cofiniteness of `{t : ℝ | lam k t ≠ lam k' t}` and `{t : ℝ | (φ k t).ofLp i ≠ 0}` for an
     analytic orthonormal eigenbasis of `H_t(A, B) = A + t B` via projective inversion `u = t⁻¹`
     (`eventually_cofinite_eigenvalue_ne`, `eventually_cofinite_eigenvector_entry_ne`).
   - Dichotomy between good and bad real symmetric pairs (`isGoodPair_or_isBadPair`) and
     invariance under swapping `(A, B) ↔ (B, A)` (`isGoodPair_swap_iff`, `isBadPair_swap_iff`).
   - Existence of a fixed degenerate eigenvalue pair or fixed vanishing eigenvector coordinate
     for any bad pair (`exists_fixed_degenerate_or_vanishing_of_isBadPair`), together with the
     `2 × 2` identity counterexample showing why spectral simplicity at some `t₁` is required
     for eigenvector non-vanishing (`prop_2_3_degenerate_counterexample`).
2. **Lemma 2.4**:
   - Normalization of the Kato–Rellich eigenbasis for `H_t(diag(x), A)` when `x` is injective
     (`exists_normalized_analytic_eigenbasis_diagonal`).
   - Graph-ball support localization
     `vectorSupport (taylorVec φ k j) ⊆ graphBall (supportGraph A) j k` and exact boundary
     formula `taylorVec φ k j i = (C ^ j) i k` for `i ∉ B_{j-1}(k)` where
     `C = -(D - x_k I)^+ A` (`taylorVec_vectorSupport_subset_graphBall`,
     `taylorVec_eq_pow_perturbationStepMatrix`).
3. **Proposition 2.5**:
   - If `A` is rational real symmetric with connected support graph and `x` is algebraically
     independent over `ℚ`, then `(A, diag(x))` is a good pair
     (`isGoodPair_of_algebraicIndependent_diagonal`).

## Source correspondence

- `Paper.tex` (`arXiv:2512.00278v1`):
  - Section 2.1, Proposition 2.3 and Remark.
  - Section 2.1, Lemma 2.4.
  - Section 2.1, Proposition 2.5.

## Formalization Notes

- For `eventually_cofinite_eigenvector_entry_ne`, the source proposition omits a non-degeneracy
  hypothesis on the pencil; we require `∃ t₁ : ℝ, HasSimpleEigenvalues (pencil A B t₁)` and
  construct the `2 × 2` identity counterexample `prop_2_3_degenerate_counterexample` (see
  `README.md#formalization-notes`).
-/

noncomputable section

open Filter MeasureTheory Set SimpleGraph Topology
open scoped BigOperators Matrix InnerProductSpace Topology

namespace Papers.arxiv_2512_00278

private abbrev toEuc {n : Type*} (v : n → ℝ) : EuclideanSpace ℝ n :=
  WithLp.toLp 2 v

private lemma analyticAt_coord {n : Type*} [Fintype n] {φ : ℝ → EuclideanSpace ℝ n}
    {t₀ : ℝ} (hφ : AnalyticAt ℝ φ t₀) (i : n) :
    AnalyticAt ℝ (fun t ↦ (φ t).ofLp i) t₀ := by
  classical
  have heq : (fun t ↦ (φ t).ofLp i) = fun t ↦ ⟪EuclideanSpace.single i (1 : ℝ), φ t⟫_ℝ := by
    funext t; simp [EuclideanSpace.inner_single_left]
  rw [heq]
  exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).analyticAt (φ t₀)).comp hφ

private lemma analyticAt_euclideanSpace {n : Type*} [Fintype n] {f : ℝ → n → ℝ} {p : ℝ}
    (hf : ∀ i, AnalyticAt ℝ (fun t ↦ f t i) p) :
    AnalyticAt ℝ (fun t ↦ toEuc (f t)) p := by
  classical
  rw [show (fun t ↦ toEuc (f t)) = fun t ↦ ∑ i : n, f t i • EuclideanSpace.single i (1 : ℝ) by
    funext t; ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]]
  exact Finset.analyticAt_fun_sum _ fun i _ ↦ (hf i).smul analyticAt_const

private lemma expand_in_orthonormal_basis {n : Type*} [Fintype n]
    {φ : n → EuclideanSpace ℝ n} (horth : Orthonormal ℝ φ) (u : EuclideanSpace ℝ n) :
    ∃ c : n → ℝ, u = ∑ k : n, c k • φ k := by
  have hcard : Module.finrank ℝ (Submodule.span ℝ (Set.range φ)) =
      Module.finrank ℝ (EuclideanSpace ℝ n) := by
    rw [finrank_span_eq_card horth.linearIndependent, finrank_euclideanSpace]
  have hu_mem : u ∈ Submodule.span ℝ (Set.range φ) :=
    Submodule.eq_top_of_finrank_eq hcard ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu_mem
  exact ⟨c, hc.symm⟩

private lemma eigenvector_coeff_eq_zero_of_ne {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {lam : n → ℝ} {φ : n → EuclideanSpace ℝ n}
    (horth : Orthonormal ℝ φ) (heig : ∀ k, M *ᵥ (φ k).ofLp = lam k • (φ k).ofLp)
    {μ : ℝ} {u : n → ℝ} (hu : M *ᵥ u = μ • u) {c : n → ℝ}
    (hc : (toEuc u : EuclideanSpace ℝ n) = ∑ k : n, c k • φ k)
    {k : n} (hk : lam k ≠ μ) :
    c k = 0 := by
  have hu_eq : u = ∑ k : n, c k • (φ k).ofLp := by
    ext i; simpa [toEuc, Finset.sum_apply] using congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hc
  have hMu : M *ᵥ u = ∑ r : n, (c r * lam r) • (φ r).ofLp := by
    rw [hu_eq, Matrix.mulVec_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mulVec_smul, heig r, smul_smul]
  have hμu : μ • u = ∑ r : n, (c r * μ) • (φ r).ofLp := by
    rw [hu_eq, Finset.smul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by rw [smul_smul, mul_comm]
  have hdiff : ∑ r : n, (c r * (lam r - μ)) • φ r = 0 := by
    ext i; have hi := congrFun (hMu.symm.trans (hu.trans hμu)) i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum,
      WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.zero_apply] at hi ⊢
    calc ∑ r : n, c r * (lam r - μ) * (φ r).ofLp i
        = (∑ r : n, c r * lam r * (φ r).ofLp i) - ∑ r : n, c r * μ * (φ r).ofLp i := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      _ = 0 := sub_eq_zero.mpr hi
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp horth.linearIndependent
    (fun r ↦ c r * (lam r - μ)) hdiff k)).resolve_right (sub_ne_zero.mpr hk)

private lemma distinct_eigenvalues_of_hasSimpleEigenvalues {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {lam : n → ℝ} {φ : n → EuclideanSpace ℝ n}
    (hsimp : HasSimpleEigenvalues M) (horth : Orthonormal ℝ φ)
    (heig : ∀ k, M *ᵥ (φ k).ofLp = lam k • (φ k).ofLp)
    {k k' : n} (hkk' : k ≠ k') :
    lam k ≠ lam k' := by
  classical
  rw [hasSimpleEigenvalues_def] at hsimp; intro heq
  obtain ⟨a, b, hab, hlin⟩ := hsimp (lam k) (φ k).ofLp (φ k').ofLp (heig k) (heq ▸ heig k')
  have hlinE : a • φ k + b • φ k' = 0 := by ext j; exact congrFun hlin j
  have hcoeff := Fintype.linearIndependent_iff.mp horth.linearIndependent
    (fun r ↦ if r = k then a else if r = k' then b else 0)
  have hsum : ∑ r : n, (if r = k then a else if r = k' then b else 0) • φ r = 0 := by
    rw [Finset.sum_eq_add k k' hkk']
    · simp [Ne.symm hkk', hlinE]
    · exact fun r _ hr ↦ by simp [hr.1, hr.2]
    · intro hk; exact absurd (Finset.mem_univ k) hk
    · intro hk; exact absurd (Finset.mem_univ k') hk
  rcases hab with ha | hb
  · exact ha (by simpa [hkk'] using hcoeff hsum k)
  · exact hb (by simpa [hkk', Ne.symm hkk'] using hcoeff hsum k')

private lemma hasSimpleEigenvalues_of_orthonormal_injective {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {lam : n → ℝ} {φ : n → EuclideanSpace ℝ n}
    (horth : Orthonormal ℝ φ) (heig : ∀ k, M *ᵥ (φ k).ofLp = lam k • (φ k).ofLp)
    (hinj : Function.Injective lam) :
    HasSimpleEigenvalues M := by
  classical
  rw [hasSimpleEigenvalues_def]; intro μ u v hu hv
  by_cases hu0 : u = 0
  · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hu0]⟩
  · obtain ⟨cu, hcu⟩ := expand_in_orthonormal_basis horth (toEuc u)
    obtain ⟨cv, hcv⟩ := expand_in_orthonormal_basis horth (toEuc v)
    have hex : ∃ k₀, lam k₀ = μ := by
      by_contra hnone; push Not at hnone
      have hcu0 : ∀ k, cu k = 0 := fun k ↦
        eigenvector_coeff_eq_zero_of_ne horth heig hu hcu (hnone k)
      apply hu0; ext i
      have hi := congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hcu
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, hcu0, zero_mul, Finset.sum_const_zero] at hi
      exact hi
    obtain ⟨k₀, hk₀⟩ := hex
    have hcu_other : ∀ k, k ≠ k₀ → cu k = 0 := fun k hk ↦
      eigenvector_coeff_eq_zero_of_ne horth heig hu hcu fun heq ↦ hk (hinj (heq.trans hk₀.symm))
    have hcv_other : ∀ k, k ≠ k₀ → cv k = 0 := fun k hk ↦
      eigenvector_coeff_eq_zero_of_ne horth heig hv hcv fun heq ↦ hk (hinj (heq.trans hk₀.symm))
    have hcu_k₀ : cu k₀ ≠ 0 := by
      intro h0; apply hu0; ext i
      have hi := congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hcu
      simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul] at hi
      rw [hi]; exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hk : k = k₀
        · subst hk; simp [h0]
        · simp [hcu_other k hk]
    refine ⟨cv k₀, -(cu k₀), Or.inr (neg_ne_zero.mpr hcu_k₀), ?_⟩
    have hsumE : cv k₀ • (toEuc u : EuclideanSpace ℝ n) +
        -(cu k₀) • (toEuc v : EuclideanSpace ℝ n) = 0 := by
      rw [hcu, hcv, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = k₀
      · subst hk; rw [smul_smul, smul_smul, ← add_smul]
        have : cv k * cu k + -cu k * cv k = 0 := by ring
        rw [this, zero_smul]
      · simp [hcu_other k hk, hcv_other k hk]
    ext i; simpa [toEuc] using congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hsumE

private lemma good_spectral_at_of_distinct_and_nonzero {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {lam : n → ℝ} {φ : n → EuclideanSpace ℝ n}
    (horth : Orthonormal ℝ φ) (heig : ∀ k, M *ᵥ (φ k).ofLp = lam k • (φ k).ofLp)
    (hdist : ∀ k k' : n, k ≠ k' → lam k ≠ lam k')
    (hnz : ∀ k i : n, (φ k).ofLp i ≠ 0) :
    HasSimpleEigenvalues M ∧ HasNonvanishingEigenvectors M := by
  have hinj : Function.Injective lam := fun k k' heq ↦ by
    by_contra hkk'; exact hdist k k' hkk' heq
  have hsimp := hasSimpleEigenvalues_of_orthonormal_injective horth heig hinj
  exact ⟨hsimp, (hasNonvanishingEigenvectors_iff_of_hasSimpleEigenvalues hsimp horth heig).mpr hnz⟩

private lemma goodPair_of_cofinite_branches {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hfin_eig : ∀ k k' : n, k ≠ k' → {t : ℝ | lam k t = lam k' t}.Finite)
    (hfin_vec : ∀ k i : n, {t : ℝ | (φ k t).ofLp i = 0}.Finite) :
    IsGoodPair A B := by
  let Seig : Set ℝ := ⋃ (k : n) (k' : n) (_ : k ≠ k'), {t : ℝ | lam k t = lam k' t}
  let Svec : Set ℝ := ⋃ (k : n) (i : n), {t : ℝ | (φ k t).ofLp i = 0}
  have hSeig : Seig.Finite :=
    Set.finite_iUnion fun k ↦ Set.finite_iUnion fun k' ↦ Set.finite_iUnion fun hkk' ↦
      hfin_eig k k' hkk'
  have hSvec : Svec.Finite :=
    Set.finite_iUnion fun k ↦ Set.finite_iUnion fun i ↦ hfin_vec k i
  rw [isGoodPair_def]
  refine (hSeig.union hSvec).subset fun t ht ↦ ?_
  by_contra hnot; rw [Set.mem_union, not_or] at hnot
  exact ht (good_spectral_at_of_distinct_and_nonzero (horth t)
    (fun k ↦ by simpa [pencil_def] using heig t k)
    (fun k k' hkk' heq ↦ hnot.1 (Set.mem_iUnion.mpr
      ⟨k, Set.mem_iUnion.mpr ⟨k', Set.mem_iUnion.mpr ⟨hkk', heq⟩⟩⟩))
    (fun k i h0 ↦ hnot.2 (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨i, h0⟩⟩)))

private lemma eigenspace_sq_coord_eq_of_distinct {n : Type*} [Fintype n]
    {M : Matrix n n ℝ} {lam : n → ℝ} {φ : n → EuclideanSpace ℝ n}
    (horth : Orthonormal ℝ φ) (heig : ∀ r, M *ᵥ (φ r).ofLp = lam r • (φ r).ofLp)
    {k : n} (hdist : ∀ r ≠ k, lam r ≠ lam k)
    {w : EuclideanSpace ℝ n} (hw_eig : M *ᵥ w.ofLp = lam k • w.ofLp) (hw_norm : ‖w‖ = 1)
    (i : n) :
    (w.ofLp i) ^ 2 = ((φ k).ofLp i) ^ 2 := by
  classical
  obtain ⟨c, hc⟩ := expand_in_orthonormal_basis horth w
  have hc_other : ∀ r, r ≠ k → c r = 0 := fun r hr ↦
    eigenvector_coeff_eq_zero_of_ne horth heig hw_eig hc (hdist r hr)
  have hw_eq : w = c k • φ k := by
    rw [hc, Finset.sum_eq_single k (fun r _ hr ↦ by simp [hc_other r hr])
      (fun hk ↦ absurd (Finset.mem_univ k) hk)]
  have hnorm_ck : |c k| = 1 := by
    have h1 := congrArg norm hw_eq
    rw [hw_norm, norm_smul, Real.norm_eq_abs, horth.1 k, mul_one] at h1
    exact h1.symm
  have hsq_ck : (c k) ^ 2 = 1 := by rw [← sq_abs, hnorm_ck, one_pow]
  have hi : w.ofLp i = c k * (φ k).ofLp i := by
    have := congrArg (fun z : EuclideanSpace ℝ n ↦ z.ofLp i) hw_eq; simpa using this
  rw [hi, mul_pow, hsq_ck, one_mul]

private lemma hasSimpleEigenvalues_smul_iff {n : Type*} [Fintype n] {c : ℝ} (hc : c ≠ 0)
    (M : Matrix n n ℝ) :
    HasSimpleEigenvalues (c • M) ↔ HasSimpleEigenvalues M := by
  simp only [hasSimpleEigenvalues_def]
  refine ⟨fun h μ u v hu hv ↦ h (c * μ) u v (by rw [Matrix.smul_mulVec, hu, smul_smul])
      (by rw [Matrix.smul_mulVec, hv, smul_smul]), fun h μ u v hu hv ↦ h (c⁻¹ * μ) u v ?_ ?_⟩
  · calc M *ᵥ u = c⁻¹ • ((c • M) *ᵥ u) := by rw [Matrix.smul_mulVec, inv_smul_smul₀ hc]
      _ = (c⁻¹ * μ) • u := by rw [hu, smul_smul]
  · calc M *ᵥ v = c⁻¹ • ((c • M) *ᵥ v) := by rw [Matrix.smul_mulVec, inv_smul_smul₀ hc]
      _ = (c⁻¹ * μ) • v := by rw [hv, smul_smul]

private lemma hasNonvanishingEigenvectors_smul_iff {n : Type*} [Fintype n] {c : ℝ} (hc : c ≠ 0)
    (M : Matrix n n ℝ) :
    HasNonvanishingEigenvectors (c • M) ↔ HasNonvanishingEigenvectors M := by
  simp only [hasNonvanishingEigenvectors_def]
  refine ⟨fun h μ φ hφ0 hφ ↦ h (c * μ) φ hφ0 (by rw [Matrix.smul_mulVec, hφ, smul_smul]),
    fun h μ φ hφ0 hφ ↦ h (c⁻¹ * μ) φ hφ0 ?_⟩
  calc M *ᵥ φ = c⁻¹ • ((c • M) *ᵥ φ) := by rw [Matrix.smul_mulVec, inv_smul_smul₀ hc]
    _ = (c⁻¹ * μ) • φ := by rw [hφ, smul_smul]

private lemma pencil_eq_smul_swap_inv {n : Type*} (A B : Matrix n n ℝ) {t : ℝ} (ht : t ≠ 0) :
    pencil A B t = t • pencil B A t⁻¹ := by
  ext i j; simp only [pencil_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp [ht]; ring

private lemma pencil_neg_right {n : Type*} (A B : Matrix n n ℝ) (t : ℝ) :
    pencil A (-B) t = pencil A B (-t) := by
  ext i j; simp [pencil_def]

/-! ### Proposition 2.3 and Remark: Analytic Zero Dichotomy and Pair Classification -/

@[expose] public section

section AnalyticDichotomy

/-- **Compact-Interval Zero-Set Dichotomy.** For a globally real-analytic function
`g : ℝ → ℝ`, the zero set `{t ∈ Set.Icc (-1 : ℝ) 1 | g t = 0}` either equals `Set.Icc (-1 : ℝ) 1`
(in which case `g` vanishes identically on `ℝ`) or is finite. -/
theorem analyticOnNhd_Icc_zero_dichotomy {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    {t ∈ Set.Icc (-1 : ℝ) 1 | g t = 0} = Set.Icc (-1 : ℝ) 1 ∨
      {t ∈ Set.Icc (-1 : ℝ) 1 | g t = 0}.Finite := by
  by_cases hfin : {t ∈ Set.Icc (-1 : ℝ) 1 | g t = 0}.Finite
  · exact Or.inr hfin
  · left
    obtain ⟨t₀, _, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hfin isCompact_Icc
      (fun _ ht ↦ ht.1)
    have hfreq : ∃ᶠ t in 𝓝[≠] t₀, g t = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ ht ↦ ht.2
    have hzero : EqOn g 0 Set.univ :=
      hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ t₀) hfreq
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_Icc, and_iff_left_iff_imp]
    exact fun _ ↦ hzero (Set.mem_univ t)

private lemma analyticOnNhd_eq_zero_of_eq_zero_Ioi {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ)
    {a : ℝ} (ha : ∀ t > a, g t = 0) (t₀ : ℝ) : g t₀ = 0 := by
  have hfreq : ∃ᶠ t in 𝓝[≠] (a + 1), g t = 0 :=
    (Filter.Eventually.mono (nhdsWithin_le_nhds (Ioi_mem_nhds (by linarith : a < a + 1)))
      fun t ht ↦ ha t ht).frequently
  exact hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ (a + 1)) hfreq (Set.mem_univ t₀)

/-- A globally real-analytic function `g : ℝ → ℝ` either vanishes identically on `ℝ` or has
finitely many zeros in `[-1, 1]`. -/
theorem analyticOnNhd_eq_zero_or_Icc_finite {g : ℝ → ℝ} (hg : AnalyticOnNhd ℝ g Set.univ) :
    (∀ t : ℝ, g t = 0) ∨ {t ∈ Set.Icc (-1 : ℝ) 1 | g t = 0}.Finite := by
  rcases analyticOnNhd_Icc_zero_dichotomy hg with heq | hfin
  · left
    have hfreq : ∃ᶠ t in 𝓝[≠] (0 : ℝ), g t = 0 := by
      refine Filter.Eventually.frequently ?_
      filter_upwards [nhdsWithin_le_nhds
        (Ioo_mem_nhds (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num))] with t ht
      have hmem : t ∈ {s ∈ Set.Icc (-1 : ℝ) 1 | g s = 0} := by
        rw [heq]; exact ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      exact hmem.2
    exact fun t ↦ hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) hfreq (Set.mem_univ t)
  · exact Or.inr hfin

private lemma exists_index_eq_on_Ioc {n : Type*} [Finite n]
    {f : ℝ → ℝ} (hf_an : AnalyticOnNhd ℝ f (Set.Ioo 0 1))
    (hf_cont : ContinuousOn f (Set.Ioc 0 1))
    {mu : n → ℝ → ℝ} (hmu_an : ∀ m, AnalyticOnNhd ℝ (mu m) Set.univ)
    (hcover : ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∃ m : n, f u = mu m u) :
    ∃ m : n, ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u = mu m u := by
  let S : n → Set ℝ := fun m ↦ {u ∈ Set.Ioc (0 : ℝ) 1 | f u = mu m u}
  let K : ℕ → Set ℝ := fun r ↦ Set.Icc (1 / ((r : ℝ) + 3)) (1 - 1 / ((r : ℝ) + 3))
  have hK_sub : ∀ r : ℕ, K r ⊆ Set.Ioo (0 : ℝ) 1 := fun r u hu ↦ by
    have hr : (0 : ℝ) < (r : ℝ) + 3 := by positivity
    exact ⟨lt_of_lt_of_le (one_div_pos.mpr hr) hu.1,
      lt_of_le_of_lt hu.2 (sub_lt_self 1 (one_div_pos.mpr hr))⟩
  have hIoo_eq : Set.Ioo (0 : ℝ) 1 = ⋃ r : ℕ, K r := by
    ext u; simp only [Set.mem_Ioo, Set.mem_iUnion, K, Set.mem_Icc]
    refine ⟨fun ⟨hu0, hu1⟩ ↦ ?_, fun ⟨r, hu1, hu2⟩ ↦ hK_sub r ⟨hu1, hu2⟩⟩
    obtain ⟨r, hr⟩ := exists_nat_gt (max (1 / u) (1 / (1 - u)))
    have hr' : (0 : ℝ) < (r : ℝ) + 3 := by positivity
    have h1 : 1 < ((r : ℝ) + 3) * u := (div_lt_iff₀ hu0).mp
      (lt_of_le_of_lt (le_max_left _ _) (hr.trans (lt_add_of_pos_right (r : ℝ) three_pos)))
    have h2 : 1 < ((r : ℝ) + 3) * (1 - u) := (div_lt_iff₀ (sub_pos.mpr hu1)).mp
      (lt_of_le_of_lt (le_max_right _ _) (hr.trans (lt_add_of_pos_right (r : ℝ) three_pos)))
    exact ⟨r, (div_le_iff₀ hr').mpr (mul_comm ((r : ℝ) + 3) u ▸ h1.le),
      le_sub_comm.mp ((div_le_iff₀ hr').mpr (mul_comm ((r : ℝ) + 3) (1 - u) ▸ h2.le))⟩
  have hex_inf : ∃ (m : n) (r : ℕ), (S m ∩ K r).Infinite := by
    by_contra hnone; push Not at hnone
    have hsub : Set.Ioc (0 : ℝ) 1 ⊆ insert (1 : ℝ) (⋃ (m : n) (r : ℕ), (S m ∩ K r)) := by
      intro u hu; rcases eq_or_ne u 1 with rfl | hu1
      · exact Set.mem_insert 1 _
      · right; obtain ⟨m, hm⟩ := hcover u hu
        have hu_Ioo : u ∈ ⋃ r : ℕ, K r := hIoo_eq ▸ ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩
        obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hu_Ioo
        exact Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨r, ⟨hu, hm⟩, hr⟩⟩
    have hcount := Set.Countable.mono hsub
      ((Set.countable_iUnion fun m ↦ Set.countable_iUnion fun r ↦ (hnone m r).countable).insert 1)
    have hvol0 := hcount.measure_zero volume; rw [Real.volume_Ioc] at hvol0; norm_num at hvol0
  obtain ⟨m, r, hinf⟩ := hex_inf
  obtain ⟨u₀, hu₀K, hacc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc
    (fun _ hu ↦ hu.2)
  have heq_Ioo : EqOn f (mu m) (Set.Ioo (0 : ℝ) 1) :=
    hf_an.eqOn_of_preconnected_of_frequently_eq ((hmu_an m).mono (Set.subset_univ _))
      isPreconnected_Ioo (hK_sub r hu₀K)
      ((accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hu ↦ hu.1.2)
  refine ⟨m, fun u hu ↦ ?_⟩
  rcases eq_or_ne u 1 with rfl | hu1
  · have hneBot : (𝓝[Set.Ioo (0 : ℝ) 1] (1 : ℝ)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo zero_ne_one]; exact ⟨zero_le_one, le_rfl⟩)
    exact tendsto_nhds_unique
      ((hf_cont 1 ⟨zero_lt_one, le_rfl⟩).mono_left (nhdsWithin_mono _ Set.Ioo_subset_Ioc_self))
      (((hmu_an m 1 (Set.mem_univ _)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
        (eventuallyEq_nhdsWithin_of_eqOn heq_Ioo.symm))
  · exact heq_Ioo ⟨hu.1, lt_of_le_of_ne hu.2 hu1⟩

private lemma exists_eigenvalue_match_of_pencil_inv {n : Type*} [Fintype n]
    {B A : Matrix n n ℝ} {mu : n → ℝ → ℝ} {ψ : n → ℝ → EuclideanSpace ℝ n}
    (horthψ : ∀ u : ℝ, Orthonormal ℝ (fun m ↦ ψ m u))
    (heigψ : ∀ (u : ℝ) (m : n), pencil B A u *ᵥ (ψ m u).ofLp = mu m u • (ψ m u).ofLp)
    {u : ℝ} (hu : u ≠ 0) {v : EuclideanSpace ℝ n} (hv0 : v ≠ 0) (c : ℝ)
    (hveig : pencil A B u⁻¹ *ᵥ v.ofLp = c • v.ofLp) :
    ∃ m : n, u * c = mu m u := by
  classical
  obtain ⟨a, ha⟩ := expand_in_orthonormal_basis (horthψ u) v
  have hv_pb : pencil B A u *ᵥ v.ofLp = (u * c) • v.ofLp := by
    have h1 := pencil_eq_smul_swap_inv A B (inv_ne_zero hu)
    simp only [inv_inv] at h1; rw [h1, Matrix.smul_mulVec] at hveig
    calc pencil B A u *ᵥ v.ofLp
        = u • (u⁻¹ • (pencil B A u *ᵥ v.ofLp)) := by rw [smul_smul, mul_inv_cancel₀ hu, one_smul]
      _ = (u * c) • v.ofLp := by rw [hveig, smul_smul]
  by_contra hnone; push Not at hnone
  have ha0 : ∀ m, a m = 0 := fun m ↦
    eigenvector_coeff_eq_zero_of_ne (horthψ u) (heigψ u) hv_pb ha (hnone m).symm
  apply hv0; rw [ha]; exact Finset.sum_eq_zero fun m _ ↦ by simp [ha0 m]

private lemma eventually_cofinite_eigenvalue_ne_Ici {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    {k k' : n} (hne : ∃ t₀ : ℝ, lam k t₀ ≠ lam k' t₀) :
    {t : ℝ | 1 ≤ t ∧ lam k t = lam k' t}.Finite := by
  obtain ⟨t₀, ht₀⟩ := hne
  obtain ⟨mu, ψ, hmu_an, _, horthψ, heigψ⟩ :=
    exists_analytic_orthonormal_eigenbasis_real hB hA
  let f : n → ℝ → ℝ := fun r u ↦ u * lam r u⁻¹
  have hf_an : ∀ r, AnalyticOnNhd ℝ (f r) (Set.Ioo 0 1) := fun r u hu ↦
    analyticAt_id.mul ((hlam r u⁻¹ trivial).comp_of_eq (analyticAt_id.inv (ne_of_gt hu.1)) rfl)
  have hf_cont : ∀ r, ContinuousOn (f r) (Set.Ioc 0 1) := fun r u hu ↦
    continuousAt_id.continuousWithinAt.mul
      ((hlam r u⁻¹ trivial).continuousAt.comp_of_eq
        (continuousAt_inv₀ (ne_of_gt hu.1)) rfl).continuousWithinAt
  have hcov : ∀ r, ∀ u ∈ Set.Ioc (0 : ℝ) 1, ∃ m : n, f r u = mu m u := fun r u hu ↦
    exists_eigenvalue_match_of_pencil_inv horthψ heigψ (ne_of_gt hu.1)
      ((horth u⁻¹).ne_zero r) (lam r u⁻¹) (heig u⁻¹ r)
  obtain ⟨m₁, hm₁⟩ := exists_index_eq_on_Ioc (hf_an k) (hf_cont k) hmu_an (hcov k)
  obtain ⟨m₂, hm₂⟩ := exists_index_eq_on_Ioc (hf_an k') (hf_cont k') hmu_an (hcov k')
  have hmu_fin : {u ∈ Set.Icc (-1 : ℝ) 1 | mu m₁ u = mu m₂ u}.Finite := by
    have hg : AnalyticOnNhd ℝ (fun u ↦ mu m₁ u - mu m₂ u) Set.univ :=
      fun u _ ↦ (hmu_an m₁ u trivial).sub (hmu_an m₂ u trivial)
    rcases analyticOnNhd_eq_zero_or_Icc_finite hg with hall | hfin
    · exfalso
      have hg_all : AnalyticOnNhd ℝ (fun t ↦ lam k t - lam k' t) Set.univ :=
        fun t _ ↦ (hlam k t trivial).sub (hlam k' t trivial)
      refine ht₀ (sub_eq_zero.mp
        (analyticOnNhd_eq_zero_of_eq_zero_Ioi (a := 1) hg_all (fun t ht ↦ ?_) t₀))
      have hu : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
      have h1 := hm₁ t⁻¹ hu; have h2 := hm₂ t⁻¹ hu
      have h3 : mu m₁ t⁻¹ = mu m₂ t⁻¹ := sub_eq_zero.mp (hall t⁻¹)
      simp only [f, inv_inv] at h1 h2
      exact sub_eq_zero.mpr
        (mul_left_cancel₀ (inv_ne_zero (by linarith : t ≠ 0)) (h1.trans (h3.trans h2.symm)))
    · simpa [sub_eq_zero] using hfin
  refine (hmu_fin.preimage (fun a _ b _ hab ↦ inv_injective hab)).subset ?_
  rintro t ⟨ht1, hlam_eq⟩
  have hu : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ ht1⟩
  refine ⟨⟨by linarith [hu.1], hu.2⟩, ?_⟩
  have h1 := hm₁ t⁻¹ hu; have h2 := hm₂ t⁻¹ hu
  simp only [f, inv_inv] at h1 h2; rw [← h1, ← h2, hlam_eq]

/-- Let `A` and `B` be real symmetric matrices and `(lam, φ)` an analytic orthonormal eigenfamily
of `H_t(A, B) = A + t B`. If `lam k t₀ ≠ lam k' t₀` for some `t₀ ∈ ℝ`, then
`{t : ℝ | lam k t = lam k' t}` is finite. -/
theorem eventually_cofinite_eigenvalue_ne {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    {k k' : n} (hne : ∃ t₀ : ℝ, lam k t₀ ≠ lam k' t₀) :
    {t : ℝ | lam k t = lam k' t}.Finite := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hmid : {t ∈ Set.Icc (-1 : ℝ) 1 | lam k t = lam k' t}.Finite := by
    have hg : AnalyticOnNhd ℝ (fun t ↦ lam k t - lam k' t) Set.univ :=
      fun t _ ↦ (hlam k t trivial).sub (hlam k' t trivial)
    rcases analyticOnNhd_eq_zero_or_Icc_finite hg with hall | hfin
    · exact absurd (sub_eq_zero.mp (hall t₀)) ht₀
    · simpa [sub_eq_zero] using hfin
  have h_pos := eventually_cofinite_eigenvalue_ne_Ici hA hB hlam horth heig ⟨t₀, ht₀⟩
  have h_neg_pos := eventually_cofinite_eigenvalue_ne_Ici hA hB.neg
    (lam := fun r t ↦ lam r (-t)) (φ := fun r t ↦ φ r (-t))
    (fun r t _ ↦ (hlam r (-t) trivial).comp_of_eq analyticAt_id.neg rfl)
    (fun t ↦ horth (-t))
    (fun t r ↦ by rw [pencil_neg_right]; exact heig (-t) r)
    ⟨-t₀, by simpa using ht₀⟩
  have h_neg : {t : ℝ | t ≤ -1 ∧ lam k t = lam k' t}.Finite :=
    (h_neg_pos.preimage (fun a _ b _ hab ↦ neg_injective hab)).subset fun t ⟨ht1, heq⟩ ↦
      ⟨by linarith, by simpa using heq⟩
  refine ((h_neg.union hmid).union h_pos).subset fun t ht ↦ ?_
  rcases le_or_gt t (-1) with hle1 | hgt1
  · exact Or.inl (Or.inl ⟨hle1, ht⟩)
  · rcases le_or_gt t 1 with hle2 | hgt2
    · exact Or.inl (Or.inr ⟨⟨le_of_lt hgt1, hle2⟩, ht⟩)
    · exact Or.inr ⟨le_of_lt hgt2, ht⟩

private lemma eventually_cofinite_eigenvector_entry_ne_Ici {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    {k i : n} {R : ℝ} (hR1 : 1 ≤ R)
    (hR_dist : ∀ t : ℝ, R ≤ |t| → ∀ r ≠ k, lam r t ≠ lam k t)
    (hne : ∃ t₀ : ℝ, (φ k t₀).ofLp i ≠ 0) :
    {t : ℝ | R ≤ t ∧ (φ k t).ofLp i = 0}.Finite := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hφ_coord_an : AnalyticOnNhd ℝ (fun t ↦ (φ k t).ofLp i) Set.univ := fun t _ ↦
    analyticAt_coord (hφ k t trivial) i
  obtain ⟨mu, ψ, hmu_an, hψ_an, horthψ, heigψ⟩ :=
    exists_analytic_orthonormal_eigenbasis_real hB hA
  let f : ℝ → ℝ := fun u ↦ u * lam k u⁻¹
  have hf_an : AnalyticOnNhd ℝ f (Set.Ioo 0 1) := fun u hu ↦
    analyticAt_id.mul ((hlam k u⁻¹ trivial).comp_of_eq (analyticAt_id.inv (ne_of_gt hu.1)) rfl)
  have hf_cont : ContinuousOn f (Set.Ioc 0 1) := fun u hu ↦
    continuousAt_id.continuousWithinAt.mul
      ((hlam k u⁻¹ trivial).continuousAt.comp_of_eq
        (continuousAt_inv₀ (ne_of_gt hu.1)) rfl).continuousWithinAt
  obtain ⟨m, hm⟩ := exists_index_eq_on_Ioc hf_an hf_cont hmu_an fun u hu ↦
    exists_eigenvalue_match_of_pencil_inv horthψ heigψ (ne_of_gt hu.1)
      ((horth u⁻¹).ne_zero k) (lam k u⁻¹) (heig u⁻¹ k)
  have hψ_coord_an : AnalyticOnNhd ℝ (fun u ↦ (ψ m u).ofLp i) Set.univ := fun u _ ↦
    analyticAt_coord (hψ_an m u trivial) i
  have hsq_eq : ∀ t ≥ R, ((ψ m t⁻¹).ofLp i) ^ 2 = ((φ k t).ofLp i) ^ 2 := by
    intro t ht; have ht_pos : 0 < t := by linarith
    have hu : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := ⟨inv_pos.mpr ht_pos, inv_le_one_of_one_le₀ (by linarith)⟩
    have hmu_eq : mu m t⁻¹ = t⁻¹ * lam k t := by
      have h := hm t⁻¹ hu; simp only [f, inv_inv] at h; exact h.symm
    have hw_eig : pencil A B t *ᵥ (ψ m t⁻¹).ofLp = lam k t • (ψ m t⁻¹).ofLp := by
      rw [pencil_eq_smul_swap_inv A B (ne_of_gt ht_pos), Matrix.smul_mulVec,
        heigψ t⁻¹ m, hmu_eq, smul_smul, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt ht_pos), one_mul]
    exact eigenspace_sq_coord_eq_of_distinct (horth t) (heig t)
      (hR_dist t (by rwa [abs_of_pos ht_pos])) hw_eig ((horthψ t⁻¹).1 m) i
  have hψ_fin : {u ∈ Set.Icc (-1 : ℝ) 1 | (ψ m u).ofLp i = 0}.Finite := by
    rcases analyticOnNhd_eq_zero_or_Icc_finite hψ_coord_an with hall | hfin
    · exfalso
      refine ht₀ (analyticOnNhd_eq_zero_of_eq_zero_Ioi hφ_coord_an (a := R) (fun t ht ↦ ?_) t₀)
      have hsq := hsq_eq t (le_of_lt ht); rw [hall t⁻¹] at hsq; ring_nf at hsq
      exact sq_eq_zero_iff.mp hsq.symm
    · exact hfin
  refine (hψ_fin.preimage (fun a _ b _ hab ↦ inv_injective hab)).subset ?_
  rintro t ⟨htR, h0⟩
  have hu : t⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨inv_pos.mpr (by linarith), inv_le_one_of_one_le₀ (by linarith)⟩
  refine ⟨⟨by linarith [hu.1], hu.2⟩, ?_⟩
  have hsq := hsq_eq t htR; rw [h0] at hsq; ring_nf at hsq; exact sq_eq_zero_iff.mp hsq

/-- If `A` and `B` are real symmetric, `(lam, φ)` is an analytic orthonormal eigenfamily of
`H_t(A, B) = A + t B` with simple eigenvalues at some `t₁ ∈ ℝ`, and `(φ k t₀).ofLp i ≠ 0` at
some `t₀ ∈ ℝ`, then `{t : ℝ | (φ k t).ofLp i = 0}` is finite. -/
theorem eventually_cofinite_eigenvector_entry_ne {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hsimp : ∃ t₁ : ℝ, HasSimpleEigenvalues (pencil A B t₁))
    {k i : n} (hne : ∃ t₀ : ℝ, (φ k t₀).ofLp i ≠ 0) :
    {t : ℝ | (φ k t).ofLp i = 0}.Finite := by
  obtain ⟨t₁, ht₁⟩ := hsimp; obtain ⟨t₀, ht₀⟩ := hne
  have hφ_coord_an : AnalyticOnNhd ℝ (fun t ↦ (φ k t).ofLp i) Set.univ := fun t _ ↦
    analyticAt_coord (hφ k t trivial) i
  have hlam_ne_t₁ : ∀ k' ≠ k, lam k t₁ ≠ lam k' t₁ := fun k' hk' ↦
    distinct_eigenvalues_of_hasSimpleEigenvalues ht₁ (horth t₁) (heig t₁) hk'.symm
  let E : Set ℝ := ⋃ (k' : n) (_ : k' ≠ k), {t : ℝ | lam k t = lam k' t}
  have hE_fin : E.Finite :=
    Set.finite_iUnion fun k' ↦ Set.finite_iUnion fun hk' ↦
      eventually_cofinite_eigenvalue_ne hA hB hlam horth heig ⟨t₁, hlam_ne_t₁ k' hk'⟩
  have hex_R : ∃ R : ℝ, 1 ≤ R ∧ ∀ t : ℝ, R ≤ |t| → ∀ r ≠ k, lam r t ≠ lam k t := by
    by_cases hE_emp : E = ∅
    · refine ⟨1, le_rfl, fun t _ r hr heq ↦ ?_⟩
      have hmem : t ∈ E := Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, heq.symm⟩⟩
      rw [hE_emp] at hmem; exact hmem
    · let Sfin := hE_fin.toFinset
      have hS_ne : Sfin.Nonempty :=
        hE_fin.toFinset_nonempty.mpr (Set.nonempty_iff_ne_empty.mpr hE_emp)
      refine ⟨max 1 (Sfin.sup' hS_ne (fun t ↦ |t|) + 1), le_max_left _ _, fun t ht r hr heq ↦ ?_⟩
      have hle := Finset.le_sup' (fun s ↦ |s|) (hE_fin.mem_toFinset.mpr
        (Set.mem_iUnion.mpr ⟨r, Set.mem_iUnion.mpr ⟨hr, heq.symm⟩⟩))
      linarith [le_max_right (1 : ℝ) (Sfin.sup' hS_ne (fun t ↦ |t|) + 1)]
  obtain ⟨R, hR1, hR_dist⟩ := hex_R
  have hR_pos : 0 < R := by linarith
  have hmid : {t ∈ Set.Icc (-R) R | (φ k t).ofLp i = 0}.Finite := by
    let g : ℝ → ℝ := fun s ↦ (φ k (R * s)).ofLp i
    have hg_an : AnalyticOnNhd ℝ g Set.univ := fun s _ ↦
      (hφ_coord_an (R * s) trivial).comp_of_eq (analyticAt_const.mul analyticAt_id) rfl
    rcases analyticOnNhd_eq_zero_or_Icc_finite hg_an with hall | hfin
    · exfalso; have h := hall (t₀ / R)
      simp only [g, mul_div_cancel₀ _ (ne_of_gt hR_pos)] at h; exact ht₀ h
    · refine (hfin.image (fun s ↦ R * s)).subset ?_
      rintro t ⟨⟨ht1, ht2⟩, h0⟩
      refine ⟨t / R, ⟨⟨(le_div_iff₀ hR_pos).mpr (by linarith),
        (div_le_iff₀ hR_pos).mpr (by linarith)⟩, ?_⟩, mul_div_cancel₀ _ (ne_of_gt hR_pos)⟩
      simp only [g, mul_div_cancel₀ _ (ne_of_gt hR_pos)]; exact h0
  have h_pos := eventually_cofinite_eigenvector_entry_ne_Ici hA hB hlam hφ horth heig
    hR1 hR_dist ⟨t₀, ht₀⟩
  have h_neg_pos := eventually_cofinite_eigenvector_entry_ne_Ici hA hB.neg
    (lam := fun r t ↦ lam r (-t)) (φ := fun r t ↦ φ r (-t))
    (fun r t _ ↦ (hlam r (-t) trivial).comp_of_eq analyticAt_id.neg rfl)
    (fun r t _ ↦ (hφ r (-t) trivial).comp_of_eq analyticAt_id.neg rfl)
    (fun t ↦ horth (-t))
    (fun t r ↦ by rw [pencil_neg_right]; exact heig (-t) r)
    hR1 (fun t ht r hr ↦ hR_dist (-t) (by simpa using ht) r hr)
    ⟨-t₀, by simpa using ht₀⟩
  have h_neg : {t : ℝ | t ≤ -R ∧ (φ k t).ofLp i = 0}.Finite :=
    (h_neg_pos.preimage (fun a _ b _ hab ↦ neg_injective hab)).subset fun t ⟨htR, h0⟩ ↦
      ⟨by linarith, by simpa using h0⟩
  refine ((h_neg.union hmid).union h_pos).subset fun t ht ↦ ?_
  rcases le_or_gt t (-R) with hle1 | hgt1
  · exact Or.inl (Or.inl ⟨hle1, ht⟩)
  · rcases le_or_gt t R with hle2 | hgt2
    · exact Or.inl (Or.inr ⟨⟨le_of_lt hgt1, hle2⟩, ht⟩)
    · exact Or.inr ⟨le_of_lt hgt2, ht⟩

/-- Every pair `(A, B)` of real symmetric matrices is either a good pair or a bad pair. -/
theorem isGoodPair_or_isBadPair {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsGoodPair A B ∨ IsBadPair A B := by
  by_cases hbad : IsBadPair A B
  · exact Or.inr hbad
  · left
    rw [isBadPair_def, not_forall] at hbad
    obtain ⟨t₁, ht₁⟩ := hbad; rw [not_not] at ht₁
    obtain ⟨lam, φ, hlam, hφ, horth, heig⟩ :=
      exists_analytic_orthonormal_eigenbasis_real hA hB
    have hsimp_t₁ : HasSimpleEigenvalues (pencil A B t₁) := by
      simpa [pencil_def] using ht₁.1
    have hφ_ne : ∀ k i : n, (φ k t₁).ofLp i ≠ 0 := by
      have hnv := ht₁.2; rw [hasNonvanishingEigenvectors_def] at hnv
      exact fun k i ↦ hnv (lam k t₁) (φ k t₁).ofLp
        (fun h0 ↦ (horth t₁).ne_zero k (by ext j; simp [h0]))
        (by simpa [pencil_def] using heig t₁ k) i
    exact goodPair_of_cofinite_branches horth heig
      (fun k k' hkk' ↦ eventually_cofinite_eigenvalue_ne hA hB hlam horth heig
        ⟨t₁, distinct_eigenvalues_of_hasSimpleEigenvalues hsimp_t₁ (horth t₁) (heig t₁) hkk'⟩)
      (fun k i ↦ eventually_cofinite_eigenvector_entry_ne hA hB hlam hφ horth heig
        ⟨t₁, hsimp_t₁⟩ ⟨t₁, hφ_ne k i⟩)

/-- A matrix pair `(A, B)` is a good pair if and only if `(B, A)` is a good pair. -/
theorem isGoodPair_swap_iff {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    IsGoodPair A B ↔ IsGoodPair B A := by
  have hdir : ∀ X Y : Matrix n n ℝ, IsGoodPair X Y → IsGoodPair Y X := by
    intro X Y hX; rw [isGoodPair_def] at hX ⊢
    let S := {t : ℝ | ¬ (HasSimpleEigenvalues (X + t • Y) ∧
      HasNonvanishingEigenvectors (X + t • Y))}
    have hS0 : (S \ {0}).Finite := hX.subset Set.sdiff_subset
    refine ((hS0.image (fun t : ℝ ↦ t⁻¹)).insert 0).subset fun u hu ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu0
    · exact Set.mem_insert 0 _
    · right; refine ⟨u⁻¹, ⟨?_, inv_ne_zero hu0⟩, inv_inv u⟩
      intro hgood; apply hu
      have hpen : Y + u • X = u • (X + u⁻¹ • Y) := by
        simpa [pencil_def] using pencil_eq_smul_swap_inv Y X hu0
      rw [hpen]
      exact ⟨(hasSimpleEigenvalues_smul_iff hu0 _).mpr hgood.1,
        (hasNonvanishingEigenvectors_smul_iff hu0 _).mpr hgood.2⟩
  exact ⟨hdir A B, hdir B A⟩

/-- For real symmetric matrices `A` and `B`, `(A, B)` is a bad pair if and only if `(B, A)` is a
bad pair. -/
theorem isBadPair_swap_iff {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    IsBadPair A B ↔ IsBadPair B A := by
  have hiff : ∀ X Y : Matrix n n ℝ, X.IsHermitian → Y.IsHermitian →
      (IsBadPair X Y ↔ ¬ IsGoodPair X Y) := fun X Y hX hY ↦
    ⟨fun h ↦ h.not_isGoodPair, fun h ↦ (isGoodPair_or_isBadPair hX hY).resolve_left h⟩
  rw [hiff A B hA hB, hiff B A hB hA, isGoodPair_swap_iff]

/-- If `(A, B)` is a bad pair, then for any analytic orthonormal eigenbasis `(lam, φ)` of
`H_t(A, B)`, either two distinct analytic eigenvalue branches coincide identically on `ℝ`, or
`H_t(A, B)` has simple eigenvalues at some `t₁` and some analytic eigenvector coordinate
`(φ k t).ofLp i` vanishes identically on `ℝ`. -/
theorem exists_fixed_degenerate_or_vanishing_of_isBadPair {n : Type*} [Fintype n]
    {A B : Matrix n n ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hbad : IsBadPair A B)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (horth : ∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t))
    (heig : ∀ (t : ℝ) (k : n), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) :
    (∃ k k' : n, k ≠ k' ∧ ∀ t : ℝ, lam k t = lam k' t) ∨
      ((∃ t₁ : ℝ, HasSimpleEigenvalues (pencil A B t₁)) ∧
        ∃ k i : n, ∀ t : ℝ, (φ k t).ofLp i = 0) := by
  by_cases hdeg : ∃ k k' : n, k ≠ k' ∧ ∀ t : ℝ, lam k t = lam k' t
  · exact Or.inl hdeg
  · right; push Not at hdeg
    let Seig : Set ℝ := ⋃ (k : n) (k' : n) (_ : k ≠ k'), {t : ℝ | lam k t = lam k' t}
    have hSeig_fin : Seig.Finite :=
      Set.finite_iUnion fun k ↦ Set.finite_iUnion fun k' ↦ Set.finite_iUnion fun hkk' ↦
        eventually_cofinite_eigenvalue_ne hA hB hlam horth heig (hdeg k k' hkk')
    obtain ⟨t₁, ht₁_not⟩ : ∃ t₁ : ℝ, t₁ ∉ Seig := by
      by_contra hall; push Not at hall
      rw [Set.eq_univ_of_forall hall] at hSeig_fin; exact Set.infinite_univ hSeig_fin
    have ht₁_simp : HasSimpleEigenvalues (pencil A B t₁) :=
      hasSimpleEigenvalues_of_orthonormal_injective (horth t₁) (heig t₁) fun k k' heq ↦ by
        by_contra hkk'
        exact ht₁_not (Set.mem_iUnion.mpr
          ⟨k, Set.mem_iUnion.mpr ⟨k', Set.mem_iUnion.mpr ⟨hkk', heq⟩⟩⟩)
    refine ⟨⟨t₁, ht₁_simp⟩, ?_⟩
    by_contra hvan; push Not at hvan
    exact hbad.not_isGoodPair (goodPair_of_cofinite_branches horth heig
      (fun k k' hkk' ↦
        eventually_cofinite_eigenvalue_ne hA hB hlam horth heig (hdeg k k' hkk'))
      (fun k i ↦
        eventually_cofinite_eigenvector_entry_ne hA hB hlam hφ horth heig
          ⟨t₁, ht₁_simp⟩ (hvan k i)))

/-- **Counterexample to Unconstrained Eigenvector Coordinate Non-Vanishing.** For the `2 × 2`
identity pencil `H_t(I, I) = (1 + t) I`, the rotating real-analytic orthonormal eigenbasis
`φ₀(t) = (cos t, sin t)`, `φ₁(t) = (-sin t, cos t)` has `(φ₀(0))₀ = 1 ≠ 0` while
`{t : ℝ | (φ₀(t))₀ = 0}` is infinite, showing why `∃ t₁, HasSimpleEigenvalues (pencil A B t₁)`
cannot be omitted from `eventually_cofinite_eigenvector_entry_ne`. -/
theorem prop_2_3_degenerate_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let lam : Fin 2 → ℝ → ℝ := fun _ t ↦ 1 + t
    let φ : Fin 2 → ℝ → EuclideanSpace ℝ (Fin 2) := fun k t ↦
      WithLp.toLp 2 (if k = 0 then ![Real.cos t, Real.sin t]
        else ![-Real.sin t, Real.cos t])
    (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
    (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
    (∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t)) ∧
    (∀ (t : ℝ) (k : Fin 2), pencil A B t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) ∧
    (φ 0 0).ofLp 0 ≠ 0 ∧
    {t : ℝ | (φ 0 t).ofLp 0 = 0}.Infinite := by
  dsimp only
  refine ⟨fun _ t _ ↦ analyticAt_const.add analyticAt_id, ?_, ?_, ?_, ?_, ?_⟩
  · intro k t _
    refine analyticAt_euclideanSpace fun i ↦ ?_
    fin_cases k <;> fin_cases i
    · exact Real.analyticAt_cos
    · exact Real.analyticAt_sin
    · exact Real.analyticAt_sin.neg
    · exact Real.analyticAt_cos
  · intro t
    have hnorm : ∀ v : EuclideanSpace ℝ (Fin 2),
        (v.ofLp 0) ^ 2 + (v.ofLp 1) ^ 2 = 1 → ‖v‖ = 1 := fun v hv ↦ by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
          Fin.sum_univ_two]
        simp only [star_trivial, ← sq]; exact hv
      nlinarith [norm_nonneg v]
    refine ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩
    · fin_cases k <;> exact hnorm _ (by simp)
    · fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne |
        (simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring)
  · intro t k; ext i; fin_cases k <;> fin_cases i <;>
      (simp [pencil_def, Matrix.add_mulVec, Matrix.smul_mulVec]; ring)
  · simp [Real.cos_zero]
  · let f : ℕ → ℝ := fun m ↦ Real.pi / 2 + (m : ℝ) * Real.pi
    have hf_inj : Function.Injective f := fun m₁ m₂ heq ↦
      Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero (by linarith))
    refine (Set.infinite_range_of_injective hf_inj).mono ?_
    rintro _ ⟨m, rfl⟩
    simp only [↓reduceIte, Matrix.cons_val_zero, Set.mem_ofPred_eq]
    induction m with
    | zero => simp [f, Real.cos_pi_div_two]
    | succ m ih =>
      rw [show f (m + 1) = f m + Real.pi by simp only [f, Nat.cast_add, Nat.cast_one]; ring,
        Real.cos_add_pi, ih, neg_zero]

end AnalyticDichotomy

/-! ### Lemma 2.4: Normalized Analytic Eigenbasis and Perturbative Support Bounds -/

section PerturbativeSupport

private lemma diagonal_isHermitian {n : Type*} [DecidableEq n] (x : n → ℝ) :
    (Matrix.diagonal x).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply, star_trivial]
  split_ifs with h1 h2 <;> simp_all [eq_comm]

/-- The Moore–Penrose pseudoinverse `(D - x_k I)^+` of `diag(x) - x_k I`: a diagonal matrix
with `0` at `(k, k)` and `(x m - x k)⁻¹` at `(m, m)` for `m ≠ k`. -/
def pseudoInvSub {n : Type*} [DecidableEq n] (x : n → ℝ) (k : n) : Matrix n n ℝ :=
  Matrix.diagonal fun m ↦ if m = k then 0 else (x m - x k)⁻¹

theorem pseudoInvSub_def {n : Type*} [DecidableEq n] (x : n → ℝ) (k : n) :
    pseudoInvSub x k = Matrix.diagonal fun m ↦ if m = k then 0 else (x m - x k)⁻¹ :=
  rfl

@[simp]
theorem pseudoInvSub_apply_self {n : Type*} [DecidableEq n] (x : n → ℝ) (k : n) :
    pseudoInvSub x k k k = 0 := by
  simp [pseudoInvSub_def]

@[simp]
theorem pseudoInvSub_apply_of_ne {n : Type*} [DecidableEq n] (x : n → ℝ) {k i j : n}
    (hij : i ≠ j) :
    pseudoInvSub x k i j = 0 := by
  simp [pseudoInvSub_def, Matrix.diagonal_apply_ne _ hij]

/-- The perturbative step matrix `C = -(diag(x) - x_k I)^+ A`. -/
def perturbationStepMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) (k : n) : Matrix n n ℝ :=
  -(pseudoInvSub x k * A)

theorem perturbationStepMatrix_def {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) (k : n) :
    perturbationStepMatrix A x k = -(pseudoInvSub x k * A) :=
  rfl

theorem perturbationStepMatrix_apply {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) (k i j : n) :
    perturbationStepMatrix A x k i j = -(if i = k then 0 else (x i - x k)⁻¹) * A i j := by
  simp [perturbationStepMatrix_def, pseudoInvSub_def, Matrix.diagonal_mul]

/-- **Normalized Kato–Rellich Eigenbasis for Diagonal Unperturbed Matrices.** When `x : n → ℝ`
is injective and `A` is real symmetric, `H_t(diag(x), A)` admits a globally real-analytic
orthonormal eigenbasis `(lam, φ)` normalized at `t = 0` so that `lam k 0 = x k` and
`(φ k 0).ofLp = Pi.single k 1`. -/
theorem exists_normalized_analytic_eigenbasis_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {x : n → ℝ} (hx : Function.Injective x) :
    ∃ (lam : n → ℝ → ℝ) (φ : n → ℝ → EuclideanSpace ℝ n),
      (∀ k, AnalyticOnNhd ℝ (lam k) Set.univ) ∧
      (∀ k, AnalyticOnNhd ℝ (φ k) Set.univ) ∧
      (∀ t : ℝ, Orthonormal ℝ (fun k ↦ φ k t)) ∧
      (∀ (t : ℝ) (k : n),
        pencil (Matrix.diagonal x) A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp) ∧
      (∀ k, lam k 0 = x k) ∧
      (∀ k, (φ k 0).ofLp = Pi.single k 1) := by
  obtain ⟨lam₀, φ₀, hlam₀, hφ₀, horth₀, heig₀⟩ :=
    exists_analytic_orthonormal_eigenbasis_real (diagonal_isHermitian x) hA
  have hdiag_eig : ∀ m : n, ∃ idx : n,
      lam₀ m 0 = x idx ∧ (φ₀ m 0).ofLp = Pi.single idx ((φ₀ m 0).ofLp idx) ∧
      ((φ₀ m 0).ofLp idx) ^ 2 = 1 := by
    intro m
    have heig0 : Matrix.diagonal x *ᵥ (φ₀ m 0).ofLp = lam₀ m 0 • (φ₀ m 0).ofLp := by
      simpa [pencil_zero] using heig₀ 0 m
    obtain ⟨idx, hidx⟩ : ∃ idx : n, (φ₀ m 0).ofLp idx ≠ 0 := by
      by_contra hnone; push Not at hnone
      exact (horth₀ 0).ne_zero m (by ext j; exact hnone j)
    have hlam_eq : lam₀ m 0 = x idx := by
      have hi := congrFun heig0 idx
      simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at hi
      exact mul_right_cancel₀ hidx (by linarith)
    have hsingle : (φ₀ m 0).ofLp = Pi.single idx ((φ₀ m 0).ofLp idx) := by
      ext j; by_cases hj : j = idx
      · subst hj; simp
      · simp only [Pi.single_apply, hj, ↓reduceIte]
        have hj_eq := congrFun heig0 j
        simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, hlam_eq] at hj_eq
        exact (mul_eq_zero.mp (by linarith : (x j - x idx) * (φ₀ m 0).ofLp j = 0)).resolve_left
          (sub_ne_zero.mpr (hx.ne hj))
    have hnorm1 : ((φ₀ m 0).ofLp idx) ^ 2 = 1 := by
      have h1 : ‖φ₀ m 0‖ ^ 2 = 1 := by rw [(horth₀ 0).1 m, one_pow]
      rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Finset.sum_eq_single idx] at h1
      · simpa [sq] using h1
      · intro j _ hj
        have hj0 : (φ₀ m 0).ofLp j = 0 := by
          rw [hsingle, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
        simp [hj0]
      · intro hmem; exact absurd (Finset.mem_univ idx) hmem
    exact ⟨idx, hlam_eq, hsingle, hnorm1⟩
  choose f hf_lam hf_single hf_sq using hdiag_eig
  have hf_inj : Function.Injective f := by
    intro m₁ m₂ heq; by_contra hne
    have horth12 : ⟪φ₀ m₁ 0, φ₀ m₂ 0⟫_ℝ = 0 := (horth₀ 0).2 hne
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (f m₁)] at horth12
    · simp only [star_trivial] at horth12
      rcases mul_eq_zero.mp horth12 with h2 | h1
      · rw [heq] at h2; have := hf_sq m₂; rw [h2] at this; norm_num at this
      · have := hf_sq m₁; rw [h1] at this; norm_num at this
    · intro j _ hj
      have hj0 : (φ₀ m₁ 0).ofLp j = 0 := by
        rw [hf_single m₁, Pi.single_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hj]
      simp [hj0]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  let σ : n ≃ n := (Equiv.ofBijective f hf_inj.bijective_of_finite).symm
  have hfσ : ∀ k, f (σ k) = k := fun k ↦
    (Equiv.ofBijective f hf_inj.bijective_of_finite).apply_symm_apply k
  let c : n → ℝ := fun k ↦ (φ₀ (σ k) 0).ofLp k
  have hc_sq : ∀ k, (c k) ^ 2 = 1 := fun k ↦ by have h := hf_sq (σ k); rwa [hfσ k] at h
  refine ⟨fun k t ↦ lam₀ (σ k) t, fun k t ↦ c k • φ₀ (σ k) t,
    fun k ↦ hlam₀ (σ k), fun k t _ ↦ analyticAt_const.fun_smul (hφ₀ (σ k) t trivial),
    fun t ↦ ⟨fun k ↦ ?_, fun k₁ k₂ hne ↦ ?_⟩, fun t k ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, (horth₀ t).1 (σ k), mul_one]
    have h1 : |c k| ^ 2 = 1 := by rw [sq_abs]; exact hc_sq k
    nlinarith [abs_nonneg (c k)]
  · dsimp only
    rw [inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
      (horth₀ t).2 (σ.injective.ne hne), mul_zero, mul_zero]
  · ext i; have hi := congrFun (heig₀ t (σ k)) i
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct] at hi ⊢
    calc ∑ j : n, pencil (Matrix.diagonal x) A t i j * (c k * (φ₀ (σ k) t).ofLp j)
        = c k * ∑ j : n, pencil (Matrix.diagonal x) A t i j * (φ₀ (σ k) t).ofLp j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
      _ = lam₀ (σ k) t * (c k * (φ₀ (σ k) t).ofLp i) := by rw [hi]; ring
  · dsimp only; rw [hf_lam (σ k), hfσ k]
  · ext i; simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, c]
    have hs := congrFun (hf_single (σ k)) i; rw [hfσ k] at hs; rw [hs]
    by_cases hi : i = k
    · rw [hi, Pi.single_eq_same, Pi.single_eq_same]
      have hsq := hc_sq k; dsimp only [c] at hsq; linarith
    · simp [hi]

/-- The `j`-th Taylor series coefficient vector `φ_k^{(j)}` at `t = 0` of a real-analytic
eigenvector family `φ : n → ℝ → EuclideanSpace ℝ n`. -/
def taylorVec {n : Type*} (φ : n → ℝ → EuclideanSpace ℝ n) (k : n) (j : ℕ) : n → ℝ :=
  fun i ↦ (iteratedDeriv j (fun t ↦ (φ k t).ofLp i) 0) / (j.factorial : ℝ)

theorem taylorVec_def {n : Type*} (φ : n → ℝ → EuclideanSpace ℝ n) (k : n) (j : ℕ) :
    taylorVec φ k j =
      fun i ↦ (iteratedDeriv j (fun t ↦ (φ k t).ofLp i) 0) / (j.factorial : ℝ) :=
  rfl

@[simp]
theorem taylorVec_zero {n : Type*} (φ : n → ℝ → EuclideanSpace ℝ n) (k : n) :
    taylorVec φ k 0 = fun i ↦ (φ k 0).ofLp i := by
  ext i; simp [taylorVec_def]

/-- For an eigenbasis normalized by `(φ k 0).ofLp = Pi.single k 1`, `taylorVec φ k 0 i`
equals `((perturbationStepMatrix A x k) ^ 0) i k`. -/
theorem taylorVec_zero_eq_single {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) {φ : n → ℝ → EuclideanSpace ℝ n}
    (hφ0 : ∀ k, (φ k 0).ofLp = Pi.single k 1) (k i : n) :
    taylorVec φ k 0 i = ((perturbationStepMatrix A x k) ^ 0) i k := by
  rw [taylorVec_zero, hφ0 k, pow_zero, Matrix.one_apply]
  simp [Pi.single_apply, eq_comm]

private lemma taylorVec_recurrence_of_ne {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} {x : n → ℝ} (hx : Function.Injective x)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (heig : ∀ (t : ℝ) (k : n),
      pencil (Matrix.diagonal x) A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hlam0 : ∀ k, lam k 0 = x k)
    (k : n) {j : ℕ} (hj : 1 ≤ j) {i : n} (hik : i ≠ k) :
    taylorVec φ k j i =
      (perturbationStepMatrix A x k *ᵥ taylorVec φ k (j - 1)) i +
        ∑ s ∈ Finset.Ico 1 (j + 1),
          ((iteratedDeriv s (lam k) 0) / (s.factorial : ℝ)) *
            ((x i - x k)⁻¹ * taylorVec φ k (j - s) i) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : j ≠ 0)
  simp only [Nat.add_sub_cancel]
  have hf_cd : ∀ r : n, ContDiffAt ℝ (m + 1) (fun t ↦ (φ k t).ofLp r) 0 := fun r ↦
    (analyticAt_coord (hφ k 0 trivial) r).contDiffAt
  have hf_cd_m : ∀ r : n, ContDiffAt ℝ m (fun t ↦ (φ k t).ofLp r) 0 := fun r ↦
    (analyticAt_coord (hφ k 0 trivial) r).contDiffAt
  have hlam_cd : ContDiffAt ℝ (m + 1) (lam k) 0 := (hlam k 0 trivial).contDiffAt
  have heig_fun : (fun t : ℝ ↦ x i * (φ k t).ofLp i + t * ∑ r : n, A i r * (φ k t).ofLp r) =
      (fun t : ℝ ↦ lam k t * (φ k t).ofLp i) := by
    funext t; have hi := congrFun (heig t k) i
    simp only [pencil_def, Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec_diagonal] at hi
    simp only [Matrix.mulVec, dotProduct] at hi; exact hi
  have hd_eq := congrArg (fun g : ℝ → ℝ ↦ iteratedDeriv (m + 1) g 0) heig_fun
  have hsum_cd : ContDiffAt ℝ (m + 1) (fun t : ℝ ↦ ∑ r : n, A i r * (φ k t).ofLp r) 0 :=
    ContDiffAt.sum fun r _ ↦ contDiffAt_const.mul (hf_cd r)
  have hd_lhs : iteratedDeriv (m + 1)
      (fun t : ℝ ↦ x i * (φ k t).ofLp i + t * ∑ r : n, A i r * (φ k t).ofLp r) 0 =
      x i * iteratedDeriv (m + 1) (fun t ↦ (φ k t).ofLp i) 0 +
        ((m + 1 : ℕ) : ℝ) * ∑ r : n, A i r * iteratedDeriv m (fun t ↦ (φ k t).ofLp r) 0 := by
    rw [iteratedDeriv_fun_add (f := fun t ↦ x i * (φ k t).ofLp i)
      (g := fun t ↦ t * ∑ r : n, A i r * (φ k t).ofLp r)
      (contDiffAt_const.mul (hf_cd i)) (contDiffAt_id.mul hsum_cd),
      iteratedDeriv_const_mul (x i) (hf_cd i),
      iteratedDeriv_fun_mul (f := fun t : ℝ ↦ t)
        (contDiffAt_id : ContDiffAt ℝ (m + 1) (fun t : ℝ ↦ t) 0) hsum_cd,
      Finset.sum_eq_single (1 : ℕ)]
    · simp only [Nat.choose_one_right, iteratedDeriv_fun_id_zero, ↓reduceIte, mul_one,
        Nat.add_sub_cancel]
      have h1 : (fun t : ℝ ↦ ∑ r : n, A i r * (φ k t).ofLp r) =
          ∑ r : n, (fun t : ℝ ↦ A i r * (φ k t).ofLp r) := by funext t; simp
      rw [h1, iteratedDeriv_sum (fun r _ ↦ contDiffAt_const.mul (hf_cd_m r))]
      simp only [Finset.mul_sum]; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by rw [iteratedDeriv_const_mul (A i r) (hf_cd_m r)]
    · intro s _ hs; simp [iteratedDeriv_fun_id_zero, hs]
    · intro hmem; simp only [Finset.mem_range] at hmem; omega
  rw [hd_lhs, iteratedDeriv_fun_mul hlam_cd (hf_cd i)] at hd_eq
  have hdiv := congrArg (fun z : ℝ ↦ z / ((m + 1).factorial : ℝ)) hd_eq
  have hdiv_lhs : (x i * iteratedDeriv (m + 1) (fun t ↦ (φ k t).ofLp i) 0 +
      ((m + 1 : ℕ) : ℝ) * ∑ r : n, A i r * iteratedDeriv m (fun t ↦ (φ k t).ofLp r) 0) /
      ((m + 1).factorial : ℝ) = x i * taylorVec φ k (m + 1) i + (A *ᵥ taylorVec φ k m) i := by
    rw [add_div, mul_div_assoc]
    refine congrArg₂ (· + ·) rfl ?_
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, mul_div_mul_left _ _ (by positivity), Finset.sum_div]
    simp only [Matrix.mulVec, dotProduct, taylorVec_def]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hdiv_rhs : (∑ s ∈ Finset.range (m + 2),
      ((m + 1).choose s : ℝ) * iteratedDeriv s (lam k) 0 *
        iteratedDeriv (m + 1 - s) (fun t ↦ (φ k t).ofLp i) 0) / ((m + 1).factorial : ℝ) =
      x k * taylorVec φ k (m + 1) i +
        ∑ s ∈ Finset.Ico 1 (m + 2),
          ((iteratedDeriv s (lam k) 0) / (s.factorial : ℝ)) * taylorVec φ k (m + 1 - s) i := by
    rw [Finset.sum_div, Finset.sum_range_eq_add_Ico _ (by omega : 1 ≤ m + 2)]
    congr 1
    · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, hlam0 k,
        Nat.sub_zero, taylorVec_def]; ring
    · refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs_le : s ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hs).2
      have hchoose : ((m + 1).choose s : ℝ) * ((s.factorial : ℝ) *
          ((m + 1 - s).factorial : ℝ)) = ((m + 1).factorial : ℝ) := by
        have hnat : (m + 1).choose s * (s.factorial * (m + 1 - s).factorial) =
            (m + 1).factorial := by
          rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial hs_le
        exact_mod_cast hnat
      simp only [taylorVec_def]
      rw [← hchoose, ← div_div, mul_assoc (((m + 1).choose s : ℝ)),
        mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.choose_pos hs_le).ne'), div_mul_div_comm]
  rw [hdiv_lhs, hdiv_rhs] at hdiv
  have hdiff : (x i - x k) * taylorVec φ k (m + 1) i = -(A *ᵥ taylorVec φ k m) i +
      ∑ s ∈ Finset.Ico 1 (m + 2),
        ((iteratedDeriv s (lam k) 0) / (s.factorial : ℝ)) * taylorVec φ k (m + 1 - s) i := by
    linarith
  have hfinal := congrArg (fun z : ℝ ↦ (x i - x k)⁻¹ * z) hdiff
  rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr (hx.ne hik)), one_mul, mul_add,
    Finset.mul_sum] at hfinal
  rw [hfinal]; congr 1
  · simp only [perturbationStepMatrix_apply, hik, ↓reduceIte, Matrix.mulVec, dotProduct, mul_neg,
      Finset.mul_sum]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · exact Finset.sum_congr rfl fun s _ ↦ by ring

private lemma lemma_support_aux {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (_hconn : (supportGraph A).Connected)
    {x : n → ℝ} (hx : Function.Injective x)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (heig : ∀ (t : ℝ) (k : n),
      pencil (Matrix.diagonal x) A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hlam0 : ∀ k, lam k 0 = x k)
    (hφ0 : ∀ k, (φ k 0).ofLp = Pi.single k 1)
    (k : n) :
    ∀ j : ℕ,
      (vectorSupport (taylorVec φ k j) ⊆ graphBall (supportGraph A) j k) ∧
      (1 ≤ j → ∀ i : n, i ∉ graphBall (supportGraph A) (j - 1) k →
        taylorVec φ k j i = ((perturbationStepMatrix A x k) ^ j) i k) := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases eq_or_ne j 0 with rfl | hj0
    · refine ⟨fun i hi ↦ ?_, fun h1 ↦ by omega⟩
      rw [mem_vectorSupport_iff, taylorVec_zero, hφ0 k] at hi
      dsimp only at hi; rw [Pi.single_apply] at hi
      have hik : i = k := by by_contra hne; simp [hne] at hi
      subst hik; exact self_mem_graphBall (supportGraph A) 0 i
    · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
      have htail0 : ∀ {d : ℕ} {i : n}, j - 1 ≤ d → i ∉ graphBall (supportGraph A) d k →
          ∑ s ∈ Finset.Ico 1 (j + 1),
            ((iteratedDeriv s (lam k) 0) / (s.factorial : ℝ)) *
              ((x i - x k)⁻¹ * taylorVec φ k (j - s) i) = 0 := by
        intro d i hd hi_not
        refine Finset.sum_eq_zero fun s hs ↦ ?_
        have hs_ge : 1 ≤ s := (Finset.mem_Ico.mp hs).1
        have h0 : taylorVec φ k (j - s) i = 0 := by
          by_contra hne
          have hmem := (ih (j - s) (by omega)).1 ((mem_vectorSupport_iff _ _).mpr hne)
          exact hi_not (graphBall_mono (supportGraph A) (by omega) k hmem)
        simp [h0]
      refine ⟨?_, ?_⟩
      · intro i hi; by_contra hi_not
        have hik : i ≠ k := fun h ↦ hi_not (h ▸ self_mem_graphBall (supportGraph A) j k)
        rw [mem_vectorSupport_iff,
          taylorVec_recurrence_of_ne hx hlam hφ heig hlam0 k hj1 hik] at hi
        apply hi
        have hstep0 : (perturbationStepMatrix A x k *ᵥ taylorVec φ k (j - 1)) i = 0 := by
          simp only [Matrix.mulVec, dotProduct, perturbationStepMatrix_apply, hik, ↓reduceIte]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hir : i = r
          · subst hir
            have h0 : taylorVec φ k (j - 1) i = 0 := by
              by_contra hne
              have hmem := (ih (j - 1) (by omega)).1 ((mem_vectorSupport_iff _ _).mpr hne)
              exact hi_not (graphBall_mono (supportGraph A) (by omega) k hmem)
            simp [h0]
          · by_cases hAir : A i r = 0
            · simp [hAir]
            · have hadj := (supportGraph_adj_iff_of_isHermitian hA i r).mpr ⟨hir, hAir⟩
              have hr0 : taylorVec φ k (j - 1) r = 0 := by
                by_contra hne
                have hr_mem := (ih (j - 1) (by omega)).1 ((mem_vectorSupport_iff _ _).mpr hne)
                have hi_mem := adj_mem_graphBall_succ hr_mem hadj
                rw [Nat.sub_add_cancel hj1] at hi_mem; exact hi_not hi_mem
              simp [hr0]
        rw [hstep0, htail0 (by omega) hi_not, add_zero]
      · intro _ i hi_not
        have hik : i ≠ k := fun h ↦ hi_not (h ▸ self_mem_graphBall (supportGraph A) (j - 1) k)
        rw [taylorVec_recurrence_of_ne hx hlam hφ heig hlam0 k hj1 hik,
          htail0 le_rfl hi_not, add_zero]
        have hpow_eq : ((perturbationStepMatrix A x k) ^ j) i k =
            (perturbationStepMatrix A x k * (perturbationStepMatrix A x k) ^ (j - 1)) i k := by
          rw [← pow_succ', Nat.sub_add_cancel hj1]
        rw [hpow_eq, Matrix.mulVec, Matrix.mul_apply, dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hCr : perturbationStepMatrix A x k i r = 0
        · simp [hCr]
        · have hAir : A i r ≠ 0 := fun h0 ↦ hCr (by simp [perturbationStepMatrix_apply, h0])
          rcases eq_or_ne j 1 with rfl | hj2
          · simp [taylorVec_zero_eq_single A x hφ0 k r]
          · have hr_not : r ∉ graphBall (supportGraph A) (j - 2) k := by
              by_cases hir : i = r
              · subst hir
                exact fun hmem ↦ hi_not (graphBall_mono (supportGraph A) (by omega) k hmem)
              · have hadj := (supportGraph_adj_iff_of_isHermitian hA i r).mpr ⟨hir, hAir⟩
                intro hr_mem
                have hi_mem := adj_mem_graphBall_succ hr_mem hadj
                rw [show j - 2 + 1 = j - 1 by omega] at hi_mem; exact hi_not hi_mem
            rw [(ih (j - 1) (by omega)).2 (by omega) r (by simpa [Nat.sub_sub] using hr_not)]

/-- For a normalized analytic eigenbasis `(lam, φ)` of `H_t(diag(x), A)` with `A` real
symmetric, `supp(A)` connected, and `x` injective, the `j`-th Taylor coefficient vector
`φ_k^{(j)}` has support inside the closed graph ball `B_j(k)` in `supp(A)`. -/
theorem taylorVec_vectorSupport_subset_graphBall {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hconn : (supportGraph A).Connected)
    {x : n → ℝ} (hx : Function.Injective x)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (heig : ∀ (t : ℝ) (k : n),
      pencil (Matrix.diagonal x) A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hlam0 : ∀ k, lam k 0 = x k)
    (hφ0 : ∀ k, (φ k 0).ofLp = Pi.single k 1)
    (k : n) (j : ℕ) :
    vectorSupport (taylorVec φ k j) ⊆ graphBall (supportGraph A) j k :=
  (lemma_support_aux hA hconn hx hlam hφ heig hlam0 hφ0 k j).1

/-- For a normalized analytic eigenbasis `(lam, φ)` of `H_t(diag(x), A)` (`A` real symmetric,
`supp(A)` connected, `x` injective), `j ≥ 1`, and `i ∉ B_{j-1}(k)` in `supp(A)`,
`taylorVec φ k j i` equals `(C ^ j)(i, k)` where `C = -(diag(x) - x_k I)^+ A`. -/
theorem taylorVec_eq_pow_perturbationStepMatrix {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hconn : (supportGraph A).Connected)
    {x : n → ℝ} (hx : Function.Injective x)
    {lam : n → ℝ → ℝ} {φ : n → ℝ → EuclideanSpace ℝ n}
    (hlam : ∀ k, AnalyticOnNhd ℝ (lam k) Set.univ)
    (hφ : ∀ k, AnalyticOnNhd ℝ (φ k) Set.univ)
    (heig : ∀ (t : ℝ) (k : n),
      pencil (Matrix.diagonal x) A t *ᵥ (φ k t).ofLp = lam k t • (φ k t).ofLp)
    (hlam0 : ∀ k, lam k 0 = x k)
    (hφ0 : ∀ k, (φ k 0).ofLp = Pi.single k 1)
    (k : n) {j : ℕ} (hj : 1 ≤ j) {i : n}
    (hi : i ∉ graphBall (supportGraph A) (j - 1) k) :
    taylorVec φ k j i = ((perturbationStepMatrix A x k) ^ j) i k :=
  (lemma_support_aux hA hconn hx hlam hφ heig hlam0 hφ0 k j).2 hj i hi

end PerturbativeSupport

/-! ### Proposition 2.5: Rational Symmetric Matrix with Algebraically Independent Diagonal -/

section AlgebraicIndependentDiagonal

private def walkWeight {n : Type*} {G : SimpleGraph n} (M : Matrix n n ℝ) :
    ∀ {u v : n}, G.Walk u v → ℝ
  | _, _, .nil => 1
  | u, _, .cons (v := w) _ q => M u w * walkWeight M q

private def walkRatWeight {n : Type*} {G : SimpleGraph n} (qA : n → n → ℚ) :
    ∀ {u v : n}, G.Walk u v → ℚ
  | _, _, .nil => 1
  | u, _, .cons (v := w) _ q => qA u w * walkRatWeight qA q

private lemma walkRatWeight_cast {n : Type*} {G : SimpleGraph n}
    {qA : n → n → ℚ} {A : Matrix n n ℝ} (hq : ∀ i j, (qA i j : ℝ) = A i j)
    {u v : n} (p : G.Walk u v) :
    (walkRatWeight qA p : ℝ) = walkWeight A p := by
  induction p with
  | nil => simp [walkRatWeight, walkWeight]
  | @cons u w v _ q ih => simp [walkRatWeight, walkWeight, hq u w, ih]

private lemma walkRatWeight_ne_zero {n : Type*} {A : Matrix n n ℝ}
    {qA : n → n → ℚ} (hq : ∀ i j, (qA i j : ℝ) = A i j)
    {u v : n} (p : (supportGraph A).Walk u v) :
    walkRatWeight qA p ≠ 0 := by
  induction p with
  | nil => simp [walkRatWeight]
  | @cons u w v hadj q ih =>
    simp only [walkRatWeight, ne_eq, mul_eq_zero, not_or]
    have hAuw : A u w ≠ 0 := ((supportGraph_adj_iff A u w).mp hadj).2.2
    exact ⟨fun h0 ↦ hAuw (by rw [← hq u w, h0, Rat.cast_zero]), ih⟩

private lemma pow_perturbationStepMatrix_eq_zero_of_dist_gt {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hconn : (supportGraph A).Connected)
    (x : n → ℝ) (k : n) :
    ∀ (m : ℕ) (u v : n), m < (supportGraph A).dist u v →
      ((perturbationStepMatrix A x k) ^ m) u v = 0 := by
  intro m; induction m with
  | zero =>
    intro u v hlt; rw [pow_zero, Matrix.one_apply]
    split_ifs with huv
    · subst huv; simp at hlt
    · rfl
  | succ m ih =>
    intro u v hlt; rw [pow_succ', Matrix.mul_apply]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases hCw : perturbationStepMatrix A x k u w = 0
    · simp [hCw]
    · have hAuw : A u w ≠ 0 := fun h0 ↦ hCw (by simp [perturbationStepMatrix_apply, h0])
      have hdist_uw : (supportGraph A).dist u w ≤ 1 := by
        by_cases huw : u = w
        · subst huw; simp
        · have hadj := (supportGraph_adj_iff_of_isHermitian hA u w).mpr ⟨huw, hAuw⟩
          rw [dist_eq_one_iff_adj.mpr hadj]
      have htri := (hconn u w).dist_triangle_left v
      rw [ih w v (by omega), mul_zero]

private lemma finite_walk_length_eq {n : Type*} [Finite n] (G : SimpleGraph n) :
    ∀ (m : ℕ) (u v : n), Finite {p : G.Walk u v // p.length = m}
  | 0, u, v => Finite.of_injective (f := fun _ : {p : G.Walk u v // p.length = 0} ↦ ())
      (by rintro ⟨_ | _, hp₁⟩ ⟨_ | _, hp₂⟩ _ <;> simp at hp₁ hp₂ ⊢)
  | m + 1, u, v => by
      have : ∀ w : {w : n // G.Adj u w}, Finite {q : G.Walk w.1 v // q.length = m} :=
        fun w ↦ finite_walk_length_eq G m w.1 v
      refine Finite.of_injective
        (f := fun p : {p : G.Walk u v // p.length = m + 1} ↦
          match p with | ⟨.cons (v := w) h q, hp⟩ => (⟨⟨w, h⟩, ⟨q, by simpa using hp⟩⟩ :
            Σ (w : {w : n // G.Adj u w}), {q : G.Walk w.1 v // q.length = m})) ?_
      rintro ⟨_ | ⟨h₁, q₁⟩, hp₁⟩ ⟨_ | ⟨h₂, q₂⟩, hp₂⟩ heq
      · simp only [Walk.length_nil] at hp₁; omega
      · simp only [Walk.length_nil] at hp₁; omega
      · simp only [Walk.length_nil] at hp₂; omega
      · simp only [Sigma.mk.injEq, Subtype.mk.injEq] at heq
        obtain ⟨rfl, hq⟩ := heq; cases Subtype.ext_iff.mp (eq_of_heq hq); rfl

private local instance (priority := high) instFintypeWalkLength {n : Type*} [Finite n]
    (G : SimpleGraph n) (m : ℕ) (u v : n) : Fintype {p : G.Walk u v // p.length = m} :=
  @Fintype.ofFinite _ (finite_walk_length_eq G m u v)

private lemma pow_perturbationStepMatrix_eq_sum_walks {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hconn : (supportGraph A).Connected)
    (x : n → ℝ) (k : n) :
    ∀ (m : ℕ) (u v : n), (supportGraph A).dist u v = m →
      ((perturbationStepMatrix A x k) ^ m) u v =
        ∑ p : {p : (supportGraph A).Walk u v // p.length = m},
          walkWeight (perturbationStepMatrix A x k) p.1 := by
  classical
  intro m; induction m with
  | zero =>
    intro u v hdist
    have huv : u = v :=
      ((supportGraph A).dist_eq_zero_iff_eq_or_not_reachable.mp hdist).resolve_right
        (not_not.mpr (hconn u v))
    subst huv; rw [pow_zero, Matrix.one_apply_eq, Finset.sum_eq_single ⟨.nil, rfl⟩]
    · rfl
    · rintro ⟨p, hp⟩ _ hne; exfalso; apply hne
      cases p with
      | nil => rfl
      | cons _ _ => simp only [Walk.length_cons, Nat.add_eq_zero_iff, one_ne_zero, and_false] at hp
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  | succ m ih =>
    intro u v hdist; rw [pow_succ', Matrix.mul_apply]
    let e : (Σ (w : {w : n // (supportGraph A).Adj u w}),
        {q : (supportGraph A).Walk w.1 v // q.length = m}) ≃
        {p : (supportGraph A).Walk u v // p.length = m + 1} :=
      { toFun := fun ⟨⟨w, hadj⟩, ⟨q, hq⟩⟩ ↦ ⟨.cons hadj q, by simp [hq]⟩
        invFun := fun ⟨p, hp⟩ ↦ match p, hp with
          | .cons (v := w) hadj q, hp => ⟨⟨w, hadj⟩, ⟨q, by simpa using hp⟩⟩
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨p, hp⟩ ↦ by
          cases p with
          | nil => simp only [Walk.length_nil] at hp; exact absurd hp (Nat.zero_ne_add_one m)
          | cons _ _ => rfl }
    conv_rhs => rw [← Equiv.sum_comp e, Fintype.sum_sigma]
    have hlhs_eq : ∑ w : n, perturbationStepMatrix A x k u w *
        ((perturbationStepMatrix A x k) ^ m) w v =
        ∑ w : {w : n // (supportGraph A).Adj u w},
          perturbationStepMatrix A x k u w.1 * ((perturbationStepMatrix A x k) ^ m) w.1 v := by
      symm
      rw [← Finset.sum_subtype (Finset.univ.filter fun w ↦ (supportGraph A).Adj u w)
        (fun w ↦ by simp)
        (fun w ↦ perturbationStepMatrix A x k u w * ((perturbationStepMatrix A x k) ^ m) w v)]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun w _ hw_not ↦ ?_
      have hadj_not : ¬ (supportGraph A).Adj u w := by simpa using hw_not
      by_cases huw : u = w
      · subst huw
        rw [pow_perturbationStepMatrix_eq_zero_of_dist_gt hA hconn x k m u v (by omega), mul_zero]
      · have hAuw : A u w = 0 := by
          by_contra hne
          exact hadj_not ((supportGraph_adj_iff_of_isHermitian hA u w).mpr ⟨huw, hne⟩)
        simp [perturbationStepMatrix_apply, hAuw]
    rw [hlhs_eq]
    refine Finset.sum_congr rfl fun ⟨w, hadj⟩ _ ↦ ?_
    have htri : m + 1 ≤ 1 + (supportGraph A).dist w v := by
      have h1 := (hconn u w).dist_triangle_left v
      rw [hdist, dist_eq_one_iff_adj.mpr hadj] at h1; exact h1
    by_cases hdist_wv : (supportGraph A).dist w v = m
    · rw [ih w v hdist_wv, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ⟨q, hq⟩ _ ↦ by simp [e, walkWeight]
    · have hgt : m < (supportGraph A).dist w v := by omega
      rw [pow_perturbationStepMatrix_eq_zero_of_dist_gt hA hconn x k m w v hgt, mul_zero]
      symm; refine Finset.sum_eq_zero fun ⟨q, hq⟩ _ ↦ ?_
      have hd : (supportGraph A).dist w v ≤ q.length := (supportGraph A).dist_le q
      omega

private lemma walkWeight_perturbationStepMatrix_eq {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : n → ℝ) (k : n) :
    ∀ {u : n} (p : (supportGraph A).Walk u k), p.IsPath →
      p.support.dropLast.toFinset ⊆ Finset.univ.erase k ∧
      (p.support.dropLast.toFinset).card = p.length ∧
      walkWeight (perturbationStepMatrix A x k) p =
        walkWeight A p * ∏ r ∈ p.support.dropLast.toFinset, (x k - x r)⁻¹ := by
  intro u p hp; induction p with
  | nil => simp [walkWeight]
  | @cons u w k hadj q ih =>
    have hu_not_q : u ∉ q.support := (List.nodup_cons.mp hp.support_nodup).1
    have hdrop : (Walk.cons hadj q).support.dropLast = u :: q.support.dropLast := by
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q)]
    have huk : u ≠ k := fun h ↦ hu_not_q (h ▸ q.end_mem_support)
    have hu_not_drop : u ∉ q.support.dropLast := fun h ↦ hu_not_q (List.dropLast_subset _ h)
    obtain ⟨hsub, hcard, hweight⟩ := ih hp.of_cons
    rw [hdrop, List.toFinset_cons]
    refine ⟨?_, ?_, ?_⟩
    · intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact Finset.mem_erase.mpr ⟨huk, Finset.mem_univ _⟩
      · exact hsub hr'
    · rw [Finset.card_insert_of_notMem (by simpa using hu_not_drop), hcard, Walk.length_cons]
    · rw [Finset.prod_insert (by simpa using hu_not_drop)]
      simp only [walkWeight, perturbationStepMatrix_apply, huk, ↓reduceIte, hweight]
      have hsign : -((x u - x k)⁻¹) = (x k - x u)⁻¹ := by rw [← inv_neg]; congr 1; ring
      rw [hsign]; ring

private lemma dist_le_length_of_mem_support {n : Type*} {G : SimpleGraph n} :
    ∀ {u v r : n} (p : G.Walk u v), r ∈ p.support → G.dist r v ≤ p.length := by
  intro u v r p hr; induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hr; subst hr; simp
  | @cons u w v hadj q ih =>
    rw [Walk.support_cons, List.mem_cons] at hr
    rcases hr with rfl | hr'
    · exact G.dist_le (.cons hadj q)
    · exact le_trans (ih hr') (by simp)

private lemma support_toFinset_eq_insert_dropLast {n : Type*} [DecidableEq n]
    {G : SimpleGraph n} {a k : n} (p : G.Walk a k) :
    p.support.toFinset = insert k p.support.dropLast.toFinset := by
  have hcons : p.support = p.support.dropLast ++ [p.support.getLast (Walk.support_ne_nil p)] :=
    (List.dropLast_append_getLast (Walk.support_ne_nil p)).symm
  rw [Walk.getLast_support] at hcons
  ext z; simp only [List.mem_toFinset, Finset.mem_insert]
  nth_rw 1 [hcons]; simp only [List.mem_append, List.mem_singleton]; tauto

private lemma shortest_walk_eq_of_dropLast_toFinset_eq {n : Type*} [DecidableEq n]
    {G : SimpleGraph n} (k : n) :
    ∀ {u : n} (p₁ p₂ : G.Walk u k),
      p₁.length = G.dist u k → p₂.length = G.dist u k →
      p₁.support.dropLast.toFinset = p₂.support.dropLast.toFinset →
      p₁ = p₂ := by
  intro u p₁; induction p₁ with
  | nil => intro p₂ hp₁ hp₂ _; cases p₂ with | nil => rfl | cons _ _ => simp at hp₁ hp₂
  | @cons u w₁ k h₁ q₁ ih =>
    intro p₂ hp₁ hp₂ hset; cases p₂ with
    | nil => simp at hp₁ hp₂
    | @cons _ w₂ _ h₂ q₂ =>
      have hpath₁ : (Walk.cons h₁ q₁).IsPath := Walk.isPath_of_length_eq_dist _ hp₁
      have hpath₂ : (Walk.cons h₂ q₂).IsPath := Walk.isPath_of_length_eq_dist _ hp₂
      have hq₁_dist : q₁.length = G.dist w₁ k := by
        apply le_antisymm _ (G.dist_le q₁)
        have htri := h₁.reachable.dist_triangle_left k
        rw [← hp₁, Walk.length_cons, dist_eq_one_iff_adj.mpr h₁] at htri; omega
      have hq₂_dist : q₂.length = G.dist w₂ k := by
        apply le_antisymm _ (G.dist_le q₂)
        have htri := h₂.reachable.dist_triangle_left k
        rw [← hp₂, Walk.length_cons, dist_eq_one_iff_adj.mpr h₂] at htri; omega
      have hsup_eq : (Walk.cons h₁ q₁).support.toFinset = (Walk.cons h₂ q₂).support.toFinset := by
        rw [support_toFinset_eq_insert_dropLast, support_toFinset_eq_insert_dropLast, hset]
      have hw₁_mem : w₁ ∈ q₂.support := by
        have hw₁_in : w₁ ∈ (Walk.cons h₁ q₁).support.toFinset := by simp [Walk.support_cons]
        rw [hsup_eq, List.mem_toFinset, Walk.support_cons, List.mem_cons] at hw₁_in
        exact hw₁_in.resolve_left (G.ne_of_adj h₁).symm
      have hw_eq : w₁ = w₂ := by
        by_contra hw_ne; cases q₂ with
        | nil => simp only [Walk.support_nil, List.mem_singleton] at hw₁_mem; exact hw_ne hw₁_mem
        | @cons _ w₂' _ h₂' q₂' =>
          rw [Walk.support_cons, List.mem_cons] at hw₁_mem
          have hd_le := dist_le_length_of_mem_support q₂' (hw₁_mem.resolve_left hw_ne)
          have htri := h₁.reachable.dist_triangle_left k
          rw [dist_eq_one_iff_adj.mpr h₁, ← hp₂] at htri; simp at htri hd_le; omega
      subst hw_eq
      rw [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q₁),
        Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil q₂),
        List.toFinset_cons, List.toFinset_cons] at hset
      have hnot : ∀ {w' : n} {h' : G.Adj u w'} {q' : G.Walk w' k},
          (Walk.cons h' q').IsPath → u ∉ q'.support.dropLast.toFinset := fun hp h ↦
        (List.nodup_cons.mp hp.support_nodup).1 (List.dropLast_subset _ (List.mem_toFinset.mp h))
      have hset' : q₁.support.dropLast.toFinset = q₂.support.dropLast.toFinset := by
        ext z; by_cases hzu : z = u
        · subst hzu; simp [hnot hpath₁, hnot hpath₂]
        · simpa [hzu] using Finset.ext_iff.mp hset z
      have hq_eq : q₁ = q₂ := ih q₂ hq₁_dist hq₂_dist hset'; subst hq_eq; rfl

/-- If `A` is a real symmetric matrix with rational entries and connected support graph `supp(A)`,
and `x : n → ℝ` is algebraically independent over `ℚ`, then `(A, diag(x))` is a good pair. -/
theorem isGoodPair_of_algebraicIndependent_diagonal {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsHermitian) (hArat : ∀ i j, ∃ q : ℚ, (q : ℝ) = A i j)
    (hconn : (supportGraph A).Connected) {x : n → ℝ} (hx_ind : AlgebraicIndependent ℚ x) :
    IsGoodPair A (Matrix.diagonal x) := by
  rw [isGoodPair_swap_iff]
  have hx_inj : Function.Injective x := hx_ind.injective
  obtain ⟨lam, φ, hlam, hφ, horth, heig, hlam0, hφ0⟩ :=
    exists_normalized_analytic_eigenbasis_diagonal hA hx_inj
  have hsimp0 : HasSimpleEigenvalues (pencil (Matrix.diagonal x) A 0) :=
    hasSimpleEigenvalues_of_orthonormal_injective (horth 0) (heig 0)
      (fun k k' heq ↦ hx_inj (by simpa [hlam0] using heq))
  choose qA hqA using hArat
  have hφ_ne : ∀ k i : n, ∃ t₀ : ℝ, (φ k t₀).ofLp i ≠ 0 := by
    intro k i; let G := supportGraph A; let j := G.dist i k
    have htaylor_ne : taylorVec φ k j i ≠ 0 := by
      rcases eq_or_ne j 0 with hj0 | hj0
      · have hik : i = k :=
          (G.dist_eq_zero_iff_eq_or_not_reachable.mp hj0).resolve_right (not_not.mpr (hconn i k))
        rw [hj0, hik, taylorVec_zero_eq_single A x hφ0 k k, pow_zero, Matrix.one_apply_eq]
        exact one_ne_zero
      · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hj0
        have hi_not : i ∉ graphBall G (j - 1) k := by
          rw [mem_graphBall_iff_dist_of_connected hconn, G.dist_comm]; omega
        rw [taylorVec_eq_pow_perturbationStepMatrix
          hA hconn hx_inj hlam hφ heig hlam0 hφ0 k hj1 hi_not,
          pow_perturbationStepMatrix_eq_sum_walks hA hconn x k j i k rfl]
        intro hsum_zero
        let S : {p : G.Walk i k // p.length = j} → Finset n := fun p ↦ p.1.support.dropLast.toFinset
        let R : MvPolynomial n ℚ := ∑ p : {p : G.Walk i k // p.length = j},
          MvPolynomial.C (walkRatWeight qA p.1) *
            ∏ r ∈ (Finset.univ.erase k) \ S p, (MvPolynomial.X k - MvPolynomial.X r)
        let denom : ℝ := ∏ r ∈ Finset.univ.erase k, (x k - x r)
        have haeval_R : MvPolynomial.aeval x R = 0 := by
          have haeval_eq : MvPolynomial.aeval x R =
              denom * ∑ p : {p : G.Walk i k // p.length = j},
                walkWeight (perturbationStepMatrix A x k) p.1 := by
            simp only [R, map_sum, map_mul, map_prod, map_sub, MvPolynomial.aeval_C,
              MvPolynomial.aeval_X]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
            obtain ⟨hsub, _, hweight⟩ := walkWeight_perturbationStepMatrix_eq A x k p.1
              (Walk.isPath_of_length_eq_dist p.1 p.2)
            change (walkRatWeight qA p.1 : ℝ) * _ = _
            rw [hweight, walkRatWeight_cast hqA p.1]
            have hprod_split : denom =
                (∏ r ∈ S p, (x k - x r)) * ∏ r ∈ (Finset.univ.erase k) \ S p, (x k - x r) :=
              (Finset.prod_sdiff hsub).symm.trans (mul_comm _ _)
            have hprod_ne : ∏ r ∈ S p, (x k - x r) ≠ 0 :=
              Finset.prod_ne_zero_iff.mpr fun r hr ↦
                sub_ne_zero.mpr (hx_inj.ne (Finset.ne_of_mem_erase (hsub hr)).symm)
            calc (walkWeight A p.1 : ℝ) * ∏ r ∈ (Finset.univ.erase k) \ S p, (x k - x r)
                = ((∏ r ∈ S p, (x k - x r)) * (∏ r ∈ S p, (x k - x r))⁻¹) *
                    ((walkWeight A p.1 : ℝ) * ∏ r ∈ (Finset.univ.erase k) \ S p, (x k - x r)) := by
                  rw [mul_inv_cancel₀ hprod_ne, one_mul]
              _ = denom * (walkWeight A p.1 * ∏ r ∈ S p, (x k - x r)⁻¹) := by
                  rw [hprod_split, Finset.prod_inv_distrib]; ring
          rw [haeval_eq, hsum_zero, mul_zero]
        have hR_zero : R = 0 := algebraicIndependent_iff.mp hx_ind R haeval_R
        obtain ⟨p₀, hp₀_len⟩ := hconn.exists_walk_length_eq_dist i k
        let p₀' : {p : G.Walk i k // p.length = j} := ⟨p₀, hp₀_len⟩
        let ev : n → ℚ := fun r ↦ if r ∈ p₀.support.toFinset then 1 else 0
        have hev_k : ev k = 1 := by simp [ev, p₀.end_mem_support]
        have hev_erase : ∀ r ∈ Finset.univ.erase k,
            ev k - ev r = if r ∈ S p₀' then 0 else 1 := by
          intro r hr; rw [hev_k]
          simp only [ev, support_toFinset_eq_insert_dropLast p₀, Finset.mem_insert,
            Finset.ne_of_mem_erase hr, false_or, S, p₀']
          split_ifs <;> norm_num
        have heval_R : MvPolynomial.eval ev R = walkRatWeight qA p₀ := by
          simp only [R, map_sum, map_mul, map_prod, map_sub, MvPolynomial.eval_C,
            MvPolynomial.eval_X]
          rw [Finset.sum_eq_single p₀']
          · have hprod1 : ∏ r ∈ (Finset.univ.erase k) \ S p₀', (ev k - ev r) = 1 :=
              Finset.prod_eq_one fun r hr ↦ by
                rw [Finset.mem_sdiff] at hr
                rw [hev_erase r hr.1, ite_eq_right_iff.mpr fun h ↦ absurd h hr.2]
            rw [hprod1, mul_one]
          · intro p _ hp_ne
            obtain ⟨_, hcard_p, _⟩ := walkWeight_perturbationStepMatrix_eq A x k p.1
              (Walk.isPath_of_length_eq_dist p.1 p.2)
            obtain ⟨hsub₀, hcard₀, _⟩ := walkWeight_perturbationStepMatrix_eq A x k p₀
              (Walk.isPath_of_length_eq_dist p₀ hp₀_len)
            have hS_ne : S p ≠ S p₀' := fun hSeq ↦ hp_ne (Subtype.ext
              (shortest_walk_eq_of_dropLast_toFinset_eq k p.1 p₀ p.2 hp₀_len hSeq))
            have hnot_sub : ¬ S p₀' ⊆ S p := fun hsub ↦
              hS_ne (Finset.eq_of_subset_of_card_le hsub (by rw [hcard_p, hcard₀, p.2, p₀'.2])).symm
            obtain ⟨r₀, hr₀_in, hr₀_not⟩ := Finset.not_subset.mp hnot_sub
            have hprod0 : ∏ r ∈ (Finset.univ.erase k) \ S p, (ev k - ev r) = 0 :=
              Finset.prod_eq_zero (Finset.mem_sdiff.mpr ⟨hsub₀ hr₀_in, hr₀_not⟩)
                (by rw [hev_erase r₀ (hsub₀ hr₀_in), ite_eq_left_iff.mpr fun h ↦ absurd hr₀_in h])
            rw [hprod0, mul_zero]
          · intro hmem; exact absurd (Finset.mem_univ p₀') hmem
        rw [hR_zero, map_zero] at heval_R; exact walkRatWeight_ne_zero hqA p₀ heval_R.symm
    by_contra hall0; push Not at hall0
    exact htaylor_ne (by simp [taylorVec_def, (funext hall0 : (fun t ↦ (φ k t).ofLp i) = 0)])
  exact goodPair_of_cofinite_branches horth heig
    (fun k k' hkk' ↦ eventually_cofinite_eigenvalue_ne (diagonal_isHermitian x) hA hlam horth heig
      ⟨0, by simpa [hlam0] using hx_inj.ne hkk'⟩)
    (fun k i ↦ eventually_cofinite_eigenvector_entry_ne (diagonal_isHermitian x) hA hlam hφ horth
      heig ⟨0, hsimp0⟩ (hφ_ne k i))

end AlgebraicIndependentDiagonal

end
end Papers.arxiv_2512_00278
