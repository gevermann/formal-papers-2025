module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Tian, "Random Operator-Valued Kernels
   and Moment Dilations", arXiv:2508.10321, https://arxiv.org/abs/2508.10321v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Definitions for Random Operator-Valued Kernels and Moment Dilations

This module formalizes the core definitions of Sections 1–3 of James Tian,
*Random Operator-Valued Kernels and Moment Dilations* (`arXiv:2508.10321v1`):

* `Papers.arxiv_2508_10321.IsPDKernel`: deterministic operator-valued positive definite
  kernels `K : X → X → (H →L[ℂ] H)` (`pd(X, H)`, eq. (2.1)), together with the equivalence
  `Papers.arxiv_2508_10321.isPDKernel_iff_matrixPosSemidef` connecting `IsPDKernel K` to
  Mathlib's `(Matrix.of K).PosSemidef` for `RKHS.OfKernel`.
* `Papers.arxiv_2508_10321.IsRandomPDKernel`: random operator-valued positive definite kernels
  `k : Ω → X → X → (H →L[ℂ] H)` (`rpd(Ω, X, H)`, Definition 1, eq. (2.2)), convex cone
  operations, deterministic embedding, and pathwise positivity criteria.
* `Papers.arxiv_2508_10321.meanKernel`: the Bochner expectation kernel `𝔼[k(·, s, t)]`
  (eq. (2.3)).
* `Papers.arxiv_2508_10321.IsTraceClass`: trace-class membership on a complex Hilbert space via
  `TauCeti.OperatorIdealFamily.traceClass`.
* `Papers.arxiv_2508_10321.momentKernel` and `Papers.arxiv_2508_10321.shiftKernel`: the
  mean-square moment kernel `K(m, n) = 𝔼[A^{*m} A^n]` (eq. (3.1)) and its shift `K(m + 1, n + 1)`.
* `Papers.arxiv_2508_10321.AdmitsMomentDilation`: existence of a filtered unitary moment dilation
  `(𝒦, W, U, P)` (Definition 7, eq. (3.2)) and its first-moment corollary `𝔼[A^n] = W^* P U^n W`.
-/

public section

namespace Papers.arxiv_2508_10321

open ComplexConjugate ContinuousLinearMap Filter InnerProductSpace MeasureTheory
open scoped ComplexOrder ENNReal InnerProductSpace

universe u v w

section DeterministicKernels

variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator-valued kernel `K : X → X → (H →L[ℂ] H)` is **positive definite** (`K ∈ pd(X, H)`,
eq. (2.1)) if all finite Gram forms `∑ i, ∑ j, ⟪a i, K (s i) (s j) (a j)⟫_ℂ` are nonnegative in
`ComplexOrder` (i.e., real and nonnegative). -/
@[expose] def IsPDKernel (K : X → X → (H →L[ℂ] H)) : Prop :=
  ∀ (n : ℕ) (s : Fin n → X) (a : Fin n → H),
    (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ

omit [CompleteSpace H] in
/-- Unfolding characterization of `IsPDKernel`. -/
theorem isPDKernel_def (K : X → X → (H →L[ℂ] H)) :
    IsPDKernel K ↔
      ∀ (n : ℕ) (s : Fin n → X) (a : Fin n → H),
        (0 : ℂ) ≤ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ :=
  Iff.rfl

omit [CompleteSpace H] in
/-- Diagonal quadratic forms of a positive definite kernel are real and nonnegative. -/
theorem IsPDKernel.inner_diag_nonneg {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    (s : X) (a : H) : (0 : ℂ) ≤ ⟪a, K s s a⟫_ℂ := by
  simpa using hK 1 (fun _ ↦ s) (fun _ ↦ a)

/-- Every positive definite operator-valued kernel is Hermitian: `adjoint (K s t) = K t s`. -/
theorem IsPDKernel.isHermitian_matrix {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K) :
    (Matrix.of K).IsHermitian := by
  refine Matrix.ext fun s t ↦ ?_
  rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, star_eq_adjoint]
  symm
  refine (ContinuousLinearMap.eq_adjoint_iff (K s t) (K t s)).2 fun a b ↦ ?_
  have h1 : (0 : ℂ) ≤ ⟪a, K s s a⟫_ℂ := hK.inner_diag_nonneg s a
  have h2 : (0 : ℂ) ≤ ⟪b, K t t b⟫_ℂ := hK.inner_diag_nonneg t b
  have h1_im : (⟪a, K s s a⟫_ℂ).im = 0 := (Complex.nonneg_iff.1 h1).2.symm
  have h2_im : (⟪b, K t t b⟫_ℂ).im = 0 := (Complex.nonneg_iff.1 h2).2.symm
  have hsum1 := hK 2 ![s, t] ![a, b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum1
  have him1 : (⟪a, K s t b⟫_ℂ).im + (⟪b, K t s a⟫_ℂ).im = 0 := by
    have h0 := (Complex.nonneg_iff.1 hsum1).2.symm
    simp only [Complex.add_im] at h0
    linarith
  have hsumI := hK 2 ![s, t] ![a, Complex.I • b]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
    inner_smul_right, inner_smul_left] at hsumI
  have himI : (⟪a, K s t b⟫_ℂ).re - (⟪b, K t s a⟫_ℂ).re = 0 := by
    have h0 := (Complex.nonneg_iff.1 hsumI).2.symm
    simp at h0
    linarith
  have hconj_eq : conj ⟪b, K s t a⟫_ℂ = ⟪a, K t s b⟫_ℂ := by
    have h1_im' : (⟪b, K s s b⟫_ℂ).im = 0 :=
      (Complex.nonneg_iff.1 (hK.inner_diag_nonneg s b)).2.symm
    have h2_im' : (⟪a, K t t a⟫_ℂ).im = 0 :=
      (Complex.nonneg_iff.1 (hK.inner_diag_nonneg t a)).2.symm
    have hsum1' := hK 2 ![s, t] ![b, a]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hsum1'
    have him1' : (⟪b, K s t a⟫_ℂ).im + (⟪a, K t s b⟫_ℂ).im = 0 := by
      have h0 := (Complex.nonneg_iff.1 hsum1').2.symm
      simp only [Complex.add_im] at h0
      linarith
    have hsumI' := hK 2 ![s, t] ![b, Complex.I • a]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_smul,
      inner_smul_right, inner_smul_left] at hsumI'
    have himI' : (⟪b, K s t a⟫_ℂ).re - (⟪a, K t s b⟫_ℂ).re = 0 := by
      have h0 := (Complex.nonneg_iff.1 hsumI').2.symm
      simp at h0
      linarith
    apply Complex.ext
    · simp only [Complex.conj_re]
      linarith
    · simp only [Complex.conj_im]
      linarith
  rw [← inner_conj_symm, hconj_eq]

/-- **Equivalence with Mathlib's `Matrix.PosSemidef`**: `IsPDKernel K` holds if and only if
`Matrix.of K` is positive semidefinite in the sense of
`Mathlib.Analysis.InnerProductSpace.Reproducing`. -/
theorem isPDKernel_iff_matrixPosSemidef {K : X → X → (H →L[ℂ] H)} :
    IsPDKernel K ↔ (Matrix.of K).PosSemidef := by
  classical
  constructor
  · intro hK
    have hHerm := hK.isHermitian_matrix
    refine (RKHS.posSemidef_iff_re_sum_kernel' (K := Matrix.of K)).2 ⟨hHerm, fun vv ↦ ?_⟩
    set n := vv.support.card
    let e : Fin n ≃ vv.support := vv.support.equivFin.symm
    let s : Fin n → X := fun i ↦ (e i).1
    let a : Fin n → H := fun i ↦ vv (s i)
    have hsum_eq :
        vv.sum (fun x w ↦ vv.sum fun x' w' ↦ ⟪Matrix.of K x' x w, w'⟫_ℂ) =
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
      simp only [Finsupp.sum]
      rw [← Finset.sum_coe_sort vv.support, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_coe_sort vv.support, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hadj : adjoint (K (s j) (s i)) = K (s i) (s j) := by
        have := congrFun (congrFun hHerm (s i)) (s j)
        simpa [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint] using this
      rw [Matrix.of_apply, ← adjoint_inner_right, hadj]
    rw [RCLike.re_to_complex, hsum_eq]
    exact (Complex.nonneg_iff.1 (hK n s a)).1
  · intro hPos n s a
    let vv : X →₀ H := ∑ i : Fin n, Finsupp.single (s i) (a i)
    let S : Finset X := Finset.univ.image s
    have hvv_apply (x : X) : vv x = ∑ i : Fin n, if s i = x then a i else 0 := by
      simp [vv, Finsupp.single_apply]
    have hsupp : vv.support ⊆ S := by
      intro x hx
      rw [Finsupp.mem_support_iff] at hx
      by_contra hnot
      apply hx
      rw [hvv_apply]
      refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun hsi ↦ ?_
      exact absurd (hsi ▸ Finset.mem_image_of_mem s (Finset.mem_univ i)) hnot
    have hre_nonneg := hPos.re_sum_kernel' vv
    have hquad :
        vv.sum (fun x w ↦ vv.sum fun x' w' ↦ ⟪Matrix.of K x' x w, w'⟫_ℂ) =
          ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
      rw [Finsupp.sum_of_support_subset vv hsupp _ (fun x _ ↦ by simp)]
      have hinner_sub (x : X) :
          vv.sum (fun x' w' ↦ ⟪Matrix.of K x' x (vv x), w'⟫_ℂ) =
            ∑ x' ∈ S, ⟪Matrix.of K x' x (vv x), vv x'⟫_ℂ :=
        Finsupp.sum_of_support_subset vv hsupp _ (fun x' _ ↦ by simp)
      simp_rw [hinner_sub, hvv_apply, map_sum, sum_inner, inner_sum]
      simp_rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin n)))]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hsi : s i ∈ S := Finset.mem_image_of_mem s (Finset.mem_univ i)
      have hsj : s j ∈ S := Finset.mem_image_of_mem s (Finset.mem_univ j)
      rw [Finset.sum_eq_single (s i)
        (fun x _ hx ↦ by simp [Ne.symm hx]) (fun hnot ↦ absurd hsi hnot)]
      rw [Finset.sum_eq_single (s j)
        (fun x' _ hx' ↦ by simp [Ne.symm hx']) (fun hnot ↦ absurd hsj hnot)]
      simp only [↓reduceIte, Matrix.of_apply]
      have hadj : adjoint (K (s j) (s i)) = K (s i) (s j) := by
        have := congrFun (congrFun hPos.isHermitian (s i)) (s j)
        simpa [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint] using this
      rw [← adjoint_inner_right, hadj]
    have him_zero : (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ).im = 0 := by
      have hconj_sum :
          conj (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) =
            ∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ := by
        simp only [map_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        have hadj : adjoint (K (s j) (s i)) = K (s i) (s j) := by
          have := congrFun (congrFun hPos.isHermitian (s i)) (s j)
          simpa [Matrix.conjTranspose_apply, Matrix.of_apply, star_eq_adjoint] using this
        rw [inner_conj_symm, ← adjoint_inner_right, hadj]
      exact Complex.conj_eq_iff_im.1 hconj_sum
    rw [Complex.nonneg_iff]
    refine ⟨?_, him_zero.symm⟩
    rw [RCLike.re_to_complex, hquad] at hre_nonneg
    exact hre_nonneg

omit [CompleteSpace H] in
/-- The zero operator-valued kernel is positive definite. -/
theorem isPDKernel_zero : IsPDKernel (fun (_ _ : X) ↦ (0 : H →L[ℂ] H)) := by
  intro n s a
  simp

omit [CompleteSpace H] in
/-- Sum of two positive definite operator-valued kernels is positive definite. -/
theorem IsPDKernel.add {K₁ K₂ : X → X → (H →L[ℂ] H)}
    (h₁ : IsPDKernel K₁) (h₂ : IsPDKernel K₂) :
    IsPDKernel (fun s t ↦ K₁ s t + K₂ s t) := by
  intro n s a
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ⟪a i, (K₁ (s i) (s j) + K₂ (s i) (s j)) (a j)⟫_ℂ) =
        (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K₁ (s i) (s j) (a j)⟫_ℂ) +
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K₂ (s i) (s j) (a j)⟫_ℂ) := by
    simp [add_apply, inner_add_right, Finset.sum_add_distrib]
  rw [hsum]
  exact add_nonneg (h₁ n s a) (h₂ n s a)

omit [CompleteSpace H] in
/-- Nonnegative real scalar multiple of a positive definite operator-valued kernel is p.d. -/
theorem IsPDKernel.smul_nonneg {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K)
    {c : ℝ} (hc : 0 ≤ c) :
    IsPDKernel (fun s t ↦ (c : ℂ) • K s t) := by
  intro n s a
  have hsum :
      (∑ i : Fin n, ∑ j : Fin n, ⟪a i, ((c : ℂ) • K (s i) (s j)) (a j)⟫_ℂ) =
        (c : ℂ) * (∑ i : Fin n, ∑ j : Fin n, ⟪a i, K (s i) (s j) (a j)⟫_ℂ) := by
    simp only [smul_apply, inner_smul_right, Finset.mul_sum]
  rw [hsum]
  exact mul_nonneg (Complex.nonneg_iff.2 ⟨hc, rfl⟩) (hK n s a)

end DeterministicKernels

section RandomKernels

variable {Ω : Type w} [MeasurableSpace Ω]
variable {X : Type u} {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma integrable_finsetSum_fn {ℙ : Measure Ω} {ι : Type*}
    (S : Finset ι) {g : ι → Ω → ℂ} (hg : ∀ i ∈ S, Integrable (g i) ℙ) :
    Integrable (fun ω ↦ ∑ i ∈ S, g i ω) ℙ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    have hrew : (fun ω ↦ ∑ j ∈ insert i S, g j ω) = fun ω ↦ g i ω + ∑ j ∈ S, g j ω := by
      ext ω
      exact Finset.sum_insert hi
    rw [hrew]
    exact (hg i (Finset.mem_insert_self i S)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace H] in
private lemma integrable_gramSum {ℙ : Measure Ω} {k : Ω → X → X → (H →L[ℂ] H)}
    (hi : ∀ s t : X, Integrable (fun ω ↦ k ω s t) ℙ) {n : ℕ} (s : Fin n → X) (a : Fin n → H) :
    Integrable (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ) ℙ := by
  have hrew :
      (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ) =
      fun ω ↦ ∑ p ∈ (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)),
        ⟪a p.1, k ω (s p.1) (s p.2) (a p.2)⟫_ℂ := by
    ext ω
    exact (Finset.sum_product' _ _ _).symm
  rw [hrew]
  refine integrable_finsetSum_fn _ fun p _ ↦ ?_
  exact (innerSL ℂ (a p.1)).integrable_comp ((hi (s p.1) (s p.2)).apply_continuousLinearMap (a p.2))

/-- **Definition 1 (`rpd(Ω, X, H)`, eq. (2.2))**: A map `k : Ω → X → X → (H →L[ℂ] H)` is a
**random positive definite kernel** on `(Ω, ℙ)` if for all `s, t ∈ X`, `ω ↦ k ω s t` is strongly
measurable and Bochner integrable, and for every finite family `{(s_i, a_i)}_{i=1}^N`,
`𝔼[∑ i, ∑ j, ⟪a_i, k(·, s_i, s_j) a_j⟫_ℂ] ≥ 0` in `ComplexOrder`. -/
structure IsRandomPDKernel (ℙ : Measure Ω) (k : Ω → X → X → (H →L[ℂ] H)) : Prop where
  stronglyMeasurable : ∀ s t : X, StronglyMeasurable (fun ω ↦ k ω s t)
  integrable : ∀ s t : X, Integrable (fun ω ↦ k ω s t) ℙ
  expectation_nonneg : ∀ (n : ℕ) (s : Fin n → X) (a : Fin n → H),
    (0 : ℂ) ≤ ∫ ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ ∂ℙ

/-- The mean kernel `K(s, t) := 𝔼[k(·, s, t)] = ∫ ω, k(ω, s, t) ∂ℙ` (eq. (2.3)). -/
@[expose] noncomputable def meanKernel (ℙ : Measure Ω) (k : Ω → X → X → (H →L[ℂ] H))
    (s t : X) : H →L[ℂ] H :=
  ∫ ω, k ω s t ∂ℙ

omit [CompleteSpace H] in
@[simp]
theorem meanKernel_apply (ℙ : Measure Ω) (k : Ω → X → X → (H →L[ℂ] H)) (s t : X) :
    meanKernel ℙ k s t = ∫ ω, k ω s t ∂ℙ :=
  rfl

omit [CompleteSpace H] in
/-- The zero random kernel belongs to `rpd(Ω, X, H)`. -/
theorem isRandomPDKernel_zero (ℙ : Measure Ω) :
    IsRandomPDKernel ℙ (fun (_ : Ω) (_ _ : X) ↦ (0 : H →L[ℂ] H)) where
  stronglyMeasurable _ _ := stronglyMeasurable_const
  integrable _ _ := integrable_zero _ _ _
  expectation_nonneg n s a := by simp

/-- Sum of two random p.d. kernels belongs to `rpd(Ω, X, H)` (convex cone property, §2.1). -/
theorem IsRandomPDKernel.add {ℙ : Measure Ω} {k₁ k₂ : Ω → X → X → (H →L[ℂ] H)}
    (h₁ : IsRandomPDKernel ℙ k₁) (h₂ : IsRandomPDKernel ℙ k₂) :
    IsRandomPDKernel ℙ (fun ω s t ↦ k₁ ω s t + k₂ ω s t) where
  stronglyMeasurable s t := (h₁.stronglyMeasurable s t).add (h₂.stronglyMeasurable s t)
  integrable s t := (h₁.integrable s t).add (h₂.integrable s t)
  expectation_nonneg n s a := by
    have hrew :
        (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n,
          ⟪a i, (k₁ ω (s i) (s j) + k₂ ω (s i) (s j)) (a j)⟫_ℂ) =
        fun ω ↦
          (∑ i : Fin n, ∑ j : Fin n, ⟪a i, k₁ ω (s i) (s j) (a j)⟫_ℂ) +
            (∑ i : Fin n, ∑ j : Fin n, ⟪a i, k₂ ω (s i) (s j) (a j)⟫_ℂ) := by
      ext ω
      simp [add_apply, inner_add_right, Finset.sum_add_distrib]
    rw [hrew, integral_add (integrable_gramSum h₁.integrable s a)
      (integrable_gramSum h₂.integrable s a)]
    exact add_nonneg (h₁.expectation_nonneg n s a) (h₂.expectation_nonneg n s a)

/-- Nonnegative real scalar multiple of a random p.d. kernel belongs to `rpd(Ω, X, H)`. -/
theorem IsRandomPDKernel.smul_nonneg {ℙ : Measure Ω} {k : Ω → X → X → (H →L[ℂ] H)}
    (hk : IsRandomPDKernel ℙ k) {c : ℝ} (hc : 0 ≤ c) :
    IsRandomPDKernel ℙ (fun ω s t ↦ (c : ℂ) • k ω s t) where
  stronglyMeasurable s t := (hk.stronglyMeasurable s t).const_smul (c : ℂ)
  integrable s t := (hk.integrable s t).smul (c : ℂ)
  expectation_nonneg n s a := by
    have hrew :
        (fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, ⟪a i, ((c : ℂ) • k ω (s i) (s j)) (a j)⟫_ℂ) =
        fun ω ↦ (c : ℂ) * ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ := by
      ext ω
      simp only [smul_apply, inner_smul_right, Finset.mul_sum]
    rw [hrew, integral_const_mul]
    exact mul_nonneg (Complex.nonneg_iff.2 ⟨hc, rfl⟩) (hk.expectation_nonneg n s a)

omit [CompleteSpace H] in
/-- Any deterministic p.d. kernel embeds into `rpd(Ω, X, H)` as a constant random kernel (§2.1). -/
theorem IsPDKernel.toRandom {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {K : X → X → (H →L[ℂ] H)} (hK : IsPDKernel K) :
    IsRandomPDKernel ℙ (fun _ ↦ K) where
  stronglyMeasurable _ _ := stronglyMeasurable_const
  integrable _ _ := integrable_const _
  expectation_nonneg n s a := by
    simp only [integral_const, probReal_univ, one_smul]
    exact hK n s a

omit [CompleteSpace H] in
/-- Any strongly measurable, integrable random kernel that is pathwise p.d. almost surely belongs
to `rpd(Ω, X, H)`. -/
theorem IsRandomPDKernel.of_ae_isPDKernel {ℙ : Measure Ω} {k : Ω → X → X → (H →L[ℂ] H)}
    (hm : ∀ s t : X, StronglyMeasurable (fun ω ↦ k ω s t))
    (hi : ∀ s t : X, Integrable (fun ω ↦ k ω s t) ℙ)
    (hae : ∀ᵐ ω ∂ℙ, IsPDKernel (k ω)) :
    IsRandomPDKernel ℙ k where
  stronglyMeasurable := hm
  integrable := hi
  expectation_nonneg n s a := by
    have hint := integrable_gramSum hi s a
    have hre : 0 ≤ (∫ ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ ∂ℙ).re := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hae] with ω hω
      exact (Complex.nonneg_iff.1 (hω n s a)).1
    have him : (∫ ω, ∑ i : Fin n, ∑ j : Fin n, ⟪a i, k ω (s i) (s j) (a j)⟫_ℂ ∂ℙ).im = 0 := by
      rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with ω hω
      exact (Complex.nonneg_iff.1 (hω n s a)).2.symm
    exact Complex.nonneg_iff.2 ⟨hre, him.symm⟩

end RandomKernels

section TraceAndMomentDefs

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `T : H →L[ℂ] H` is **trace class** (`tr(T) < ∞` in eq. (2.4)) if it belongs to
the trace-class operator ideal `TauCeti.OperatorIdealFamily.traceClass ℂ`. -/
@[expose] def IsTraceClass (T : H →L[ℂ] H) : Prop :=
  T ∈ ((TauCeti.OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

/-- Characterization of `IsTraceClass` via finite singular-value nuclear gauge. -/
theorem isTraceClass_iff_nuclearENorm_lt_top (T : H →L[ℂ] H) :
    IsTraceClass T ↔ T.nuclearENorm < ∞ := by
  simp [IsTraceClass, TauCeti.OperatorGauge.mem_finiteSubmodule,
    TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]

/-- Rank-one operators on a complete complex Hilbert space are trace class. -/
theorem rankOne_isTraceClass (u v : H) : IsTraceClass (rankOne ℂ u v) :=
  ContinuousLinearMap.rankOne_mem_traceClass u v

variable {Ω : Type w} [MeasurableSpace Ω]

/-- **Mean-square moment kernel** `K(m, n) := 𝔼[A^{*m} A^n]` (eq. (3.1)) of a random bounded
linear operator `A : Ω → (H →L[ℂ] H)`. -/
noncomputable def momentKernel (ℙ : Measure Ω) (A : Ω → (H →L[ℂ] H)) (m n : ℕ) :
    H →L[ℂ] H :=
  ∫ ω, ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n) ∂ℙ

/-- Definitional evaluation of `momentKernel`. -/
theorem momentKernel_apply (ℙ : Measure Ω) (A : Ω → (H →L[ℂ] H)) (m n : ℕ) :
    momentKernel ℙ A m n = ∫ ω, ((adjoint (A ω)) ^ m) ∘L ((A ω) ^ n) ∂ℙ := by
  rfl

/-- Shifted kernel `K_{shift}(m, n) := K(m + 1, n + 1)` (Theorem 8). -/
@[expose] def shiftKernel (K : ℕ → ℕ → (H →L[ℂ] H)) (m n : ℕ) : H →L[ℂ] H :=
  K (m + 1) (n + 1)

omit [CompleteSpace H] in
@[simp]
theorem shiftKernel_apply (K : ℕ → ℕ → (H →L[ℂ] H)) (m n : ℕ) :
    shiftKernel K m n = K (m + 1) (n + 1) :=
  rfl

/-- **Definition 7 (Moment dilation, eq. (3.2))**: A random operator `A : Ω → (H →L[ℂ] H)` on a
complete complex Hilbert space `H : Type v` admits a **moment dilation** if there exist a complex
Hilbert space `𝒦 : Type v`, a linear isometry `W : H →ₗᵢ[ℂ] 𝒦`, a unitary `U : 𝒦 ≃ₗᵢ[ℂ] 𝒦`,
and a self-adjoint projection `P : 𝒦 →L[ℂ] 𝒦` (`IsSelfAdjoint P ∧ P ∘L P = P`) such that
`𝔼[A^{*m} A^n] = W^* U^{*m} P U^n W` for all `m, n : ℕ`. -/
@[expose] def AdmitsMomentDilation (ℙ : Measure Ω) (A : Ω → (H →L[ℂ] H)) : Prop :=
  ∃ (𝒦 : Type v) (_ : NormedAddCommGroup 𝒦) (_ : InnerProductSpace ℂ 𝒦) (_ : CompleteSpace 𝒦)
    (W : H →ₗᵢ[ℂ] 𝒦) (U : 𝒦 ≃ₗᵢ[ℂ] 𝒦) (P : 𝒦 →L[ℂ] 𝒦),
    IsSelfAdjoint P ∧ P ∘L P = P ∧
    ∀ m n : ℕ,
      momentKernel ℙ A m n =
        W.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
          P ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
          W.toContinuousLinearMap

/-- Immediate consequence in Definition 7 (`m = 0`): `𝔼[A^n] = W^* P U^n W` for all `n : ℕ`. -/
theorem moment_eq_of_momentDilation {ℙ : Measure Ω} {A : Ω → (H →L[ℂ] H)}
    {𝒦 : Type v} [NormedAddCommGroup 𝒦] [InnerProductSpace ℂ 𝒦] [CompleteSpace 𝒦]
    {W : H →ₗᵢ[ℂ] 𝒦} {U : 𝒦 ≃ₗᵢ[ℂ] 𝒦} {P : 𝒦 →L[ℂ] 𝒦}
    (hDil : ∀ m n : ℕ,
      momentKernel ℙ A m n =
        W.toContinuousLinearMap.adjoint ∘L
          (U.toLinearIsometry.toContinuousLinearMap.adjoint ^ m) ∘L
          P ∘L
          (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L
          W.toContinuousLinearMap)
    (n : ℕ) :
    (∫ ω, (A ω) ^ n ∂ℙ) =
      W.toContinuousLinearMap.adjoint ∘L P ∘L
        (U.toLinearIsometry.toContinuousLinearMap ^ n) ∘L W.toContinuousLinearMap := by
  have h0 := hDil 0 n
  simp only [momentKernel, pow_zero, one_def, id_comp] at h0
  exact h0

end TraceAndMomentDefs

end Papers.arxiv_2508_10321
