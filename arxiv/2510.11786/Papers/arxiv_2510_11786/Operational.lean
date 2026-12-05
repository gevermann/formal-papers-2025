module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kiran Adhikari, "Krylov Polynomials and
   Quantum Query Complexity", arXiv:2510.11786, https://arxiv.org/abs/2510.11786. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2510_11786.JacobiChain
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Lagrange
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Intertwining
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Operational Picture: Krylov Isometry, Compression, Intertwining, and Correlators

This module formalizes Section 3 of Kiran Adhikari, *Krylov Polynomials and Quantum Query
Complexity* (`arXiv:2510.11786`), covering:

* the Krylov isometry `V : ℂ^m →ₗᵢ[ℂ] E` sending `|e_j⟩ ↦ |K_j⟩` (`main.tex:372`),
  `V† V = I_m`, `P = V V† = starProjection 𝒦_m`, and the compressed Krylov operator
  `J = V† H V` (`main.tex:374-376`),
* polynomial, continuous functional calculus, Borel functional calculus, and unitary time
  evolution intertwining `H V = V J`, `p(H) V = V p(J)`, `f(H) V = V f(J)`, and
  `e^{-iHt} V = V e^{-iJt}` (`main.tex:385-428`),
* the exact Jacobi continued fraction formula for the Green's function `G(z)` of `(H, ψ₀)` when
  the Krylov dimension is finite (`main.tex:308-312`),
* single-time Heisenberg expectation values `⟪ψ₀, A(t) ψ₀⟫ = ⟪e₀, e^{iJt} Ã e^{-iJt} e₀⟫`
  for arbitrary bounded observables `A` (`main.tex:432-435`),
* multi-time and two-time Heisenberg correlators (`main.tex:438-448`): a concrete counterexample
  (`twotime_correlator_counterexample`) showing the unrestricted formula fails when observables
  couple `𝒦_m` to `𝒦_mᗮ`, together with the sharp repaired theorems (`twotime_correlator_eq`,
  `multitime_correlator_eq`) when intermediate observables preserve `𝒦_m`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Topology Polynomial TauCeti
open scoped InnerProductSpace ENNReal Matrix

namespace Papers.arxiv_2510_11786

section KrylovIsometryAndCompression

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Standard basis vector `|e_j⟩` in `EuclideanSpace ℂ (Fin m)`. -/
def stdBasisVec (m : ℕ) (j : Fin m) : EuclideanSpace ℂ (Fin m) :=
  EuclideanSpace.single j 1

/-- Coordinate evaluation of `stdBasisVec`. -/
theorem stdBasisVec_apply (m : ℕ) (j i : Fin m) :
    stdBasisVec m j i = if i = j then 1 else 0 := by
  unfold stdBasisVec
  simp [EuclideanSpace.single]

/-- `stdBasisVec m j` has unit norm. -/
theorem norm_stdBasisVec (m : ℕ) (j : Fin m) : ‖stdBasisVec m j‖ = 1 := by
  unfold stdBasisVec
  simp

/-- Inner product with a standard basis vector extracts the `j`-th coordinate. -/
theorem inner_stdBasisVec_left (m : ℕ) (j : Fin m) (v : EuclideanSpace ℂ (Fin m)) :
    ⟪stdBasisVec m j, v⟫_ℂ = v j := by
  unfold stdBasisVec
  simp [EuclideanSpace.inner_single_left]

/-- Inner product of two standard basis vectors is the Kronecker delta. -/
theorem inner_stdBasisVec_stdBasisVec (m : ℕ) (i j : Fin m) :
    ⟪stdBasisVec m i, stdBasisVec m j⟫_ℂ = if i = j then 1 else 0 := by
  rw [inner_stdBasisVec_left, stdBasisVec_apply]

/-- The Krylov isometry `V : ℂ^m →ₗᵢ[ℂ] E` mapping `|e_j⟩ ↦ |K_j⟩` (`main.tex:372`), defined
whenever `m ≤ krylovDim H ψ₀` (in particular when `krylovDim H ψ₀ = m`). -/
def krylovIsometry {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E where
  toLinearMap :=
    { toFun := fun v ↦ ∑ j : Fin m, v j • krylovVec H ψ₀ j.1
      map_add' := fun u v ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul] }
  norm_map' := fun v ↦ by
    have horth : Orthonormal ℂ (fun j : Fin m ↦ krylovVec H ψ₀ j.1) := by
      rw [orthonormal_iff_ite]
      intro i j
      have hi : krylovVec H ψ₀ i.1 ≠ 0 :=
        (lt_krylovDim_iff H ψ₀ i.1).mp (lt_of_lt_of_le (Nat.cast_lt.mpr i.2) hm)
      rw [inner_krylovVec_eq_ite hH hψ hi]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Fin.val_ne_of_ne hij]
    have hsq : ‖∑ j : Fin m, v j • krylovVec H ψ₀ j.1‖ ^ 2 = ∑ j : Fin m, ‖v j‖ ^ 2 := by
      have hinner : ⟪∑ i : Fin m, v i • krylovVec H ψ₀ i.1,
          ∑ j : Fin m, v j • krylovVec H ψ₀ j.1⟫_ℂ = ∑ j : Fin m, (‖v j‖ ^ 2 : ℂ) := by
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum]
        have hterm : ∀ j : Fin m, ⟪v i • krylovVec H ψ₀ i.1, v j • krylovVec H ψ₀ j.1⟫_ℂ =
            if i = j then (‖v i‖ ^ 2 : ℂ) else 0 := by
          intro j
          rw [inner_smul_left, inner_smul_right, orthonormal_iff_ite.mp horth i j]
          split_ifs with hij
          · subst hij
            rw [mul_one, Complex.conj_mul']
          · simp
        simp [hterm]
      have hC : ((‖∑ j : Fin m, v j • krylovVec H ψ₀ j.1‖ ^ 2 : ℝ) : ℂ) =
          ((∑ j : Fin m, ‖v j‖ ^ 2 : ℝ) : ℂ) := by
        simpa [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow] using hinner
      exact Complex.ofReal_injective hC
    have hv_sq : ‖v‖ ^ 2 = ∑ j : Fin m, ‖v j‖ ^ 2 := by
      simpa using EuclideanSpace.norm_sq_eq v
    have h1 : ‖∑ j : Fin m, v j • krylovVec H ψ₀ j.1‖ ^ 2 = ‖v‖ ^ 2 := hsq.trans hv_sq.symm
    change ‖∑ j : Fin m, v j • krylovVec H ψ₀ j.1‖ = ‖v‖
    nlinarith [norm_nonneg (∑ j : Fin m, v j • krylovVec H ψ₀ j.1), norm_nonneg v]

/-- Continuous linear map version of `krylovIsometry`. -/
def krylovIsometryCLM {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] E :=
  (krylovIsometry hH hψ hm).toContinuousLinearMap

/-- `V |e_j⟩ = |K_j⟩` (`main.tex:372`). -/
@[simp]
theorem krylovIsometryCLM_stdBasisVec {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) (j : Fin m) :
    krylovIsometryCLM hH hψ hm (stdBasisVec m j) = krylovVec H ψ₀ j.1 := by
  change ∑ i : Fin m, stdBasisVec m j i • krylovVec H ψ₀ i.1 =
    krylovVec H ψ₀ j.1
  rw [Finset.sum_eq_single j]
  · simp [stdBasisVec_apply]
  · intro i _ hij
    simp [stdBasisVec_apply, hij]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

/-- `V |e_0⟩ = |ψ₀⟩` when `0 < m`. -/
theorem krylovIsometryCLM_zero {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) (hm0 : 0 < m) :
    krylovIsometryCLM hH hψ hm (stdBasisVec m ⟨0, hm0⟩) = ψ₀ := by
  rw [krylovIsometryCLM_stdBasisVec, krylovVec_zero]

/-- Coordinates of `V† x`: `(V† x) j = ⟪K_j, x⟫`. -/
theorem krylovIsometryCLM_adjoint_apply {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) (x : E) (j : Fin m) :
    ((krylovIsometryCLM hH hψ hm).adjoint x) j = ⟪krylovVec H ψ₀ j.1, x⟫_ℂ := by
  have h1 : ((krylovIsometryCLM hH hψ hm).adjoint x) j =
      ⟪stdBasisVec m j, (krylovIsometryCLM hH hψ hm).adjoint x⟫_ℂ := by
    simp [stdBasisVec, EuclideanSpace.inner_single_left]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, krylovIsometryCLM_stdBasisVec]

/-- `V† V = I_m` (`main.tex:374`). -/
theorem krylovIsometryCLM_adjoint_comp_self {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    (krylovIsometryCLM hH hψ hm).adjoint.comp (krylovIsometryCLM hH hψ hm) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) := by
  ext v j
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    krylovIsometryCLM_adjoint_apply]
  change ⟪krylovVec H ψ₀ j.1, ∑ i : Fin m, v i • krylovVec H ψ₀ i.1⟫_ℂ = v j
  rw [inner_sum]
  have hj : krylovVec H ψ₀ j.1 ≠ 0 :=
    (lt_krylovDim_iff H ψ₀ j.1).mp (lt_of_lt_of_le (Nat.cast_lt.mpr j.2) hm)
  rw [Finset.sum_eq_single j]
  · rw [inner_smul_right, inner_krylovVec_eq_ite hH hψ hj]
    simp
  · intro i _ hij
    rw [inner_smul_right, inner_krylovVec_eq_ite hH hψ hj]
    simp [Fin.val_ne_of_ne hij.symm]
  · intro hj'; exact False.elim (hj' (Finset.mem_univ j))

/-- The range of `V` is `krylovSubspace H ψ₀ m`. -/
theorem range_krylovIsometryCLM {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    LinearMap.range (krylovIsometryCLM hH hψ hm : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] E) =
      krylovSubspace H ψ₀ m := by
  rw [← span_krylovVec_eq_krylovSubspace]
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩
    change (∑ j : Fin m, v j • krylovVec H ψ₀ j.1) ∈ _
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨stdBasisVec m j, krylovIsometryCLM_stdBasisVec hH hψ hm j⟩

/-- `P = V V†` is the orthogonal projector onto `𝒦_m(H, |ψ₀⟩)` (`main.tex:374`). -/
theorem krylovIsometryCLM_comp_adjoint {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    (krylovIsometryCLM hH hψ hm).comp (krylovIsometryCLM hH hψ hm).adjoint =
      (krylovSubspace H ψ₀ m).starProjection := by
  set V := krylovIsometryCLM hH hψ hm
  ext x
  have hmem : V (V.adjoint x) ∈ krylovSubspace H ψ₀ m := by
    rw [← range_krylovIsometryCLM hH hψ hm]
    exact ⟨V.adjoint x, rfl⟩
  have horth : x - V (V.adjoint x) ∈ (krylovSubspace H ψ₀ m)ᗮ := by
    rw [← range_krylovIsometryCLM hH hψ hm, Submodule.mem_orthogonal]
    rintro _ ⟨v, rfl⟩
    have hVV : V.adjoint (V v) = v := by
      have := congrArg (fun T ↦ T v) (krylovIsometryCLM_adjoint_comp_self hH hψ hm)
      simpa [V] using this
    have heq : ⟪V v, V (V.adjoint x)⟫_ℂ = ⟪V v, x⟫_ℂ := by
      calc ⟪V v, V (V.adjoint x)⟫_ℂ
          = ⟪V.adjoint (V v), V.adjoint x⟫_ℂ :=
              (ContinuousLinearMap.adjoint_inner_left V _ _).symm
        _ = ⟪v, V.adjoint x⟫_ℂ := by rw [hVV]
        _ = ⟪V v, x⟫_ℂ := ContinuousLinearMap.adjoint_inner_right V v x
    change ⟪V v, x - V (V.adjoint x)⟫_ℂ = 0
    rw [inner_sub_right, heq, sub_self]
  change V (V.adjoint x) = (krylovSubspace H ψ₀ m).starProjection x
  have hdecomp : x = V (V.adjoint x) + (x - V (V.adjoint x)) := by abel
  conv_rhs => rw [hdecomp]
  rw [map_add, Submodule.starProjection_eq_self_iff.mpr hmem,
    (Submodule.starProjection_apply_eq_zero_iff (krylovSubspace H ψ₀ m)).mpr horth, add_zero]

/-- The Krylov compression operator `J = V† H V : ℂ^m →L[ℂ] ℂ^m` (`main.tex:376`). -/
def krylovCompression {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    EuclideanSpace ℂ (Fin m) →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  (krylovIsometryCLM hH hψ hm).adjoint.comp (H.comp (krylovIsometryCLM hH hψ hm))

/-- `J = V† H V` is self-adjoint. -/
theorem krylovCompression_isSelfAdjoint {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) :
    IsSelfAdjoint (krylovCompression hH hψ hm) :=
  hH.adjoint_conj (krylovIsometryCLM hH hψ hm)

/-- Matrix elements of `krylovCompression` in the standard basis equal `krylovMatrix H ψ₀ m`
(`main.tex:231,376,393`). -/
theorem inner_krylovCompression_stdBasisVec {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀) (i j : Fin m) :
    ⟪stdBasisVec m i, krylovCompression hH hψ hm (stdBasisVec m j)⟫_ℂ =
      krylovMatrix H ψ₀ m i j := by
  unfold krylovCompression
  simp only [ContinuousLinearMap.comp_apply]
  rw [ContinuousLinearMap.adjoint_inner_right, krylovIsometryCLM_stdBasisVec,
    krylovIsometryCLM_stdBasisVec, krylovMatrix_apply_eq_inner hH hψ hm]

/-- `krylovCompression` acts on `EuclideanSpace ℂ (Fin m)` via multiplication by
`krylovMatrix H ψ₀ m`. -/
theorem krylovCompression_apply_coord {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : (m : ℕ∞) ≤ krylovDim H ψ₀)
    (v : EuclideanSpace ℂ (Fin m)) (i : Fin m) :
    krylovCompression hH hψ hm v i = (krylovMatrix H ψ₀ m *ᵥ v.ofLp) i := by
  have h1 : krylovCompression hH hψ hm v i =
      ⟪stdBasisVec m i, krylovCompression hH hψ hm v⟫_ℂ := by
    simp [stdBasisVec, EuclideanSpace.inner_single_left]
  rw [h1]
  have hv : v = ∑ j : Fin m, v j • stdBasisVec m j := by
    ext k
    simp [stdBasisVec_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, inner_sum, inner_smul_right,
    inner_krylovCompression_stdBasisVec]
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

end KrylovIsometryAndCompression

section IntertwiningRelations

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Fundamental intertwining relation `H V = V J` (`main.tex:389-396`) when `krylovDim H ψ₀ = m`. -/
theorem intertwine_H {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) :
    H.comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp (krylovCompression hH hψ hm.ge) := by
  set V := krylovIsometryCLM hH hψ hm.ge
  ext v
  have hVv : V v ∈ krylovSubspace H ψ₀ m := by
    rw [← range_krylovIsometryCLM hH hψ hm.ge]
    exact ⟨v, rfl⟩
  have hHVv : H (V v) ∈ krylovSubspace H ψ₀ m :=
    apply_mem_krylovSubspace_of_krylovDim_eq H ψ₀ hm hVv
  have hproj := Submodule.starProjection_eq_self_iff.mpr hHVv
  have hVV : V (V.adjoint (H (V v))) = (krylovSubspace H ψ₀ m).starProjection (H (V v)) := by
    have := congrArg (fun T ↦ T (H (V v))) (krylovIsometryCLM_comp_adjoint hH hψ hm.ge)
    simpa [V] using this
  change H (V v) = V (V.adjoint (H (V v)))
  rw [hVV, hproj]

/-- Power intertwining `H^n V = V J^n` (`main.tex:388,396`). -/
theorem intertwine_pow {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (n : ℕ) :
    (H ^ n).comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp (krylovCompression hH hψ hm.ge ^ n) := by
  induction n with
  | zero => ext v; simp
  | succ k ih =>
    rw [pow_succ', pow_succ']
    change H.comp ((H ^ k).comp (krylovIsometryCLM hH hψ hm.ge)) =
      (krylovIsometryCLM hH hψ hm.ge).comp
        ((krylovCompression hH hψ hm.ge).comp (krylovCompression hH hψ hm.ge ^ k))
    rw [ih, ← ContinuousLinearMap.comp_assoc, intertwine_H hH hψ hm, ContinuousLinearMap.comp_assoc]

/-- Polynomial intertwining `p(H) V = V p(J)` (`main.tex:386`). -/
theorem intertwine_poly {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (p : ℂ[X]) :
    (Polynomial.aeval H p).comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp (Polynomial.aeval (krylovCompression hH hψ hm.ge) p)
        := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, hp, hq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
    rw [intertwine_pow hH hψ hm n]

/-- Adjoint intertwining `V† H = J V†`. -/
theorem intertwine_adjoint_H {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) :
    (krylovIsometryCLM hH hψ hm.ge).adjoint.comp H =
      (krylovCompression hH hψ hm.ge).comp (krylovIsometryCLM hH hψ hm.ge).adjoint := by
  have h := congrArg ContinuousLinearMap.adjoint (intertwine_H hH hψ hm)
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    hH.adjoint_eq, (krylovCompression_isSelfAdjoint hH hψ hm.ge).adjoint_eq] at h
  exact h

/-- The complex spectrum of the compressed operator `J` is contained in `spectrum ℂ H`. -/
theorem spectrum_krylovCompression_subset {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) :
    spectrum ℂ (krylovCompression hH hψ hm.ge) ⊆ spectrum ℂ H := by
  set V := krylovIsometryCLM hH hψ hm.ge
  set J := krylovCompression hH hψ hm.ge
  intro z hz
  by_contra hres
  have hunit : IsUnit (algebraMap ℂ (E →L[ℂ] E) z - H) := by
    rwa [spectrum.mem_iff, not_not] at hres
  rcases hunit with ⟨u, hu⟩
  let R : E →L[ℂ] E := ↑u⁻¹
  have hRu : R * (algebraMap ℂ (E →L[ℂ] E) z - H) = 1 := by rw [← hu]; simp [R]
  have huR : (algebraMap ℂ (E →L[ℂ] E) z - H) * R = 1 := by rw [← hu]; simp [R]
  have hI : V.adjoint.comp V = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin m)) :=
    krylovIsometryCLM_adjoint_comp_self hH hψ hm.ge
  have hsub_right : (algebraMap ℂ (E →L[ℂ] E) z - H).comp V =
      V.comp (algebraMap ℂ _ z - J) := by
    ext v
    have hHV : H (V v) = V (J v) := congrArg (fun T ↦ T v) (intertwine_H hH hψ hm)
    simp [Algebra.algebraMap_eq_smul_one, hHV]
  have hsub_left : V.adjoint.comp (algebraMap ℂ (E →L[ℂ] E) z - H) =
      (algebraMap ℂ _ z - J).comp V.adjoint := by
    ext x
    have hVH : V.adjoint (H x) = J (V.adjoint x) :=
      congrArg (fun T ↦ T x) (intertwine_adjoint_H hH hψ hm)
    simp [Algebra.algebraMap_eq_smul_one, hVH]
  let RJ := V.adjoint.comp (R.comp V)
  have hleft : RJ * (algebraMap ℂ _ z - J) = 1 := by
    change (V.adjoint.comp (R.comp V)).comp (algebraMap ℂ _ z - J) =
      ContinuousLinearMap.id ℂ _
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, ← hsub_right,
      ← ContinuousLinearMap.comp_assoc R, show R.comp (algebraMap ℂ (E →L[ℂ] E) z - H) =
        ContinuousLinearMap.id ℂ E from hRu, ContinuousLinearMap.id_comp, hI]
  have hright : (algebraMap ℂ _ z - J) * RJ = 1 := by
    change (algebraMap ℂ _ z - J).comp (V.adjoint.comp (R.comp V)) =
      ContinuousLinearMap.id ℂ _
    rw [← ContinuousLinearMap.comp_assoc, ← hsub_left,
      ContinuousLinearMap.comp_assoc V.adjoint, ← ContinuousLinearMap.comp_assoc _ R,
      show (algebraMap ℂ (E →L[ℂ] E) z - H).comp R = ContinuousLinearMap.id ℂ E from huR,
      ContinuousLinearMap.id_comp, hI]
  exact hz ⟨⟨algebraMap ℂ _ z - J, RJ, hright, hleft⟩, rfl⟩

/-- The real spectrum of `J` is contained in `spectrum ℝ H`. -/
theorem spectrum_real_krylovCompression_subset {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) :
    spectrum ℝ (krylovCompression hH hψ hm.ge) ⊆ spectrum ℝ H := by
  intro r hr
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  have hrC : (r : ℂ) ∈ spectrum ℂ (krylovCompression hH hψ hm.ge) :=
    hJ.spectrumRestricts.algebraMap_image ▸ ⟨r, hr, rfl⟩
  have hrH : (r : ℂ) ∈ spectrum ℂ H := spectrum_krylovCompression_subset hH hψ hm hrC
  simpa using re_mem_spectrum_real hH hrH

/-- Continuous functional calculus intertwining (`main.tex:401`): `f(H) V = V f(J)` for every
function `f : ℂ → ℂ` continuous
on `spectrum ℂ H`. -/
theorem intertwine_cfc {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m)
    (f : ℂ → ℂ) (hf : ContinuousOn f (spectrum ℂ H)) :
    (cfc f H).comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp (cfc f (krylovCompression hH hψ hm.ge)) := by
  let _ : IsStarNormal H := hH.isStarNormal
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  let _ : IsStarNormal (krylovCompression hH hψ hm.ge) := hJ.isStarNormal
  have hfJ : ContinuousOn f (spectrum ℂ (krylovCompression hH hψ hm.ge)) :=
    hf.mono (spectrum_krylovCompression_subset hH hψ hm)
  have h1 : (krylovIsometryCLM hH hψ hm.ge).comp (krylovCompression hH hψ hm.ge) =
      H.comp (krylovIsometryCLM hH hψ hm.ge) := (intertwine_H hH hψ hm).symm
  have hstar : (krylovIsometryCLM hH hψ hm.ge).comp (star (krylovCompression hH hψ hm.ge)) =
      (star H).comp (krylovIsometryCLM hH hψ hm.ge) := by
    rw [hH.star_eq, hJ.star_eq]
    exact h1
  exact (ContinuousLinearMap.comp_cfc_eq_cfc_comp (krylovIsometryCLM hH hψ hm.ge)
    h1 hstar f hfJ hf hJ.isStarNormal hH.isStarNormal).symm

/-- Spectral measures of `H` at `V x` and of `J` at `x` coincide identically. -/
theorem spectralMeasure_krylovIsometry {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m)
    (x : EuclideanSpace ℂ (Fin m)) :
    spectralMeasure (krylovCompression hH hψ hm.ge)
      (krylovCompression_isSelfAdjoint hH hψ hm.ge) x =
      spectralMeasure H hH (krylovIsometryCLM hH hψ hm.ge x) := by
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  refine eq_spectralMeasure_of_moments H hH (krylovIsometryCLM hH hψ hm.ge x)
    (spectralMeasure (krylovCompression hH hψ hm.ge) hJ x) ?_ ?_
  · exact measure_mono_null
      (Set.compl_subset_compl.mpr (spectrum_real_krylovCompression_subset hH hψ hm))
      (spectralMeasure_compl_spectrum _ hJ x)
  · intro k
    rw [← moment_eq_integral _ hJ x k, moment_eq_inner, moment_eq_inner]
    have hpow := congrArg (fun T ↦ T x) (intertwine_pow hH hψ hm k)
    simp only [ContinuousLinearMap.comp_apply] at hpow
    rw [hpow]
    exact ((krylovIsometry hH hψ hm.ge).inner_map_map x _).symm

/-- Borel functional calculus intertwining: `f(H) V = V f(J)` for every bounded Borel symbol `f`. -/
theorem intertwine_borelOp {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m)
    (f : BoundedBorelFunction ℝ) :
    (borelOp H hH f).comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp
        (borelOp (krylovCompression hH hψ hm.ge) (krylovCompression_isSelfAdjoint hH hψ hm.ge) f)
          := by
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  set J := krylovCompression hH hψ hm.ge
  set V := krylovIsometryCLM hH hψ hm.ge
  -- Since `J` acts on a finite-dimensional space `ℂ^m`, its real spectrum is finite (equal to the
  -- range of the eigenvalues of `krylovMatrix H ψ₀ m`), so `f` agrees on `spectrum ℝ J` with a
  -- Lagrange interpolating polynomial `p : ℂ[X]`.
  have hmat_spec : spectrum ℝ J = Set.range (krylovMatrix_isHermitian H ψ₀ m).eigenvalues := by
    have hJ_eq : (J : EuclideanSpace ℂ (Fin m) →ₗ[ℂ] EuclideanSpace ℂ (Fin m)) =
        Matrix.toEuclideanLin (krylovMatrix H ψ₀ m) := by
      ext v i
      change J v i = (Matrix.toEuclideanLin (krylovMatrix H ψ₀ m) v) i
      rw [krylovCompression_apply_coord hH hψ hm.ge]
      rfl
    have hspec_eq : spectrum ℝ J = spectrum ℝ (krylovMatrix H ψ₀ m) := by
      have hspecC : spectrum ℂ J = spectrum ℂ (krylovMatrix H ψ₀ m) := by
        have h1 : spectrum ℂ J = spectrum ℂ (J : EuclideanSpace ℂ (Fin m) →ₗ[ℂ]
            EuclideanSpace ℂ (Fin m)) := by
          ext z
          simp only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
          constructor <;> intro h hunit
          · exact h (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mpr hunit)
          · exact h (ContinuousLinearMap.isUnit_iff_isUnit_toLinearMap.mp hunit)
        rw [h1, hJ_eq]
        exact Matrix.spectrum_toLpLin (𝕜 := ℂ) (A := krylovMatrix H ψ₀ m) 2
      ext r
      have hJ_iff : r ∈ spectrum ℝ J ↔ (r : ℂ) ∈ spectrum ℂ J := by
        simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      have hM_iff : r ∈ spectrum ℝ (krylovMatrix H ψ₀ m) ↔
          (r : ℂ) ∈ spectrum ℂ (krylovMatrix H ψ₀ m) := by
        simp [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      rw [hJ_iff, hM_iff, hspecC]
    rw [hspec_eq, (krylovMatrix_isHermitian H ψ₀ m).spectrum_real_eq_range_eigenvalues]
  have hfin : (spectrum ℝ J).Finite := by
    rw [hmat_spec]; exact Set.finite_range _
  let s : Finset ℝ := hfin.toFinset
  let p : ℂ[X] := Lagrange.interpolate s (fun r : ℝ ↦ (r : ℂ)) (fun r : ℝ ↦ f r)
  have hp_eq : ∀ r ∈ spectrum ℝ J, p.eval (r : ℂ) = f r := by
    intro r hr
    have hrs : r ∈ s := hfin.mem_toFinset.mpr hr
    exact Lagrange.eval_interpolate_at_node _ (Complex.ofReal_injective.injOn) hrs
  ext x
  have hμeq := spectralMeasure_krylovIsometry hH hψ hm x
  have hJ_zero : ‖(borelOp J hJ f - Polynomial.aeval J p) x‖ ^ 2 = 0 := by
    rw [norm_sq_borelOp_sub_aeval J hJ f p x]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_spectrum_spectralMeasure J hJ x] with r hr
    simp [hp_eq r hr]
  have hH_zero : ‖(borelOp H hH f - Polynomial.aeval H p) (V x)‖ ^ 2 = 0 := by
    rw [norm_sq_borelOp_sub_aeval H hH f p (V x), ← hμeq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_mem_spectrum_spectralMeasure J hJ x] with r hr
    simp [hp_eq r hr]
  have hJ_eq_p : borelOp J hJ f x = Polynomial.aeval J p x :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hJ_zero))
  have hH_eq_p : borelOp H hH f (V x) = Polynomial.aeval H p (V x) :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hH_zero))
  change borelOp H hH f (V x) = V (borelOp J hJ f x)
  rw [hH_eq_p, hJ_eq_p]
  exact congrArg (fun T ↦ T x) (intertwine_poly hH hψ hm p)

/-- Action on the initial state (`main.tex:406`): `f(H) |ψ₀⟩ = V f(J) |e₀⟩`. -/
theorem intertwine_borelOp_initial {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    (f : BoundedBorelFunction ℝ) :
    borelOp H hH f ψ₀ =
      krylovIsometryCLM hH hψ hm.ge
        (borelOp (krylovCompression hH hψ hm.ge) (krylovCompression_isSelfAdjoint hH hψ hm.ge) f
          (stdBasisVec m ⟨0, hm0⟩)) := by
  have h := congrArg (fun T ↦ T (stdBasisVec m ⟨0, hm0⟩)) (intertwine_borelOp hH hψ hm f)
  simpa [krylovIsometryCLM_zero hH hψ hm.ge hm0] using h

/-- Unitary time-evolution intertwining (`main.tex:421`):
`e^{-iHt} V = V e^{-iJt}`. -/
theorem intertwine_timeEvolution {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (t : ℝ) :
    (timeEvolution H t).comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp (timeEvolution (krylovCompression hH hψ hm.ge) t) := by
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  rw [timeEvolution_eq_cfc hH, timeEvolution_eq_cfc hJ]
  exact intertwine_cfc hH hψ hm (fun z : ℂ ↦ Complex.exp ((-Complex.I * (t : ℂ)) * z))
    (Complex.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn

/-- State-evolution compression (`main.tex:427`):
`e^{-iHt} |ψ₀⟩ = V e^{-iJt} |e₀⟩`. -/
theorem intertwine_timeEvolution_initial {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m) (t : ℝ) :
    timeEvolution H t ψ₀ =
      krylovIsometryCLM hH hψ hm.ge
        (timeEvolution (krylovCompression hH hψ hm.ge) t (stdBasisVec m ⟨0, hm0⟩)) := by
  have h := congrArg (fun T ↦ T (stdBasisVec m ⟨0, hm0⟩)) (intertwine_timeEvolution hH hψ hm t)
  simpa [krylovIsometryCLM_zero hH hψ hm.ge hm0] using h

/-- Exact finite Jacobi continued-fraction formula for the Green's function of `(H, ψ₀)`
(`main.tex:308-312`) when `krylovDim H ψ₀ = m` and `z.im ≠ 0`. -/
theorem greensFunction_eq_jacobiContFrac {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    {z : ℂ} (hz : z.im ≠ 0) :
    greensFunction H ψ₀ z = jacobiContFrac (lanczosA H ψ₀) (lanczosB H ψ₀) 0 m z := by
  have hresH : z ∈ resolventSet ℂ H := mem_resolventSet_of_im_ne_zero hH hz
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  have hresJ : z ∈ resolventSet ℂ (krylovCompression hH hψ hm.ge) :=
    mem_resolventSet_of_im_ne_zero hJ hz
  -- First reduce `G_H(z)` to `G_J(z)` via `intertwine_cfc`.
  have hG_eq : greensFunction H ψ₀ z =
      greensFunction (krylovCompression hH hψ hm.ge) (stdBasisVec m ⟨0, hm0⟩) z := by
    rw [greensFunction_eq_inner, greensFunction_eq_inner, resolvent_eq_cfc hH hresH,
      resolvent_eq_cfc hJ hresJ]
    have hnotmem : z ∉ spectrum ℂ H := by
      rw [spectrum.mem_iff, not_not]
      exact (spectrum.mem_resolventSet_iff).mp hresH
    have hcont : ContinuousOn (fun w : ℂ ↦ (z - w)⁻¹) (spectrum ℂ H) :=
      (continuousOn_const.sub continuousOn_id).inv₀ fun w hw hzw ↦
        hnotmem (by
          have h : z = w := sub_eq_zero.mp hzw
          exact h ▸ hw)
    have hint := congrArg (fun T ↦ T (stdBasisVec m ⟨0, hm0⟩))
      (intertwine_cfc hH hψ hm (fun w : ℂ ↦ (z - w)⁻¹) hcont)
    simp only [ContinuousLinearMap.comp_apply, krylovIsometryCLM_zero hH hψ hm.ge hm0] at hint
    rw [hint]
    calc ⟪ψ₀, krylovIsometryCLM hH hψ hm.ge
            ((cfc (fun w : ℂ ↦ (z - w)⁻¹) (krylovCompression hH hψ hm.ge))
              (stdBasisVec m ⟨0, hm0⟩))⟫_ℂ
        = ⟪krylovIsometryCLM hH hψ hm.ge (stdBasisVec m ⟨0, hm0⟩),
            krylovIsometryCLM hH hψ hm.ge
              ((cfc (fun w : ℂ ↦ (z - w)⁻¹) (krylovCompression hH hψ hm.ge))
                (stdBasisVec m ⟨0, hm0⟩))⟫_ℂ := by
            rw [krylovIsometryCLM_zero hH hψ hm.ge hm0]
      _ = ⟪stdBasisVec m ⟨0, hm0⟩,
            (cfc (fun w : ℂ ↦ (z - w)⁻¹) (krylovCompression hH hψ hm.ge))
              (stdBasisVec m ⟨0, hm0⟩)⟫_ℂ :=
            (krylovIsometry hH hψ hm.ge).inner_map_map _ _
  -- Next identify `G_J(z)` with `((z • 1 - krylovMatrix H ψ₀ m)⁻¹)_{0,0}`.
  rw [hG_eq, ← tridiagonalJacobi_resolvent_zero_zero (lanczosA H ψ₀) (lanczosB H ψ₀) 0 m hm0 hz]
  set M : Matrix (Fin m) (Fin m) ℂ := z • 1 - krylovMatrix H ψ₀ m
  have hunitM : IsUnit M :=
    isUnit_smul_one_sub_of_isHermitian (krylovMatrix_isHermitian H ψ₀ m) hz
  set Rop := Ring.inverse (algebraMap ℂ _ z - krylovCompression hH hψ hm.ge)
  have hRmul : (algebraMap ℂ _ z - krylovCompression hH hψ hm.ge) (Rop (stdBasisVec m ⟨0, hm0⟩)) =
      stdBasisVec m ⟨0, hm0⟩ := by
    have h1 : (algebraMap ℂ _ z - krylovCompression hH hψ hm.ge) * Rop = 1 :=
      Ring.mul_inverse_cancel _ hresJ
    exact congrArg (fun T ↦ T (stdBasisVec m ⟨0, hm0⟩)) h1
  let u : Fin m → ℂ := (Rop (stdBasisVec m ⟨0, hm0⟩)).ofLp
  have hMu : M *ᵥ u = Pi.single ⟨0, hm0⟩ 1 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin m) ↦ v i) hRmul
    simp only [sub_apply, Algebra.algebraMap_eq_smul_one,
      smul_apply, one_apply_eq_self, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, krylovCompression_apply_coord hH hψ hm.ge,
      stdBasisVec_apply] at hi
    have hM_u : (M *ᵥ u) i = z * u i - (krylovMatrix H ψ₀ m *ᵥ u) i := by
      simp [M, Matrix.sub_mulVec, Matrix.smul_mulVec]
    rw [hM_u]
    simpa [u, Pi.single_apply] using hi
  have hu_eq : u = M⁻¹ *ᵥ Pi.single ⟨0, hm0⟩ 1 := by
    calc u = (M⁻¹ * M) *ᵥ u := by
          rw [Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det _).mp hunitM),
            Matrix.one_mulVec]
      _ = M⁻¹ *ᵥ (M *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = M⁻¹ *ᵥ Pi.single ⟨0, hm0⟩ 1 := by rw [hMu]
  rw [greensFunction_eq_inner]
  have hinner : ⟪stdBasisVec m ⟨0, hm0⟩, Rop (stdBasisVec m ⟨0, hm0⟩)⟫_ℂ = u ⟨0, hm0⟩ := by
    simpa [u] using inner_stdBasisVec_left m ⟨0, hm0⟩ (Rop (stdBasisVec m ⟨0, hm0⟩))
  rw [hinner, hu_eq]
  simp only [M, krylovMatrix_eq_tridiagonalJacobi, Matrix.mulVec, dotProduct, Pi.single_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end IntertwiningRelations

section HeisenbergCorrelators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Heisenberg-evolved observable `A(t) = e^{iHt} A e^{-iHt}` (`main.tex:432`). -/
def heisenbergEvolve (H A : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  timeEvolution H (-t) * A * timeEvolution H t

/-- Single-time Heisenberg expectation value (`main.tex:432-435`):
`⟪ψ₀, A(t) ψ₀⟫ = ⟪e₀, e^{iJt} (V† A V) e^{-iJt} e₀⟫` for EVERY bounded operator `A`. -/
theorem singleTime_correlator_eq {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    (A : E →L[ℂ] E) (t : ℝ) :
    ⟪ψ₀, heisenbergEvolve H A t ψ₀⟫_ℂ =
      ⟪stdBasisVec m ⟨0, hm0⟩,
        heisenbergEvolve (krylovCompression hH hψ hm.ge)
          ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp (A.comp (krylovIsometryCLM hH hψ hm.ge)))
          t (stdBasisVec m ⟨0, hm0⟩)⟫_ℂ := by
  set V := krylovIsometryCLM hH hψ hm.ge
  set J := krylovCompression hH hψ hm.ge
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  unfold heisenbergEvolve
  have h1 : timeEvolution H t ψ₀ = V (timeEvolution J t (stdBasisVec m ⟨0, hm0⟩)) :=
    intertwine_timeEvolution_initial hH hψ hm hm0 t
  calc ⟪ψ₀, (timeEvolution H (-t) * A * timeEvolution H t) ψ₀⟫_ℂ
      = ⟪(timeEvolution H (-t)).adjoint ψ₀, A (timeEvolution H t ψ₀)⟫_ℂ := by
          change ⟪ψ₀, timeEvolution H (-t) (A (timeEvolution H t ψ₀))⟫_ℂ = _
          rw [ContinuousLinearMap.adjoint_inner_left]
    _ = ⟪timeEvolution H t ψ₀, A (timeEvolution H t ψ₀)⟫_ℂ := by
          rw [adjoint_timeEvolution hH (-t), neg_neg]
    _ = ⟪V (timeEvolution J t (stdBasisVec m ⟨0, hm0⟩)),
          A (V (timeEvolution J t (stdBasisVec m ⟨0, hm0⟩)))⟫_ℂ := by rw [h1]
    _ = ⟪timeEvolution J t (stdBasisVec m ⟨0, hm0⟩),
          (V.adjoint.comp (A.comp V)) (timeEvolution J t (stdBasisVec m ⟨0, hm0⟩))⟫_ℂ := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_right]
    _ = ⟪(timeEvolution J (-t)).adjoint (stdBasisVec m ⟨0, hm0⟩),
          (V.adjoint.comp (A.comp V)) (timeEvolution J t (stdBasisVec m ⟨0, hm0⟩))⟫_ℂ := by
          rw [adjoint_timeEvolution hJ (-t), neg_neg]
    _ = ⟪stdBasisVec m ⟨0, hm0⟩,
          (timeEvolution J (-t) * (V.adjoint.comp (A.comp V)) * timeEvolution J t)
            (stdBasisVec m ⟨0, hm0⟩)⟫_ℂ := by
          change _ = ⟪stdBasisVec m ⟨0, hm0⟩,
            timeEvolution J (-t) ((V.adjoint.comp (A.comp V))
              (timeEvolution J t (stdBasisVec m ⟨0, hm0⟩)))⟫_ℂ
          rw [ContinuousLinearMap.adjoint_inner_left]

/-- An observable `A` preserving `krylovSubspace H ψ₀ m` intertwines `V` with `V† A V`:
`A V = V (V† A V)`. -/
private theorem intertwine_of_invariant {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m)
    {A : E →L[ℂ] E} (hA : ∀ x ∈ krylovSubspace H ψ₀ m, A x ∈ krylovSubspace H ψ₀ m) :
    A.comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp
        ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp (A.comp (krylovIsometryCLM hH hψ hm.ge)))
          := by
  set V := krylovIsometryCLM hH hψ hm.ge
  ext v
  have hVv : V v ∈ krylovSubspace H ψ₀ m := by
    rw [← range_krylovIsometryCLM hH hψ hm.ge]; exact ⟨v, rfl⟩
  have hAVv : A (V v) ∈ krylovSubspace H ψ₀ m := hA _ hVv
  have hVV : V (V.adjoint (A (V v))) = (krylovSubspace H ψ₀ m).starProjection (A (V v)) := by
    have := congrArg (fun T ↦ T (A (V v))) (krylovIsometryCLM_comp_adjoint hH hψ hm.ge)
    simpa [V] using this
  change A (V v) = V (V.adjoint (A (V v)))
  rw [hVV, Submodule.starProjection_eq_self_iff.mpr hAVv]

/-- Intertwining for `heisenbergEvolve H A t` when `A` preserves `krylovSubspace H ψ₀ m`. -/
private theorem intertwine_heisenbergEvolve_of_invariant {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m)
    {A : E →L[ℂ] E} (hA : ∀ x ∈ krylovSubspace H ψ₀ m, A x ∈ krylovSubspace H ψ₀ m) (t : ℝ) :
    (heisenbergEvolve H A t).comp (krylovIsometryCLM hH hψ hm.ge) =
      (krylovIsometryCLM hH hψ hm.ge).comp
        (heisenbergEvolve (krylovCompression hH hψ hm.ge)
          ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp
            (A.comp (krylovIsometryCLM hH hψ hm.ge))) t) := by
  set V := krylovIsometryCLM hH hψ hm.ge
  set J := krylovCompression hH hψ hm.ge
  set At := V.adjoint.comp (A.comp V)
  unfold heisenbergEvolve
  calc (timeEvolution H (-t) * A * timeEvolution H t).comp V
      = (timeEvolution H (-t)).comp (A.comp ((timeEvolution H t).comp V)) := rfl
    _ = (timeEvolution H (-t)).comp (A.comp (V.comp (timeEvolution J t))) := by
          rw [intertwine_timeEvolution hH hψ hm t]
    _ = (timeEvolution H (-t)).comp ((A.comp V).comp (timeEvolution J t)) := by
          rw [ContinuousLinearMap.comp_assoc]
    _ = (timeEvolution H (-t)).comp ((V.comp At).comp (timeEvolution J t)) := by
          rw [intertwine_of_invariant hH hψ hm hA]
    _ = ((timeEvolution H (-t)).comp V).comp (At.comp (timeEvolution J t)) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = (V.comp (timeEvolution J (-t))).comp (At.comp (timeEvolution J t)) := by
          rw [intertwine_timeEvolution hH hψ hm (-t)]
    _ = V.comp (timeEvolution J (-t) * At * timeEvolution J t) := by
          simp only [ContinuousLinearMap.comp_assoc]; rfl

/-- Repaired multi-time Heisenberg correlator identity (`main.tex:438-441`): when every
observable in `ops` (or all observables after the
first) preserves the Krylov subspace `𝒦_m(H, |ψ₀⟩)`, the multi-time correlator reduces exactly
to the compressed operator `J` and compressed observables `Ã_s = V† A_s V`. -/
theorem multitime_correlator_eq {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    (ops : List ((E →L[ℂ] E) × ℝ))
    (hinv : ∀ p ∈ ops.tail, ∀ x ∈ krylovSubspace H ψ₀ m, p.1 x ∈ krylovSubspace H ψ₀ m) :
    ⟪ψ₀, (ops.map fun p ↦ heisenbergEvolve H p.1 p.2).prod ψ₀⟫_ℂ =
      ⟪stdBasisVec m ⟨0, hm0⟩,
        (ops.map fun p ↦ heisenbergEvolve (krylovCompression hH hψ hm.ge)
          ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp
            (p.1.comp (krylovIsometryCLM hH hψ hm.ge))) p.2).prod
          (stdBasisVec m ⟨0, hm0⟩)⟫_ℂ := by
  set V := krylovIsometryCLM hH hψ hm.ge
  set J := krylovCompression hH hψ hm.ge
  have hJ := krylovCompression_isSelfAdjoint hH hψ hm.ge
  -- Helper: any list whose elements all preserve `𝒦_m` intertwines `V`.
  have hprod_intertwine : ∀ l : List ((E →L[ℂ] E) × ℝ),
      (∀ p ∈ l, ∀ x ∈ krylovSubspace H ψ₀ m, p.1 x ∈ krylovSubspace H ψ₀ m) →
      (l.map fun p ↦ heisenbergEvolve H p.1 p.2).prod.comp V =
        V.comp (l.map fun p ↦ heisenbergEvolve J (V.adjoint.comp (p.1.comp V)) p.2).prod := by
    intro l
    induction l with
    | nil =>
      intro _; simp [ContinuousLinearMap.one_def]
    | cons hd tl ih =>
      intro hall
      simp only [List.map_cons, List.prod_cons]
      have hhd := intertwine_heisenbergEvolve_of_invariant hH hψ hm
        (hall hd List.mem_cons_self) hd.2
      have htl := ih (fun p hp ↦ hall p (List.mem_cons_of_mem _ hp))
      calc (heisenbergEvolve H hd.1 hd.2 * (tl.map fun p ↦ heisenbergEvolve H p.1 p.2).prod).comp V
          = (heisenbergEvolve H hd.1 hd.2).comp
              ((tl.map fun p ↦ heisenbergEvolve H p.1 p.2).prod.comp V) := rfl
        _ = (heisenbergEvolve H hd.1 hd.2).comp
              (V.comp (tl.map fun p ↦ heisenbergEvolve J
                (V.adjoint.comp (p.1.comp V)) p.2).prod) := by rw [htl]
        _ = ((heisenbergEvolve H hd.1 hd.2).comp V).comp
              (tl.map fun p ↦ heisenbergEvolve J
                (V.adjoint.comp (p.1.comp V)) p.2).prod := by rw [ContinuousLinearMap.comp_assoc]
        _ = (V.comp (heisenbergEvolve J (V.adjoint.comp (hd.1.comp V)) hd.2)).comp
              (tl.map fun p ↦ heisenbergEvolve J
                (V.adjoint.comp (p.1.comp V)) p.2).prod := by rw [hhd]
        _ = V.comp (heisenbergEvolve J (V.adjoint.comp (hd.1.comp V)) hd.2 *
              (tl.map fun p ↦ heisenbergEvolve J
                (V.adjoint.comp (p.1.comp V)) p.2).prod) := by
              rw [ContinuousLinearMap.comp_assoc]; rfl
  cases ops with
  | nil =>
    simp only [List.map_nil, List.prod_nil, one_apply_eq_self]
    conv_lhs => rw [← krylovIsometryCLM_zero hH hψ hm.ge hm0]
    exact (krylovIsometry hH hψ hm.ge).inner_map_map _ _
  | cons hd tl =>
    simp only [List.tail_cons] at hinv
    simp only [List.map_cons, List.prod_cons]
    set w := (tl.map fun p ↦ heisenbergEvolve J (V.adjoint.comp (p.1.comp V)) p.2).prod
      (stdBasisVec m ⟨0, hm0⟩)
    have htl_apply : (tl.map fun p ↦ heisenbergEvolve H p.1 p.2).prod ψ₀ = V w := by
      have h := congrArg (fun T ↦ T (stdBasisVec m ⟨0, hm0⟩)) (hprod_intertwine tl hinv)
      simpa [V, w, krylovIsometryCLM_zero hH hψ hm.ge hm0] using h
    change ⟪ψ₀, heisenbergEvolve H hd.1 hd.2
        ((tl.map fun p ↦ heisenbergEvolve H p.1 p.2).prod ψ₀)⟫_ℂ =
      ⟪stdBasisVec m ⟨0, hm0⟩, heisenbergEvolve J (V.adjoint.comp (hd.1.comp V)) hd.2 w⟫_ℂ
    rw [htl_apply]
    -- Now reduce `⟪ψ₀, heisenbergEvolve H hd.1 hd.2 (V w)⟫` to `⟪e₀, heisenbergEvolve J hd_tilde
    -- hd.2 w⟫`.
    unfold heisenbergEvolve
    have hVt : timeEvolution H hd.2 (V w) = V (timeEvolution J hd.2 w) :=
      congrArg (fun T ↦ T w) (intertwine_timeEvolution hH hψ hm hd.2)
    have hV0 : timeEvolution H hd.2 ψ₀ = V (timeEvolution J hd.2 (stdBasisVec m ⟨0, hm0⟩)) :=
      intertwine_timeEvolution_initial hH hψ hm hm0 hd.2
    calc ⟪ψ₀, (timeEvolution H (-hd.2) * hd.1 * timeEvolution H hd.2) (V w)⟫_ℂ
        = ⟪(timeEvolution H (-hd.2)).adjoint ψ₀, hd.1 (timeEvolution H hd.2 (V w))⟫_ℂ := by
            change ⟪ψ₀, timeEvolution H (-hd.2) (hd.1 (timeEvolution H hd.2 (V w)))⟫_ℂ = _
            rw [ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪timeEvolution H hd.2 ψ₀, hd.1 (timeEvolution H hd.2 (V w))⟫_ℂ := by
            rw [adjoint_timeEvolution hH (-hd.2), neg_neg]
      _ = ⟪V (timeEvolution J hd.2 (stdBasisVec m ⟨0, hm0⟩)),
            hd.1 (V (timeEvolution J hd.2 w))⟫_ℂ := by rw [hV0, hVt]
      _ = ⟪timeEvolution J hd.2 (stdBasisVec m ⟨0, hm0⟩),
            (V.adjoint.comp (hd.1.comp V)) (timeEvolution J hd.2 w)⟫_ℂ := by
            rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
              ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪(timeEvolution J (-hd.2)).adjoint (stdBasisVec m ⟨0, hm0⟩),
            (V.adjoint.comp (hd.1.comp V)) (timeEvolution J hd.2 w)⟫_ℂ := by
            rw [adjoint_timeEvolution hJ (-hd.2), neg_neg]
      _ = ⟪stdBasisVec m ⟨0, hm0⟩,
            (timeEvolution J (-hd.2) * (V.adjoint.comp (hd.1.comp V)) *
              timeEvolution J hd.2) w⟫_ℂ := by
            change _ = ⟪stdBasisVec m ⟨0, hm0⟩,
              timeEvolution J (-hd.2)
                ((V.adjoint.comp (hd.1.comp V)) (timeEvolution J hd.2 w))⟫_ℂ
            rw [ContinuousLinearMap.adjoint_inner_left]

/-- Repaired two-time Heisenberg correlator identity (`main.tex:445`):
when `B` preserves `𝒦_m(H, |ψ₀⟩)`,
`⟪ψ₀, A(t) B(s) ψ₀⟫ = ⟪e₀, e^{iJt} Ã e^{-iJ(t-s)} B̃ e^{-iJs} e₀⟫`. -/
theorem twotime_correlator_eq {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {ψ₀ : E} (hψ : ‖ψ₀‖ = 1) {m : ℕ} (hm : krylovDim H ψ₀ = m) (hm0 : 0 < m)
    (A B : E →L[ℂ] E) (hB : ∀ x ∈ krylovSubspace H ψ₀ m, B x ∈ krylovSubspace H ψ₀ m) (t s : ℝ) :
    ⟪ψ₀, (heisenbergEvolve H A t * heisenbergEvolve H B s) ψ₀⟫_ℂ =
      ⟪stdBasisVec m ⟨0, hm0⟩,
        (timeEvolution (krylovCompression hH hψ hm.ge) (-t) *
          ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp (A.comp (krylovIsometryCLM hH hψ hm.ge))) *
          timeEvolution (krylovCompression hH hψ hm.ge) (t - s) *
          ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp (B.comp (krylovIsometryCLM hH hψ hm.ge))) *
          timeEvolution (krylovCompression hH hψ hm.ge) s)
          (stdBasisVec m ⟨0, hm0⟩)⟫_ℂ := by
  have h := multitime_correlator_eq hH hψ hm hm0 [(A, t), (B, s)] (by
    intro p hp; simp only [List.tail_cons, List.mem_singleton] at hp; subst hp; exact hB)
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  rw [h]
  set J := krylovCompression hH hψ hm.ge
  set At := (krylovIsometryCLM hH hψ hm.ge).adjoint.comp (A.comp (krylovIsometryCLM hH hψ hm.ge))
  set Bt := (krylovIsometryCLM hH hψ hm.ge).adjoint.comp (B.comp (krylovIsometryCLM hH hψ hm.ge))
  have hcomb : heisenbergEvolve J At t * heisenbergEvolve J Bt s =
      timeEvolution J (-t) * At * timeEvolution J (t - s) * Bt * timeEvolution J s := by
    unfold heisenbergEvolve
    have hts : timeEvolution J t * timeEvolution J (-s) = timeEvolution J (t - s) := by
      rw [← timeEvolution_add, sub_eq_add_neg]
    calc (timeEvolution J (-t) * At * timeEvolution J t) *
            (timeEvolution J (-s) * Bt * timeEvolution J s)
        = timeEvolution J (-t) * At * (timeEvolution J t * timeEvolution J (-s)) *
            Bt * timeEvolution J s := by simp only [mul_assoc]
      _ = timeEvolution J (-t) * At * timeEvolution J (t - s) * Bt * timeEvolution J s := by
            rw [hts]
  rw [hcomb]

/-- Counterexample to the unrestricted multi-time / two-time correlator formula
(`main.tex:438-447`): on `ℂ^3` with `H = diag(0, 1, 2)`, unit state `|ψ₀⟩ = (|0⟩ + |1⟩) / √2`
(Krylov dimension `m = 2`), and Hermitian observable `A = |0⟩⟨2| + |2⟩⟨0|` coupling `𝒦_2` to
`𝒦_2ᗮ`, at `t = s = 0` we have `⟪ψ₀, A(0) A(0) ψ₀⟫ = 1/2 ≠ 0 = ⟪e₀, Ã(0) Ã(0) e₀⟫`. -/
theorem twotime_correlator_counterexample :
    ∃ (H A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3))
      (ψ₀ : EuclideanSpace ℂ (Fin 3)) (hH : IsSelfAdjoint H) (hψ : ‖ψ₀‖ = 1)
      (hm : krylovDim H ψ₀ = 2),
      IsSelfAdjoint A ∧
      ⟪ψ₀, (heisenbergEvolve H A 0 * heisenbergEvolve H A 0) ψ₀⟫_ℂ ≠
        ⟪stdBasisVec 2 ⟨0, by decide⟩,
          (heisenbergEvolve (krylovCompression hH hψ hm.ge)
            ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp
              (A.comp (krylovIsometryCLM hH hψ hm.ge))) 0 *
          heisenbergEvolve (krylovCompression hH hψ hm.ge)
            ((krylovIsometryCLM hH hψ hm.ge).adjoint.comp
              (A.comp (krylovIsometryCLM hH hψ hm.ge))) 0)
            (stdBasisVec 2 ⟨0, by decide⟩)⟫_ℂ := by
  -- Define `H = diag(0, 1, 2)` and `A = |0⟩⟨2| + |2⟩⟨0|` on `EuclideanSpace ℂ (Fin 3)`.
  let Hmat : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 1, 2]
  let H : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Matrix.toEuclideanLin Hmat).toContinuousLinearMap
  have hH : IsSelfAdjoint H := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    change (Matrix.toEuclideanLin Hmat).IsSymmetric
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Hmat]
  let Amat : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j ↦ if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1 else 0
  let A : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) :=
    (Matrix.toEuclideanLin Amat).toContinuousLinearMap
  have hA : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    change (Matrix.toEuclideanLin Amat).IsSymmetric
    rw [Matrix.isSymmetric_toEuclideanLin_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Amat]
  let c : ℝ := (Real.sqrt 2)⁻¹
  have hc_sq : c ^ 2 = (2 : ℝ)⁻¹ := by
    dsimp [c]; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  let ψ₀ : EuclideanSpace ℂ (Fin 3) := WithLp.toLp 2 ![(c : ℂ), (c : ℂ), 0]
  have hψ : ‖ψ₀‖ = 1 := by
    have hsq : ‖ψ₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [ψ₀, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, norm_zero, zero_pow two_ne_zero, add_zero]
      linarith [hc_sq]
    nlinarith [norm_nonneg ψ₀]
  have hH_apply : ∀ v : EuclideanSpace ℂ (Fin 3), H v = WithLp.toLp 2 (Hmat *ᵥ v.ofLp) := fun v ↦
    Matrix.toLpLin_apply 2 2 Hmat v
  have hA_apply : ∀ v : EuclideanSpace ℂ (Fin 3), A v = WithLp.toLp 2 (Amat *ᵥ v.ofLp) := fun v ↦
    Matrix.toLpLin_apply 2 2 Amat v
  -- Compute Lanczos vectors: `K_0 = (c, c, 0)`, `a_0 = 1/2`, `A_1 = (-c/2, c/2, 0)`, `b_1 = 1/2`,
  -- `K_1 = (-c, c, 0)`, `a_1 = 1/2`, `A_2 = 0`, `b_2 = 0`, so `krylovDim H ψ₀ = 2`.
  have hHψ₀ : H ψ₀ = WithLp.toLp 2 ![0, (c : ℂ), 0] := by
    rw [hH_apply]
    ext i; fin_cases i <;> simp [Hmat, ψ₀, Matrix.mulVec_diagonal]
  have ha₀ : lanczosA H ψ₀ 0 = 1 / 2 := by
    rw [lanczosA_eq_re_inner, krylovVec_zero, hHψ₀, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ₀, dotProduct, Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, Complex.conj_ofReal, zero_mul, zero_add, add_zero, RCLike.re_to_complex,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [hc_sq]
  have hres₀ : lanczosResidual H ψ₀ 0 = WithLp.toLp 2 ![(-(c / 2) : ℂ), ((c / 2) : ℂ), 0] := by
    rw [lanczosResidual_eq, krylovVec_zero, lanczosPrev_zero, lanczosB_zero, ha₀, hHψ₀]
    ext i
    fin_cases i <;>
      simp [ψ₀] <;> ring
  have hb₁ : lanczosB H ψ₀ 1 = 1 / 2 := by
    rw [lanczosB_succ, hres₀]
    have hsq : ‖(WithLp.toLp 2 ![(-(c / 2) : ℂ), ((c / 2) : ℂ),
      0] : EuclideanSpace ℂ (Fin 3))‖ ^ 2 =
        (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, norm_neg, norm_div,
        Complex.norm_real, Real.norm_eq_abs, norm_ofNat, norm_zero, zero_pow two_ne_zero,
        add_zero]
      have : (|c| / 2) ^ 2 = c ^ 2 / 4 := by rw [div_pow, sq_abs]; norm_num
      linarith [this, hc_sq]
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(-(c / 2) : ℂ), ((c / 2) : ℂ), 0] :
      EuclideanSpace ℂ (Fin 3))]
  have hK₁ : krylovVec H ψ₀ 1 = WithLp.toLp 2 ![(-c : ℂ), (c : ℂ), 0] := by
    rw [krylovVec_succ, hb₁, hres₀]
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    ext i
    fin_cases i <;> simp <;> ring
  have hHK₁ : H (krylovVec H ψ₀ 1) = WithLp.toLp 2 ![0, (c : ℂ), 0] := by
    rw [hK₁, hH_apply]
    ext i; fin_cases i <;> simp [Hmat, Matrix.mulVec_diagonal]
  have ha₁ : lanczosA H ψ₀ 1 = 1 / 2 := by
    rw [lanczosA_eq_re_inner, hHK₁, hK₁, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, Complex.conj_ofReal, zero_mul, zero_add, add_zero, RCLike.re_to_complex,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    linarith [hc_sq]
  have hres₁ : lanczosResidual H ψ₀ 1 = 0 := by
    rw [lanczosResidual_eq, hHK₁, hK₁, ha₁, hb₁, lanczosPrev_succ, krylovVec_zero]
    ext i
    fin_cases i <;> simp [ψ₀]
    ring
  have hK₂ : krylovVec H ψ₀ 2 = 0 := by
    rw [krylovVec_succ_eq_zero_iff, lanczosB_succ, hres₁, norm_zero]
  have hm : krylovDim H ψ₀ = 2 := by
    exact (krylovDim_eq_nat_iff H ψ₀ 2).mpr ⟨fun k hk ↦ by
      interval_cases k
      · intro h0
        have h0' : ‖ψ₀‖ = 0 := by simpa [krylovVec_zero] using congrArg norm h0
        linarith
      · intro h1
        have h1' : krylovVec H ψ₀ (0 + 1) = 0 := h1
        rw [krylovVec_succ_eq_zero_iff, hb₁] at h1'
        norm_num at h1', hK₂⟩
  refine ⟨H, A, ψ₀, hH, hψ, hm, hA, ?_⟩
  -- Compute LHS = 1/2 and RHS = 0 (since `A` maps `K_0, K_1` into `span{|2⟩} ⊥ 𝒦_2`).
  have hA_on_0 : A ψ₀ = WithLp.toLp 2 ![0, 0, (c : ℂ)] := by
    rw [hA_apply]
    ext i; fin_cases i <;> simp [Amat, ψ₀, Matrix.mulVec, dotProduct]
  have hA_on_1 : A (krylovVec H ψ₀ 1) = WithLp.toLp 2 ![0, 0, (-c : ℂ)] := by
    rw [hK₁, hA_apply]
    ext i; fin_cases i <;> simp [Amat, Matrix.mulVec, dotProduct]
  have hAAψ₀ : A (A ψ₀) = WithLp.toLp 2 ![(c : ℂ), 0, 0] := by
    rw [hA_on_0, hA_apply]
    ext i; fin_cases i <;> simp [Amat, Matrix.mulVec, dotProduct]
  have hLHS : ⟪ψ₀, (heisenbergEvolve H A 0 * heisenbergEvolve H A 0) ψ₀⟫_ℂ = (1 / 2 : ℂ) := by
    simp only [heisenbergEvolve, neg_zero, timeEvolution_zero, one_mul, mul_one]
    change ⟪ψ₀, A (A ψ₀)⟫_ℂ = (1 / 2 : ℂ)
    rw [hAAψ₀, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [ψ₀, dotProduct, Fin.sum_univ_three, Pi.star_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Complex.star_def, Complex.conj_ofReal, zero_mul, add_zero, ← Complex.ofReal_mul]
    have hc_eq : c * c = (1 / 2 : ℝ) := by linarith [hc_sq]
    rw [hc_eq]
    norm_num
  have hAt_zero : (krylovIsometryCLM hH hψ hm.ge).adjoint.comp
      (A.comp (krylovIsometryCLM hH hψ hm.ge)) = 0 := by
    ext v i
    have hv : v = v 0 • stdBasisVec 2 0 + v 1 • stdBasisVec 2 1 := by
      ext k; fin_cases k <;> simp [stdBasisVec_apply]
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      krylovIsometryCLM_adjoint_apply, hv, map_add, map_smul, map_smul,
      krylovIsometryCLM_stdBasisVec, krylovIsometryCLM_stdBasisVec,
      Fin.val_zero, Fin.val_one, krylovVec_zero,
      map_add, map_smul, map_smul, hA_on_0, hA_on_1]
    fin_cases i
    · simp only [krylovVec_zero, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp [ψ₀]
    · simp only [hK₁, inner_add_right, inner_smul_right,
        EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp
  rw [hLHS, hAt_zero]
  simp [heisenbergEvolve]

end HeisenbergCorrelators

end Papers.arxiv_2510_11786
