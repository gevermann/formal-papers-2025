/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Jacob Johnston, Carl
   Schildkraut, Michael Tait, "Expansion in Distance Matrices", arXiv:2503.10895,
   https://arxiv.org/abs/2503.10895. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_10895.Defs

import PaperLib.Analysis.Matrix.Interlacing
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Courant–Fischer Characterization for Normalized Distance Laplacians (`arXiv:2503.10895`)

Formalizes Lemma 2.1 (`\label{Courant-Fischer}`, `latex.tex:174-189`) and the basic spectral
properties (`0 = ∂_1 < ∂_2 ≤ ... ≤ ∂_n ≤ 2`) of the normalized distance Laplacian for both finite
metric spaces and finite connected graphs, proved under standard Lean axioms.

## Main declarations

- `metricNormDistLapEigenvalue_nonneg`, `metricNormDistLapEigenvalue_le_two`,
  `metricNormDistLapEigenvalue_zero`, `metricSpectralGap_pos`
- `exists_eigenvector_metricSpectralGap`, `metricSpectralGap_le_rayleigh_of_orthog`
- `metricSpectralGap_eq_sInf_orthog`, `le_metricSpectralGap_of_forall_orthog`,
  `metricSpectralGap_eq_sSup_sInf`
- `metricNormDistLapRayleigh_graphMetricSpace`, `graph_courant_fischer`
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace

namespace Papers.arxiv_2503_10895

section MetricCourantFischer

variable {X : Type*} [Fintype X] [MetricSpace X]

private lemma metricSqrt_mul_invSqrt [DecidableEq X] [Nontrivial X] (x : X → ℝ) :
    metricSqrtTransmissionMatrix X *ᵥ (metricInvSqrtTransmissionMatrix X *ᵥ x) = x := by
  ext u
  rw [metricSqrtTransmissionMatrix_mulVec_apply, metricInvSqrtTransmissionMatrix_mulVec_apply,
    mul_inv_cancel_left₀ (Real.sqrt_pos.mpr (metricTransmission_pos u)).ne']

private lemma metricInvSqrt_mul_sqrt [DecidableEq X] [Nontrivial X] (y : X → ℝ) :
    metricInvSqrtTransmissionMatrix X *ᵥ (metricSqrtTransmissionMatrix X *ᵥ y) = y := by
  ext u
  rw [metricInvSqrtTransmissionMatrix_mulVec_apply, metricSqrtTransmissionMatrix_mulVec_apply,
    inv_mul_cancel_left₀ (Real.sqrt_pos.mpr (metricTransmission_pos u)).ne']

private lemma metricNormDistLapMatrix_mulVec_sqrtTransmission [DecidableEq X] [Nontrivial X] :
    metricNormDistLapMatrix X *ᵥ (fun u ↦ Real.sqrt (metricTransmission X u)) = 0 := by
  have h1 : (fun u ↦ Real.sqrt (metricTransmission X u)) =
      metricSqrtTransmissionMatrix X *ᵥ (fun _ ↦ (1 : ℝ)) := by
    ext u; simp
  have hL1 : metricDistLapMatrix X *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
    ext u
    rw [metricDistLapMatrix_def, Matrix.sub_mulVec, Pi.sub_apply, Pi.zero_apply,
      metricTransmissionMatrix_def, Matrix.mulVec_diagonal, mul_one, Matrix.mulVec, dotProduct,
      metricTransmission_def]
    simp only [metricDistMatrix_apply, mul_one, sub_self]
  rw [h1, metricNormDistLapMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    metricInvSqrt_mul_sqrt, hL1, Matrix.mulVec_zero]

private lemma dotProduct_metricNormDistLapMatrix_mulVec_eq_half_sum [DecidableEq X] [Nontrivial X]
    (x : X → ℝ) :
    x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) =
      2⁻¹ * ∑ u : X, ∑ v : X,
        dist u v *
          (x u / Real.sqrt (metricTransmission X u) -
            x v / Real.sqrt (metricTransmission X v)) ^ 2 := by
  let y : X → ℝ := metricInvSqrtTransmissionMatrix X *ᵥ x
  have hxy : metricSqrtTransmissionMatrix X *ᵥ y = x := metricSqrt_mul_invSqrt x
  have h2 := two_mul_dotProduct_metricDistLapMatrix_mulVec y
  have hq : x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) = y ⬝ᵥ (metricDistLapMatrix X *ᵥ y) := by
    rw [← hxy, dotProduct_metricNormDistLapMatrix_mulVec_sqrt]
  have hy_apply : ∀ u : X, y u = x u / Real.sqrt (metricTransmission X u) := fun u ↦ by
    simp [y, div_eq_inv_mul]
  rw [hq]
  have hsum : ∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2 =
      ∑ u : X, ∑ v : X,
        dist u v *
          (x u / Real.sqrt (metricTransmission X u) -
            x v / Real.sqrt (metricTransmission X v)) ^ 2 :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by rw [hy_apply, hy_apply]
  linarith

private lemma posSemidef_metricNormDistLapMatrix [DecidableEq X] [Nontrivial X] :
    (metricNormDistLapMatrix X).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg isHermitian_metricNormDistLapMatrix ?_
  intro x
  rw [star_trivial, dotProduct_metricNormDistLapMatrix_mulVec_eq_half_sum]
  exact mul_nonneg (by norm_num) <|
    Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (sq_nonneg _)

private lemma dotProduct_metricNormDistLapMatrix_mulVec_le_two_mul [DecidableEq X] [Nontrivial X]
    (x : X → ℝ) :
    x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) ≤ 2 * (x ⬝ᵥ x) := by
  let y : X → ℝ := metricInvSqrtTransmissionMatrix X *ᵥ x
  have hxy : metricSqrtTransmissionMatrix X *ᵥ y = x := metricSqrt_mul_invSqrt x
  have hq : x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) = y ⬝ᵥ (metricDistLapMatrix X *ᵥ y) := by
    rw [← hxy, dotProduct_metricNormDistLapMatrix_mulVec_sqrt]
  have h2 := two_mul_dotProduct_metricDistLapMatrix_mulVec y
  have hsum_le : ∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2 ≤
      4 * ∑ u : X, metricTransmission X u * y u ^ 2 := by
    have h1 : ∑ u : X, ∑ v : X, dist u v * (y u - y v) ^ 2 ≤
        ∑ u : X, ∑ v : X, dist u v * (2 * (y u ^ 2 + y v ^ 2)) :=
      Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦
        mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y u + y v)]) dist_nonneg
    have h2' : ∑ u : X, ∑ v : X, dist u v * (2 * (y u ^ 2 + y v ^ 2)) =
        2 * (∑ u : X, ∑ v : X, dist u v * y u ^ 2) +
          2 * (∑ u : X, ∑ v : X, dist u v * y v ^ 2) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by ring
    have hA : ∑ u : X, ∑ v : X, dist u v * y u ^ 2 =
        ∑ u : X, metricTransmission X u * y u ^ 2 :=
      Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.sum_mul, metricTransmission_def]
    have hB : ∑ u : X, ∑ v : X, dist u v * y v ^ 2 =
        ∑ v : X, metricTransmission X v * y v ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [metricTransmission_def, Finset.sum_mul]
      exact Finset.sum_congr rfl fun u _ ↦ by rw [dist_comm]
    linarith
  have hden : x ⬝ᵥ x = ∑ u : X, metricTransmission X u * y u ^ 2 := by
    rw [← hxy]
    simp only [dotProduct, metricSqrtTransmissionMatrix_mulVec_apply]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hsq := Real.mul_self_sqrt (metricTransmission_nonneg u)
    calc Real.sqrt (metricTransmission X u) * y u * (Real.sqrt (metricTransmission X u) * y u)
        = (Real.sqrt (metricTransmission X u) * Real.sqrt (metricTransmission X u)) * y u ^ 2 := by
          ring
      _ = metricTransmission X u * y u ^ 2 := by rw [hsq]
  linarith

private lemma metricNormDistLapMatrix_mulVec_eq_zero_iff [DecidableEq X] [Nontrivial X]
    {x : X → ℝ} (hx : metricNormDistLapMatrix X *ᵥ x = 0) :
    ∃ c : ℝ, x = c • fun u ↦ Real.sqrt (metricTransmission X u) := by
  have hzero : x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
  rw [dotProduct_metricNormDistLapMatrix_mulVec_eq_half_sum, mul_eq_zero] at hzero
  have hsum0 := hzero.resolve_left (by norm_num)
  have hterm0 : ∀ u v : X,
      dist u v *
        (x u / Real.sqrt (metricTransmission X u) -
          x v / Real.sqrt (metricTransmission X v)) ^ 2 = 0 :=
    fun u v ↦ (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ by positivity).mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ by positivity).mp hsum0 u (Finset.mem_univ u))
      v (Finset.mem_univ v)
  obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
  let t : X → ℝ := fun u ↦ Real.sqrt (metricTransmission X u)
  have ht_pos : ∀ u : X, 0 < t u := fun u ↦ Real.sqrt_pos.mpr (metricTransmission_pos u)
  refine ⟨x u₀ / t u₀, funext fun u ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul]
  by_cases hu : u = u₀
  · rw [hu]; exact (div_mul_cancel₀ _ (ht_pos u₀).ne').symm
  · have hd : dist u₀ u ≠ 0 := (dist_pos.mpr (Ne.symm hu)).ne'
    have hdiv : x u / t u = x u₀ / t u₀ := (sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hterm0 u₀ u)).resolve_left hd))).symm
    exact (div_eq_iff (ht_pos u).ne').mp hdiv

private lemma isSymm_metricNormDistLapLin [DecidableEq X] :
    (metricNormDistLapMatrix X).toEuclideanLin.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_metricNormDistLapMatrix (X := X))

private noncomputable def metricEigenvectorBasis [DecidableEq X] :
    OrthonormalBasis (Fin (Fintype.card X)) ℝ (EuclideanSpace ℝ X) :=
  (isSymm_metricNormDistLapLin (X := X)).eigenvectorBasis finrank_euclideanSpace

private def lastFin [Nontrivial X] : Fin (Fintype.card X) :=
  ⟨Fintype.card X - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

private lemma metricEigenvectorBasis_apply [DecidableEq X] (k : Fin (Fintype.card X)) :
    metricNormDistLapMatrix X *ᵥ (metricEigenvectorBasis (X := X) k).ofLp =
      (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀ k •
        (metricEigenvectorBasis (X := X) k).ofLp := by
  have ha := (isSymm_metricNormDistLapLin (X := X)).apply_eigenvectorBasis finrank_euclideanSpace k
  change (metricNormDistLapMatrix X).toEuclideanLin (metricEigenvectorBasis (X := X) k) =
    (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀ k •
      metricEigenvectorBasis (X := X) k at ha
  simpa only [Matrix.toLpLin_apply, WithLp.ofLp_smul] using congrArg WithLp.ofLp ha

private lemma metricEigenvectorBasis_dot_self [DecidableEq X] (k : Fin (Fintype.card X)) :
    (metricEigenvectorBasis (X := X) k).ofLp ⬝ᵥ (metricEigenvectorBasis (X := X) k).ofLp = 1 := by
  have hinner :
      inner ℝ (metricEigenvectorBasis (X := X) k) (metricEigenvectorBasis (X := X) k) =
        (metricEigenvectorBasis (X := X) k).ofLp ⬝ᵥ (metricEigenvectorBasis (X := X) k).ofLp := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rw [← hinner, real_inner_self_eq_norm_sq, (metricEigenvectorBasis (X := X)).orthonormal.1 k,
    one_pow]

/-- Every eigenvalue of the normalized distance Laplacian of a nontrivial finite metric space is
nonnegative. -/
theorem metricNormDistLapEigenvalue_nonneg [Nontrivial X] (i : Fin (Fintype.card X)) :
    0 ≤ metricNormDistLapEigenvalue X i := by
  classical
  rw [metricNormDistLapEigenvalue_def]
  exact posSemidef_metricNormDistLapMatrix.eigenvaluesInc_nonneg i

/-- Every eigenvalue of the normalized distance Laplacian of a nontrivial finite metric space is
at most `2`. -/
theorem metricNormDistLapEigenvalue_le_two [Nontrivial X] (i : Fin (Fintype.card X)) :
    metricNormDistLapEigenvalue X i ≤ 2 := by
  classical
  rw [metricNormDistLapEigenvalue_def]
  let k : Fin (Fintype.card X) := i.rev
  let x : X → ℝ := (metricEigenvectorBasis (X := X) k).ofLp
  have heig : metricNormDistLapMatrix X *ᵥ x =
      (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc i • x := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def]
    exact metricEigenvectorBasis_apply k
  have hle := dotProduct_metricNormDistLapMatrix_mulVec_le_two_mul x
  rw [heig, dotProduct_smul, smul_eq_mul, metricEigenvectorBasis_dot_self k, mul_one] at hle
  linarith

/-- The smallest eigenvalue of the normalized distance Laplacian of a nontrivial finite metric
space is `0`. -/
theorem metricNormDistLapEigenvalue_zero [Nontrivial X] :
    metricNormDistLapEigenvalue X ⟨0, Fintype.card_pos⟩ = 0 := by
  classical
  apply le_antisymm
  · rw [metricNormDistLapEigenvalue_def]
    let v : X → ℝ := fun u ↦ Real.sqrt (metricTransmission X u)
    have hv_ne : v ≠ 0 := by
      obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
      intro h0
      have hu := congrFun h0 u₀
      exact (Real.sqrt_pos.mpr (metricTransmission_pos u₀)).ne' hu
    have hle :=
      (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc_zero_le_rayleighQuotient hv_ne
    have hray : Matrix.rayleighQuotient (metricNormDistLapMatrix X) v = 0 := by
      rw [Matrix.rayleighQuotient_def, metricNormDistLapMatrix_mulVec_sqrtTransmission,
        dotProduct_zero, zero_div]
    linarith
  · exact metricNormDistLapEigenvalue_nonneg ⟨0, Fintype.card_pos⟩

private lemma metricEigenvectorBasis_last_eq_smul_sqrtTransmission [DecidableEq X] [Nontrivial X] :
    ∃ c : ℝ, c ≠ 0 ∧
      (metricEigenvectorBasis (X := X) lastFin).ofLp =
        c • fun u ↦ Real.sqrt (metricTransmission X u) := by
  have heig0 : (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀ lastFin = 0 := by
    rw [← (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc_rev_eq_eigenvalues₀
        lastFin,
      show (lastFin (X := X)).rev = ⟨0, Fintype.card_pos⟩ from
        Fin.ext (by simp only [Fin.val_rev, lastFin]; omega),
      ← metricNormDistLapEigenvalue_def, metricNormDistLapEigenvalue_zero]
  have hmul : metricNormDistLapMatrix X *ᵥ (metricEigenvectorBasis (X := X) lastFin).ofLp = 0 := by
    rw [metricEigenvectorBasis_apply, heig0, zero_smul]
  obtain ⟨c, hc⟩ := metricNormDistLapMatrix_mulVec_eq_zero_iff hmul
  refine ⟨c, fun hc0 ↦ ?_, hc⟩
  have hb0 : metricEigenvectorBasis (X := X) lastFin = 0 :=
    WithLp.ofLp_injective 2 (by simp [hc, hc0])
  have hnorm := (metricEigenvectorBasis (X := X)).orthonormal.1 lastFin
  rw [hb0, norm_zero] at hnorm
  norm_num at hnorm

/-- The spectral gap of a nontrivial finite metric space is strictly positive. -/
theorem metricSpectralGap_pos [Nontrivial X] : 0 < metricSpectralGap X := by
  classical
  have hnn : 0 ≤ metricSpectralGap X := by
    rw [metricSpectralGap_def]
    exact metricNormDistLapEigenvalue_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · exfalso
    let k1 : Fin (Fintype.card X) := (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card X)).rev
    have hk_ne : k1 ≠ lastFin := fun h ↦ by
      have hv := congrArg Fin.val h
      simp only [k1, Fin.val_rev, lastFin] at hv
      have := Fintype.one_lt_card (α := X); omega
    obtain ⟨c₀, hc₀, hlast⟩ := metricEigenvectorBasis_last_eq_smul_sqrtTransmission (X := X)
    have heig1 : (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀ k1 = 0 := by
      rw [← (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc_def,
        ← metricNormDistLapEigenvalue_def, ← metricSpectralGap_def, ← h0]
    have hmul1 : metricNormDistLapMatrix X *ᵥ (metricEigenvectorBasis (X := X) k1).ofLp = 0 := by
      rw [metricEigenvectorBasis_apply, heig1, zero_smul]
    obtain ⟨c₁, hc₁⟩ := metricNormDistLapMatrix_mulVec_eq_zero_iff hmul1
    have hc₁_ne : c₁ ≠ 0 := fun h ↦ by
      have hb0 : metricEigenvectorBasis (X := X) k1 = 0 :=
        WithLp.ofLp_injective 2 (by simp [hc₁, h])
      have hnorm := (metricEigenvectorBasis (X := X)).orthonormal.1 k1
      rw [hb0, norm_zero] at hnorm; norm_num at hnorm
    have horth :
        inner ℝ (metricEigenvectorBasis (X := X) lastFin) (metricEigenvectorBasis (X := X) k1) =
          0 := (metricEigenvectorBasis (X := X)).orthonormal.2 hk_ne.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hlast, hc₁, dotProduct_smul,
      smul_dotProduct, smul_eq_mul, smul_eq_mul] at horth
    have hdot_pos : 0 < (fun u ↦ Real.sqrt (metricTransmission X u)) ⬝ᵥ
        (fun u ↦ Real.sqrt (metricTransmission X u)) := by
      obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
      simp only [dotProduct]
      exact lt_of_lt_of_le (mul_pos (Real.sqrt_pos.mpr (metricTransmission_pos u₀))
          (Real.sqrt_pos.mpr (metricTransmission_pos u₀))) <|
        Finset.single_le_sum (f := fun u ↦ Real.sqrt (metricTransmission X u) *
          Real.sqrt (metricTransmission X u))
          (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ u₀)
    have hprod_ne : c₀ * (c₁ * ((fun u ↦ Real.sqrt (metricTransmission X u)) ⬝ᵥ
        (fun u ↦ Real.sqrt (metricTransmission X u)))) ≠ 0 :=
      mul_ne_zero hc₀ (mul_ne_zero hc₁_ne hdot_pos.ne')
    exact hprod_ne horth
  · exact hpos

private lemma metricSum_mul_transmission_eq_dotProduct_sqrt [DecidableEq X] (y : X → ℝ) :
    ∑ u : X, metricTransmission X u * y u =
      (metricSqrtTransmissionMatrix X *ᵥ y) ⬝ᵥ (fun u ↦ Real.sqrt (metricTransmission X u)) :=
  Finset.sum_congr rfl fun u _ ↦ by
    rw [metricSqrtTransmissionMatrix_mulVec_apply]
    calc metricTransmission X u * y u
        = Real.sqrt (metricTransmission X u) * Real.sqrt (metricTransmission X u) * y u := by
          rw [Real.mul_self_sqrt (metricTransmission_nonneg u)]
      _ = Real.sqrt (metricTransmission X u) * y u * Real.sqrt (metricTransmission X u) := by ring

/-- Existence of a nonzero vector orthogonal to the transmission vector attaining the spectral gap
of a nontrivial finite metric space. -/
theorem exists_eigenvector_metricSpectralGap [Nontrivial X] :
    ∃ y : X → ℝ, y ≠ 0 ∧ (∑ u : X, metricTransmission X u * y u = 0) ∧
      metricNormDistLapRayleigh X y = metricSpectralGap X := by
  classical
  let k : Fin (Fintype.card X) := (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card X)).rev
  have hk_ne : k ≠ lastFin := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [k, Fin.val_rev, lastFin] at hv
    have := Fintype.one_lt_card (α := X); omega
  obtain ⟨c, hc_ne, hblast⟩ := metricEigenvectorBasis_last_eq_smul_sqrtTransmission (X := X)
  let x : X → ℝ := (metricEigenvectorBasis (X := X) k).ofLp
  let y : X → ℝ := metricInvSqrtTransmissionMatrix X *ᵥ x
  have hxy : metricSqrtTransmissionMatrix X *ᵥ y = x := metricSqrt_mul_invSqrt x
  have hx_ne : x ≠ 0 := fun hx0 ↦ by
    have hb0 : metricEigenvectorBasis (X := X) k = 0 :=
      WithLp.ofLp_injective 2 (by simpa [x] using hx0)
    have hnorm := (metricEigenvectorBasis (X := X)).orthonormal.1 k
    rw [hb0, norm_zero] at hnorm; norm_num at hnorm
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne (by rw [← hxy, hy0, Matrix.mulVec_zero])
  have heig : metricNormDistLapMatrix X *ᵥ x = metricSpectralGap X • x := by
    rw [metricSpectralGap_def, metricNormDistLapEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    exact metricEigenvectorBasis_apply k
  have hray : metricNormDistLapRayleigh X y = metricSpectralGap X := by
    rw [metricNormDistLapRayleigh_eq_rayleighQuotient, hxy, Matrix.rayleighQuotient_def, heig,
      dotProduct_smul, smul_eq_mul, metricEigenvectorBasis_dot_self k, mul_one, div_one]
  have hsum : ∑ u : X, metricTransmission X u * y u = 0 := by
    have horth :
        inner ℝ (metricEigenvectorBasis (X := X) lastFin) (metricEigenvectorBasis (X := X) k) =
          0 := (metricEigenvectorBasis (X := X)).orthonormal.2 hk_ne.symm
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hblast, dotProduct_smul,
      smul_eq_mul] at horth
    rw [metricSum_mul_transmission_eq_dotProduct_sqrt, hxy]
    exact (mul_eq_zero.mp horth).resolve_left hc_ne
  exact ⟨y, hy_ne, hsum, hray⟩

/-- Variational lower bound for the spectral gap on vectors orthogonal to the transmission
vector. -/
theorem metricSpectralGap_le_rayleigh_of_orthog [Nontrivial X] {y : X → ℝ} (hy : y ≠ 0)
    (hsum : ∑ u : X, metricTransmission X u * y u = 0) :
    metricSpectralGap X ≤ metricNormDistLapRayleigh X y := by
  classical
  let b := metricEigenvectorBasis (X := X)
  obtain ⟨c, _, hblast⟩ := metricEigenvectorBasis_last_eq_smul_sqrtTransmission (X := X)
  let x : X → ℝ := metricSqrtTransmissionMatrix X *ᵥ y
  let xe : EuclideanSpace ℝ X := WithLp.toLp 2 x
  have hden_pos : 0 < x ⬝ᵥ x := by
    obtain ⟨u₀, hu₀⟩ := Function.ne_iff.mp hy
    simp only [dotProduct, x, metricSqrtTransmissionMatrix_mulVec_apply]
    have hpos0 : 0 < Real.sqrt (metricTransmission X u₀) * y u₀ *
        (Real.sqrt (metricTransmission X u₀) * y u₀) :=
      mul_self_pos.mpr (mul_ne_zero (Real.sqrt_pos.mpr (metricTransmission_pos u₀)).ne' hu₀)
    exact lt_of_lt_of_le hpos0 <|
      Finset.single_le_sum (f := fun u ↦ Real.sqrt (metricTransmission X u) * y u *
        (Real.sqrt (metricTransmission X u) * y u))
        (fun _ _ ↦ mul_self_nonneg _) (Finset.mem_univ u₀)
  have hrepr_last : b.repr xe lastFin = 0 := by
    rw [OrthonormalBasis.repr_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      WithLp.ofLp_toLp, hblast, dotProduct_smul, smul_eq_mul,
      ← metricSum_mul_transmission_eq_dotProduct_sqrt y, hsum, mul_zero]
  have hnorm_sq : ∑ k : Fin (Fintype.card X), ‖b.repr xe k‖ ^ 2 = x ⬝ᵥ x := by
    have hsq := b.sum_sq_norm_inner_right xe
    simp_rw [← b.repr_apply_apply] at hsq
    rw [hsq, EuclideanSpace.norm_sq_eq]
    simp only [xe, Real.norm_eq_abs, dotProduct, sq]
    exact Finset.sum_congr rfl fun u _ ↦ by rw [← sq, sq_abs, sq]
  have hquad_exp : x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) =
      ∑ k : Fin (Fintype.card X),
        (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀ k * ‖b.repr xe k‖ ^ 2 := by
    let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_metricNormDistLapMatrix (X := X))
    have hre := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace xe
    have hinner : RCLike.re (inner ℝ ((metricNormDistLapMatrix X).toEuclideanLin xe) xe) =
        x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) := by
      simp only [RCLike.re_to_real, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        Matrix.toLpLin_apply, xe]
    exact hinner ▸ hre
  have hge : metricSpectralGap X * (x ⬝ᵥ x) ≤ x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) := by
    rw [← hnorm_sq, Finset.mul_sum, hquad_exp]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    by_cases hk : k = lastFin
    · subst hk; simp [hrepr_last]
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [metricSpectralGap_def, metricNormDistLapEigenvalue_def,
        Matrix.IsHermitian.eigenvaluesInc_def]
      refine (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀_antitone ?_
      have hk_lt : k.1 < Fintype.card X - 1 := by
        have hk2 := k.2
        have hne : k.1 ≠ (lastFin (X := X)).1 := fun h ↦ hk (Fin.ext h)
        simp only [lastFin] at hne; omega
      rw [Fin.le_def, Fin.val_rev]; dsimp; omega
  rw [metricNormDistLapRayleigh_eq_rayleighQuotient, Matrix.rayleighQuotient_def]
  exact (le_div_iff₀ hden_pos).mpr hge

/-- Infimum variational characterization of the spectral gap of a finite metric space over
nonzero vectors orthogonal to the transmission vector. -/
theorem metricSpectralGap_eq_sInf_orthog [Nontrivial X] :
    metricSpectralGap X =
      sInf {r : ℝ | ∃ y : X → ℝ, y ≠ 0 ∧ (∑ u : X, metricTransmission X u * y u = 0) ∧
        metricNormDistLapRayleigh X y = r} := by
  symm
  apply IsLeast.csInf_eq
  refine ⟨?_, fun _ ⟨y, hy, hsum, hEq⟩ ↦ hEq ▸ metricSpectralGap_le_rayleigh_of_orthog hy hsum⟩
  obtain ⟨y, hy, hsum, hray⟩ := exists_eigenvector_metricSpectralGap (X := X)
  exact ⟨y, hy, hsum, hray⟩

private lemma exists_orthog_rayleigh_le_metricSpectralGap [Nontrivial X] (z : X → ℝ) :
    ∃ y : X → ℝ, y ≠ 0 ∧ (∑ u : X, z u * y u = 0) ∧
      metricNormDistLapRayleigh X y ≤ metricSpectralGap X := by
  classical
  let k0 : Fin (Fintype.card X) := lastFin
  let k1 : Fin (Fintype.card X) := (⟨1, Fintype.one_lt_card⟩ : Fin (Fintype.card X)).rev
  have hk_ne : k0 ≠ k1 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp only [k0, k1, Fin.val_rev, lastFin] at hv
    have := Fintype.one_lt_card (α := X); omega
  let v₀ : X → ℝ := (metricEigenvectorBasis (X := X) k0).ofLp
  let v₁ : X → ℝ := (metricEigenvectorBasis (X := X) k1).ofLp
  have hv₀_dot : v₀ ⬝ᵥ v₀ = 1 := metricEigenvectorBasis_dot_self k0
  have hv₁_dot : v₁ ⬝ᵥ v₁ = 1 := metricEigenvectorBasis_dot_self k1
  have hv01_dot : v₀ ⬝ᵥ v₁ = 0 := by
    have horth :
        inner ℝ (metricEigenvectorBasis (X := X) k1) (metricEigenvectorBasis (X := X) k0) = 0 :=
      (metricEigenvectorBasis (X := X)).orthonormal.2 hk_ne.symm
    simpa only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, v₀, v₁] using horth
  have hv10_dot : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hv01_dot]
  have heig0 : metricNormDistLapMatrix X *ᵥ v₀ = 0 := by
    have hval : (isHermitian_metricNormDistLapMatrix (X := X)).eigenvalues₀ k0 = 0 := by
      rw [← (isHermitian_metricNormDistLapMatrix (X := X)).eigenvaluesInc_rev_eq_eigenvalues₀ k0,
        show k0.rev = ⟨0, Fintype.card_pos⟩ from
          Fin.ext (by simp only [Fin.val_rev, k0, lastFin]; omega),
        ← metricNormDistLapEigenvalue_def, metricNormDistLapEigenvalue_zero]
    rw [metricEigenvectorBasis_apply k0, hval, zero_smul]
  have heig1 : metricNormDistLapMatrix X *ᵥ v₁ = metricSpectralGap X • v₁ := by
    rw [metricSpectralGap_def, metricNormDistLapEigenvalue_def,
      Matrix.IsHermitian.eigenvaluesInc_def]
    exact metricEigenvectorBasis_apply k1
  let w : X → ℝ := metricInvSqrtTransmissionMatrix X *ᵥ z
  have hx_exists : ∃ x : X → ℝ, x ≠ 0 ∧ w ⬝ᵥ x = 0 ∧
      Matrix.rayleighQuotient (metricNormDistLapMatrix X) x ≤ metricSpectralGap X := by
    by_cases hw1 : w ⬝ᵥ v₁ = 0
    · refine ⟨v₁, fun h0 ↦ by rw [h0, dotProduct_zero] at hv₁_dot; norm_num at hv₁_dot, hw1, ?_⟩
      rw [Matrix.rayleighQuotient_def, heig1, dotProduct_smul, smul_eq_mul, hv₁_dot, mul_one,
        div_one]
    · let a : ℝ := w ⬝ᵥ v₁
      let c : ℝ := -(w ⬝ᵥ v₀)
      let x : X → ℝ := a • v₀ + c • v₁
      have hxx : x ⬝ᵥ x = a ^ 2 + c ^ 2 := by
        simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hv₀_dot, hv₁_dot, hv01_dot, hv10_dot]
        ring
      have hxx_pos : 0 < x ⬝ᵥ x := by rw [hxx]; positivity
      have hx_ne : x ≠ 0 := fun h0 ↦ by
        rw [h0, dotProduct_zero] at hxx_pos; exact lt_irrefl 0 hxx_pos
      have hwx : w ⬝ᵥ x = 0 := by
        simp only [x, a, c, dotProduct_add, dotProduct_smul, smul_eq_mul]; ring
      have hquad : x ⬝ᵥ (metricNormDistLapMatrix X *ᵥ x) = metricSpectralGap X * c ^ 2 := by
        have hMx : metricNormDistLapMatrix X *ᵥ x = (c * metricSpectralGap X) • v₁ := by
          simp only [x, Matrix.mulVec_add, Matrix.mulVec_smul, heig0, heig1, smul_zero, zero_add,
            smul_smul]
        rw [hMx, dotProduct_smul, smul_eq_mul]
        simp only [x, add_dotProduct, smul_dotProduct, smul_eq_mul, hv01_dot, hv₁_dot]
        ring
      refine ⟨x, hx_ne, hwx, ?_⟩
      rw [Matrix.rayleighQuotient_le_iff hx_ne, hquad, hxx]
      have hgap_nn : 0 ≤ metricSpectralGap X := (metricSpectralGap_pos (X := X)).le
      nlinarith [sq_nonneg a]
  obtain ⟨x, hx_ne, hwx, hray_x⟩ := hx_exists
  let y : X → ℝ := metricInvSqrtTransmissionMatrix X *ᵥ x
  have hxy : metricSqrtTransmissionMatrix X *ᵥ y = x := metricSqrt_mul_invSqrt x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx_ne (by rw [← hxy, hy0, Matrix.mulVec_zero])
  have hzy : ∑ u : X, z u * y u = 0 := by
    have hEq : ∑ u : X, z u * y u = w ⬝ᵥ x := by
      simp only [dotProduct, w, y, metricInvSqrtTransmissionMatrix_mulVec_apply]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      ring
    rw [hEq, hwx]
  refine ⟨y, hy_ne, hzy, ?_⟩
  rw [metricNormDistLapRayleigh_eq_rayleighQuotient, hxy]
  exact hray_x

/-- Courant–Fischer lower bound for the spectral gap: if every nonzero vector orthogonal to a
fixed vector `z` has Rayleigh quotient at least `c`, then `c ≤ metricSpectralGap X`. -/
theorem le_metricSpectralGap_of_forall_orthog [Nontrivial X] (z : X → ℝ) {c : ℝ}
    (h : ∀ y : X → ℝ, y ≠ 0 → (∑ u : X, z u * y u = 0) → c ≤ metricNormDistLapRayleigh X y) :
    c ≤ metricSpectralGap X := by
  obtain ⟨y, hy_ne, hzy, hray⟩ := exists_orthog_rayleigh_le_metricSpectralGap z
  exact (h y hy_ne hzy).trans hray

/-- Max-min Courant–Fischer variational characterization of the spectral gap of a finite metric
space. -/
theorem metricSpectralGap_eq_sSup_sInf [Nontrivial X] :
    metricSpectralGap X =
      sSup {r : ℝ | ∃ z : X → ℝ, z ≠ 0 ∧
        r = sInf {q : ℝ | ∃ y : X → ℝ, y ≠ 0 ∧ (∑ u : X, z u * y u = 0) ∧
          metricNormDistLapRayleigh X y = q}} := by
  symm
  apply IsGreatest.csSup_eq
  constructor
  · have ht_ne : metricTransmission X ≠ 0 := by
      obtain ⟨u₀⟩ := (inferInstance : Nonempty X)
      intro h0
      exact (metricTransmission_pos u₀).ne' (congrFun h0 u₀)
    exact ⟨metricTransmission X, ht_ne, metricSpectralGap_eq_sInf_orthog⟩
  · rintro r ⟨z, _, rfl⟩
    obtain ⟨y, hy_ne, hzy, hray⟩ := exists_orthog_rayleigh_le_metricSpectralGap z
    have hbdd : BddBelow {q : ℝ | ∃ y : X → ℝ, y ≠ 0 ∧ (∑ u : X, z u * y u = 0) ∧
        metricNormDistLapRayleigh X y = q} := by
      refine ⟨0, ?_⟩
      rintro q ⟨y', _, _, rfl⟩
      rw [metricNormDistLapRayleigh_def]
      exact div_nonneg
        (Finset.sum_nonneg fun u _ ↦
          Finset.sum_nonneg fun v _ ↦ mul_nonneg dist_nonneg (sq_nonneg _))
        (mul_nonneg (by norm_num) <|
          Finset.sum_nonneg fun u _ ↦ mul_nonneg (metricTransmission_nonneg u) (sq_nonneg _))
    exact (csInf_le hbdd ⟨y, hy_ne, hzy, rfl⟩).trans hray

/-- Identification of the metric Rayleigh quotient of `graphMetricSpace hG` with the graph
normalized distance Laplacian Rayleigh quotient. -/
theorem metricNormDistLapRayleigh_graphMetricSpace {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (y : V → ℝ) :
    @metricNormDistLapRayleigh V _ (graphMetricSpace hG) y = G.normDistLapRayleigh y := by
  let _ : MetricSpace V := graphMetricSpace hG
  rw [metricNormDistLapRayleigh_def, SimpleGraph.normDistLapRayleigh_def]
  have hnum : (∑ u : V, ∑ v : V, @dist V (graphMetricSpace hG).toDist u v * (y u - y v) ^ 2) =
      ∑ u : V, ∑ v : V, (G.dist u v : ℝ) * (y u - y v) ^ 2 :=
    Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by
      rw [graphMetricSpace_dist]
  have hden : (∑ u : V, @metricTransmission V _ (graphMetricSpace hG) u * y u ^ 2) =
      ∑ v : V, y v ^ 2 * (G.transmission v : ℝ) :=
    Finset.sum_congr rfl fun u _ ↦ by rw [metricTransmission_graphMetricSpace, mul_comm]
  rw [hnum, hden]
  ring

/-- Courant–Fischer variational characterization of the spectral gap of the normalized distance
Laplacian of a finite connected graph (Lemma 2.1, `latex.tex:174-189`). -/
theorem graph_courant_fischer {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (hG : G.Connected) :
    G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
        sInf {r : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, (G.transmission u : ℝ) * y u = 0) ∧
          G.normDistLapRayleigh y = r} ∧
      G.normDistLapEigenvalue ⟨1, Fintype.one_lt_card⟩ =
        sSup {r : ℝ | ∃ z : V → ℝ, z ≠ 0 ∧
          r = sInf {q : ℝ | ∃ y : V → ℝ, y ≠ 0 ∧ (∑ u : V, z u * y u = 0) ∧
            G.normDistLapRayleigh y = q}} := by
  let _ : MetricSpace V := graphMetricSpace hG
  rw [← metricSpectralGap_graphMetricSpace hG]
  constructor
  · rw [metricSpectralGap_eq_sInf_orthog]
    congr 1; ext r
    simp only [Set.mem_ofPred_eq, metricTransmission_graphMetricSpace,
      metricNormDistLapRayleigh_graphMetricSpace]
  · rw [metricSpectralGap_eq_sSup_sInf]
    congr 1; ext r
    simp only [Set.mem_ofPred_eq, metricNormDistLapRayleigh_graphMetricSpace]

end MetricCourantFischer

end Papers.arxiv_2503_10895
