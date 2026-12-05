module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Honghao Fu, Minglong Qin, Haochen Xu,
   Penghui Yao, "Nonlocal Games in the High-Noise Regime: Optimal Quantum Values and Rigidity",
   arXiv:2509.20350, https://arxiv.org/abs/2509.20350. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_20350/README.md.
-/

public import Papers.arxiv_2509_20350.PauliAnalysis
import CslibFrontier.Foundations.Quantum.Bell
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Correlation Matrices, SVD Diagonalization, and Observable Scaling (`arXiv:2509.20350`)

This module formalizes Section 2.3 and Lemma `general-obs-scaling` of Fu, Qin, Xu, and Yao
(`arXiv:2509.20350`):

* `fact_corr_tensor` (`qylemma7.2`): tensorization of correlation matrices.
* `bipartiteTensorPower_trace_eq_sum` (`pre-noise-to-obs` and `pre-noise-to-obs-mgs`):
  noisy-observable trace transfer on tensor powers of a correlation-diagonal bipartite state.
* `abs_trace_kronecker_le_of_maxMixed`: Cauchy–Schwarz bound for states with maximally mixed
  marginals.
* `fact_corr_diag` (`qylemma7.3`): singular-value diagonalization of the correlation matrix and
  equality of the leading non-trivial singular value with `quantumMaximalCorrelation`.
* `corrMatrix_depolarizedEpr` and `corrMatrix_depolarizedTwoEpr`: correlation matrices of
  depolarized EPR and two-EPR states.
* `lemma_general_obs_scaling` (`general-obs-scaling`): quantitative noise-scaling rigidity.
-/

public section

namespace Papers.arxiv_2509_20350

open Matrix Finset Cslib.Quantum
open scoped BigOperators Kronecker ComplexOrder MatrixOrder

/-! ### Correlation matrices, SVD diagonalization (`qylemma7.2`, `qylemma7.3`), and scaling -/

section CorrelationAndScaling

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

/-- **Tensorization of correlation matrices** (`qylemma7.2`, Section 2.3):
`Corr(φ^{⊗ n}, 𝒜, ℬ)_{x, y} = ∏_t Corr(φ, 𝒜, ℬ)_{x_t, y_t}`. -/
theorem fact_corr_tensor {n : ℕ} (φ : Matrix (ι × ι) (ι × ι) ℂ) (hφ : φ.IsHermitian)
    (A B : StandardONB ι) (x y : Fin n → Fin (Fintype.card ι ^ 2)) :
    corrMatrixPower n φ A B x y = ∏ t : Fin n, corrMatrix φ A B (x t) (y t) := by
  have hreal (i j : Fin (Fintype.card ι ^ 2)) :
      ((corrMatrix φ A B i j : ℝ) : ℂ) = ((A.elem i ⊗ₖ B.elem j) * φ).trace := by
    rw [corrMatrix_apply, trace_mul_comm φ]
    have him : (((A.elem i ⊗ₖ B.elem j) * φ).trace).im = 0 := by
      have h := trace_conjTranspose ((A.elem i ⊗ₖ B.elem j) * φ)
      rw [conjTranspose_mul, hφ.eq, conjTranspose_kronecker, (A.isHermitian i).eq,
        (B.isHermitian j).eq, trace_mul_comm] at h
      have hi := congrArg Complex.im h
      simp only [Complex.star_def, Complex.conj_im] at hi
      linarith
    exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
  rw [corrMatrixPower_apply, trace_mul_comm (bipartiteTensorPower n φ), StandardONB.tensorElem_eq,
    StandardONB.tensorElem_eq, trace_kronecker_tensorProd_bipartiteTensorPower]
  simp_rw [← hreal, ← Complex.ofReal_prod, Complex.ofReal_re]

/-- **Noisy-observable trace transfer** (`pre-noise-to-obs` and `pre-noise-to-obs-mgs`):
if `Corr(φ, 𝒜, ℬ)` is diagonal with diagonal `c`, then for any Hermitian `P, Q` on `Fin n → ι`,
`Re(Tr((P ⊗ Q) φ^{⊗ n})) = ∑_x (∏_j c_j^{w_j(x)}) P̂(x) Q̂(x)`. -/
theorem bipartiteTensorPower_trace_eq_sum {n : ℕ}
    {φ : Matrix (ι × ι) (ι × ι) ℂ} (hφ : φ.IsHermitian)
    (A B : StandardONB ι) (c : Fin (Fintype.card ι ^ 2) → ℝ)
    (hdiag : ∀ i j, corrMatrix φ A B i j = if i = j then c i else 0)
    {P Q : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    (((P ⊗ₖ Q) * bipartiteTensorPower n φ).trace).re =
      ∑ x : Fin n → Fin (Fintype.card ι ^ 2),
        (∏ j, c j ^ StandardONB.coordCount x j) * A.pauliCoeff P x * B.pauliCoeff Q x := by
  have hreal_prod (x y : Fin n → Fin (Fintype.card ι ^ 2)) :
      (((A.tensorElem x ⊗ₖ B.tensorElem y) * bipartiteTensorPower n φ).trace).re =
        if x = y then ∏ j, c j ^ StandardONB.coordCount x j else 0 := by
    have h1 := fact_corr_tensor (n := n) φ hφ A B x y
    rw [corrMatrixPower_apply, trace_mul_comm (bipartiteTensorPower n φ)] at h1
    rw [h1]
    simp_rw [hdiag]
    by_cases hxy : x = y
    · subst hxy
      simp only [ite_true]
      -- Group `∏ t : Fin n, c (x t)` by fibers `j : Fin (|ι|²)`.
      have hgrp : ∏ t : Fin n, c (x t) =
          ∏ j : Fin (Fintype.card ι ^ 2), ∏ t ∈ Finset.univ.filter (fun t => x t = j), c (x t) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := x) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hgrp]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [StandardONB.coordCount_eq]
      calc ∏ t ∈ Finset.univ.filter (fun t => x t = j), c (x t)
          = ∏ _ ∈ Finset.univ.filter (fun t => x t = j), c j :=
            Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        _ = c j ^ (Finset.univ.filter fun t => x t = j).card := Finset.prod_const _
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' hxy]
      obtain ⟨t, ht⟩ : ∃ t, x t ≠ y t := Function.ne_iff.mp hxy
      exact Finset.prod_eq_zero (Finset.mem_univ t)
        (ite_eq_right_iff.mpr fun h' => absurd h' ht)
  conv_lhs => rw [A.pauli_expansion hP, B.pauli_expansion hQ]
  have hlin : (∑ x, ((A.pauliCoeff P x : ℝ) : ℂ) • A.tensorElem x) ⊗ₖ
      (∑ y, ((B.pauliCoeff Q y : ℝ) : ℂ) • B.tensorElem y) =
      ∑ x, ∑ y, (((A.pauliCoeff P x * B.pauliCoeff Q y : ℝ) : ℂ)) •
        (A.tensorElem x ⊗ₖ B.tensorElem y) := by
    ext ⟨u₁, u₂⟩ ⟨v₁, v₂⟩
    simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_mul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [hlin]
  simp only [Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_sum,
    Complex.re_ofReal_mul, hreal_prod]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single x]
  · simp only [ite_true]; ring
  · intro y _ hyx; simp [Ne.symm hyx]
  · intro hx; exact absurd (Finset.mem_univ x) hx

/-- Concrete bijection from `EuclideanSpace ℝ (Fin d × Fin d)` to Hermitian `d × d` matrices,
preserving the Hilbert–Schmidt trace inner product. -/
private noncomputable def realToHerm {d : ℕ} (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun i j =>
    if i = j then (v.ofLp (i, i) : ℂ)
    else if i < j then ((v.ofLp (i, j) / Real.sqrt 2 : ℝ) : ℂ) +
      ((v.ofLp (j, i) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I
    else ((v.ofLp (j, i) / Real.sqrt 2 : ℝ) : ℂ) -
      ((v.ofLp (i, j) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

private theorem realToHerm_isHermitian {d : ℕ} (v : EuclideanSpace ℝ (Fin d × Fin d)) :
    (realToHerm v).IsHermitian := by
  ext i j
  simp only [conjTranspose_apply, realToHerm]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    by_cases hlt : i < j
    · have hgt : ¬j < i := not_lt.mpr hlt.le
      simp only [hij, hji, hlt, hgt, ite_false, ite_true, Complex.star_def, map_sub,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
      simp only [hij, hji, hlt, hlt', ite_false, ite_true, Complex.star_def, map_add,
        map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring

private theorem trace_realToHerm_mul {d : ℕ} (u v : EuclideanSpace ℝ (Fin d × Fin d)) :
    (realToHerm u * realToHerm v).trace = ((inner ℝ u v : ℝ) : ℂ) := by
  have hre : ((realToHerm u * realToHerm v).trace).re = inner ℝ u v := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fintype.sum_prod_type]
    have hsplit (i j : Fin d) :
        (realToHerm u i j * realToHerm v j i).re =
          if i = j then u.ofLp (i, i) * v.ofLp (i, i)
          else (u.ofLp (i, j) * v.ofLp (i, j) + u.ofLp (j, i) * v.ofLp (j, i)) / 2 := by
      simp only [realToHerm]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        by_cases hlt : i < j
        · have hgt : ¬j < i := not_lt.mpr hlt.le
          simp only [hij, hji, hlt, hgt, ite_false, ite_true, Complex.mul_re, Complex.mul_im,
            Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
            sub_zero, zero_sub]
          field_simp; rw [hs2]; ring
        · have hlt' : j < i := lt_of_le_of_ne (not_lt.mp hlt) hji
          simp only [hij, hji, hlt, hlt', ite_false, ite_true, Complex.mul_re, Complex.mul_im,
            Complex.add_re, Complex.sub_re, Complex.add_im, Complex.sub_im, Complex.ofReal_re,
            Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_add, add_zero,
            sub_zero, zero_sub]
          field_simp; rw [hs2]; ring
    simp_rw [hsplit]
    have hsymm : ∑ i : Fin d, ∑ j : Fin d,
        (if i = j then u.ofLp (i, i) * v.ofLp (i, i)
         else (u.ofLp (i, j) * v.ofLp (i, j) + u.ofLp (j, i) * v.ofLp (j, i)) / 2) =
        ∑ i : Fin d, ∑ j : Fin d, u.ofLp (i, j) * v.ofLp (i, j) := by
      have h1 : ∑ i : Fin d, ∑ j : Fin d,
          (if i = j then u.ofLp (i, i) * v.ofLp (i, i)
           else (u.ofLp (i, j) * v.ofLp (i, j) + u.ofLp (j, i) * v.ofLp (j, i)) / 2) =
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, u.ofLp (i, j) * v.ofLp (i, j)) +
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, u.ofLp (j, i) * v.ofLp (j, i)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs with h
        · subst h; ring
        · ring
      rw [h1, Finset.sum_comm (f := fun i j => u.ofLp (j, i) * v.ofLp (j, i))]
      ring
    rw [hsymm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have him : ((realToHerm u * realToHerm v).trace).im = 0 := by
    have h := trace_conjTranspose (realToHerm u * realToHerm v)
    rw [conjTranspose_mul, (realToHerm_isHermitian u).eq, (realToHerm_isHermitian v).eq,
      trace_mul_comm] at h
    have hi := congrArg Complex.im h
    simp only [Complex.star_def, Complex.conj_im] at hi
    linarith
  exact Complex.ext (by rw [hre, Complex.ofReal_re]) (by rw [him, Complex.ofReal_im])

/-- Existence of a standard orthonormal basis on any finite nonempty type `ι`. -/
private noncomputable def baseStandardONB : StandardONB ι := by
  let d := Fintype.card ι
  have hd_pos : 0 < d := Fintype.card_pos
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let e : ι ≃ Fin d := Fintype.equivFin ι
  let u₀ : EuclideanSpace ℝ (Fin d × Fin d) :=
    WithLp.toLp 2 fun p => if p.1 = p.2 then 1 else 0
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have hp := congrFun (congrArg WithLp.ofLp h0) (⟨0, hd_pos⟩, ⟨0, hd_pos⟩)
    simp [u₀] at hp
  have hu₀_herm : realToHerm u₀ = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [realToHerm, u₀]
    · simp [realToHerm, u₀, hij, Ne.symm hij]
  let L : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)) := Submodule.span ℝ {u₀}
  have hfinL : Module.finrank ℝ L = 1 := finrank_span_singleton hu₀_ne
  have hfinW : Module.finrank ℝ (Lᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d))) =
      d ^ 2 - 1 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal L
    rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, hfinL, ← pow_two] at hadd
    omega
  let obW := stdOrthonormalBasis ℝ (Lᗮ : Submodule ℝ (EuclideanSpace ℝ (Fin d × Fin d)))
  have hreidx (k : Fin (d ^ 2)) (hk : k.val ≠ 0) : k.val - 1 < Module.finrank ℝ (Lᗮ : _) := by
    rw [hfinW]; omega
  let elemFin : Fin (d ^ 2) → Matrix (Fin d) (Fin d) ℂ := fun k =>
    if hk : k.val = 0 then 1
    else realToHerm ((Real.sqrt d) • (obW ⟨k.val - 1, hreidx k hk⟩ :
      EuclideanSpace ℝ (Fin d × Fin d)))
  let lift (M : Matrix (Fin d) (Fin d) ℂ) : Matrix ι ι ℂ := fun a b => M (e a) (e b)
  refine ⟨fun k => lift (elemFin k), ?_, ?_, ?_⟩
  · intro k
    change (lift (elemFin k))ᴴ = lift (elemFin k)
    have hH : (elemFin k).IsHermitian := by
      simp only [elemFin]
      split_ifs
      · exact isHermitian_one
      · exact realToHerm_isHermitian _
    ext a b
    simp only [lift]
    exact congrFun (congrFun hH.eq (e a)) (e b)
  · ext a b
    simp only [lift, elemFin, dite_true, Matrix.one_apply, e.injective.eq_iff]
  · intro i j
    have hmul : lift (elemFin i) * lift (elemFin j) = lift (elemFin i * elemFin j) := by
      ext a b
      simp only [lift, Matrix.mul_apply]
      exact (Fintype.sum_equiv e _ _ fun _ => rfl)
    have htr : (lift (elemFin i * elemFin j)).trace = (elemFin i * elemFin j).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, lift]
      exact Fintype.sum_equiv e _ _ fun _ => rfl
    rw [hmul, normTrace_eq, htr]
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · have hij : i = j := Fin.ext (hi.trans hj.symm)
        subst hij
        simp only [elemFin, hi, dite_true, Matrix.one_mul, trace_one, Fintype.card_fin, ite_true]
        exact inv_mul_cancel₀ hd_ne
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [elemFin, hi, hj, dite_true, dite_false, hij, ite_false]
        rw [← hu₀_herm, trace_realToHerm_mul]
        have horth : inner ℝ u₀ ((Real.sqrt d) •
            (obW ⟨j.val - 1, hreidx j hj⟩ : EuclideanSpace ℝ (Fin d × Fin d))) = 0 := by
          rw [inner_smul_right,
            (Submodule.mem_orthogonal L _).mp (obW ⟨j.val - 1, hreidx j hj⟩).2 u₀
              (Submodule.subset_span (Set.mem_singleton u₀)), mul_zero]
        rw [horth, Complex.ofReal_zero, mul_zero]
    · by_cases hj : j.val = 0
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        simp only [elemFin, hi, hj, dite_true, dite_false, hij, ite_false]
        rw [← hu₀_herm, trace_realToHerm_mul]
        have horth : inner ℝ ((Real.sqrt d) •
            (obW ⟨i.val - 1, hreidx i hi⟩ : EuclideanSpace ℝ (Fin d × Fin d))) u₀ = 0 := by
          rw [real_inner_comm, inner_smul_right,
            (Submodule.mem_orthogonal L _).mp (obW ⟨i.val - 1, hreidx i hi⟩).2 u₀
              (Submodule.subset_span (Set.mem_singleton u₀)), mul_zero]
        rw [horth, Complex.ofReal_zero, mul_zero]
      · simp only [elemFin, hi, hj, dite_false]
        rw [trace_realToHerm_mul, inner_smul_left, inner_smul_right]
        have hinner := orthonormal_iff_ite.mp obW.orthonormal
          ⟨i.val - 1, hreidx i hi⟩ ⟨j.val - 1, hreidx j hj⟩
        change (d : ℂ)⁻¹ * ((starRingEnd ℝ (Real.sqrt d) * (Real.sqrt d *
          inner ℝ (obW ⟨i.val - 1, hreidx i hi⟩) (obW ⟨j.val - 1, hreidx j hj⟩)) : ℝ) : ℂ) = _
        rw [hinner, starRingEnd_apply, star_trivial, ← mul_assoc,
          Real.mul_self_sqrt (Nat.cast_nonneg d)]
        have heq_idx : (⟨i.val - 1, hreidx i hi⟩ : Fin _) = ⟨j.val - 1, hreidx j hj⟩ ↔ i = j := by
          simp only [Fin.ext_iff]; omega
        simp only [heq_idx]
        split_ifs
        · rw [mul_one, Complex.ofReal_natCast, inv_mul_cancel₀ hd_ne]
        · simp

/-- Cauchy–Schwarz bound `|Re Tr((P ⊗ Q) φ)| ≤ ‖P‖_2 ‖Q‖_2` for any bipartite density matrix `φ`
with maximally mixed marginals. -/
theorem abs_trace_kronecker_le_of_maxMixed
    {φ : Matrix (ι × ι) (ι × ι) ℂ} (hφ : IsDensityMatrix φ) (hmix : HasMaxMixedMarginals φ)
    {P Q : Matrix ι ι ℂ} (hP : P.IsHermitian) (hQ : Q.IsHermitian) :
    |(((P ⊗ₖ Q) * φ).trace).re| ≤ normFrob P * normFrob Q := by
  set R : Matrix (ι × ι) (ι × ι) ℂ := CFC.sqrt φ
  have hR_psd : R.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg φ)
  have hR2 : R * R = φ := CFC.sqrt_mul_sqrt_self φ hφ.posSemidef.nonneg
  set X : Matrix (ι × ι) (ι × ι) ℂ := (P ⊗ₖ (1 : Matrix ι ι ℂ)) * R
  set Y : Matrix (ι × ι) (ι × ι) ℂ := ((1 : Matrix ι ι ℂ) ⊗ₖ Q) * R
  have hXY : (Xᴴ * Y).trace = ((P ⊗ₖ Q) * φ).trace := by
    have hXh : Xᴴ = R * (P ⊗ₖ (1 : Matrix ι ι ℂ)) := by
      simp [X, conjTranspose_mul, hR_psd.isHermitian.eq, conjTranspose_kronecker, hP.eq]
    rw [hXh]
    calc (R * (P ⊗ₖ 1) * ((1 ⊗ₖ Q) * R)).trace
        = (R * ((P ⊗ₖ 1) * (1 ⊗ₖ Q) * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P ⊗ₖ 1) * (1 ⊗ₖ Q) * R * R).trace := trace_mul_comm _ _
      _ = ((P ⊗ₖ 1) * (1 ⊗ₖ Q) * (R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P ⊗ₖ Q) * φ).trace := by
          rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hR2]
  have hXX : (Xᴴ * X).trace = normTrace (P * P) := by
    have hXh : Xᴴ = R * (P ⊗ₖ (1 : Matrix ι ι ℂ)) := by
      simp [X, conjTranspose_mul, hR_psd.isHermitian.eq, conjTranspose_kronecker, hP.eq]
    rw [hXh]
    calc (R * (P ⊗ₖ 1) * ((P ⊗ₖ 1) * R)).trace
        = (R * ((P ⊗ₖ 1) * (P ⊗ₖ 1) * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((P ⊗ₖ 1) * (P ⊗ₖ 1) * R * R).trace := trace_mul_comm _ _
      _ = ((P ⊗ₖ 1) * (P ⊗ₖ 1) * (R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (((P * P) ⊗ₖ (1 : Matrix ι ι ℂ)) * φ).trace := by
          rw [← mul_kronecker_mul, Matrix.one_mul, hR2]
      _ = (P * P * partialTraceRight φ).trace := fact_partialtrace (P * P) φ
      _ = normTrace (P * P) := by
          rw [hmix.partialTraceRight_eq, Matrix.mul_smul, Matrix.mul_one, trace_smul,
            smul_eq_mul, normTrace_eq]
  have hYY : (Yᴴ * Y).trace = normTrace (Q * Q) := by
    have hYh : Yᴴ = R * ((1 : Matrix ι ι ℂ) ⊗ₖ Q) := by
      simp [Y, conjTranspose_mul, hR_psd.isHermitian.eq, conjTranspose_kronecker, hQ.eq]
    rw [hYh]
    calc (R * (1 ⊗ₖ Q) * ((1 ⊗ₖ Q) * R)).trace
        = (R * ((1 ⊗ₖ Q) * (1 ⊗ₖ Q) * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((1 ⊗ₖ Q) * (1 ⊗ₖ Q) * R * R).trace := trace_mul_comm _ _
      _ = ((1 ⊗ₖ Q) * (1 ⊗ₖ Q) * (R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = (((1 : Matrix ι ι ℂ) ⊗ₖ (Q * Q)) * φ).trace := by
          rw [← mul_kronecker_mul, Matrix.one_mul, hR2]
      _ = (Q * Q * partialTraceLeft φ).trace := fact_partialtrace_left (Q * Q) φ
      _ = normTrace (Q * Q) := by
          rw [hmix.partialTraceLeft_eq, Matrix.mul_smul, Matrix.mul_one, trace_smul,
            smul_eq_mul, normTrace_eq]
  have hcard_pos : (0 : ℝ) < Fintype.card (ι × ι) := Nat.cast_pos.mpr Fintype.card_pos
  have hX_nf : Real.sqrt (Fintype.card (ι × ι)) * normFrob X = normFrob P := by
    rw [← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (normFrob_nonneg _)) (normFrob_nonneg _),
      mul_pow, Real.sq_sqrt hcard_pos.le, normFrob_sq, hsInner_eq, normTrace_eq, hXX,
      normFrob_sq, hsInner_eq, hP.eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  have hY_nf : Real.sqrt (Fintype.card (ι × ι)) * normFrob Y = normFrob Q := by
    rw [← sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (normFrob_nonneg _)) (normFrob_nonneg _),
      mul_pow, Real.sq_sqrt hcard_pos.le, normFrob_sq, hsInner_eq, normTrace_eq, hYY,
      normFrob_sq, hsInner_eq, hQ.eq, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, ← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
  have hcs' := re_hsInner_le X Y
  rw [hsInner_eq, normTrace_eq, hXY, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, abs_mul, abs_of_pos (inv_pos.mpr hcard_pos)] at hcs'
  calc |(((P ⊗ₖ Q) * φ).trace).re|
      = (Fintype.card (ι × ι) : ℝ) *
          ((Fintype.card (ι × ι) : ℝ)⁻¹ * |(((P ⊗ₖ Q) * φ).trace).re|) := by
        rw [← mul_assoc, mul_inv_cancel₀ hcard_pos.ne', one_mul]
    _ ≤ (Fintype.card (ι × ι) : ℝ) * (normFrob X * normFrob Y) :=
        mul_le_mul_of_nonneg_left hcs' hcard_pos.le
    _ = (Real.sqrt (Fintype.card (ι × ι)) * normFrob X) *
          (Real.sqrt (Fintype.card (ι × ι)) * normFrob Y) := by
        have hsq := Real.mul_self_sqrt hcard_pos.le
        calc (Fintype.card (ι × ι) : ℝ) * (normFrob X * normFrob Y)
            = (Real.sqrt (Fintype.card (ι × ι)) * Real.sqrt (Fintype.card (ι × ι))) *
                (normFrob X * normFrob Y) := by rw [hsq]
          _ = (Real.sqrt (Fintype.card (ι × ι)) * normFrob X) *
                (Real.sqrt (Fintype.card (ι × ι)) * normFrob Y) := by ring
    _ = normFrob P * normFrob Q := by rw [hX_nf, hY_nf]

/-- **Singular-value diagonalization of the correlation matrix** (`qylemma7.3`, Section 2.3):
for any bipartite density matrix `φ` on `ι × ι` with maximally mixed marginals, there exist
standard orthonormal bases `𝒜, ℬ` and singular values `1 = c₀ ≥ c₁ ≥ ⋯ ≥ c_{d²-1} ≥ 0` such that
`Corr(φ, 𝒜, ℬ)_{i, j} = cᵢ δ_{i, j}`, `φ = d⁻² ∑ᵢ cᵢ (𝒜ᵢ ⊗ ℬᵢ)`, and (when `2 ≤ |ι|`)
`c₁ = quantumMaximalCorrelation φ`. -/
theorem fact_corr_diag
    {φ : Matrix (ι × ι) (ι × ι) ℂ} (hφ : IsDensityMatrix φ) (hmix : HasMaxMixedMarginals φ) :
    ∃ (A B : StandardONB ι) (c : Fin (Fintype.card ι ^ 2) → ℝ),
      c StandardONB.zeroIdx = 1 ∧
      Antitone c ∧
      (∀ i, 0 ≤ c i) ∧
      (∀ i j, corrMatrix φ A B i j = if i = j then c i else 0) ∧
      φ = ((Fintype.card ι : ℂ) ^ 2)⁻¹ •
        ∑ i : Fin (Fintype.card ι ^ 2), (c i : ℂ) • (A.elem i ⊗ₖ B.elem i) ∧
      (∀ h : 1 < Fintype.card ι ^ 2, c ⟨1, h⟩ = quantumMaximalCorrelation φ) := by
  let B₀ : StandardONB ι := baseStandardONB
  set d2 : ℕ := Fintype.card ι ^ 2
  have hd2_pos : 0 < d2 := sq_pos_of_pos Fintype.card_pos
  set m : ℕ := d2 - 1
  have hm1 : m + 1 = d2 := Nat.sub_add_cancel hd2_pos
  let succIdx : Fin m → Fin d2 := fun k => ⟨k.val + 1, by omega⟩
  let C : Matrix (Fin m) (Fin m) ℝ := fun i j => corrMatrix φ B₀ B₀ (succIdx i) (succIdx j)
  let e := EuclideanSpace.basisFun (Fin m) ℝ
  obtain ⟨U, V, hSVD⟩ :=
    C.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e
  let σ : Fin m → ℝ := fun k => C.toEuclideanLin.singularValues k
  have hσ_nn : ∀ k, 0 ≤ σ k := fun k => C.toEuclideanLin.singularValues_nonneg k
  have hσ_anti : Antitone σ := fun a b hab => C.toEuclideanLin.singularValues_antitone hab
  let u : Fin m → EuclideanSpace ℝ (Fin m) := fun k => U (e k)
  let v : Fin m → EuclideanSpace ℝ (Fin m) := fun k => V.symm (e k)
  have hu_orth : ∀ k l, inner ℝ (u k) (u l) = if k = l then 1 else 0 := fun k l => by
    simp only [u, LinearIsometryEquiv.inner_map_map]
    exact orthonormal_iff_ite.mp e.orthonormal k l
  have hv_orth : ∀ k l, inner ℝ (v k) (v l) = if k = l then 1 else 0 := fun k l => by
    simp only [v, LinearIsometryEquiv.inner_map_map]
    exact orthonormal_iff_ite.mp e.orthonormal k l
  have hCuv (k l : Fin m) : inner ℝ (u k) (C.toEuclideanLin (v l)) = if k = l then σ k else 0 := by
    have happly := LinearMap.congr_fun hSVD (v l)
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearEquiv.coe_toLinearEquiv, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      v, LinearIsometryEquiv.apply_symm_apply] at happly
    rw [happly, LinearIsometryEquiv.inner_map_map]
    change inner ℝ (e k) ((Matrix.toLin e.toBasis e.toBasis (diagonal σ)) (e l)) = _
    have hdiag : (Matrix.toLin e.toBasis e.toBasis (diagonal σ)) (e l) = σ l • e l := by
      simp
    rw [hdiag, inner_smul_right, orthonormal_iff_ite.mp e.orthonormal k l]
    split_ifs with h
    · subst h; simp
    · simp
  -- Construct rotated `StandardONB ι` bases `A` and `B`.
  let hrot_build (w : Fin m → EuclideanSpace ℝ (Fin m))
      (hw : ∀ k l, inner ℝ (w k) (w l) = if k = l then 1 else 0) : StandardONB ι := by
    let elem : Fin d2 → Matrix ι ι ℂ := fun idx =>
      if h0 : idx.val = 0 then 1
      else ∑ r : Fin m, ((w ⟨idx.val - 1, by omega⟩).ofLp r : ℂ) • B₀.elem (succIdx r)
    refine ⟨elem, ?_, ?_, ?_⟩
    · intro idx
      simp only [elem]
      split_ifs
      · exact isHermitian_one
      · refine isHermitian_finset_sum Finset.univ _ fun r _ => ?_
        change (((w _).ofLp r : ℂ) • B₀.elem (succIdx r))ᴴ = _
        rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (B₀.isHermitian _).eq]
    · simp [elem]
    · intro i j
      by_cases hi : i.val = 0
      · by_cases hj : j.val = 0
        · have hij : i = j := Fin.ext (hi.trans hj.symm)
          subst hij
          simp only [elem, hi, dite_true, Matrix.one_mul, normTrace_one, ite_true]
        · have hij : i ≠ j := fun h => hj (h ▸ hi)
          simp only [elem, hi, hj, dite_true, dite_false, Matrix.one_mul, hij, ite_false,
            normTrace_sum, normTrace_smul]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hr0 : succIdx r ≠ StandardONB.zeroIdx := by
            intro h; have := congrArg Fin.val h; simp [succIdx, StandardONB.zeroIdx_val] at this
          rw [normTrace_eq, B₀.trace_elem_of_ne_zero hr0, mul_zero, mul_zero]
      · by_cases hj : j.val = 0
        · have hij : i ≠ j := fun h => hi (h ▸ hj)
          simp only [elem, hi, hj, dite_true, dite_false, Matrix.mul_one, hij, ite_false,
            normTrace_sum, normTrace_smul]
          refine Finset.sum_eq_zero fun r _ => ?_
          have hr0 : succIdx r ≠ StandardONB.zeroIdx := by
            intro h; have := congrArg Fin.val h; simp [succIdx, StandardONB.zeroIdx_val] at this
          rw [normTrace_eq, B₀.trace_elem_of_ne_zero hr0, mul_zero, mul_zero]
        · simp only [elem, hi, hj, dite_false]
          rw [Finset.sum_mul, normTrace_sum]
          have hsum_eq :
              ∑ r : Fin m,
                normTrace ((((w ⟨i.val - 1, by omega⟩).ofLp r : ℂ) • B₀.elem (succIdx r)) *
                  ∑ s : Fin m, ((w ⟨j.val - 1, by omega⟩).ofLp s : ℂ) • B₀.elem (succIdx s)) =
              ((inner ℝ (w ⟨i.val - 1, by omega⟩) (w ⟨j.val - 1, by omega⟩) : ℝ) : ℂ) := by
            have hpt (r : Fin m) :
                normTrace ((((w ⟨i.val - 1, by omega⟩).ofLp r : ℂ) • B₀.elem (succIdx r)) *
                  ∑ s : Fin m, ((w ⟨j.val - 1, by omega⟩).ofLp s : ℂ) • B₀.elem (succIdx s)) =
                (((w ⟨i.val - 1, by omega⟩).ofLp r *
                  (w ⟨j.val - 1, by omega⟩).ofLp r : ℝ) : ℂ) := by
              rw [Matrix.smul_mul, normTrace_smul, Finset.mul_sum, normTrace_sum]
              rw [Finset.sum_eq_single r]
              · rw [Matrix.mul_smul, normTrace_smul, B₀.orthonormal]
                simp [Complex.ofReal_mul]
              · intro s _ hsr
                have hne : succIdx r ≠ succIdx s := fun h => hsr (Fin.ext (by
                  have := congrArg Fin.val h; simp only [succIdx] at this; omega)).symm
                rw [Matrix.mul_smul, normTrace_smul, B₀.orthonormal]
                simp [hne]
              · intro hr; exact absurd (Finset.mem_univ r) hr
            simp_rw [hpt, ← Complex.ofReal_sum]
            congr 1
            rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
            refine Finset.sum_congr rfl fun r _ => by simp [mul_comm]
          rw [hsum_eq, hw]
          have heq_ij : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨j.val - 1, by omega⟩ ↔ i = j := by
            simp only [Fin.ext_iff]; omega
          simp only [heq_ij]
          split_ifs <;> simp
  let A : StandardONB ι := hrot_build u hu_orth
  let B : StandardONB ι := hrot_build v hv_orth
  let c : Fin d2 → ℝ := fun idx => if h0 : idx.val = 0 then 1 else σ ⟨idx.val - 1, by omega⟩
  have hdiag : ∀ i j, corrMatrix φ A B i j = if i = j then c i else 0 := by
    intro i j
    rw [corrMatrix_apply, trace_mul_comm φ]
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · have hij : i = j := Fin.ext (hi.trans hj.symm)
        subst hij
        have hAi : A.elem i = 1 := by simp [A, hrot_build, hi]
        have hBi : B.elem i = 1 := by simp [B, hrot_build, hi]
        simp only [c, hi, dite_true, hAi, hBi, one_kronecker_one, Matrix.one_mul,
          hφ.trace_eq_one, Complex.one_re, ite_true]
      · have hij : i ≠ j := fun h => hj (h ▸ hi)
        have hAi : A.elem i = 1 := by simp [A, hrot_build, hi]
        have hj0 : j ≠ StandardONB.zeroIdx := fun h => hj (by rw [h, StandardONB.zeroIdx_val])
        rw [hAi, fact_partialtrace_left, hmix.partialTraceLeft_eq, Matrix.mul_smul,
          Matrix.mul_one, trace_smul, smul_eq_mul, B.trace_elem_of_ne_zero hj0, mul_zero,
          Complex.zero_re]
        simp [hij]
    · by_cases hj : j.val = 0
      · have hij : i ≠ j := fun h => hi (h ▸ hj)
        have hBj : B.elem j = 1 := by simp [B, hrot_build, hj]
        have hi0 : i ≠ StandardONB.zeroIdx := fun h => hi (by rw [h, StandardONB.zeroIdx_val])
        rw [hBj, fact_partialtrace, hmix.partialTraceRight_eq, Matrix.mul_smul,
          Matrix.mul_one, trace_smul, smul_eq_mul, A.trace_elem_of_ne_zero hi0, mul_zero,
          Complex.zero_re]
        simp [hij]
      · have hAi : A.elem i = ∑ r : Fin m, ((u ⟨i.val - 1, by omega⟩).ofLp r : ℂ) •
            B₀.elem (succIdx r) := by simp [A, hrot_build, hi]
        have hBj : B.elem j = ∑ s : Fin m, ((v ⟨j.val - 1, by omega⟩).ofLp s : ℂ) •
            B₀.elem (succIdx s) := by simp [B, hrot_build, hj]
        have hlin : A.elem i ⊗ₖ B.elem j =
            ∑ r : Fin m, ∑ s : Fin m,
              (((u ⟨i.val - 1, by omega⟩).ofLp r * (v ⟨j.val - 1, by omega⟩).ofLp s : ℝ) : ℂ) •
                (B₀.elem (succIdx r) ⊗ₖ B₀.elem (succIdx s)) := by
          rw [hAi, hBj]
          ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
          simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            Complex.ofReal_mul]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hlin]
        simp only [Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul,
          Complex.re_sum, Complex.re_ofReal_mul]
        have hinner_eq : ∑ r : Fin m, ∑ s : Fin m,
            (u ⟨i.val - 1, by omega⟩).ofLp r * (v ⟨j.val - 1, by omega⟩).ofLp s *
              (((B₀.elem (succIdx r) ⊗ₖ B₀.elem (succIdx s)) * φ).trace).re =
            inner ℝ (u ⟨i.val - 1, by omega⟩) (C.toEuclideanLin (v ⟨j.val - 1, by omega⟩)) := by
          have hCe (w : EuclideanSpace ℝ (Fin m)) (r : Fin m) :
              (C.toEuclideanLin w).ofLp r = ∑ s : Fin m, C r s * w.ofLp s := by
            rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply]
            simp [EuclideanSpace.basisFun_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [hCe, star_trivial, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => ?_
          simp only [C, corrMatrix_apply, trace_mul_comm φ]
          ring
        rw [hinner_eq, hCuv]
        have heq_ij : (⟨i.val - 1, by omega⟩ : Fin m) = ⟨j.val - 1, by omega⟩ ↔ i = j := by
          simp only [Fin.ext_iff]; omega
        simp only [heq_ij, c, hi, dite_false]
  -- Prove `σ k ≤ 1` for all `k` via `abs_trace_kronecker_le_of_maxMixed`.
  have hσ_le_one (k : Fin m) : σ k ≤ 1 := by
    have h1 := hdiag (succIdx k) (succIdx k)
    simp only [ite_true, c, succIdx, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false,
      Nat.add_sub_cancel] at h1
    have h2 := abs_trace_kronecker_le_of_maxMixed hφ hmix
      (A.isHermitian (succIdx k)) (B.isHermitian (succIdx k))
    have hAn : normFrob (A.elem (succIdx k)) = 1 := by
      rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, one_pow, normFrob_sq, hsInner_eq,
        (A.isHermitian _).eq, A.orthonormal]; simp
    have hBn : normFrob (B.elem (succIdx k)) = 1 := by
      rw [← sq_eq_sq₀ (normFrob_nonneg _) zero_le_one, one_pow, normFrob_sq, hsInner_eq,
        (B.isHermitian _).eq, B.orthonormal]; simp
    rw [corrMatrix_apply, trace_mul_comm φ] at h1
    rw [h1, hAn, hBn, mul_one] at h2
    exact (le_abs_self _).trans h2
  have hc0 : c StandardONB.zeroIdx = 1 := by simp only [c, StandardONB.zeroIdx_val, dite_true]
  have hc_nn : ∀ i, 0 ≤ c i := fun i => by
    simp only [c]; split_ifs
    · exact zero_le_one
    · exact hσ_nn _
  have hc_anti : Antitone c := by
    intro i j hij
    by_cases hi : i.val = 0
    · by_cases hj : j.val = 0
      · simp only [c, hi, hj, dite_true, le_rfl]
      · simp only [c, hi, hj, dite_true, dite_false]
        exact hσ_le_one _
    · have hj : j.val ≠ 0 := by omega
      simp only [c, hi, hj, dite_false]
      exact hσ_anti (by change i.val - 1 ≤ j.val - 1; omega)
  -- Expand `φ` in the product basis `A.kronecker B`!
  have hφ_exp : φ = ((Fintype.card ι : ℂ) ^ 2)⁻¹ •
      ∑ i : Fin d2, (c i : ℂ) • (A.elem i ⊗ₖ B.elem i) := by
    let AB : StandardONB (ι × ι) := A.kronecker B
    have hexp := AB.single_expansion φ
    let e2 : Fin d2 × Fin d2 ≃ Fin (Fintype.card (ι × ι) ^ 2) :=
      ⟨fun p => ⟨p.1.val * d2 + p.2.val, by
          have : Fintype.card (ι × ι) ^ 2 = d2 * d2 := by
            simp only [Fintype.card_prod, mul_pow, d2]
          rw [this]
          calc p.1.val * d2 + p.2.val < p.1.val * d2 + d2 := Nat.add_lt_add_left p.2.isLt _
            _ = (p.1.val + 1) * d2 := by ring
            _ ≤ d2 * d2 := Nat.mul_le_mul_right d2 p.1.isLt⟩,
       fun k => (⟨k.val / d2, by
          have : Fintype.card (ι × ι) ^ 2 = d2 * d2 := by
            simp only [Fintype.card_prod, mul_pow, d2]
          exact Nat.div_lt_of_lt_mul (this ▸ k.isLt)⟩,
        ⟨k.val % d2, Nat.mod_lt _ hd2_pos⟩),
       fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ => by
         ext <;> dsimp
         · rw [mul_comm a, Nat.mul_add_div hd2_pos, Nat.div_eq_of_lt hb, add_zero]
         · rw [mul_comm a, Nat.mul_add_mod, Nat.mod_eq_of_lt hb],
       fun ⟨k, hk⟩ => by ext; dsimp; rw [mul_comm]; exact Nat.div_add_mod k d2⟩
    rw [hexp, ← Fintype.sum_equiv e2 _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hAB_elem (i j : Fin d2) : AB.elem (e2 (i, j)) = A.elem i ⊗ₖ B.elem j :=
      StandardONB.kronecker_elem A B i j (e2 (i, j)) rfl
    have hcoeff (i j : Fin d2) :
        normTrace (AB.elem (e2 (i, j)) * φ) =
          ((Fintype.card ι : ℂ) ^ 2)⁻¹ * (if i = j then (c i : ℂ) else 0) := by
      rw [hAB_elem, normTrace_eq, Fintype.card_prod, Nat.cast_mul, ← sq]
      congr 1
      have him : (((A.elem i ⊗ₖ B.elem j) * φ).trace).im = 0 := by
        have h := trace_conjTranspose ((A.elem i ⊗ₖ B.elem j) * φ)
        rw [conjTranspose_mul, hφ.posSemidef.isHermitian.eq, conjTranspose_kronecker,
          (A.isHermitian i).eq, (B.isHermitian j).eq, trace_mul_comm] at h
        have hi := congrArg Complex.im h
        simp only [Complex.star_def, Complex.conj_im] at hi
        linarith
      have hre : (((A.elem i ⊗ₖ B.elem j) * φ).trace).re = if i = j then c i else 0 := by
        rw [← trace_mul_comm φ, ← corrMatrix_apply, hdiag]
      apply Complex.ext
      · rw [hre]; split_ifs <;> simp
      · rw [him]; split_ifs <;> simp
    simp_rw [hcoeff, hAB_elem]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp only [ite_true, smul_smul]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  -- Show `c 1 = quantumMaximalCorrelation φ` whenever `1 < d2`.
  refine ⟨A, B, c, hc0, hc_anti, hc_nn, hdiag, hφ_exp, fun h1 => ?_⟩
  rw [quantumMaximalCorrelation_eq]
  set S_set : Set ℝ := { r : ℝ | ∃ P Q : Matrix ι ι ℂ,
    P.IsHermitian ∧ Q.IsHermitian ∧ P.trace = 0 ∧ Q.trace = 0 ∧
    (normTrace (P * P)).re = 1 ∧ (normTrace (Q * Q)).re = 1 ∧
    r = |((P ⊗ₖ Q) * φ).trace.re| }
  have hc1_mem : c ⟨1, h1⟩ ∈ S_set := by
    refine ⟨A.elem ⟨1, h1⟩, B.elem ⟨1, h1⟩, A.isHermitian _, B.isHermitian _,
      A.trace_elem_of_ne_zero (by
        intro h; have := congrArg Fin.val h; simp [StandardONB.zeroIdx_val] at this),
      B.trace_elem_of_ne_zero (by
        intro h; have := congrArg Fin.val h; simp [StandardONB.zeroIdx_val] at this),
      by rw [A.orthonormal]; simp, by rw [B.orthonormal]; simp, ?_⟩
    have htr := hdiag ⟨1, h1⟩ ⟨1, h1⟩
    rw [corrMatrix_apply, trace_mul_comm φ] at htr
    simp only [ite_true] at htr
    rw [htr, abs_of_nonneg (hc_nn _)]
  have hc1_ub : ∀ r ∈ S_set, r ≤ c ⟨1, h1⟩ := by
    rintro r ⟨P, Q, hP, hQ, hPtr, hQtr, hPn, hQn, rfl⟩
    -- Expand `P` in `A` and `Q` in `B`.
    let p : Fin d2 → ℝ := fun i => (normTrace (A.elem i * P)).re
    let q : Fin d2 → ℝ := fun i => (normTrace (B.elem i * Q)).re
    have hp_real (i : Fin d2) : ((p i : ℝ) : ℂ) = normTrace (A.elem i * P) := by
      have him : (normTrace (A.elem i * P)).im = 0 := by
        have h := normTrace_conjTranspose (A.elem i * P)
        rw [conjTranspose_mul, hP.eq, (A.isHermitian i).eq, normTrace_mul_comm] at h
        have hi := congrArg Complex.im h; simp only [Complex.star_def, Complex.conj_im] at hi
        linarith
      exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    have hq_real (i : Fin d2) : ((q i : ℝ) : ℂ) = normTrace (B.elem i * Q) := by
      have him : (normTrace (B.elem i * Q)).im = 0 := by
        have h := normTrace_conjTranspose (B.elem i * Q)
        rw [conjTranspose_mul, hQ.eq, (B.isHermitian i).eq, normTrace_mul_comm] at h
        have hi := congrArg Complex.im h; simp only [Complex.star_def, Complex.conj_im] at hi
        linarith
      exact Complex.ext (Complex.ofReal_re _) (by rw [Complex.ofReal_im, him])
    have hp0 : p StandardONB.zeroIdx = 0 := by
      simp [p, A.elem_zeroIdx, normTrace_eq, hPtr]
    have hq0 : q StandardONB.zeroIdx = 0 := by
      simp [q, B.elem_zeroIdx, normTrace_eq, hQtr]
    have hP_exp : P = ∑ i : Fin d2, (p i : ℂ) • A.elem i := by
      conv_lhs => rw [A.single_expansion P]
      exact Finset.sum_congr rfl fun i _ => by rw [hp_real]
    have hQ_exp : Q = ∑ i : Fin d2, (q i : ℂ) • B.elem i := by
      conv_lhs => rw [B.single_expansion Q]
      exact Finset.sum_congr rfl fun i _ => by rw [hq_real]
    have hp_sq : ∑ i : Fin d2, p i ^ 2 = 1 := by
      rw [← hPn]; conv_rhs => rw [hP_exp]
      rw [Finset.sum_mul, normTrace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, normTrace_smul, Complex.re_ofReal_mul, Finset.mul_sum, normTrace_sum,
        Complex.re_sum]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, normTrace_smul, A.orthonormal]
        simp [sq]
      · intro j _ hji
        rw [Matrix.mul_smul, normTrace_smul, A.orthonormal]
        simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hq_sq : ∑ i : Fin d2, q i ^ 2 = 1 := by
      rw [← hQn]; conv_rhs => rw [hQ_exp]
      rw [Finset.sum_mul, normTrace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.smul_mul, normTrace_smul, Complex.re_ofReal_mul, Finset.mul_sum, normTrace_sum,
        Complex.re_sum]
      rw [Finset.sum_eq_single i]
      · rw [Matrix.mul_smul, normTrace_smul, B.orthonormal]
        simp [sq]
      · intro j _ hji
        rw [Matrix.mul_smul, normTrace_smul, B.orthonormal]
        simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hval : (((P ⊗ₖ Q) * φ).trace).re = ∑ i : Fin d2, c i * p i * q i := by
      conv_lhs => rw [hP_exp, hQ_exp]
      have hlin : (∑ i : Fin d2, (p i : ℂ) • A.elem i) ⊗ₖ (∑ j : Fin d2, (q j : ℂ) • B.elem j) =
          ∑ i : Fin d2, ∑ j : Fin d2, ((p i * q j : ℝ) : ℂ) • (A.elem i ⊗ₖ B.elem j) := by
        ext ⟨a, b⟩ ⟨a', b'⟩
        simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Complex.ofReal_mul]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hlin]
      simp only [Finset.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul,
        Complex.re_sum, Complex.re_ofReal_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      have htr (j : Fin d2) :
          (((A.elem i ⊗ₖ B.elem j) * φ).trace).re = if i = j then c i else 0 := by
        rw [← trace_mul_comm φ, ← corrMatrix_apply, hdiag]
      simp_rw [htr]
      rw [Finset.sum_eq_single i]
      · simp only [ite_true]; ring
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hval]
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d2))
      (fun i => |p i|) (fun i => |q i|)
    simp only [sq_abs, hp_sq, hq_sq, Real.sqrt_one, mul_one] at hcs
    calc |∑ i : Fin d2, c i * p i * q i|
        ≤ ∑ i : Fin d2, |c i * p i * q i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d2, c ⟨1, h1⟩ * (|p i| * |q i|) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (hc_nn i), mul_assoc]
          by_cases hi0 : i = StandardONB.zeroIdx
          · subst hi0; simp [hp0]
          · have hge : (⟨1, h1⟩ : Fin d2) ≤ i := by
              change 1 ≤ i.val
              by_contra hlt
              exact hi0 (Fin.ext (by rw [StandardONB.zeroIdx_val]; omega))
            exact mul_le_mul_of_nonneg_right (hc_anti hge) (by positivity)
      _ = c ⟨1, h1⟩ * ∑ i : Fin d2, |p i| * |q i| := (Finset.mul_sum _ _ _).symm
      _ ≤ c ⟨1, h1⟩ * 1 := mul_le_mul_of_nonneg_left hcs (hc_nn _)
      _ = c ⟨1, h1⟩ := mul_one _
  exact (le_antisymm (csSup_le ⟨_, hc1_mem⟩ hc1_ub)
    (le_csSup ⟨c ⟨1, h1⟩, hc1_ub⟩ hc1_mem)).symm

private theorem standardONB_trace_mul_elem (B : StandardONB ι) (k i : Fin (Fintype.card ι ^ 2)) :
    (B.elem k * B.elem i).trace = if k.val = i.val then (Fintype.card ι : ℂ) else 0 := by
  have h := B.orthonormal k i
  rw [normTrace_eq] at h
  have hd : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h2 := congrArg (fun z : ℂ => (Fintype.card ι : ℂ) * z) h
  rw [← mul_assoc, mul_inv_cancel₀ hd, one_mul, mul_ite, mul_one, mul_zero] at h2
  simpa [Fin.ext_iff] using h2

private theorem standardONB_trace_elem (B : StandardONB ι) (i : Fin (Fintype.card ι ^ 2)) :
    (B.elem i).trace = if i.val = 0 then (Fintype.card ι : ℂ) else 0 := by
  have h := standardONB_trace_mul_elem B StandardONB.zeroIdx i
  rw [B.elem_zeroIdx, Matrix.one_mul, StandardONB.zeroIdx_val] at h
  simpa [eq_comm] using h

/-- Correlation matrix of the depolarized EPR state `Φ_ρ = Δ_ρ(Φ)` in the Pauli bases. -/
theorem corrMatrix_depolarizedEpr (ρ : ℝ) (i j : Fin 4) :
    corrMatrix (depolarizedEpr ρ) pauliBasis pauliConjBasis i j =
      if i = j then (if i = 0 then 1 else ρ) else 0 := by
  have hcm := corrMatrix_apply (depolarizedEpr ρ) pauliBasis pauliConjBasis i j
  rw [hcm, depolarizedEpr_eq, depolarizingChannel_eq, eprState_pauli_expansion]
  have htr_epr : normTrace eprState = (4 : ℂ)⁻¹ := by
    rw [normTrace_eq, eprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
      Fintype.card_fin]
    norm_num
  have h1 : normTrace (((4 : ℂ)⁻¹) • ∑ k : Fin 4, pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k) =
      (4 : ℂ)⁻¹ := by
    rw [← eprState_pauli_expansion, htr_epr]
  rw [h1]
  have htr_pair (k : Fin 4) :
      ((pauliBasis.elem k ⊗ₖ pauliConjBasis.elem k) *
        (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem j)).trace =
      if k = i ∧ k = j then 4 else 0 := by
    rw [← mul_kronecker_mul, trace_kronecker]
    have hA : (pauliBasis.elem k * pauliBasis.elem i).trace = if k.val = i.val then 2 else 0 := by
      simpa using standardONB_trace_mul_elem pauliBasis k i
    have hB : (pauliConjBasis.elem k * pauliConjBasis.elem j).trace =
        if k.val = j.val then 2 else 0 := by
      simpa using standardONB_trace_mul_elem pauliConjBasis k j
    rw [hA, hB]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true, and_self]; norm_num
      · have hne : k.val ≠ j.val := fun e => hkj (Fin.ext e)
        simp [hkj, hne]
    · have hne : k.val ≠ i.val := fun e => hki (Fin.ext e)
      simp [hki, hne]
  have htr_one : ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) *
      (pauliBasis.elem i ⊗ₖ pauliConjBasis.elem j)).trace =
      if i = 0 ∧ j = 0 then 4 else 0 := by
    rw [Matrix.one_mul, trace_kronecker]
    have hA : (pauliBasis.elem i).trace = if i.val = 0 then 2 else 0 := by
      simpa using standardONB_trace_elem pauliBasis i
    have hB : (pauliConjBasis.elem j).trace = if j.val = 0 then 2 else 0 := by
      simpa using standardONB_trace_elem pauliConjBasis j
    rw [hA, hB]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp only [Fin.val_zero, ite_true, and_self]; norm_num
      · have hne : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
        simp [hj0, hne]
    · have hne : i.val ≠ 0 := fun e => hi0 (Fin.ext e)
      simp [hi0, hne]
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
    trace_smul, trace_smul, trace_smul, trace_smul, Finset.sum_mul, trace_sum]
  simp_rw [htr_pair, htr_one, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, and_self]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [hki]) (by simp)]
    simp only [ite_true]
    by_cases hi0 : i = 0 <;> simp [hi0]
  · simp only [hij, ite_false]
    have hsum0 : ∑ k : Fin 4, (if k = i ∧ k = j then (4 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hij
        · rfl
    have h0 : ¬(i = 0 ∧ j = 0) := fun h => hij (h.1.trans h.2.symm)
    simp [hsum0, h0]

/-- Correlation matrix of the depolarized two-EPR state `Φ_ρ^{(2)} = Δ_ρ(Φ^{⊗ 2})`. -/
theorem corrMatrix_depolarizedTwoEpr (ρ : ℝ) (i j : Fin 16) :
    corrMatrix (depolarizedTwoEpr ρ) twoQubitPauliBasis twoQubitPauliConjBasis i j =
      if i = j then (if i = 0 then 1 else ρ) else 0 := by
  have hcm := corrMatrix_apply (depolarizedTwoEpr ρ) twoQubitPauliBasis twoQubitPauliConjBasis i j
  rw [hcm, depolarizedTwoEpr_eq, depolarizingChannel_eq, twoEprState_pauli_expansion]
  have htr_two : normTrace twoEprState = (16 : ℂ)⁻¹ := by
    rw [normTrace_eq, twoEprState_eq, trace_pureState, norm_maxEntangled, Fintype.card_prod,
      Fintype.card_prod, Fintype.card_fin]
    norm_num
  have h1 : normTrace (((16 : ℂ)⁻¹) •
      ∑ k : Fin 16, twoQubitPauliBasis.elem k ⊗ₖ twoQubitPauliConjBasis.elem k) = (16 : ℂ)⁻¹ := by
    rw [← twoEprState_pauli_expansion, htr_two]
  rw [h1]
  have htr_pair (k : Fin 16) :
      ((twoQubitPauliBasis.elem k ⊗ₖ twoQubitPauliConjBasis.elem k) *
        (twoQubitPauliBasis.elem i ⊗ₖ twoQubitPauliConjBasis.elem j)).trace =
      if k = i ∧ k = j then 16 else 0 := by
    rw [← mul_kronecker_mul, trace_kronecker]
    have hA : (twoQubitPauliBasis.elem k * twoQubitPauliBasis.elem i).trace =
        if k.val = i.val then 4 else 0 := by
      have h := standardONB_trace_mul_elem twoQubitPauliBasis k i
      have h4 : (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4 := by norm_num
      rwa [h4] at h
    have hB : (twoQubitPauliConjBasis.elem k * twoQubitPauliConjBasis.elem j).trace =
        if k.val = j.val then 4 else 0 := by
      have h := standardONB_trace_mul_elem twoQubitPauliConjBasis k j
      have h4 : (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4 := by norm_num
      rwa [h4] at h
    rw [hA, hB]
    by_cases hki : k = i
    · subst hki
      by_cases hkj : k = j
      · subst hkj; simp only [ite_true, and_self]; norm_num
      · have hne : k.val ≠ j.val := fun e => hkj (Fin.ext e)
        simp [hkj, hne]
    · have hne : k.val ≠ i.val := fun e => hki (Fin.ext e)
      simp [hki, hne]
  have htr_one :
      ((1 : Matrix ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ((Fin 2 × Fin 2) × (Fin 2 × Fin 2)) ℂ) *
        (twoQubitPauliBasis.elem i ⊗ₖ twoQubitPauliConjBasis.elem j)).trace =
      if i = 0 ∧ j = 0 then 16 else 0 := by
    rw [Matrix.one_mul, trace_kronecker]
    have hA : (twoQubitPauliBasis.elem i).trace = if i.val = 0 then 4 else 0 := by
      have h := standardONB_trace_elem twoQubitPauliBasis i
      have h4 : (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4 := by norm_num
      rwa [h4] at h
    have hB : (twoQubitPauliConjBasis.elem j).trace = if j.val = 0 then 4 else 0 := by
      have h := standardONB_trace_elem twoQubitPauliConjBasis j
      have h4 : (Fintype.card (Fin 2 × Fin 2) : ℂ) = 4 := by norm_num
      rwa [h4] at h
    rw [hA, hB]
    by_cases hi0 : i = 0
    · subst hi0
      by_cases hj0 : j = 0
      · subst hj0; simp only [Fin.val_zero, ite_true, and_self]; norm_num
      · have hne : j.val ≠ 0 := fun e => hj0 (Fin.ext e)
        simp [hj0, hne]
    · have hne : i.val ≠ 0 := fun e => hi0 (Fin.ext e)
      simp [hi0, hne]
  rw [add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, trace_add,
    trace_smul, trace_smul, trace_smul, trace_smul, Finset.sum_mul, trace_sum]
  simp_rw [htr_pair, htr_one, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true, and_self]
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [hki]) (by simp)]
    simp only [ite_true]
    by_cases hi0 : i = 0 <;> simp [hi0]
  · simp only [hij, ite_false]
    have hsum0 : ∑ k : Fin 16, (if k = i ∧ k = j then (16 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun k _ => by
        split_ifs with h
        · exact absurd (h.1.symm.trans h.2) hij
        · rfl
    have h0 : ¬(i = 0 ∧ j = 0) := fun h => hij (h.1.trans h.2.symm)
    simp [hsum0, h0]

/-- **Observable scaling lemma** (`general-obs-scaling`, Appendix A):
for any standard ONB `B`, weights `c` with `c 0 = 1` and `0 ≤ c i ≤ r` for `i ≠ 0` (`r ≤ 1`),
and Hermitian `Q`,
`‖Q' - r Q‖_2² ≤ 2 (1 - r) (Tr̄ Q)² + (r² ‖Q‖_2² - ‖Q'‖_2²)`.
In particular, if `(Tr̄ Q)² ≤ r² ε`, `‖Q‖_2² ≤ 1`, and `‖Q'‖_2² ≥ r² (1 - ε)`, then
`‖Q' - r Q‖_2² ≤ 3 r² ε`. -/
theorem lemma_general_obs_scaling {n : ℕ} (B : StandardONB ι)
    (c : Fin (Fintype.card ι ^ 2) → ℝ) {r : ℝ}
    (hc0 : c StandardONB.zeroIdx = 1)
    (hc_le : ∀ i, i ≠ StandardONB.zeroIdx → 0 ≤ c i ∧ c i ≤ r)
    (hr_le : r ≤ 1)
    {Q : Matrix (Fin n → ι) (Fin n → ι) ℂ} (hQ : Q.IsHermitian) :
    normFrob (B.noisyObs c Q - (r : ℂ) • Q) ^ 2 ≤
      2 * (1 - r) * (normTrace Q).re ^ 2 +
        (r ^ 2 * normFrob Q ^ 2 - normFrob (B.noisyObs c Q) ^ 2) := by
  have hQ'_herm : (B.noisyObs c Q).IsHermitian := B.noisyObs_isHermitian c Q
  have hdiff_herm : (B.noisyObs c Q - (r : ℂ) • Q).IsHermitian := by
    refine hQ'_herm.sub ?_
    change ((r : ℂ) • Q)ᴴ = (r : ℂ) • Q
    rw [conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hQ.eq]
  let lam : (Fin n → Fin (Fintype.card ι ^ 2)) → ℝ :=
    fun x => ∏ j, c j ^ StandardONB.coordCount x j
  have hlam0 : lam (fun _ => StandardONB.zeroIdx) = 1 := by
    simp only [lam]
    refine Finset.prod_eq_one fun j _ => ?_
    by_cases hj : j = StandardONB.zeroIdx
    · subst hj; rw [hc0, one_pow]
    · have hcard0 : StandardONB.coordCount (fun _ : Fin n => StandardONB.zeroIdx) j = 0 := by
        rw [StandardONB.coordCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t _; exact Ne.symm hj
      rw [hcard0, pow_zero]
  have hlam_bound (x : Fin n → Fin (Fintype.card ι ^ 2))
      (hx : x ≠ fun _ => StandardONB.zeroIdx) : 0 ≤ lam x ∧ lam x ≤ r := by
    obtain ⟨t₀, ht₀⟩ : ∃ t₀, x t₀ ≠ StandardONB.zeroIdx := Function.ne_iff.mp hx
    have hprod_eq : lam x = ∏ t : Fin n, c (x t) := by
      simp only [lam]
      have hgrp : ∏ t : Fin n, c (x t) =
          ∏ j : Fin (Fintype.card ι ^ 2),
            ∏ t ∈ Finset.univ.filter (fun t => x t = j), c (x t) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := x) (t := Finset.univ)
          (fun _ _ => Finset.mem_univ _)]
      rw [hgrp]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [StandardONB.coordCount_eq]
      symm
      calc ∏ t ∈ Finset.univ.filter (fun t => x t = j), c (x t)
          = ∏ _ ∈ Finset.univ.filter (fun t => x t = j), c j :=
            Finset.prod_congr rfl fun t ht => by rw [(Finset.mem_filter.mp ht).2]
        _ = c j ^ (Finset.univ.filter fun t => x t = j).card := Finset.prod_const _
    rw [hprod_eq]
    have hfac (t : Fin n) : 0 ≤ c (x t) ∧ c (x t) ≤ 1 := by
      by_cases ht : x t = StandardONB.zeroIdx
      · rw [ht, hc0]; exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨(hc_le _ ht).1, (hc_le _ ht).2.trans hr_le⟩
    constructor
    · exact Finset.prod_nonneg fun t _ => (hfac t).1
    · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t₀)]
      have hrest : ∏ t ∈ Finset.univ.erase t₀, c (x t) ≤ 1 :=
        Finset.prod_le_one₀ (fun t _ => (hfac t).1) (fun t _ => (hfac t).2)
      calc c (x t₀) * ∏ t ∈ Finset.univ.erase t₀, c (x t)
          ≤ c (x t₀) * 1 := mul_le_mul_of_nonneg_left hrest (hfac t₀).1
        _ = c (x t₀) := mul_one _
        _ ≤ r := (hc_le _ ht₀).2
  rw [B.normFrob_sq_eq_sum_pauliCoeff hdiff_herm, B.normFrob_sq_eq_sum_pauliCoeff hQ,
    B.normFrob_sq_eq_sum_pauliCoeff hQ'_herm]
  have hcoeff_diff (x : Fin n → Fin (Fintype.card ι ^ 2)) :
      B.pauliCoeff (B.noisyObs c Q - (r : ℂ) • Q) x = (lam x - r) * B.pauliCoeff Q x := by
    rw [B.pauliCoeff_sub, B.pauliCoeff_noisyObs, B.pauliCoeff_real_smul]; ring
  have hcoeff_noisy (x : Fin n → Fin (Fintype.card ι ^ 2)) :
      B.pauliCoeff (B.noisyObs c Q) x = lam x * B.pauliCoeff Q x := B.pauliCoeff_noisyObs c Q x
  simp_rw [hcoeff_diff, hcoeff_noisy, mul_pow]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← B.pauliCoeff_zero Q]
  set z : Fin n → Fin (Fintype.card ι ^ 2) := fun _ => StandardONB.zeroIdx
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z),
    ← Finset.add_sum_erase (f := fun x => r ^ 2 * B.pauliCoeff Q x ^ 2 -
      lam x ^ 2 * B.pauliCoeff Q x ^ 2) _ (Finset.mem_univ z)]
  have hhead : (lam z - r) ^ 2 * B.pauliCoeff Q z ^ 2 =
      2 * (1 - r) * B.pauliCoeff Q z ^ 2 +
        (r ^ 2 * B.pauliCoeff Q z ^ 2 - lam z ^ 2 * B.pauliCoeff Q z ^ 2) := by
    rw [hlam0]; ring
  have htail : ∑ x ∈ Finset.univ.erase z, (lam x - r) ^ 2 * B.pauliCoeff Q x ^ 2 ≤
      ∑ x ∈ Finset.univ.erase z,
        (r ^ 2 * B.pauliCoeff Q x ^ 2 - lam x ^ 2 * B.pauliCoeff Q x ^ 2) := by
    refine Finset.sum_le_sum fun x hx => ?_
    obtain ⟨hl0, hlr⟩ := hlam_bound x (Finset.mem_erase.mp hx).1
    have h1 : (lam x - r) ^ 2 ≤ r ^ 2 - lam x ^ 2 := by nlinarith
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (B.pauliCoeff Q x))
    linarith
  linarith

end CorrelationAndScaling

end Papers.arxiv_2509_20350
