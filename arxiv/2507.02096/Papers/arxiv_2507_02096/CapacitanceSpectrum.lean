module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Habib Ammari, Silvio Barandun, Clemens
   Thalhammer, Alexander Uhlmann, "Competing edge and bulk localisation in non-reciprocal
   disordered systems", arXiv:2507.02096 (v2), https://arxiv.org/abs/2507.02096v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02096.Setting
public import PaperLib.Analysis.Matrix.Interlacing

import TauCeti.LinearAlgebra.Eigenspace.Matrix

/-!
# Positivity and Simplicity of the Gauge Capacitance Spectrum

Positivity, quadratic form identity, strict spectral simplicity $\lambda_0 < \lambda_1 < \dots
< \lambda_{N-1}$, vanishing lowest eigenvalue $\lambda_0 = 0$, and spatially constant
fundamental mode $\bm{u}_0$ for the generalised gauge capacitance matrix $\mathcal{C}^\gamma
= V C^\gamma$ (`\label{eq:ch}`, Section 2.1--2.2) of Ammari, Barandun, Thalhammer, and Uhlmann,
*Competing edge and bulk localisation in non-reciprocal disordered systems* (`arXiv:2507.02096v2`).

## Main declarations

- `ResonatorChain.dotProduct_symmGaugeCapacitanceMatrix_mulVec`,
  `ResonatorChain.posSemidef_symmGaugeCapacitanceMatrix`,
  `ResonatorChain.posSemidef_symmWeightedCapacitance`: weighted bond-difference quadratic form and
  positive semidefiniteness of $J^\gamma$ and $V^{1/2} J^\gamma V^{1/2}$.
- `capacitanceEigenvalue`, `capacitanceEigenvector`,
  `genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector`,
  `capacitanceEigenvector_apply_zero_ne_zero`, `capacitanceEigenvalue_strictMono`,
  `capacitanceEigenvalue_zero`, `capacitanceEigenvalue_pos`,
  `capacitanceEigenvector_zero_apply`: ordered eigenvalues $\lambda_k$ and eigenvectors
  $\bm{u}_k$ of $\mathcal{C}^\gamma = V C^\gamma$.
- `ResonatorChain.genGaugeCapacitanceMatrix_diag_eq_sum_abs_offDiag`,
  `mem_spectrum_complex_genGaugeCapacitanceMatrix_iff`,
  `genGaugeCapacitanceMatrix_eigenvalues_real_distinct_nonneg`: full complex spectrum
  classification and row-sum identity showing $\mathcal{C}^\gamma$ has $N$ real, distinct,
  nonnegative eigenvalues (Section 2.2 Corollary, `main.tex:236-247`).

## Source correspondence

- `\label{eq:ch}` (`main.tex:180-185`) and Section 2.2 Corollary (`main.tex:236-247`):
  Section 2.1 and Section 2.2.
-/

public section

noncomputable section

open scoped BigOperators Matrix

namespace Papers.arxiv_2507_02096

/-! ### Positivity and Simplicity of the Gauge Capacitance Spectrum -/

namespace ResonatorChain

variable {N : ℕ} (c : ResonatorChain N)

/-- Inverse transformation weights lie in the kernel of $J^\gamma$:
$J^\gamma (\bm{r}^{-1}) = 0$. -/
theorem symmGaugeCapacitanceMatrix_mulVec_inv_transformWeight :
    c.symmGaugeCapacitanceMatrix.mulVec (fun i ↦ (c.transformWeight i)⁻¹) = 0 := by
  have hunit : IsUnit c.transformMatrix :=
    (Matrix.isUnit_iff_isUnit_det _).mpr c.isUnit_det_transformMatrix
  refine (Matrix.mulVec_injective_of_isUnit hunit) ?_
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← c.gaugeCapacitanceMatrix_mul_transformMatrix,
    ← Matrix.mulVec_mulVec]
  have hR : c.transformMatrix.mulVec (fun i ↦ (c.transformWeight i)⁻¹) = fun _ ↦ 1 := by
    ext i
    simp only [c.transformMatrix_def, Matrix.mulVec_diagonal]
    exact mul_inv_cancel₀ (c.transformWeight_pos i).ne'
  rw [hR, c.gaugeCapacitanceMatrix_mulVec_one]

/-- Weighted bond-difference quadratic form identity for the symmetrised gauge capacitance matrix
$J^\gamma$. -/
theorem dotProduct_symmGaugeCapacitanceMatrix_mulVec (x : Fin N → ℝ) :
    dotProduct x (c.symmGaugeCapacitanceMatrix.mulVec x) =
      ∑ r : Fin (N - 1),
        c.symmOffDiag ⟨r, by have := r.2; omega⟩ (by dsimp; have := r.2; omega) /
          (c.transformWeight r * c.transformWeight ((r : ℕ) + 1)) *
          (x ⟨r, by have := r.2; omega⟩ * c.transformWeight r -
            x ⟨(r : ℕ) + 1, by have := r.2; omega⟩ * c.transformWeight ((r : ℕ) + 1)) ^ 2 := by
  let w : Fin N → ℝ := fun i ↦ (c.transformWeight i)⁻¹
  have hw_ne : ∀ i : Fin N, w i ≠ 0 := fun i ↦ inv_ne_zero (c.transformWeight_pos i).ne'
  have hker := c.symmGaugeCapacitanceMatrix_mulVec_inv_transformWeight
  have hdouble : dotProduct x (c.symmGaugeCapacitanceMatrix.mulVec x) =
      (1 / 2 : ℝ) * ∑ i : Fin N, ∑ j : Fin N,
        (-c.symmGaugeCapacitanceMatrix i j) * w i * w j * (x i / w i - x j / w j) ^ 2 := by
    have hexp : ∀ i j : Fin N,
        (-c.symmGaugeCapacitanceMatrix i j) * w i * w j * (x i / w i - x j / w j) ^ 2 =
          -(x i ^ 2 / w i * (c.symmGaugeCapacitanceMatrix i j * w j)) +
          2 * (x i * (c.symmGaugeCapacitanceMatrix i j * x j)) -
          (x j ^ 2 / w j * (c.symmGaugeCapacitanceMatrix j i * w i)) := by
      intro i j
      have hsymm : c.symmGaugeCapacitanceMatrix j i = c.symmGaugeCapacitanceMatrix i j := by
        simpa [Matrix.IsSymm] using congrFun (congrFun c.isSymm_symmGaugeCapacitanceMatrix i) j
      rw [hsymm]; field_simp [hw_ne i, hw_ne j]; ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have hterm1 : ∑ i : Fin N, ∑ j : Fin N,
        -(x i ^ 2 / w i * (c.symmGaugeCapacitanceMatrix i j * w j)) = 0 := by
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      have hrow : ∑ j : Fin N, c.symmGaugeCapacitanceMatrix i j * w j = 0 := by
        simpa [Matrix.mulVec, dotProduct, w] using congrFun hker i
      rw [hrow, mul_zero, neg_zero]
    have hterm3 : ∑ i : Fin N, ∑ j : Fin N,
        x j ^ 2 / w j * (c.symmGaugeCapacitanceMatrix j i * w i) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [← Finset.mul_sum]
      have hrow : ∑ i : Fin N, c.symmGaugeCapacitanceMatrix j i * w i = 0 := by
        simpa [Matrix.mulVec, dotProduct, w] using congrFun hker j
      rw [hrow, mul_zero]
    have hterm2 : ∑ i : Fin N, ∑ j : Fin N,
        2 * (x i * (c.symmGaugeCapacitanceMatrix i j * x j)) =
        2 * dotProduct x (c.symmGaugeCapacitanceMatrix.mulVec x) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hterm1, hterm3, zero_add, sub_zero, hterm2]; ring
  rw [hdouble]
  by_cases hN : N ≤ 1
  · have hempty : IsEmpty (Fin (N - 1)) := by rw [Fin.isEmpty_iff]; omega
    simp [c.symmGaugeCapacitanceMatrix_apply, hN]
  · have hinner : ∀ i : Fin N,
        ∑ j : Fin N, (-c.symmGaugeCapacitanceMatrix i j) * w i * w j *
          (x i / w i - x j / w j) ^ 2 =
        (if hi : (i : ℕ) + 1 < N then
          c.symmOffDiag i hi / (c.transformWeight i * c.transformWeight ((i : ℕ) + 1)) *
            (x i * c.transformWeight i - x ⟨(i : ℕ) + 1, hi⟩ * c.transformWeight ((i : ℕ) + 1)) ^ 2
        else 0) +
        (if h0 : 0 < (i : ℕ) then
          c.symmOffDiag ⟨(i : ℕ) - 1, by omega⟩ (by dsimp; omega) /
            (c.transformWeight ((i : ℕ) - 1) * c.transformWeight i) *
            (x ⟨(i : ℕ) - 1, by omega⟩ * c.transformWeight ((i : ℕ) - 1) -
              x i * c.transformWeight i) ^ 2
        else 0) := by
      intro i
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun j : Fin N ↦ (i : ℕ) + 1 = (j : ℕ))]
      have hsup_sum : ∑ j ∈ Finset.filter (fun j : Fin N ↦ (i : ℕ) + 1 = (j : ℕ)) Finset.univ,
          (-c.symmGaugeCapacitanceMatrix i j) * w i * w j * (x i / w i - x j / w j) ^ 2 =
          if hi : (i : ℕ) + 1 < N then
            c.symmOffDiag i hi / (c.transformWeight i * c.transformWeight ((i : ℕ) + 1)) *
              (x i * c.transformWeight i -
                x ⟨(i : ℕ) + 1, hi⟩ * c.transformWeight ((i : ℕ) + 1)) ^ 2
          else 0 := by
        split_ifs with hi
        · have hf : Finset.filter (fun j : Fin N ↦ (i : ℕ) + 1 = (j : ℕ)) Finset.univ =
              {⟨(i : ℕ) + 1, hi⟩} := by ext j; simp [Fin.ext_iff]; omega
          rw [hf, Finset.sum_singleton, c.symmGaugeCapacitanceMatrix_apply]
          simp only [hN, show ¬((i : ℕ) = (i : ℕ) + 1) by omega, ↓reduceDIte, ↓reduceIte, neg_neg]
          dsimp [w]; rw [div_inv_eq_mul, div_inv_eq_mul]; ring
        · have hf : Finset.filter (fun j : Fin N ↦ (i : ℕ) + 1 = (j : ℕ)) Finset.univ = ∅ := by
            ext j; simp; have := j.2; omega
          rw [hf, Finset.sum_empty]
      have hsub_sum : ∑ j ∈ Finset.filter (fun j : Fin N ↦ ¬((i : ℕ) + 1 = (j : ℕ))) Finset.univ,
          (-c.symmGaugeCapacitanceMatrix i j) * w i * w j * (x i / w i - x j / w j) ^ 2 =
          if h0 : 0 < (i : ℕ) then
            c.symmOffDiag ⟨(i : ℕ) - 1, by omega⟩ (by dsimp; omega) /
              (c.transformWeight ((i : ℕ) - 1) * c.transformWeight i) *
              (x ⟨(i : ℕ) - 1, by omega⟩ * c.transformWeight ((i : ℕ) - 1) -
                x i * c.transformWeight i) ^ 2
          else 0 := by
        rw [← Finset.sum_filter_add_sum_filter_not _ (fun j : Fin N ↦ (j : ℕ) + 1 = (i : ℕ))]
        have hrest0 : ∑ j ∈ Finset.filter (fun j : Fin N ↦ ¬((j : ℕ) + 1 = (i : ℕ)))
            (Finset.filter (fun j : Fin N ↦ ¬((i : ℕ) + 1 = (j : ℕ))) Finset.univ),
            (-c.symmGaugeCapacitanceMatrix i j) * w i * w j * (x i / w i - x j / w j) ^ 2 = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          by_cases hij : i = j
          · subst hij; simp
          · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
            rw [c.symmGaugeCapacitanceMatrix_apply]; simp [hN, hval, hj.1, hj.2]
        rw [hrest0, add_zero]
        split_ifs with h0
        · have hf : Finset.filter (fun j : Fin N ↦ (j : ℕ) + 1 = (i : ℕ))
              (Finset.filter (fun j : Fin N ↦ ¬((i : ℕ) + 1 = (j : ℕ))) Finset.univ) =
              {⟨(i : ℕ) - 1, by omega⟩} := by ext j; simp [Fin.ext_iff]; omega
          rw [hf, Finset.sum_singleton, c.symmGaugeCapacitanceMatrix_apply]
          simp only [hN, show ¬((i : ℕ) = (i : ℕ) - 1) by omega,
            show ¬((i : ℕ) + 1 = (i : ℕ) - 1) by omega,
            show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, ↓reduceDIte, ↓reduceIte, neg_neg]
          dsimp [w]; rw [div_inv_eq_mul, div_inv_eq_mul]; ring
        · have hf : Finset.filter (fun j : Fin N ↦ (j : ℕ) + 1 = (i : ℕ))
              (Finset.filter (fun j : Fin N ↦ ¬((i : ℕ) + 1 = (j : ℕ))) Finset.univ) = ∅ := by
            ext j; simp; omega
          rw [hf, Finset.sum_empty]
      rw [hsup_sum, hsub_sum]
    simp_rw [hinner, Finset.sum_add_distrib]
    let term : Fin (N - 1) → ℝ := fun r ↦
      c.symmOffDiag ⟨r, by have := r.2; omega⟩ (by dsimp; have := r.2; omega) /
        (c.transformWeight r * c.transformWeight ((r : ℕ) + 1)) *
        (x ⟨r, by have := r.2; omega⟩ * c.transformWeight r -
          x ⟨(r : ℕ) + 1, by have := r.2; omega⟩ * c.transformWeight ((r : ℕ) + 1)) ^ 2
    have hlast : (⟨N - 1, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have hzero : (⟨0, by omega⟩ : Fin N) ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ _
    have hA : (∑ i : Fin N, if hi : (i : ℕ) + 1 < N then
        c.symmOffDiag i hi / (c.transformWeight i * c.transformWeight ((i : ℕ) + 1)) *
          (x i * c.transformWeight i - x ⟨(i : ℕ) + 1, hi⟩ * c.transformWeight ((i : ℕ) + 1)) ^ 2
        else 0) = ∑ r : Fin (N - 1), term r := by
      rw [← Finset.add_sum_erase _ _ hlast]
      have h0_last : (if hi : (N - 1) + 1 < N then
          c.symmOffDiag ⟨N - 1, by omega⟩ hi /
            (c.transformWeight (N - 1) * c.transformWeight ((N - 1) + 1)) *
            (x ⟨N - 1, by omega⟩ * c.transformWeight (N - 1) -
              x ⟨(N - 1) + 1, hi⟩ * c.transformWeight ((N - 1) + 1)) ^ 2
          else 0) = 0 := by simp [show ¬(N - 1 + 1 < N) by omega]
      rw [h0_last, zero_add]
      symm
      refine Finset.sum_bij (fun (r : Fin (N - 1)) _ ↦ (⟨r, by have := r.2; omega⟩ : Fin N))
        (fun r _ ↦ by have := r.2; simp [Fin.ext_iff]; omega)
        (fun r₁ r₂ _ _ h ↦ by ext; simpa [Fin.ext_iff] using h)
        (fun i hi ↦ ?_) (fun r _ ↦ ?_)
      · have hne : (i : ℕ) ≠ N - 1 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        exact ⟨⟨i, by have := i.2; omega⟩, Finset.mem_univ _, by ext; rfl⟩
      · have hr : (r : ℕ) + 1 < N := by have := r.2; omega
        simp [term, hr]
    have hB : (∑ i : Fin N, if h0 : 0 < (i : ℕ) then
        c.symmOffDiag ⟨(i : ℕ) - 1, by omega⟩ (by dsimp; omega) /
          (c.transformWeight ((i : ℕ) - 1) * c.transformWeight i) *
          (x ⟨(i : ℕ) - 1, by omega⟩ * c.transformWeight ((i : ℕ) - 1) -
            x i * c.transformWeight i) ^ 2
        else 0) = ∑ r : Fin (N - 1), term r := by
      rw [← Finset.add_sum_erase _ _ hzero]
      simp only [lt_self_iff_false, ↓reduceDIte, zero_add]
      symm
      refine Finset.sum_bij
        (fun (r : Fin (N - 1)) _ ↦ (⟨(r : ℕ) + 1, by have := r.2; omega⟩ : Fin N))
        (fun r _ ↦ by simp [Fin.ext_iff])
        (fun r₁ r₂ _ _ h ↦ by ext; simpa [Fin.ext_iff] using h)
        (fun i hi ↦ ?_) (fun r _ ↦ ?_)
      · have hne : (i : ℕ) ≠ 0 := fun heq ↦ (Finset.mem_erase.mp hi).1 (Fin.ext heq)
        exact ⟨⟨(i : ℕ) - 1, by have := i.2; omega⟩, Finset.mem_univ _, by ext; dsimp; omega⟩
      · simp [term]
    rw [hA, hB]; ring

/-- Positive semidefiniteness of the symmetrised gauge capacitance matrix $J^\gamma$. -/
theorem posSemidef_symmGaugeCapacitanceMatrix : c.symmGaugeCapacitanceMatrix.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c.isHermitian_symmGaugeCapacitanceMatrix
    fun x ↦ ?_
  have hstar : star x = x := rfl
  rw [hstar, c.dotProduct_symmGaugeCapacitanceMatrix_mulVec]
  refine Finset.sum_nonneg fun r _ ↦ ?_
  exact mul_nonneg (div_nonneg (c.symmOffDiag_pos _ _).le
    (mul_pos (c.transformWeight_pos _) (c.transformWeight_pos _)).le) (sq_nonneg _)

/-- Positive semidefiniteness of the symmetric weighted capacitance matrix
$V^{1/2} J^\gamma V^{1/2}$. -/
theorem posSemidef_symmWeightedCapacitance : c.symmWeightedCapacitance.PosSemidef := by
  have h := c.posSemidef_symmGaugeCapacitanceMatrix.conjTranspose_mul_mul_same c.sqrtMaterialMatrix
  have hconj : c.sqrtMaterialMatrixᴴ = c.sqrtMaterialMatrix := by
    rw [Matrix.conjTranspose, c.sqrtMaterialMatrix_def, Matrix.diagonal_transpose]
    ext i j; simp [Matrix.diagonal_apply]
  rwa [hconj, ← c.symmWeightedCapacitance_def] at h

end ResonatorChain

lemma eq_zero_of_symmGen_eigenvector_apply_zero {N : ℕ} (hN : 0 < N)
    (c : ResonatorChain N) (lambda : ℝ) (v : Fin N → ℝ)
    (heig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = lambda • v)
    (hv0 : v ⟨0, hN⟩ = 0) : v = 0 := by
  suffices hall : ∀ m : ℕ, (hm : m < N) → v ⟨m, hm⟩ = 0 by ext k; exact hall k k.2
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases hm0 : m = 0
    · subst hm0; exact hv0
    · have hN2 : ¬(N ≤ 1) := by omega
      by_cases hm1 : m = 1
      · subst hm1
        have hrow := congrFun heig ⟨0, hN⟩
        rw [c.materialMatrix_def] at hrow
        simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc, Pi.smul_apply,
          smul_eq_mul] at hrow
        rw [← Finset.mul_sum, hv0, mul_zero] at hrow
        have hsum0 : ∑ j : Fin N, c.symmGaugeCapacitanceMatrix ⟨0, hN⟩ j * v j = 0 :=
          (mul_eq_zero.mp hrow).resolve_left
            (div_ne_zero (pow_ne_zero 2 (c.speed_pos _).ne') (c.ell_pos _).ne')
        let i0 : Fin N := ⟨0, hN⟩
        let i1 : Fin N := ⟨1, hm⟩
        have huniv : (Finset.univ : Finset (Fin N)) =
            insert i0 (insert i1 (Finset.univ \ {i0, i1})) := by ext j; simp; tauto
        rw [huniv, Finset.sum_insert, Finset.sum_insert] at hsum0
        · have hrest : ∑ j ∈ Finset.univ \ {i0, i1},
              c.symmGaugeCapacitanceMatrix i0 j * v j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or, Fin.ext_iff, i0, i1] at hj
            rw [c.symmGaugeCapacitanceMatrix_apply]
            simp [hN2, i0, show (0 : ℕ) ≠ (j : ℕ) by omega, show (1 : ℕ) ≠ (j : ℕ) by omega]
          have he01 : c.symmGaugeCapacitanceMatrix i0 i1 = -(c.symmOffDiag i0 hm) := by
            rw [c.symmGaugeCapacitanceMatrix_apply]; simp [hN2, i0, i1]
          rw [hv0, mul_zero, zero_add, hrest, add_zero, he01] at hsum0
          exact (mul_eq_zero.mp hsum0).resolve_left (neg_ne_zero.mpr (c.symmOffDiag_pos i0 hm).ne')
        · simp [Fin.ext_iff, i0, i1]
        · simp [Fin.ext_iff, i0, i1]
      · set r := m - 1
        let ir : Fin N := ⟨r, by omega⟩
        let iprev : Fin N := ⟨r - 1, by omega⟩
        let inext : Fin N := ⟨m, hm⟩
        have hv_r : v ir = 0 := ih r (by omega) (by omega)
        have hv_prev : v iprev = 0 := ih (r - 1) (by omega) (by omega)
        have hrow := congrFun heig ir
        rw [c.materialMatrix_def] at hrow
        simp only [Matrix.mulVec, dotProduct, Matrix.diagonal_mul, mul_assoc, Pi.smul_apply,
          smul_eq_mul] at hrow
        rw [← Finset.mul_sum, hv_r, mul_zero] at hrow
        have hsum0 : ∑ j : Fin N, c.symmGaugeCapacitanceMatrix ir j * v j = 0 :=
          (mul_eq_zero.mp hrow).resolve_left
            (div_ne_zero (pow_ne_zero 2 (c.speed_pos _).ne') (c.ell_pos _).ne')
        have huniv : (Finset.univ : Finset (Fin N)) =
            insert iprev (insert ir (insert inext (Finset.univ \ {iprev, ir, inext}))) := by
          ext j; simp; tauto
        rw [huniv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert] at hsum0
        · have hrest : ∑ j ∈ Finset.univ \ {iprev, ir, inext},
              c.symmGaugeCapacitanceMatrix ir j * v j = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_singleton, not_or, Fin.ext_iff, iprev, ir, inext] at hj
            rw [c.symmGaugeCapacitanceMatrix_apply]
            simp [hN2, ir, show r ≠ (j : ℕ) by omega, show r + 1 ≠ (j : ℕ) by omega,
              show (j : ℕ) + 1 ≠ r by omega]
          have he_next : c.symmGaugeCapacitanceMatrix ir inext =
              -(c.symmOffDiag ir (by dsimp [ir]; omega)) := by
            rw [c.symmGaugeCapacitanceMatrix_apply]
            simp [hN2, ir, inext, show r + 1 = m by omega, show r ≠ m by omega]
          rw [hv_prev, hv_r, mul_zero, mul_zero, zero_add, zero_add, hrest, add_zero,
            he_next] at hsum0
          exact (mul_eq_zero.mp hsum0).resolve_left (neg_ne_zero.mpr (c.symmOffDiag_pos ir _).ne')
        · simp [Fin.ext_iff, ir, inext]
        · simp [Fin.ext_iff, iprev, ir, inext]; omega
        · simp [Fin.ext_iff, iprev, ir, inext]; omega

/-- The $k$-th ascending eigenvalue $\lambda_k$ of the generalised gauge capacitance matrix
$\mathcal{C}^\gamma = V C^\gamma$, obtained from its symmetric conjugate
$V^{1/2} J^\gamma V^{1/2}$. -/
def capacitanceEigenvalue {N : ℕ} (c : ResonatorChain N) (k : Fin N) : ℝ :=
  c.isHermitian_symmWeightedCapacitance.eigenvaluesInc (finCongr (Fintype.card_fin N).symm k)

/-- Definitional formula for `capacitanceEigenvalue`. -/
lemma capacitanceEigenvalue_def {N : ℕ} (c : ResonatorChain N) (k : Fin N) :
    capacitanceEigenvalue c k =
      c.isHermitian_symmWeightedCapacitance.eigenvaluesInc
        (finCongr (Fintype.card_fin N).symm k) := by rfl

/-- The $k$-th eigenvector $\bm{u}_k = R V^{1/2} \bm{\varphi}_k$ of
$\mathcal{C}^\gamma = V C^\gamma$ associated with `capacitanceEigenvalue c k`. -/
def capacitanceEigenvector {N : ℕ} (c : ResonatorChain N) (k : Fin N) : Fin N → ℝ :=
  (c.transformMatrix * c.sqrtMaterialMatrix).mulVec
    ⇑(c.isHermitian_symmWeightedCapacitance.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
        ((finCongr (Fintype.card_fin N).symm k).rev)))

/-- Definitional formula for `capacitanceEigenvector`. -/
lemma capacitanceEigenvector_def {N : ℕ} (c : ResonatorChain N) (k : Fin N) :
    capacitanceEigenvector c k =
      (c.transformMatrix * c.sqrtMaterialMatrix).mulVec
        ⇑(c.isHermitian_symmWeightedCapacitance.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
            ((finCongr (Fintype.card_fin N).symm k).rev))) := by rfl

private def eigBasisIndex {N : ℕ} (k : Fin N) : Fin N :=
  Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))
    ((finCongr (Fintype.card_fin N).symm k).rev)

private lemma eigenvalues_eigBasisIndex {N : ℕ} (c : ResonatorChain N) (k : Fin N) :
    c.isHermitian_symmWeightedCapacitance.eigenvalues (eigBasisIndex k) =
      capacitanceEigenvalue c k := by
  rw [capacitanceEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def,
    Matrix.IsHermitian.eigenvalues, eigBasisIndex, Equiv.symm_apply_apply]

/-- Nonnegativity $\lambda_k \ge 0$ of all eigenvalues of $\mathcal{C}^\gamma$. -/
theorem capacitanceEigenvalue_nonneg {N : ℕ} (c : ResonatorChain N) (k : Fin N) :
    0 ≤ capacitanceEigenvalue c k := by
  rw [capacitanceEigenvalue_def]
  have hcongr := Matrix.IsHermitian.eigenvaluesInc_congr rfl
    c.isHermitian_symmWeightedCapacitance c.posSemidef_symmWeightedCapacitance.isHermitian
  rw [hcongr]
  exact c.posSemidef_symmWeightedCapacitance.eigenvaluesInc_nonneg _

/-- Eigenvalue equation $\mathcal{C}^\gamma \bm{u}_k = \lambda_k \bm{u}_k$. -/
theorem genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector {N : ℕ} (c : ResonatorChain N)
    (k : Fin N) :
    c.genGaugeCapacitanceMatrix.mulVec (capacitanceEigenvector c k) =
      capacitanceEigenvalue c k • capacitanceEigenvector c k := by
  let hW := c.isHermitian_symmWeightedCapacitance
  let y : Fin N → ℝ := ⇑(hW.eigenvectorBasis (eigBasisIndex k))
  have hy_eig : c.symmWeightedCapacitance.mulVec y = capacitanceEigenvalue c k • y := by
    rw [← eigenvalues_eigBasisIndex c k]; exact hW.mulVec_eigenvectorBasis (eigBasisIndex k)
  let v : Fin N → ℝ := c.sqrtMaterialMatrix.mulVec y
  have hv_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v =
      capacitanceEigenvalue c k • v := by
    have hlhs : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v =
        c.sqrtMaterialMatrix.mulVec (c.symmWeightedCapacitance.mulVec y) := by
      dsimp [v]
      rw [← c.sqrtMaterialMatrix_mul_self, Matrix.mulVec_mulVec, c.symmWeightedCapacitance_def]
      simp only [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    rw [hlhs, hy_eig, Matrix.mulVec_smul]
  rw [capacitanceEigenvector_def]; change c.genGaugeCapacitanceMatrix.mulVec
    ((c.transformMatrix * c.sqrtMaterialMatrix).mulVec y) =
    capacitanceEigenvalue c k • (c.transformMatrix * c.sqrtMaterialMatrix).mulVec y
  rw [← Matrix.mulVec_mulVec]
  exact (c.eigenvector_symm_iff (capacitanceEigenvalue c k) v).mp hv_eig

/-- Nonvanishing $\bm{u}_k \ne 0$ of every `capacitanceEigenvector`. -/
theorem capacitanceEigenvector_ne_zero {N : ℕ} (c : ResonatorChain N) (k : Fin N) :
    capacitanceEigenvector c k ≠ 0 := by
  intro h0
  have hunit : IsUnit (c.transformMatrix * c.sqrtMaterialMatrix) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul]
      exact c.isUnit_det_transformMatrix.mul c.isUnit_det_sqrtMaterialMatrix)
  have hy0 : (⇑(c.isHermitian_symmWeightedCapacitance.eigenvectorBasis (eigBasisIndex k)) :
      Fin N → ℝ) = 0 :=
    Matrix.mulVec_injective_of_isUnit hunit (by
      rw [Matrix.mulVec_zero]; simpa [capacitanceEigenvector_def, eigBasisIndex] using h0)
  have hvec0 : c.isHermitian_symmWeightedCapacitance.eigenvectorBasis (eigBasisIndex k) = 0 := by
    ext i; exact congrFun hy0 i
  have hnorm :=
    c.isHermitian_symmWeightedCapacitance.eigenvectorBasis.orthonormal.1 (eigBasisIndex k)
  rw [hvec0, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- Every `capacitanceEigenvector` has strictly nonzero initial component $\bm{u}_k^{(0)} \ne 0$. -/
theorem capacitanceEigenvector_apply_zero_ne_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (k : Fin N) : capacitanceEigenvector c k ⟨0, hN⟩ ≠ 0 := by
  intro hu0
  let v := c.transformMatrix⁻¹.mulVec (capacitanceEigenvector c k)
  have hRv : c.transformMatrix.mulVec v = capacitanceEigenvector c k := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ c.isUnit_det_transformMatrix,
      Matrix.one_mulVec]
  have hv_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v =
      capacitanceEigenvalue c k • v :=
    (c.eigenvector_symm_iff _ v).mpr
      (by rw [hRv]; exact genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c k)
  have hv0 : v ⟨0, hN⟩ = 0 := by
    have h1 := congrFun hRv ⟨0, hN⟩
    simp only [c.transformMatrix_def, Matrix.mulVec_diagonal] at h1
    rw [hu0] at h1
    exact (mul_eq_zero.mp h1).resolve_left (c.transformWeight_pos 0).ne'
  have hv_zero := eq_zero_of_symmGen_eigenvector_apply_zero hN c _ v hv_eig hv0
  rw [hv_zero, Matrix.mulVec_zero] at hRv
  exact capacitanceEigenvector_ne_zero c k hRv.symm

/-- Strict simplicity $\lambda_0 < \lambda_1 < \dots < \lambda_{N-1}$ of the eigenvalues of
$\mathcal{C}^\gamma = V C^\gamma$. -/
theorem capacitanceEigenvalue_strictMono {N : ℕ} (c : ResonatorChain N) :
    StrictMono (capacitanceEigenvalue c) := by
  have hmono : Monotone (capacitanceEigenvalue c) := fun a b hab ↦
    c.isHermitian_symmWeightedCapacitance.eigenvaluesInc_mono (Fin.mk_le_mk.mpr hab)
  refine hmono.strictMono_of_injective ?_
  intro k₁ k₂ heq
  have hN : 0 < N := k₁.pos
  by_contra hne
  let u₁ := capacitanceEigenvector c k₁
  let u₂ := capacitanceEigenvector c k₂
  let v₁ := c.transformMatrix⁻¹.mulVec u₁
  let v₂ := c.transformMatrix⁻¹.mulVec u₂
  have hRv₁ : c.transformMatrix.mulVec v₁ = u₁ := by
    dsimp [v₁]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ c.isUnit_det_transformMatrix,
      Matrix.one_mulVec]
  have hRv₂ : c.transformMatrix.mulVec v₂ = u₂ := by
    dsimp [v₂]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ c.isUnit_det_transformMatrix,
      Matrix.one_mulVec]
  have hv₁_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v₁ =
      capacitanceEigenvalue c k₁ • v₁ :=
    (c.eigenvector_symm_iff _ v₁).mpr
      (by rw [hRv₁]; exact genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c k₁)
  have hv₂_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v₂ =
      capacitanceEigenvalue c k₁ • v₂ := by
    rw [heq]; exact (c.eigenvector_symm_iff _ v₂).mpr
      (by rw [hRv₂]; exact genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c k₂)
  let w := v₂ ⟨0, hN⟩ • v₁ - v₁ ⟨0, hN⟩ • v₂
  have hw_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec w =
      capacitanceEigenvalue c k₁ • w := by
    dsimp [w]
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hv₁_eig, hv₂_eig,
      smul_comm (v₂ ⟨0, hN⟩), smul_comm (v₁ ⟨0, hN⟩), smul_sub]
  have hw0 : w ⟨0, hN⟩ = 0 := by simp [w]; ring
  have hw_zero := eq_zero_of_symmGen_eigenvector_apply_zero hN c _ w hw_eig hw0
  have hv₂0_ne : v₂ ⟨0, hN⟩ ≠ 0 := by
    intro h0
    have hv₂_z := eq_zero_of_symmGen_eigenvector_apply_zero hN c _ v₂ hv₂_eig h0
    rw [hv₂_z, Matrix.mulVec_zero] at hRv₂
    exact capacitanceEigenvector_ne_zero c k₂ hRv₂.symm
  have hcomb : v₂ ⟨0, hN⟩ • u₁ - v₁ ⟨0, hN⟩ • u₂ = 0 := by
    have hRw : c.transformMatrix.mulVec w = v₂ ⟨0, hN⟩ • u₁ - v₁ ⟨0, hN⟩ • u₂ := by
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hRv₁, hRv₂]
    rw [← hRw, hw_zero, Matrix.mulVec_zero]
  have hunit_VR : IsUnit (c.transformMatrix * c.sqrtMaterialMatrix) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by
      rw [Matrix.det_mul]
      exact c.isUnit_det_transformMatrix.mul c.isUnit_det_sqrtMaterialMatrix)
  let b := c.isHermitian_symmWeightedCapacitance.eigenvectorBasis
  have hy_comb : v₂ ⟨0, hN⟩ • (⇑(b (eigBasisIndex k₁)) : Fin N → ℝ) -
      v₁ ⟨0, hN⟩ • (⇑(b (eigBasisIndex k₂)) : Fin N → ℝ) = 0 := by
    refine Matrix.mulVec_injective_of_isUnit hunit_VR ?_
    rw [Matrix.mulVec_zero, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simpa [u₁, u₂, capacitanceEigenvector_def, eigBasisIndex] using hcomb
  have heb_comb : v₂ ⟨0, hN⟩ • b (eigBasisIndex k₁) + (-v₁ ⟨0, hN⟩) • b (eigBasisIndex k₂) = 0 := by
    ext i; simpa [sub_eq_add_neg] using congrFun hy_comb i
  have hidx_ne : eigBasisIndex k₁ ≠ eigBasisIndex k₂ := by
    intro hidx; apply hne
    have h1 := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).injective hidx
    exact (finCongr (Fintype.card_fin N).symm).injective (Fin.rev_injective h1)
  have hpair := linearIndependent_iff'.mp b.orthonormal.linearIndependent
    ({eigBasisIndex k₁, eigBasisIndex k₂} : Finset (Fin N))
    (fun idx ↦ if idx = eigBasisIndex k₁ then v₂ ⟨0, hN⟩ else -v₁ ⟨0, hN⟩)
  have hsum_zero : ∑ idx ∈ ({eigBasisIndex k₁, eigBasisIndex k₂} : Finset (Fin N)),
      (if idx = eigBasisIndex k₁ then v₂ ⟨0, hN⟩ else -v₁ ⟨0, hN⟩) • b idx = 0 := by
    rw [Finset.sum_pair hidx_ne]; simpa [hidx_ne.symm] using heb_comb
  have hc1 := hpair hsum_zero (eigBasisIndex k₁) (by simp)
  simp only [↓reduceIte] at hc1
  exact hv₂0_ne hc1

/-- The lowest eigenvalue of $\mathcal{C}^\gamma = V C^\gamma$ vanishes: $\lambda_0 = 0$. -/
theorem capacitanceEigenvalue_zero {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) :
    capacitanceEigenvalue c ⟨0, hN⟩ = 0 := by
  refine le_antisymm ?_ (capacitanceEigenvalue_nonneg c ⟨0, hN⟩)
  let hW := c.isHermitian_symmWeightedCapacitance
  have h0_mem : (0 : ℝ) ∈ spectrum ℝ c.symmWeightedCapacitance := by
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    let y : Fin N → ℝ := (c.sqrtMaterialMatrix * c.transformMatrix)⁻¹.mulVec (fun _ ↦ 1)
    have hVR_det : IsUnit (c.sqrtMaterialMatrix * c.transformMatrix).det := by
      rw [Matrix.det_mul]
      exact c.isUnit_det_sqrtMaterialMatrix.mul c.isUnit_det_transformMatrix
    have hVRy : (c.sqrtMaterialMatrix * c.transformMatrix).mulVec y = fun _ ↦ 1 := by
      dsimp [y]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hVR_det, Matrix.one_mulVec]
    have hy_ne : y ≠ 0 := by
      intro hy0; rw [hy0, Matrix.mulVec_zero] at hVRy
      have := congrFun hVRy ⟨0, hN⟩; norm_num at this
    refine ⟨y, hy_ne, ?_⟩
    rw [zero_smul, ← c.symmWeightedCapacitance_similar_genGaugeCapacitance,
      ← Matrix.mulVec_mulVec, hVRy, ← Matrix.mulVec_mulVec,
      c.genGaugeCapacitanceMatrix_mulVec_one, Matrix.mulVec_zero]
  rw [hW.spectrum_real_eq_range_eigenvalues] at h0_mem
  rcases h0_mem with ⟨idx, hidx⟩
  let r0 : Fin (Fintype.card (Fin N)) :=
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm idx
  let k : Fin N := finCongr (Fintype.card_fin N) r0.rev
  have hk_eq : capacitanceEigenvalue c k = hW.eigenvalues idx := by
    simp [k, r0, capacitanceEigenvalue, Matrix.IsHermitian.eigenvalues,
      Matrix.IsHermitian.eigenvaluesInc_def, Fin.rev_rev]
  have hle : capacitanceEigenvalue c ⟨0, hN⟩ ≤ capacitanceEigenvalue c k :=
    (capacitanceEigenvalue_strictMono c).monotone (by simp [Fin.le_def])
  linarith

/-- Strict positivity $\lambda_k > 0$ for all nonzero modes $k \ge 1$. -/
theorem capacitanceEigenvalue_pos {N : ℕ} (hN : 0 < N) (c : ResonatorChain N) {k : Fin N}
    (hk : 1 ≤ (k : ℕ)) : 0 < capacitanceEigenvalue c k := by
  rw [← capacitanceEigenvalue_zero hN c]
  exact capacitanceEigenvalue_strictMono c (by simp [Fin.lt_def]; omega)

/-- The fundamental eigenvector $\bm{u}_0$ is spatially constant across all $N$ resonators. -/
theorem capacitanceEigenvector_zero_apply {N : ℕ} (hN : 0 < N) (c : ResonatorChain N)
    (j : Fin N) :
    capacitanceEigenvector c ⟨0, hN⟩ j = capacitanceEigenvector c ⟨0, hN⟩ ⟨0, hN⟩ := by
  let u0 := capacitanceEigenvector c ⟨0, hN⟩
  let c0 := u0 ⟨0, hN⟩
  let v := c.transformMatrix⁻¹.mulVec u0
  let w : Fin N → ℝ := fun i ↦ c0 * (c.transformWeight i)⁻¹
  have hRv : c.transformMatrix.mulVec v = u0 := by
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ c.isUnit_det_transformMatrix,
      Matrix.one_mulVec]
  have hRw : c.transformMatrix.mulVec w = fun _ ↦ c0 := by
    ext i
    simp only [w, c.transformMatrix_def, Matrix.mulVec_diagonal]
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ (c.transformWeight_pos i).ne', mul_one]
  have hv_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec v = (0 : ℝ) • v := by
    rw [← capacitanceEigenvalue_zero hN c]
    exact (c.eigenvector_symm_iff _ v).mpr
      (by rw [hRv]; exact genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c ⟨0, hN⟩)
  have hw_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec w = (0 : ℝ) • w := by
    refine (c.eigenvector_symm_iff _ w).mpr ?_
    rw [hRw, zero_smul]
    have hconst : (fun _ : Fin N ↦ c0) = c0 • (fun _ ↦ (1 : ℝ)) := by ext; simp
    rw [hconst, Matrix.mulVec_smul, c.genGaugeCapacitanceMatrix_mulVec_one, smul_zero]
  have hdiff_eig : (c.materialMatrix * c.symmGaugeCapacitanceMatrix).mulVec (v - w) =
      (0 : ℝ) • (v - w) := by rw [Matrix.mulVec_sub, hv_eig, hw_eig, smul_sub]
  have hdiff0 : (v - w) ⟨0, hN⟩ = 0 := by
    have h1 := congrFun hRv ⟨0, hN⟩
    have h2 := congrFun hRw ⟨0, hN⟩
    simp only [c.transformMatrix_def, Matrix.mulVec_diagonal] at h1 h2
    have hvw : c.transformWeight 0 * (v ⟨0, hN⟩ - w ⟨0, hN⟩) = 0 := by
      dsimp [c0] at h2; linarith
    exact (mul_eq_zero.mp hvw).resolve_left (c.transformWeight_pos 0).ne'
  have hvw_eq : v = w := sub_eq_zero.mp
    (eq_zero_of_symmGen_eigenvector_apply_zero hN c 0 (v - w) hdiff_eig hdiff0)
  have hu_eq : u0 = fun _ ↦ c0 := by rw [← hRv, hvw_eq, hRw]
  exact congrFun hu_eq j

private lemma ResonatorChain.gaugeCapacitanceMatrix_nonpos_of_ne {N : ℕ}
    (c : ResonatorChain N) {i j : Fin N} (hij : i ≠ j) :
    c.gaugeCapacitanceMatrix i j ≤ 0 := by
  have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
  rw [c.gaugeCapacitanceMatrix_apply]
  by_cases hN : N ≤ 1
  · simp [hN]
  · simp only [hN, hval, ↓reduceDIte]
    by_cases hsup : (i : ℕ) + 1 = (j : ℕ)
    · simp only [hsup, ↓reduceDIte]
      exact neg_nonpos.mpr (div_pos (zeta_pos _) (c.spacing_pos i)).le
    · simp only [hsup, ↓reduceDIte]
      by_cases hsub : (j : ℕ) + 1 = (i : ℕ)
      · simp only [hsub, ↓reduceDIte]
        exact neg_nonpos.mpr (div_pos (zeta_pos _) (c.spacing_pos j)).le
      · simp [hsub]

/-- Row-sum identity $(\mathcal{C}^\gamma)_{ii} = \sum_{j \ne i} |(\mathcal{C}^\gamma)_{ij}|$
(`main.tex:244`). -/
theorem ResonatorChain.genGaugeCapacitanceMatrix_diag_eq_sum_abs_offDiag {N : ℕ}
    (c : ResonatorChain N) (i : Fin N) :
    c.genGaugeCapacitanceMatrix i i =
      ∑ j ∈ Finset.univ.erase i, |c.genGaugeCapacitanceMatrix i j| := by
  have hnonpos : ∀ j ∈ Finset.univ.erase i, c.genGaugeCapacitanceMatrix i j ≤ 0 := by
    intro j hj
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [c.genGaugeCapacitanceMatrix_def, c.materialMatrix_def, Matrix.diagonal_mul]
    exact mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sq_nonneg _) (c.ell_pos i).le)
      (c.gaugeCapacitanceMatrix_nonpos_of_ne hij)
  have hsum_abs : ∑ j ∈ Finset.univ.erase i, |c.genGaugeCapacitanceMatrix i j| =
      -∑ j ∈ Finset.univ.erase i, c.genGaugeCapacitanceMatrix i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ abs_of_nonpos (hnonpos j hj)
  have hrow : c.genGaugeCapacitanceMatrix i i +
      ∑ j ∈ Finset.univ.erase i, c.genGaugeCapacitanceMatrix i j = 0 := by
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun j ↦ c.genGaugeCapacitanceMatrix i j) (Finset.mem_univ i)
    have hmul : ∑ j : Fin N, c.genGaugeCapacitanceMatrix i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun c.genGaugeCapacitanceMatrix_mulVec_one i
    linarith
  linarith

private lemma mem_spectrum_real_of_mem_spectrum_complex_isHermitian {N : ℕ}
    {W : Matrix (Fin N) (Fin N) ℝ} (hW : W.IsHermitian) {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (W.map (algebraMap ℝ ℂ))) :
    μ.im = 0 ∧ μ.re ∈ spectrum ℝ W := by
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ
  obtain ⟨y, hy_ne, hy_eig⟩ := hμ
  have hnorm_pos : 0 < ∑ i : Fin N, ((y i).re ^ 2 + (y i).im ^ 2) := by
    refine Finset.sum_pos' (fun i _ ↦ by positivity) ?_
    have hne_coord : ∃ i : Fin N, y i ≠ 0 := by
      by_contra h
      push Not at h
      exact hy_ne (funext h)
    obtain ⟨i, hi⟩ := hne_coord
    refine ⟨i, Finset.mem_univ i, ?_⟩
    by_contra hle
    push Not at hle
    have hre : (y i).re = 0 := by nlinarith [sq_nonneg (y i).re, sq_nonneg (y i).im]
    have him : (y i).im = 0 := by nlinarith [sq_nonneg (y i).re, sq_nonneg (y i).im]
    exact hi (Complex.ext hre him)
  let S : ℝ := ∑ i : Fin N, ((y i).re ^ 2 + (y i).im ^ 2)
  have hquad_eq :
      ∑ i : Fin N, starRingEnd ℂ (y i) * (W.map (algebraMap ℝ ℂ)).mulVec y i = μ * (S : ℂ) := by
    have hterm : ∀ i : Fin N,
        starRingEnd ℂ (y i) * (W.map (algebraMap ℝ ℂ)).mulVec y i =
          μ * (((y i).re ^ 2 + (y i).im ^ 2 : ℝ) : ℂ) := by
      intro i
      have hi := congrFun hy_eig i
      rw [hi, Pi.smul_apply, smul_eq_mul]
      have hconj : starRingEnd ℂ (y i) * y i = (((y i).re ^ 2 + (y i).im ^ 2 : ℝ) : ℂ) := by
        apply Complex.ext
        · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
          ring
        · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
          ring
      rw [mul_left_comm, hconj]
    simp_rw [hterm, ← Finset.mul_sum]
    dsimp [S]
    rw [Complex.ofReal_sum]
  have hquad_real :
      (∑ i : Fin N, starRingEnd ℂ (y i) * (W.map (algebraMap ℝ ℂ)).mulVec y i).im = 0 := by
    have hconj_self :
        starRingEnd ℂ (∑ i : Fin N, starRingEnd ℂ (y i) * (W.map (algebraMap ℝ ℂ)).mulVec y i) =
          ∑ i : Fin N, starRingEnd ℂ (y i) * (W.map (algebraMap ℝ ℂ)).mulVec y i := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have hsymm : W j i = W i j := by
        simpa using (congrFun (congrFun hW.eq j) i).symm
      simp only [Matrix.map_apply, Complex.coe_algebraMap, Complex.conj_ofReal, hsymm,
        Complex.conj_conj]
      ring
    have him := congrArg Complex.im hconj_self
    simp only [Complex.conj_im] at him
    linarith
  have him_zero : μ.im = 0 := by
    have him := congrArg Complex.im hquad_eq
    rw [hquad_real, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero,
      zero_add] at him
    exact (mul_eq_zero.mp him.symm).resolve_right hnorm_pos.ne'
  refine ⟨him_zero, ?_⟩
  have hμ_eq : μ = (μ.re : ℂ) := Complex.ext rfl him_zero
  rw [hμ_eq] at hy_eig
  have hre_eig : W.mulVec (fun i ↦ (y i).re) = μ.re • (fun i ↦ (y i).re) := by
    ext i
    have hi := congrArg Complex.re (congrFun hy_eig i)
    simpa [Matrix.mulVec, dotProduct, Complex.re_sum] using hi
  have him_eig : W.mulVec (fun i ↦ (y i).im) = μ.re • (fun i ↦ (y i).im) := by
    ext i
    have hi := congrArg Complex.im (congrFun hy_eig i)
    simpa [Matrix.mulVec, dotProduct, Complex.im_sum] using hi
  rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
  by_cases hre0 : (fun i : Fin N ↦ (y i).re) = 0
  · refine ⟨fun i ↦ (y i).im, fun him0 ↦ hy_ne ?_, him_eig⟩
    ext i
    exact Complex.ext (congrFun hre0 i) (congrFun him0 i)
  · exact ⟨fun i ↦ (y i).re, hre0, hre_eig⟩

/-- Full complex spectrum characterization of $\mathcal{C}^\gamma = V C^\gamma$: every complex
eigenvalue is real and equals `capacitanceEigenvalue c k` for a unique `k : Fin N`. -/
theorem mem_spectrum_complex_genGaugeCapacitanceMatrix_iff {N : ℕ} (c : ResonatorChain N)
    (μ : ℂ) :
    μ ∈ spectrum ℂ (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)) ↔
      ∃ k : Fin N, μ = (capacitanceEigenvalue c k : ℂ) := by
  let P : Matrix (Fin N) (Fin N) ℝ := c.sqrtMaterialMatrix * c.transformMatrix
  have hP_unit : IsUnit P.det := by
    dsimp [P]; rw [Matrix.det_mul]
    exact c.isUnit_det_sqrtMaterialMatrix.mul c.isUnit_det_transformMatrix
  let PC : Matrix (Fin N) (Fin N) ℂ := P.map (algebraMap ℝ ℂ)
  have hPC_unit : IsUnit PC.det := by
    have hdet : PC.det = algebraMap ℝ ℂ P.det := by
      simpa [PC] using (RingHom.map_det (algebraMap ℝ ℂ) P).symm
    rw [hdet]
    exact hP_unit.map (algebraMap ℝ ℂ)
  have hsim : PC⁻¹ * (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)) * PC =
      c.symmWeightedCapacitance.map (algebraMap ℝ ℂ) := by
    have hmul : (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)) * PC =
        PC * (c.symmWeightedCapacitance.map (algebraMap ℝ ℂ)) := by
      have hR : c.genGaugeCapacitanceMatrix * P = P * c.symmWeightedCapacitance := by
        calc c.genGaugeCapacitanceMatrix * P
            = P * (P⁻¹ * c.genGaugeCapacitanceMatrix * P) := by
              simp only [← Matrix.mul_assoc, Matrix.mul_nonsing_inv P hP_unit, Matrix.one_mul]
          _ = P * c.symmWeightedCapacitance := by
              rw [c.symmWeightedCapacitance_similar_genGaugeCapacitance]
      change ((algebraMap ℝ ℂ).mapMatrix c.genGaugeCapacitanceMatrix) *
          ((algebraMap ℝ ℂ).mapMatrix P) =
        ((algebraMap ℝ ℂ).mapMatrix P) * ((algebraMap ℝ ℂ).mapMatrix c.symmWeightedCapacitance)
      rw [← map_mul, ← map_mul, hR]
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul PC hPC_unit,
      Matrix.one_mul]
  constructor
  · intro hμ
    have hμW : μ ∈ spectrum ℂ (c.symmWeightedCapacitance.map (algebraMap ℝ ℂ)) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul] at hμ ⊢
      obtain ⟨u, hu_ne, heig⟩ := hμ
      refine ⟨PC⁻¹.mulVec u, fun h0 ↦ hu_ne ?_, ?_⟩
      · have := congrArg (PC.mulVec ·) h0
        simpa [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv PC hPC_unit] using this
      · have h1 : PC.mulVec (PC⁻¹.mulVec u) = u := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv PC hPC_unit, Matrix.one_mulVec]
        have h2 : (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ) * PC).mulVec
            (PC⁻¹.mulVec u) = μ • u := by
          rw [← Matrix.mulVec_mulVec, h1, heig]
        rw [← hsim, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_smul]
    obtain ⟨him, hre⟩ := mem_spectrum_real_of_mem_spectrum_complex_isHermitian
      c.isHermitian_symmWeightedCapacitance hμW
    rw [c.isHermitian_symmWeightedCapacitance.spectrum_real_eq_range_eigenvalues] at hre
    obtain ⟨idx, hidx⟩ := hre
    let r0 : Fin (Fintype.card (Fin N)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin N)))).symm idx
    let k : Fin N := finCongr (Fintype.card_fin N) r0.rev
    have hidx_eq : eigBasisIndex k = idx := by
      simp [eigBasisIndex, k, r0, Fin.rev_rev]
    have hk_eq :
        capacitanceEigenvalue c k = c.isHermitian_symmWeightedCapacitance.eigenvalues idx := by
      rw [← eigenvalues_eigBasisIndex c k, hidx_eq]
    refine ⟨k, Complex.ext ?_ him⟩
    rw [Complex.ofReal_re, hk_eq, hidx]
  · rintro ⟨k, rfl⟩
    rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
    refine ⟨fun i ↦ (capacitanceEigenvector c k i : ℂ), fun h0 ↦ ?_, ?_⟩
    · apply capacitanceEigenvector_ne_zero c k
      ext i
      exact congrArg Complex.re (congrFun h0 i)
    · have hreal := genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c k
      ext i
      have hi := congrArg (algebraMap ℝ ℂ) (congrFun hreal i)
      simpa [Matrix.mulVec, dotProduct] using hi

/-- Section 2.2 Corollary (`main.tex:236-247`): the generalised gauge capacitance matrix
$\mathcal{C}^\gamma = V C^\gamma$ has $N$ real, distinct, and non-negative eigenvalues. -/
theorem genGaugeCapacitanceMatrix_eigenvalues_real_distinct_nonneg {N : ℕ}
    (c : ResonatorChain N) :
    StrictMono (capacitanceEigenvalue c) ∧
      (∀ k : Fin N, 0 ≤ capacitanceEigenvalue c k) ∧
      (∀ k : Fin N, ∃ u : Fin N → ℝ, u ≠ 0 ∧
        c.genGaugeCapacitanceMatrix.mulVec u = capacitanceEigenvalue c k • u) ∧
      (∀ μ : ℂ, μ ∈ spectrum ℂ (c.genGaugeCapacitanceMatrix.map (algebraMap ℝ ℂ)) ↔
        ∃ k : Fin N, μ = (capacitanceEigenvalue c k : ℂ)) :=
  ⟨capacitanceEigenvalue_strictMono c,
   capacitanceEigenvalue_nonneg c,
   fun k ↦ ⟨capacitanceEigenvector c k, capacitanceEigenvector_ne_zero c k,
     genGaugeCapacitanceMatrix_mulVec_capacitanceEigenvector c k⟩,
   mem_spectrum_complex_genGaugeCapacitanceMatrix_iff c⟩

end Papers.arxiv_2507_02096
