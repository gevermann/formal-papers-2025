module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jerry Liu, Yasa Baig, Denise Hui Jean Lee, Rajat Vadiraj Dwaraknath, Atri Rudra, and Chris Ré,
"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs",
arXiv:2506.23024 (v1), https://arxiv.org/abs/2506.23024v1. Original paper copyright (c) 2025 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2506_23024.Spectral

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent

/-!
# Fourier Spectral Differentiation, Banded Finite Differences, and Domain Maps

This module formalizes equispaced Fourier trigonometric interpolation, the skew-symmetric cotangent
Fourier differentiation matrix, banded Fornberg finite-difference stencils, and affine domain
transformations for arbitrary physical intervals `[a, b]` from Liu, Baig, Lee, Dwaraknath, Rudra,
and Ré, *"BWLer: Barycentric Weight Layer Elucidates a Precision-Conditioning Tradeoff for PINNs"*
(`arXiv:2506.23024v1`, Appendix B.1.2–B.1.4).

## Main declarations

* `fourierNode`, `fourierNode_mem_Ico`, `strictMono_fourierNode`, `injective_fourierNode`.
* `fourierEvalComplex`, `fourierEval`, `fourierEvalComplex_node`, `fourierEval_node`,
  `fourierEvalComplex_exact`.
* `fourierDiffMatrix`, `fourierDiffMatrix_skewSymm`, `fourierDiffMatrix_mulVec_const`,
  `fourierDiffMatrix_mulVec_trigPoly`, `fourierDiffMatrix_three_mulVec_const_ne_zero`.
* `FornbergBandMatrix`, `fornbergBandMatrix_mulVec_eq_sum`, `centeredDiffMatrix`,
  `fornbergBandMatrix_centeredDiffMatrix`.
* `toCanonicalCheb`, `fromCanonicalCheb`, `fromCanonicalCheb_toCanonicalCheb`,
  `toCanonicalCheb_fromCanonicalCheb`, `toCanonicalCheb_mem_Icc_iff`,
  `iteratedDeriv_comp_toCanonicalCheb`, `deriv_comp_toCanonicalCheb`.
* `toCanonicalFourier`, `fromCanonicalFourier`, `fromCanonicalFourier_toCanonicalFourier`,
  `toCanonicalFourier_fromCanonicalFourier`, `toCanonicalFourier_mem_Icc_iff`,
  `iteratedDeriv_comp_toCanonicalFourier`.

## Source correspondence

* `sections/appendix/method.tex`: Algorithm 4, Eq. (6),
  Algorithm 5, Algorithm 6 (Appendix B.1.2–B.1.4).
-/

@[expose] public section

namespace Papers.arxiv_2506_23024

open scoped Matrix

/-! ### Fourier Equispaced Interpolation & Differentiation Matrix -/

section FourierDiscretization

/-- Equispaced periodic Fourier nodes `x_j = 2π j / N` on `[0, 2π)`. -/
noncomputable def fourierNode (N : ℕ) (j : Fin N) : ℝ :=
  2 * Real.pi * (j : ℝ) / (N : ℝ)

/-- Definitional expansion of `fourierNode`. -/
theorem fourierNode_def (N : ℕ) (j : Fin N) :
    fourierNode N j = 2 * Real.pi * (j : ℝ) / (N : ℝ) := rfl

/-- Every Fourier node lies in `[0, 2π)` when `1 ≤ N`. -/
theorem fourierNode_mem_Ico {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    fourierNode N j ∈ Set.Ico 0 (2 * Real.pi) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  refine ⟨div_nonneg (by positivity) hN_pos.le, (div_lt_iff₀ hN_pos).mpr ?_⟩
  have hj : (j : ℝ) < (N : ℝ) := Nat.cast_lt.mpr j.isLt
  nlinarith [Real.pi_pos]

/-- Strict monotonicity of `fourierNode` when `1 ≤ N`. -/
theorem strictMono_fourierNode {N : ℕ} (hN : 1 ≤ N) : StrictMono (fourierNode N) := by
  intro i j hij
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [fourierNode_def, fourierNode_def]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hij) (by positivity))
    hN_pos

/-- Injectivity of `fourierNode` for all `N : ℕ`. -/
theorem injective_fourierNode (N : ℕ) : Function.Injective (fourierNode N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact fun i ↦ Fin.elim0 i
  · exact (strictMono_fourierNode hN).injective

/-- Complex trigonometric interpolant `∑_{k=0}^{N-1} (dft f)_k / N * exp(i k x)`
(Algorithm 4). -/
noncomputable def fourierEvalComplex (N : ℕ) (f : Fin N → ℂ) (x : ℝ) : ℂ :=
  ∑ k : Fin N, ((1 / (N : ℂ)) * dft N f k) *
    Complex.exp (Complex.I * (k : ℂ) * (x : ℂ))

/-- Real-valued trigonometric interpolant (Algorithm 4). -/
noncomputable def fourierEval (N : ℕ) (f : Fin N → ℝ) (x : ℝ) : ℝ :=
  (fourierEvalComplex N (fun j ↦ (f j : ℂ)) x).re

/-- Exact nodal interpolation for `fourierEvalComplex` when `1 ≤ N`. -/
theorem fourierEvalComplex_node {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℂ) (j : Fin N) :
    fourierEvalComplex N f (fourierNode N j) = f j := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcongr : fourierEvalComplex N f (fourierNode N j) = idft N (dft N f) j := by
    rw [fourierEvalComplex, idft_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [fourierNode_def]; simp only [cexp2pi_def]; push_cast
    rw [one_div, mul_assoc]; congr 2
    field_simp [hN_ne]
  rw [hcongr, idft_dft hN f]

/-- Exact nodal interpolation `fourierEval N f (fourierNode N j) = f j` (Algorithm 4). -/
@[simp]
theorem fourierEval_node {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ) (j : Fin N) :
    fourierEval N f (fourierNode N j) = f j := by
  rw [fourierEval, fourierEvalComplex_node hN, Complex.ofReal_re]

/-- Exact trigonometric polynomial reproduction for `fourierEvalComplex` on modes `0 ≤ k < N`. -/
theorem fourierEvalComplex_exact {N : ℕ} (hN : 1 ≤ N) (c : Fin N → ℂ) (x : ℝ) :
    fourierEvalComplex N (fun j ↦ ∑ k : Fin N, c k *
        Complex.exp (Complex.I * (k : ℂ) * (fourierNode N j : ℂ))) x =
      ∑ k : Fin N, c k * Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdft : ∀ m : Fin N,
      dft N (fun j ↦ ∑ k : Fin N, c k *
        Complex.exp (Complex.I * (k : ℂ) * (fourierNode N j : ℂ))) m = (N : ℂ) * c m := by
    intro m
    rw [dft_def]
    have hswap : (∑ j : Fin N, (∑ k : Fin N, c k *
        Complex.exp (Complex.I * (k : ℂ) * (fourierNode N j : ℂ))) *
        cexp2pi N (-((j : ℤ) * (m : ℤ))) 1) =
        ∑ k : Fin N, c k * ∑ j : Fin N, cexp2pi N ((k : ℤ) - (m : ℤ)) j := by
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [fourierNode_def, mul_assoc]
      simp only [cexp2pi_def, ← Complex.exp_add]
      congr 2; push_cast; ring
    rw [hswap]
    simp_rw [sum_cexp2pi_sub_fin hN]
    simp [mul_comm]
  rw [fourierEvalComplex]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hdft k]
  congr 1; field_simp [hN_ne]

/-- Skew-symmetric Fourier spectral differentiation matrix on `N` equispaced nodes
(Eq. (6), Algorithm 5): `(D_N)_{ij} = (-1)^(i - j) / 2 * cot(π (i - j) / N)` for `i ≠ j`
and `0` for `i = j`. -/
noncomputable def fourierDiffMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 0
    else (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) / 2 *
      Real.cot (Real.pi * ((i : ℤ) - (j : ℤ)) / (N : ℝ))

/-- Entrywise formula for `fourierDiffMatrix`. -/
theorem fourierDiffMatrix_apply (N : ℕ) (i j : Fin N) :
    fourierDiffMatrix N i j =
      if i = j then 0
      else (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) / 2 *
        Real.cot (Real.pi * ((i : ℤ) - (j : ℤ)) / (N : ℝ)) := rfl

/-- Diagonal entries of `fourierDiffMatrix` vanish. -/
@[simp]
theorem fourierDiffMatrix_diag (N : ℕ) (i : Fin N) : fourierDiffMatrix N i i = 0 := by
  simp [fourierDiffMatrix_apply]

/-- Skew-symmetry `(D_N)ᵀ = -D_N` of `fourierDiffMatrix N` for all `N : ℕ`. -/
theorem fourierDiffMatrix_skewSymm (N : ℕ) :
    (fourierDiffMatrix N)ᵀ = -fourierDiffMatrix N := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, fourierDiffMatrix_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij
    simp only [hij, hji, ↓reduceIte]
    have hsub : ((j : ℤ) - (i : ℤ)) = -((i : ℤ) - (j : ℤ)) := by ring
    have hneg_pow : (-1 : ℝ) ^ (-((i : ℤ) - (j : ℤ))) = (-1 : ℝ) ^ ((i : ℤ) - (j : ℤ)) := by
      rw [zpow_neg, ← inv_zpow, show (-1 : ℝ)⁻¹ = -1 by norm_num]
    have hang : Real.pi * (((j : ℤ) : ℝ) - ((i : ℤ) : ℝ)) / (N : ℝ) =
        -(Real.pi * (((i : ℤ) : ℝ) - ((j : ℤ) : ℝ)) / (N : ℝ)) := by
      ring
    rw [hsub, hneg_pow, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, hang,
      Real.cos_neg, Real.sin_neg]
    ring

private lemma cot_nat_div_two_mul_eq {M r : ℕ} (hM : 1 ≤ M) (hr1 : 1 ≤ r) (hr2 : r < 2 * M) :
    ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) =
      Complex.I * (1 + (1 / (M : ℂ)) * ∑ p ∈ Finset.range (2 * M),
        (p : ℂ) * cexp2pi (2 * M) r p) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2M_ne : ((2 * M : ℕ) : ℂ) ≠ 0 := by push_cast; exact mul_ne_zero two_ne_zero hM_ne
  let z : ℂ := cexp2pi (2 * M) r 1
  have hz_ne : z ≠ 1 := by
    intro hz1
    obtain ⟨q, hq⟩ := Complex.exp_eq_one_iff.mp hz1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hcz : (r : ℂ) = ((2 * M * q : ℤ) : ℂ) := by
      have hmul := congrArg (· * ((2 * M : ℕ) : ℂ)) hq
      rw [div_mul_cancel₀ _ h2M_ne] at hmul
      have hmul' : 2 * Real.pi * Complex.I * (r : ℂ) =
          (2 * Real.pi * Complex.I) * ((2 * M * q : ℤ) : ℂ) := by
        push_cast at hmul ⊢; linear_combination hmul
      exact mul_left_cancel₀ h2piI hmul'
    have hrz : (r : ℤ) = 2 * (M : ℤ) * q := Int.cast_injective hcz
    have hq0 : q = 0 := by nlinarith
    subst hq0; omega
  have hz_pow : z ^ (2 * M) = 1 := by
    simp only [z, cexp2pi_def]
    rw [← Complex.exp_nat_mul]
    have hexp : ((2 * M : ℕ) : ℂ) *
        (2 * Real.pi * Complex.I * ((r : ℤ) : ℂ) * (1 : ℕ) / ((2 * M : ℕ) : ℂ)) =
        ((r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [h2M_ne]; simp
    rw [hexp]
    exact Complex.exp_eq_one_iff.mpr ⟨r, rfl⟩
  have htel : (z - 1) * ∑ p ∈ Finset.range (2 * M), (p : ℂ) * z ^ p = (2 * M : ℂ) := by
    have h1 : (z - 1) * ∑ p ∈ Finset.range (2 * M), (p : ℂ) * z ^ p =
        ∑ p ∈ Finset.range (2 * M), ((((p + 1 : ℕ) : ℂ) * z ^ (p + 1) - (p : ℂ) * z ^ p) -
          z * z ^ p) := by
      rw [sub_mul, one_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      push_cast; ring
    rw [h1, Finset.sum_sub_distrib, Finset.sum_range_sub (fun p : ℕ ↦ (p : ℂ) * z ^ p) (2 * M),
      ← Finset.mul_sum, geom_sum_eq hz_ne (2 * M), hz_pow]
    simp
  have hpow_congr : ∀ p : ℕ, cexp2pi (2 * M) r p = z ^ p := fun p ↦ by
    simp only [z, cexp2pi_def]; rw [← Complex.exp_nat_mul]; congr 1; ring
  simp_rw [hpow_congr]
  have hsum_val : ∑ p ∈ Finset.range (2 * M), (p : ℂ) * z ^ p = (2 * M : ℂ) / (z - 1) :=
    (eq_div_iff (sub_ne_zero.mpr hz_ne)).mpr (by linear_combination htel)
  rw [hsum_val, show ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) =
      Complex.cot (Real.pi * (((r : ℝ) / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ)) by
        rw [Complex.ofReal_cot]; congr 1; push_cast; ring,
    Complex.cot_pi_eq_exp_ratio,
    show Complex.exp (2 * Real.pi * Complex.I * (((r : ℝ) / ((2 * M : ℕ) : ℝ) : ℝ) : ℂ)) = z by
      simp only [z, cexp2pi_def]; congr 1; push_cast; ring]
  have hz_sub : z - 1 ≠ 0 := sub_ne_zero.mpr hz_ne
  have h1_sub : 1 - z ≠ 0 := sub_ne_zero.mpr hz_ne.symm
  field_simp [hM_ne, hz_sub, h1_sub]
  rw [Complex.I_sq]; ring

private def mirrorIdx (M : ℕ) (i r : Fin (2 * M)) : Fin (2 * M) :=
  if h : (r : ℕ) ≤ (i : ℕ) then ⟨(i : ℕ) - (r : ℕ), by omega⟩
  else ⟨(i : ℕ) + 2 * M - (r : ℕ), by omega⟩

private lemma mirrorIdx_val {M : ℕ} (i r : Fin (2 * M)) :
    (mirrorIdx M i r : ℕ) =
      if (r : ℕ) ≤ (i : ℕ) then (i : ℕ) - (r : ℕ) else (i : ℕ) + 2 * M - (r : ℕ) := by
  dsimp only [mirrorIdx]; split_ifs <;> rfl

private lemma fourierDiffMatrix_mulVec_cexp {M : ℕ} (hM : 1 ≤ M) {k : ℤ}
    (hk1 : -(M : ℤ) < k) (hk2 : k ≤ (M : ℤ)) (i : Fin (2 * M)) :
    (∑ j : Fin (2 * M), (fourierDiffMatrix (2 * M) i j : ℂ) *
      cexp2pi (2 * M) k j) =
      if k = (M : ℤ) then 0 else Complex.I * (k : ℂ) * cexp2pi (2 * M) k i := by
  have h2M : 1 ≤ 2 * M := by omega
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_neR : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hi_lt : (i : ℕ) < 2 * M := i.isLt
  have hσ_inv : ∀ r : Fin (2 * M), mirrorIdx M i (mirrorIdx M i r) = r := fun r ↦ by
    have hr_lt : (r : ℕ) < 2 * M := r.isLt
    ext; simp only [mirrorIdx_val]; split_ifs <;> omega
  let σ : Fin (2 * M) ≃ Fin (2 * M) := ⟨mirrorIdx M i, mirrorIdx M i, hσ_inv, hσ_inv⟩
  rw [← Equiv.sum_comp σ]
  have hterm : ∀ r : Fin (2 * M),
      (fourierDiffMatrix (2 * M) i (σ r) : ℂ) * cexp2pi (2 * M) k (σ r) =
      cexp2pi (2 * M) k i *
        if (r : ℕ) = 0 then 0
        else (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
          ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
          cexp2pi (2 * M) (-k) r := by
    intro r
    have hr_lt : (r : ℕ) < 2 * M := r.isLt
    by_cases hr0 : (r : ℕ) = 0
    · have hσ0 : σ r = i := by
        ext; change (mirrorIdx M i r : ℕ) = (i : ℕ); rw [mirrorIdx_val]; simp [hr0]
      simp only [hr0, ↓reduceIte, hσ0, fourierDiffMatrix_diag, Complex.ofReal_zero, zero_mul,
        mul_zero]
    · have hr_pos : 0 < (r : ℕ) := Nat.pos_of_ne_zero hr0
      have hσ_ne : i ≠ σ r := by
        intro heq
        have hr0' : (mirrorIdx M i (mirrorIdx M i r) : ℕ) = (mirrorIdx M i i : ℕ) :=
          congrArg Fin.val (congrArg (mirrorIdx M i) heq.symm)
        rw [hσ_inv, mirrorIdx_val] at hr0'
        simp only [le_rfl, ↓reduceIte, Nat.sub_self] at hr0'
        exact hr0 hr0'
      have hval_sr : (σ r : ℕ) =
          if (r : ℕ) ≤ (i : ℕ) then (i : ℕ) - (r : ℕ) else (i : ℕ) + 2 * M - (r : ℕ) :=
        mirrorIdx_val i r
      have hentry : fourierDiffMatrix (2 * M) i (σ r) =
          (-1 : ℝ) ^ (r : ℕ) / 2 * Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) := by
        rw [fourierDiffMatrix_apply]
        split_ifs with h
        · exact absurd h hσ_ne
        by_cases hri : (r : ℕ) ≤ (i : ℕ)
        · have hsr : (σ r : ℕ) = (i : ℕ) - (r : ℕ) := by rw [hval_sr]; simp [hri]
          have hsub : ((i : ℤ) - (σ r : ℤ)) = (r : ℤ) := by omega
          have hsubR : (((i : ℤ) : ℝ) - ((σ r : ℤ) : ℝ)) = (r : ℝ) := by
            rw [show ((σ r : ℤ) : ℝ) = ((σ r : ℕ) : ℝ) by simp, hsr, Nat.cast_sub hri]
            simp
          rw [hsub, zpow_natCast, hsubR]
        · have hsr : (σ r : ℕ) = (i : ℕ) + 2 * M - (r : ℕ) := by rw [hval_sr]; simp [hri]
          have hsub : ((i : ℤ) - (σ r : ℤ)) = (r : ℤ) - 2 * (M : ℤ) := by omega
          have hsubR : (((i : ℤ) : ℝ) - ((σ r : ℤ) : ℝ)) = (r : ℝ) - 2 * (M : ℝ) := by
            rw [show ((σ r : ℤ) : ℝ) = ((σ r : ℕ) : ℝ) by simp, hsr, Nat.cast_sub (by omega)]
            push_cast; ring
          have hpow : (-1 : ℝ) ^ ((r : ℤ) - 2 * (M : ℤ)) = (-1 : ℝ) ^ (r : ℕ) := by
            rw [sub_eq_add_neg, zpow_add₀ (by norm_num), zpow_natCast,
              show (-(2 * (M : ℤ))) = 2 * (-(M : ℤ)) by ring, zpow_mul]
            norm_num
          have hcot : Real.cot (Real.pi * ((r : ℝ) - 2 * (M : ℝ)) / ((2 * M : ℕ) : ℝ)) =
              Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) := by
            rw [Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin,
              show Real.pi * ((r : ℝ) - 2 * (M : ℝ)) / ((2 * M : ℕ) : ℝ) =
                Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ) - Real.pi by
                  push_cast; field_simp [hM_neR],
              Real.cos_sub_pi, Real.sin_sub_pi]
            ring
          rw [hsub, hpow, hsubR, hcot]
      have hexp : cexp2pi (2 * M) k (σ r) = cexp2pi (2 * M) k i * cexp2pi (2 * M) (-k) r := by
        simp only [cexp2pi_def]
        by_cases hri : (r : ℕ) ≤ (i : ℕ)
        · have hsr : (σ r : ℕ) = (i : ℕ) - (r : ℕ) := by rw [hval_sr]; simp [hri]
          rw [← Complex.exp_add, hsr, Nat.cast_sub hri]
          congr 1; push_cast; ring
        · have hsr : (σ r : ℕ) = (i : ℕ) + 2 * M - (r : ℕ) := by rw [hval_sr]; simp [hri]
          rw [← Complex.exp_add, hsr, Nat.cast_sub (by omega)]
          rw [show 2 * Real.pi * Complex.I * (k : ℂ) * (i : ℂ) / ((2 * M : ℕ) : ℂ) +
              2 * Real.pi * Complex.I * ((-k : ℤ) : ℂ) * (r : ℂ) / ((2 * M : ℕ) : ℂ) =
              2 * Real.pi * Complex.I * (k : ℂ) * (((i + 2 * M : ℕ) : ℂ) - (r : ℂ)) /
                ((2 * M : ℕ) : ℂ) + ((-(k : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
              push_cast; field_simp [hM_ne]; ring,
            Complex.exp_add, Complex.exp_eq_one_iff.mpr ⟨-k, rfl⟩, mul_one]
      simp only [hr0, ↓reduceIte]
      rw [hentry, hexp]; push_cast; ring
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r, ← Finset.mul_sum]
  have hinner : (∑ r : Fin (2 * M), if (r : ℕ) = 0 then (0 : ℂ)
      else (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
        ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
        cexp2pi (2 * M) (-k) r) =
      if k = (M : ℤ) then 0 else Complex.I * (k : ℂ) := by
    let F : Fin (2 * M) → ℂ := fun r ↦
      (1 / 2 : ℂ) * Complex.I * (cexp2pi (2 * M) ((M : ℤ) - k) r +
        (1 / (M : ℂ)) * ∑ p ∈ Finset.range (2 * M),
          (p : ℂ) * cexp2pi (2 * M) ((p : ℤ) + (M : ℤ) - k) r)
    have hF_eq : ∀ r : Fin (2 * M), (r : ℕ) ≠ 0 →
        (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
          ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
          cexp2pi (2 * M) (-k) r = F r := by
      intro r hr0
      rw [cot_nat_div_two_mul_eq hM (Nat.pos_of_ne_zero hr0) r.isLt]
      have hsign : (((-1 : ℝ) ^ (r : ℕ) : ℝ) : ℂ) = cexp2pi (2 * M) (M : ℤ) r := by
        simp only [cexp2pi_def]
        rw [show 2 * Real.pi * Complex.I * ((M : ℤ) : ℂ) * (r : ℂ) / ((2 * M : ℕ) : ℂ) =
          ((r : ℝ) * Real.pi : ℝ) * Complex.I by push_cast; field_simp [hM_ne],
          Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          Real.sin_nat_mul_pi, Complex.ofReal_zero, zero_mul, add_zero, Real.cos_nat_mul_pi]
      dsimp only [F]
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, hsign]
      simp_rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · calc (cexp2pi (2 * M) (M : ℤ) r / 2) * (Complex.I * 1) * cexp2pi (2 * M) (-k) r
            = (1 / 2 : ℂ) * Complex.I * (cexp2pi (2 * M) (M : ℤ) r * cexp2pi (2 * M) (-k) r) := by
                ring
          _ = (1 / 2 : ℂ) * Complex.I * cexp2pi (2 * M) ((M : ℤ) - k) r := by
              rw [cexp2pi_mul_cexp2pi h2M, sub_eq_add_neg]
      · refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hswap_cexp : cexp2pi (2 * M) (r : ℤ) p = cexp2pi (2 * M) (p : ℤ) r := by
          simp only [cexp2pi_def]; congr 1; push_cast; ring
        rw [hswap_cexp]
        calc (cexp2pi (2 * M) (M : ℤ) r / 2) * (Complex.I * ((1 / ↑M) *
                ((p : ℂ) * cexp2pi (2 * M) (p : ℤ) r))) * cexp2pi (2 * M) (-k) r
            = (1 / 2 : ℂ) * Complex.I * ((1 / (M : ℂ)) * ((p : ℂ) *
                (cexp2pi (2 * M) (M : ℤ) r * cexp2pi (2 * M) (p : ℤ) r *
                  cexp2pi (2 * M) (-k) r))) := by ring
          _ = (1 / 2 : ℂ) * Complex.I * ((1 / (M : ℂ)) *
                ((p : ℂ) * cexp2pi (2 * M) ((p : ℤ) + (M : ℤ) - k) r)) := by
              rw [cexp2pi_mul_cexp2pi h2M, cexp2pi_mul_cexp2pi h2M]
              congr 4; ring
    let r0 : Fin (2 * M) := ⟨0, by omega⟩
    have hsplit_F : (∑ r : Fin (2 * M), if (r : ℕ) = 0 then (0 : ℂ)
        else (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
          ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
          cexp2pi (2 * M) (-k) r) = (∑ r : Fin (2 * M), F r) - F r0 := by
      have hcongr_F : (∑ r : Fin (2 * M), if (r : ℕ) = 0 then (0 : ℂ)
          else (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
            ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
            cexp2pi (2 * M) (-k) r) =
          ∑ r : Fin (2 * M), (F r - if r = r0 then F r0 else 0) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r = r0
        · subst hr; simp [r0]
        · have hr0' : (r : ℕ) ≠ 0 := fun h ↦ hr (Fin.ext h)
          have hif1 : (if r = r0 then F r0 else 0) = 0 := by split_ifs; rfl
          have hif2 : (if (r : ℕ) = 0 then (0 : ℂ) else (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
              ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
              cexp2pi (2 * M) (-k) r) =
            (((-1 : ℝ) ^ (r : ℕ) / 2 : ℝ) : ℂ) *
              ((Real.cot (Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) *
              cexp2pi (2 * M) (-k) r := by
            split_ifs
            · contradiction
            · rfl
          rw [hif1, sub_zero, hif2]
          exact hF_eq r hr0'
      rw [hcongr_F, Finset.sum_sub_distrib, Finset.sum_ite_eq']
      simp [Finset.mem_univ]
    have hF0 : F r0 = Complex.I * (M : ℂ) := by
      dsimp only [F, r0]
      simp only [cexp2pi_def, CharP.cast_eq_zero, mul_zero, zero_div, Complex.exp_zero, mul_one]
      have hs : ∑ p ∈ Finset.range (2 * M), p = M * (2 * M - 1) := by
        rw [Finset.sum_range_id, mul_assoc, Nat.mul_div_right _ (by omega)]
      have hsum_nat : ∑ p ∈ Finset.range (2 * M), (p : ℂ) =
          (M : ℂ) * (2 * (M : ℂ) - 1) := by
        have hcast : ((∑ p ∈ Finset.range (2 * M), p : ℕ) : ℂ) =
            ((M * (2 * M - 1) : ℕ) : ℂ) := congrArg Nat.cast hs
        push_cast [show 1 ≤ 2 * M by omega] at hcast
        exact hcast
      rw [hsum_nat]; field_simp [hM_ne]; ring
    have hsum_F : ∑ r : Fin (2 * M), F r =
        if k = (M : ℤ) then Complex.I * (M : ℂ) else Complex.I * ((k : ℂ) + (M : ℂ)) := by
      dsimp only [F]
      simp_rw [mul_add]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm]
      simp_rw [← Finset.mul_sum]
      have hs1 : (∑ r : Fin (2 * M), cexp2pi (2 * M) ((M : ℤ) - k) r) =
          if k = (M : ℤ) then ((2 * M : ℕ) : ℂ) else 0 := by
        rw [sum_cexp2pi_fin h2M ((M : ℤ) - k)]
        have hiff : (((2 * M : ℕ) : ℤ) ∣ ((M : ℤ) - k)) ↔ k = (M : ℤ) := by
          constructor
          · rintro ⟨q, hq⟩; push_cast at hq; have hq0 : q = 0 := by nlinarith
            subst hq0; omega
          · rintro rfl; simp
        simp only [hiff]
      have hs2 : (∑ x ∈ Finset.range (2 * M), (x : ℂ) *
          ∑ r : Fin (2 * M), cexp2pi (2 * M) ((x : ℤ) + (M : ℤ) - k) r) =
          if k = (M : ℤ) then 0 else ((k + (M : ℤ) : ℤ) : ℂ) * ((2 * M : ℕ) : ℂ) := by
        by_cases hkM : k = (M : ℤ)
        · subst hkM; simp only [↓reduceIte]
          refine Finset.sum_eq_zero fun p hp ↦ ?_
          have hp_lt : p < 2 * M := Finset.mem_range.mp hp
          rw [add_sub_cancel_right, sum_cexp2pi_fin h2M (p : ℤ)]
          by_cases hp0 : p = 0
          · subst hp0; simp
          · have hndvd : ¬ (2 * (M : ℤ) ∣ (p : ℤ)) := by
              rintro ⟨q, hq⟩; have hq0 : q = 0 := by nlinarith
              subst hq0; omega
            simp [hndvd]
        · simp only [hkM, ↓reduceIte]
          let p0 : ℕ := ((M : ℤ) + k).toNat
          have hp0_mem : p0 ∈ Finset.range (2 * M) := Finset.mem_range.mpr (by dsimp [p0]; omega)
          have hp0_eq : (p0 : ℤ) = k + (M : ℤ) := by dsimp [p0]; omega
          have hMZ : (1 : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hM
          have hcongr_p : ∀ p ∈ Finset.range (2 * M),
              (p : ℂ) * ∑ r : Fin (2 * M), cexp2pi (2 * M) ((p : ℤ) + (M : ℤ) - k) r =
              if p = p0 then ((k + (M : ℤ) : ℤ) : ℂ) * ((2 * M : ℕ) : ℂ) else 0 := by
            intro p hp
            have hp_lt : p < 2 * M := Finset.mem_range.mp hp
            have hp_ltZ : (p : ℤ) < 2 * (M : ℤ) := Int.ofNat_lt.mpr hp_lt
            have hp0Z : 0 ≤ (p : ℤ) := Int.natCast_nonneg p
            rw [sum_cexp2pi_fin h2M ((p : ℤ) + (M : ℤ) - k)]
            have hiff : (((2 * M : ℕ) : ℤ) ∣ ((p : ℤ) + (M : ℤ) - k)) ↔ p = p0 := by
              constructor
              · rintro ⟨q, hq⟩
                have hq' : (p : ℤ) + (M : ℤ) - k = 2 * (M : ℤ) * q := by
                  simpa [Nat.cast_mul, Nat.cast_ofNat] using hq
                have hq_ge : 1 ≤ q := by
                  by_contra hlt
                  have hle0 : q ≤ 0 := by omega
                  have hmul : 2 * (M : ℤ) * q ≤ 0 :=
                    mul_nonpos_of_nonneg_of_nonpos (by omega) hle0
                  omega
                have hq_le : q ≤ 1 := by
                  by_contra hgt
                  have hge2 : 2 ≤ q := by omega
                  have hmul : 2 * (M : ℤ) * 2 ≤ 2 * (M : ℤ) * q :=
                    mul_le_mul_of_nonneg_left hge2 (by omega)
                  omega
                have hq1 : q = 1 := by omega
                subst hq1; omega
              · intro hp_eq; rw [hp_eq]
                exact ⟨1, by omega⟩
            simp only [hiff]
            split_ifs with hp_eq
            · rw [hp_eq, ← hp0_eq]; push_cast; rfl
            · simp
          rw [Finset.sum_congr rfl hcongr_p, Finset.sum_ite_eq']
          simp [hp0_mem]
      rw [hs1, hs2]
      split_ifs <;> push_cast <;> field_simp [hM_ne] <;> ring
    rw [hsplit_F, hsum_F, hF0]
    split_ifs <;> ring
  rw [hinner]
  split_ifs <;> ring

/-- Constant nullspace `D_N *ᵥ 1 = 0` of `fourierDiffMatrix N` for all even `N`. -/
theorem fourierDiffMatrix_mulVec_const {N : ℕ} (hN : Even N) :
    fourierDiffMatrix N *ᵥ (fun _ ↦ 1) = 0 := by
  rcases even_iff_exists_two_mul.mp hN with ⟨M, rfl⟩
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · ext i; exact Fin.elim0 i
  · ext i
    have hcexp := fourierDiffMatrix_mulVec_cexp hM (k := 0) (by omega) (by omega) i
    simp only [cexp2pi_def, Int.cast_zero, mul_zero, zero_mul, zero_div, Complex.exp_zero, mul_one,
      show (0 : ℤ) ≠ (M : ℤ) by omega, ↓reduceIte] at hcexp
    simpa [Matrix.mulVec, dotProduct] using congrArg Complex.re hcexp

private lemma cexp2pi_fourierNode {M : ℕ} (k : ℕ) (r : Fin (2 * M)) :
    cexp2pi (2 * M) (k : ℤ) r =
      Real.cos ((k : ℝ) * fourierNode (2 * M) r) +
        Real.sin ((k : ℝ) * fourierNode (2 * M) r) * Complex.I := by
  rw [cexp2pi_def, fourierNode_def,
    show 2 * Real.pi * Complex.I * ((k : ℤ) : ℂ) * (r : ℂ) / ((2 * M : ℕ) : ℂ) =
      (((k : ℝ) * (2 * Real.pi * (r : ℝ) / ((2 * M : ℕ) : ℝ)) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
    Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma re_ofReal_mul_cos_add_sin_I (a c s : ℝ) :
    ((a : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I)).re = a * c := by
  rw [show (a : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I) =
    ((a * c : ℝ) : ℂ) + ((a * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

private lemma im_ofReal_mul_cos_add_sin_I (a c s : ℝ) :
    ((a : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I)).im = a * s := by
  rw [show (a : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I) =
    ((a * c : ℝ) : ℂ) + ((a * s : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp

private lemma re_I_mul_nat_mul_cos_add_sin_I (k : ℕ) (c s : ℝ) :
    (Complex.I * ((k : ℤ) : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I)).re = -(k : ℝ) * s := by
  rw [show Complex.I * ((k : ℤ) : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I) =
    ((-(k : ℝ) * s : ℝ) : ℂ) + (((k : ℝ) * c : ℝ) : ℂ) * Complex.I by
      push_cast; ring_nf; rw [Complex.I_sq]; ring]
  simp

private lemma im_I_mul_nat_mul_cos_add_sin_I (k : ℕ) (c s : ℝ) :
    (Complex.I * ((k : ℤ) : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I)).im = (k : ℝ) * c := by
  rw [show Complex.I * ((k : ℤ) : ℂ) * ((c : ℂ) + (s : ℂ) * Complex.I) =
    ((-(k : ℝ) * s : ℝ) : ℂ) + (((k : ℝ) * c : ℝ) : ℂ) * Complex.I by
      push_cast; ring_nf; rw [Complex.I_sq]; ring]
  simp

/-- Exact derivative of real trigonometric polynomials under `fourierDiffMatrix (2 * M)` (`1 ≤ M`):
for `f(x) = a_0 + ∑_{k=1}^{M-1} (a_k cos(k x) + b_k sin(k x)) + a_M cos(M x)`,
`(D_{2M} *ᵥ (j ↦ f(x_j)))_i = f'(x_i)` at every node `x_i = 2π i / (2M)`. -/
theorem fourierDiffMatrix_mulVec_trigPoly {M : ℕ} (hM : 1 ≤ M)
    (a : Fin (M + 1) → ℝ) (b : Fin M → ℝ) (i : Fin (2 * M)) :
    let f : ℝ → ℝ := fun x ↦
      a 0 + (∑ k : Fin (M - 1),
        (a ⟨k + 1, by omega⟩ * Real.cos (((k + 1 : ℕ) : ℝ) * x) +
         b ⟨k + 1, by omega⟩ * Real.sin (((k + 1 : ℕ) : ℝ) * x))) +
      a ⟨M, Nat.lt_succ_self M⟩ * Real.cos ((M : ℝ) * x)
    let df : ℝ → ℝ := fun x ↦
      (∑ k : Fin (M - 1),
        (-((k + 1 : ℕ) : ℝ) * a ⟨k + 1, by omega⟩ * Real.sin (((k + 1 : ℕ) : ℝ) * x) +
          ((k + 1 : ℕ) : ℝ) * b ⟨k + 1, by omega⟩ * Real.cos (((k + 1 : ℕ) : ℝ) * x))) -
      (M : ℝ) * a ⟨M, Nat.lt_succ_self M⟩ * Real.sin ((M : ℝ) * x)
    (fourierDiffMatrix (2 * M) *ᵥ (fun j ↦ f (fourierNode (2 * M) j))) i =
      df (fourierNode (2 * M) i) := by
  intro f df
  have hcos : ∀ (k : ℕ) (hk : k ≤ M),
      ∑ j : Fin (2 * M), fourierDiffMatrix (2 * M) i j *
        Real.cos ((k : ℝ) * fourierNode (2 * M) j) =
        -(k : ℝ) * Real.sin ((k : ℝ) * fourierNode (2 * M) i) := by
    intro k hk
    have hre := congrArg Complex.re
      (fourierDiffMatrix_mulVec_cexp hM (k := (k : ℤ)) (by omega) (by omega) i)
    simp only [cexp2pi_fourierNode] at hre
    rw [Complex.re_sum] at hre
    simp_rw [re_ofReal_mul_cos_add_sin_I] at hre
    by_cases hkM : k = M
    · subst hkM
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [↓reduceIte, Complex.zero_re] at hre
      rw [hre, fourierNode_def,
        show (k : ℝ) * (2 * Real.pi * (i : ℝ) / ((2 * k : ℕ) : ℝ)) = ((i : ℤ) : ℝ) * Real.pi by
          push_cast; field_simp [hk0],
        Real.sin_int_mul_pi, mul_zero]
    · have hne : (k : ℤ) ≠ (M : ℤ) := fun h ↦ hkM (Int.ofNat.inj h)
      simp only [hne, ↓reduceIte, re_I_mul_nat_mul_cos_add_sin_I] at hre
      exact hre
  have hsin : ∀ (k : ℕ) (hk : k < M),
      ∑ j : Fin (2 * M), fourierDiffMatrix (2 * M) i j *
        Real.sin ((k : ℝ) * fourierNode (2 * M) j) =
        (k : ℝ) * Real.cos ((k : ℝ) * fourierNode (2 * M) i) := by
    intro k hk
    have him := congrArg Complex.im
      (fourierDiffMatrix_mulVec_cexp hM (k := (k : ℤ)) (by omega) (by omega) i)
    simp only [cexp2pi_fourierNode] at him
    rw [Complex.im_sum] at him
    simp_rw [im_ofReal_mul_cos_add_sin_I] at him
    have hne : (k : ℤ) ≠ (M : ℤ) := by omega
    simp only [hne, ↓reduceIte, im_I_mul_nat_mul_cos_add_sin_I] at him
    exact him
  have hconst := congrFun (fourierDiffMatrix_mulVec_const (even_two_mul M)) i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hconst
  have h0 : ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x * a 0 = 0 := by
    rw [← Finset.sum_mul, hconst, zero_mul]
  have hM_term : ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x *
      (a ⟨M, Nat.lt_succ_self M⟩ * Real.cos ((M : ℝ) * fourierNode (2 * M) x)) =
      -((M : ℝ) * a ⟨M, Nat.lt_succ_self M⟩ * Real.sin ((M : ℝ) * fourierNode (2 * M) i)) := by
    calc ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x *
          (a ⟨M, Nat.lt_succ_self M⟩ * Real.cos ((M : ℝ) * fourierNode (2 * M) x))
        = a ⟨M, Nat.lt_succ_self M⟩ * ∑ x : Fin (2 * M),
            fourierDiffMatrix (2 * M) i x * Real.cos ((M : ℝ) * fourierNode (2 * M) x) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = _ := by rw [hcos M le_rfl]; ring
  have hsum_k : ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x * ∑ k : Fin (M - 1),
      (a ⟨k + 1, by omega⟩ * Real.cos (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x) +
       b ⟨k + 1, by omega⟩ * Real.sin (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x)) =
      ∑ k : Fin (M - 1),
        (-((k + 1 : ℕ) : ℝ) * a ⟨k + 1, by omega⟩ *
          Real.sin (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) i) +
         ((k + 1 : ℕ) : ℝ) * b ⟨k + 1, by omega⟩ *
          Real.cos (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) i)) := by
    simp_rw [Finset.mul_sum, mul_add]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_add_distrib]
    have hc1 : ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x *
        (a ⟨k + 1, by omega⟩ * Real.cos (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x)) =
        a ⟨k + 1, by omega⟩ * ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x *
          Real.cos (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    have hs1 : ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x *
        (b ⟨k + 1, by omega⟩ * Real.sin (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x)) =
        b ⟨k + 1, by omega⟩ * ∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x *
          Real.sin (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by ring
    rw [hc1, hs1, hcos (k + 1) (by omega), hsin (k + 1) (by omega)]
    ring
  have hsplit_x : ∀ x : Fin (2 * M),
      fourierDiffMatrix (2 * M) i x * f (fourierNode (2 * M) x) =
      fourierDiffMatrix (2 * M) i x * a 0 +
      fourierDiffMatrix (2 * M) i x * (∑ k : Fin (M - 1),
        (a ⟨k + 1, by omega⟩ * Real.cos (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x) +
         b ⟨k + 1, by omega⟩ * Real.sin (((k + 1 : ℕ) : ℝ) * fourierNode (2 * M) x))) +
      fourierDiffMatrix (2 * M) i x *
        (a ⟨M, Nat.lt_succ_self M⟩ * Real.cos ((M : ℝ) * fourierNode (2 * M) x)) := fun x ↦ by
    dsimp [f]; ring
  change (∑ x : Fin (2 * M), fourierDiffMatrix (2 * M) i x * f (fourierNode (2 * M) x)) =
    df (fourierNode (2 * M) i)
  rw [Finset.sum_congr rfl fun x _ ↦ hsplit_x x, Finset.sum_add_distrib, Finset.sum_add_distrib,
    h0, zero_add, hsum_k, hM_term]
  dsimp [df]; ring

/-- Sharpness witness for `fourierDiffMatrix_mulVec_const`: at odd `N = 3`, the cotangent
differentiation matrix `fourierDiffMatrix 3` has nonzero row-sum `(D_3 *ᵥ 1)_0 = 1 / √3 ≠ 0`. -/
theorem fourierDiffMatrix_three_mulVec_const_ne_zero :
    (fourierDiffMatrix 3 *ᵥ (fun _ ↦ 1)) 0 ≠ 0 := by
  simp only [Matrix.mulVec, dotProduct, mul_one, Fin.sum_univ_three, fourierDiffMatrix_diag,
    zero_add]
  have h01 : fourierDiffMatrix 3 0 1 = 1 / (2 * Real.sqrt 3) := by
    rw [fourierDiffMatrix_apply]; split_ifs with h; · exact absurd h (by decide)
    rw [Real.cot_eq_cos_div_sin,
      show Real.pi * (((0 : Fin 3) : ℤ) - ((1 : Fin 3) : ℤ)) / ((3 : ℕ) : ℝ) =
        -(Real.pi / 3) by norm_num; ring,
      show (-1 : ℝ) ^ (((0 : Fin 3) : ℤ) - ((1 : Fin 3) : ℤ)) = -1 by norm_num,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  have h02 : fourierDiffMatrix 3 0 2 = 1 / (2 * Real.sqrt 3) := by
    rw [fourierDiffMatrix_apply]; split_ifs with h; · exact absurd h (by decide)
    rw [Real.cot_eq_cos_div_sin,
      show Real.pi * (((0 : Fin 3) : ℤ) - ((2 : Fin 3) : ℤ)) / ((3 : ℕ) : ℝ) =
        -(Real.pi - Real.pi / 3) by norm_num; ring,
      show (-1 : ℝ) ^ (((0 : Fin 3) : ℤ) - ((2 : Fin 3) : ℤ)) = 1 by norm_num,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring
  rw [h01, h02]
  positivity

end FourierDiscretization

/-! ### Banded Fornberg Finite-Difference Matrices and Affine Domain Transformations -/

section BandedFDAndDomainMaps

/-- Banded Fornberg finite-difference matrix predicate (Algorithm 6): `D` has
half-bandwidth `k`, meaning `D i j = 0` whenever `|i - j| > k`. -/
def FornbergBandMatrix {N : ℕ} (k : ℕ) (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : Prop :=
  ∀ i j : Fin (N + 1), k < Int.natAbs ((i : ℤ) - (j : ℤ)) → D i j = 0

/-- Definitional characterization of `FornbergBandMatrix`. -/
theorem fornbergBandMatrix_iff {N : ℕ} (k : ℕ) (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    FornbergBandMatrix k D ↔
      ∀ i j : Fin (N + 1), k < Int.natAbs ((i : ℤ) - (j : ℤ)) → D i j = 0 := Iff.rfl

/-- Banded stencil summation formula (`sections/appendix/method.tex`): when
`FornbergBandMatrix k D`, `(D *ᵥ u) i` reduces to the sum over `|i - j| ≤ k`. -/
theorem fornbergBandMatrix_mulVec_eq_sum {N k : ℕ} {D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hD : FornbergBandMatrix k D) (u : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    (D *ᵥ u) i = ∑ j ∈ (Finset.Icc ((i : ℕ) - k) (min N ((i : ℕ) + k))).attach,
      D i ⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩ *
        u ⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  have hfilter : (∑ j : Fin (N + 1), D i j * u j) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (N + 1) ↦ (i : ℕ) - k ≤ j ∧ (j : ℕ) ≤ min N (i + k)),
        D i j * u j := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun j : Fin (N + 1) ↦ (i : ℕ) - k ≤ j ∧ (j : ℕ) ≤ min N (i + k))]
    have hzero : (∑ j ∈ Finset.univ.filter
        (fun j : Fin (N + 1) ↦ ¬((i : ℕ) - k ≤ j ∧ (j : ℕ) ≤ min N (i + k))),
        D i j * u j) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot := (Finset.mem_filter.mp hj).2
      rw [hD i j (by omega), zero_mul]
    rw [hzero, add_zero]
  rw [hfilter]
  refine Finset.sum_bij
    (fun j hj ↦ ⟨(j : ℕ), Finset.mem_Icc.mpr (Finset.mem_filter.mp hj).2⟩)
    (fun j hj ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg Subtype.val h))
    (fun j _ ↦ ⟨⟨j.1, by have := (Finset.mem_Icc.mp j.2).2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_Icc.mp j.2⟩, Subtype.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- Three-point centered first-order finite-difference matrix of half-bandwidth `k = 1`. -/
noncomputable def centeredDiffMatrix (N : ℕ) (h : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (j : ℕ) = (i : ℕ) + 1 then 1 / (2 * h)
    else if (i : ℕ) = (j : ℕ) + 1 then -(1 / (2 * h))
    else 0

/-- `centeredDiffMatrix N h` is a banded Fornberg matrix of half-bandwidth `1`. -/
theorem fornbergBandMatrix_centeredDiffMatrix (N : ℕ) (h : ℝ) :
    FornbergBandMatrix 1 (centeredDiffMatrix N h) := by
  intro i j hij
  simp only [centeredDiffMatrix, Matrix.of_apply]
  split_ifs <;> first | omega | rfl

/-- Affine map `x ↦ 2(x - a)/(b - a) - 1` from `[a, b]` to `[-1, 1]`
(`sections/appendix/method.tex`). -/
noncomputable def toCanonicalCheb (a b x : ℝ) : ℝ :=
  2 * (x - a) / (b - a) - 1

/-- Inverse affine map `x̃ ↦ a + (b - a)(x̃ + 1)/2` from `[-1, 1]` to `[a, b]`. -/
noncomputable def fromCanonicalCheb (a b xTilde : ℝ) : ℝ :=
  a + (b - a) * (xTilde + 1) / 2

/-- Left-inversion `fromCanonicalCheb a b (toCanonicalCheb a b x) = x` when `a ≠ b`. -/
theorem fromCanonicalCheb_toCanonicalCheb {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    fromCanonicalCheb a b (toCanonicalCheb a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [fromCanonicalCheb, toCanonicalCheb]; field_simp [hba]; ring

/-- Right-inversion `toCanonicalCheb a b (fromCanonicalCheb a b xTilde) = xTilde` when `a ≠ b`. -/
theorem toCanonicalCheb_fromCanonicalCheb {a b : ℝ} (hab : a ≠ b) (xTilde : ℝ) :
    toCanonicalCheb a b (fromCanonicalCheb a b xTilde) = xTilde := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [toCanonicalCheb, fromCanonicalCheb]; field_simp [hba]; ring

/-- Interval correspondence `toCanonicalCheb a b x ∈ [-1, 1] ↔ x ∈ [a, b]` for `a < b`. -/
theorem toCanonicalCheb_mem_Icc_iff {a b : ℝ} (hab : a < b) (x : ℝ) :
    toCanonicalCheb a b x ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [toCanonicalCheb, Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    have h1' : 0 ≤ 2 * (x - a) / (b - a) := by linarith
    have h2' : 2 * (x - a) / (b - a) ≤ 2 := by linarith
    rw [le_div_iff₀ hba, zero_mul] at h1'
    rw [div_le_iff₀ hba] at h2'
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hax, hxb⟩
    exact ⟨by have : 0 ≤ 2 * (x - a) / (b - a) := div_nonneg (by linarith) hba.le; linarith,
      by have : 2 * (x - a) / (b - a) ≤ 2 := (div_le_iff₀ hba).mpr (by linarith); linarith⟩

private lemma iteratedDeriv_comp_affine {g : ℝ → ℝ} {k : ℕ} (hg : ContDiff ℝ k g)
    (c d x : ℝ) :
    iteratedDeriv k (fun y ↦ g (c * y + d)) x = c ^ k * iteratedDeriv k g (c * x + d) := by
  have hg_shift : ContDiff ℝ k (fun z : ℝ ↦ g (z + d)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [congrFun (iteratedDeriv_comp_const_mul hg_shift c) x, iteratedDeriv_comp_add_const k g d]

/-- Chain-rule derivative scaling for `toCanonicalCheb`:
`iteratedDeriv k (g ∘ toCanonicalCheb a b) x =
  (2 / (b - a))^k * iteratedDeriv k g (toCanonicalCheb a b x)`. -/
theorem iteratedDeriv_comp_toCanonicalCheb {g : ℝ → ℝ} {k : ℕ} (hg : ContDiff ℝ k g)
    (a b x : ℝ) :
    iteratedDeriv k (fun y ↦ g (toCanonicalCheb a b y)) x =
      (2 / (b - a)) ^ k * iteratedDeriv k g (toCanonicalCheb a b x) := by
  rw [show (fun y ↦ g (toCanonicalCheb a b y)) =
      fun y ↦ g ((2 / (b - a)) * y + (-2 * a / (b - a) - 1)) by
        ext y; rw [toCanonicalCheb]; ring_nf,
    iteratedDeriv_comp_affine hg]
  congr 2; rw [toCanonicalCheb]; ring

/-- First-order chain-rule derivative scaling for `toCanonicalCheb`. -/
theorem deriv_comp_toCanonicalCheb {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (a b x : ℝ) :
    deriv (fun y ↦ g (toCanonicalCheb a b y)) x =
      (2 / (b - a)) * deriv g (toCanonicalCheb a b x) := by
  simpa only [iteratedDeriv_one, pow_one] using iteratedDeriv_comp_toCanonicalCheb hg a b x

/-- Affine map `x ↦ 2π (x - a) / (b - a)` from `[a, b]` to `[0, 2π]`. -/
noncomputable def toCanonicalFourier (a b x : ℝ) : ℝ :=
  2 * Real.pi * (x - a) / (b - a)

/-- Inverse affine map `x̃ ↦ a + (b - a) x̃ / (2π)` from `[0, 2π]` to `[a, b]`. -/
noncomputable def fromCanonicalFourier (a b xTilde : ℝ) : ℝ :=
  a + (b - a) * xTilde / (2 * Real.pi)

/-- Left-inversion `fromCanonicalFourier a b (toCanonicalFourier a b x) = x` when `a ≠ b`. -/
theorem fromCanonicalFourier_toCanonicalFourier {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    fromCanonicalFourier a b (toCanonicalFourier a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [fromCanonicalFourier, toCanonicalFourier]; field_simp [hba, Real.pi_ne_zero]; ring

/-- Right-inversion `toCanonicalFourier a b (fromCanonicalFourier a b xTilde) = xTilde`
when `a ≠ b`. -/
theorem toCanonicalFourier_fromCanonicalFourier {a b : ℝ} (hab : a ≠ b) (xTilde : ℝ) :
    toCanonicalFourier a b (fromCanonicalFourier a b xTilde) = xTilde := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rw [toCanonicalFourier, fromCanonicalFourier]; field_simp [hba, Real.pi_ne_zero]; ring

/-- Interval correspondence `toCanonicalFourier a b x ∈ [0, 2π] ↔ x ∈ [a, b]` for `a < b`. -/
theorem toCanonicalFourier_mem_Icc_iff {a b : ℝ} (hab : a < b) (x : ℝ) :
    toCanonicalFourier a b x ∈ Set.Icc 0 (2 * Real.pi) ↔ x ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [toCanonicalFourier, Set.mem_Icc, Set.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩
    rw [le_div_iff₀ hba, zero_mul] at h1
    rw [div_le_iff₀ hba] at h2
    exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  · rintro ⟨hax, hxb⟩
    exact ⟨div_nonneg (by positivity) hba.le, (div_le_iff₀ hba).mpr (by nlinarith [Real.pi_pos])⟩

/-- Chain-rule derivative scaling for `toCanonicalFourier`. -/
theorem iteratedDeriv_comp_toCanonicalFourier {g : ℝ → ℝ} {k : ℕ} (hg : ContDiff ℝ k g)
    (a b x : ℝ) :
    iteratedDeriv k (fun y ↦ g (toCanonicalFourier a b y)) x =
      (2 * Real.pi / (b - a)) ^ k * iteratedDeriv k g (toCanonicalFourier a b x) := by
  rw [show (fun y ↦ g (toCanonicalFourier a b y)) =
      fun y ↦ g ((2 * Real.pi / (b - a)) * y + (-2 * Real.pi * a / (b - a))) by
        ext y; rw [toCanonicalFourier]; ring_nf,
    iteratedDeriv_comp_affine hg]
  congr 2; rw [toCanonicalFourier]; ring

end BandedFDAndDomainMaps

end Papers.arxiv_2506_23024
