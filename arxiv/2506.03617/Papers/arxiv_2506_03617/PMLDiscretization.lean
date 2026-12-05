module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, Qing Huo Liu, Qiwei Zhan,
   Eric T. Chung, Changqing Ye, "MatExPre: A matrix exponential preconditioner for the
   high-frequency Helmholtz equation", arXiv:2506.03617,
   https://arxiv.org/abs/2506.03617. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See
   Papers/arxiv_2506_03617/README.md.
-/

public import Papers.arxiv_2506_03617.PreconditionerAnalysis
public import PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian

import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# 1D PML Stretching, Finite-Difference Discretization, and DST-I Spectral Witness

This module formalizes the one-dimensional perfectly matched layer (PML) coordinate stretching
profile, the 3-point finite-difference Helmholtz discretizations (both unstretched and
PML-stretched), their sparse support-propagation and column $\ell_1$-norm bounds, the complex
DST-I unitary diagonalization of the 1D constant-coefficient Helmholtz operator, and an explicit
$2 \times 2$ complex-shifted witness verifying the preconditioner analysis under standard Lean
axioms.

## Main declarations

- `pmlStretch1D`, `pmlStretch1D_of_mem_Icc`, `re_pmlStretch1D`, `im_pmlStretch1D_nonneg`,
  `pmlStretch1D_ne_zero`, `continuous_pmlStretch1D`, `norm_pmlStretch1D_ge_one`,
  `norm_inv_pmlStretch1D_le_one`.
- `helmholtz1D`, `helmholtz1D_mulVec_eq_zero_of_natAbs_gt`,
  `helmholtz1D_pow_mulVec_eq_zero_of_natAbs_gt`, `sum_norm_col_helmholtz1D_le`.
- `helmholtzPML1D`, `helmholtzPML1D_eq_helmholtz1D_of_one`,
  `helmholtzPML1D_mulVec_eq_zero_of_natAbs_gt`, `helmholtzPML1D_pow_mulVec_eq_zero_of_natAbs_gt`,
  `sum_norm_col_helmholtzPML1D_le`, `sum_norm_col_helmholtzPML1D_pmlStretch1D_le`,
  `sum_norm_col_helmholtzPML1D_le_of_ppw`.
- `dstOneComplex`, `dstOneComplex_mem_unitaryGroup`, `l2CondNumber_dstOneComplex`,
  `helmholtz1DEig`, `helmholtz1D_eq_dstOneComplex_mul_diagonal`,
  `shiftedOperator_helmholtz1D_one_eq_dstOneComplex_mul_diagonal`,
  `witnessShiftedHelmholtz1D`, `exists_eigenpair_witnessShiftedHelmholtz1D`,
  `im_eigenvalue_witnessShiftedHelmholtz1D`, `isUnit_witnessShiftedHelmholtz1D`,
  `isUnit_fixedPointMatrix_witnessShiftedHelmholtz1D`,
  `gmres_residual_witnessShiftedHelmholtz1D`, `algPrecond_witnessShiftedHelmholtz1D`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2506_03617

open scoped Matrix InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. 1D PML Stretching Function -/

section PMLStretch1D

/-- One-dimensional PML complex coordinate stretching profile $s(x)$ on $\mathbb{R}$, equal to $1$
on $[0, 1]$ and $1 + i \frac{C_{\mathrm{pml}}}{\delta \omega} (\mathrm{dist}(x, [0, 1]) / \delta)^2$
in the absorbing layers $x < 0$ and $x > 1$. -/
noncomputable def pmlStretch1D (δ ω C_pml : ℝ) (x : ℝ) : ℂ :=
  if x < 0 then 1 + Complex.I * ((C_pml / (δ * ω) * (x / δ) ^ 2 : ℝ) : ℂ)
  else if x ≤ 1 then 1
  else 1 + Complex.I * ((C_pml / (δ * ω) * ((x - 1) / δ) ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `pmlStretch1D`. -/
theorem pmlStretch1D_def (δ ω C_pml : ℝ) (x : ℝ) :
    pmlStretch1D δ ω C_pml x =
      if x < 0 then 1 + Complex.I * ((C_pml / (δ * ω) * (x / δ) ^ 2 : ℝ) : ℂ)
      else if x ≤ 1 then 1
      else 1 + Complex.I * ((C_pml / (δ * ω) * ((x - 1) / δ) ^ 2 : ℝ) : ℂ) := by
  simp only [pmlStretch1D]

@[simp, grind =]
theorem pmlStretch1D_of_mem_Icc {δ ω C_pml x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    pmlStretch1D δ ω C_pml x = 1 := by
  rcases hx with ⟨hx0, hx1⟩
  rw [pmlStretch1D_def]
  split_ifs <;> first | rfl | linarith

/-- The real part of `pmlStretch1D δ ω C_pml x` is identically $1$. -/
@[simp, grind =]
theorem re_pmlStretch1D (δ ω C_pml x : ℝ) : (pmlStretch1D δ ω C_pml x).re = 1 := by
  rw [pmlStretch1D_def]
  split_ifs <;>
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul, sub_zero, add_zero]

/-- When $\delta > 0$, $\omega > 0$, and $C_{\mathrm{pml}} \ge 0$, `pmlStretch1D` has nonnegative
imaginary part everywhere. -/
theorem im_pmlStretch1D_nonneg {δ ω C_pml : ℝ} (hδ : 0 < δ) (hω : 0 < ω) (hC : 0 ≤ C_pml)
    (x : ℝ) :
    0 ≤ (pmlStretch1D δ ω C_pml x).im := by
  rw [pmlStretch1D_def]
  split_ifs
  · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
      mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    positivity
  · simp
  · simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.ofReal_im,
      mul_zero, Complex.I_im, Complex.ofReal_re, one_mul, zero_add]
    positivity

/-- `pmlStretch1D` never vanishes at any point $x \in \mathbb{R}$. -/
theorem pmlStretch1D_ne_zero (δ ω C_pml x : ℝ) : pmlStretch1D δ ω C_pml x ≠ 0 := by
  intro h0
  have hre := congr_arg Complex.re h0
  simp at hre

/-- `pmlStretch1D δ ω C_pml` is continuous on $\mathbb{R}$. -/
theorem continuous_pmlStretch1D (δ ω C_pml : ℝ) : Continuous (pmlStretch1D δ ω C_pml) := by
  let fLeft : ℝ → ℂ := fun x ↦ 1 + Complex.I * ((C_pml / (δ * ω) * (x / δ) ^ 2 : ℝ) : ℂ)
  let fRight : ℝ → ℂ := fun x ↦
    if x ≤ 1 then (1 : ℂ)
    else 1 + Complex.I * ((C_pml / (δ * ω) * ((x - 1) / δ) ^ 2 : ℝ) : ℂ)
  have hfLeft : Continuous fLeft := by fun_prop
  have hfRight : Continuous fRight := by
    refine Continuous.if_le continuous_const (by fun_prop) continuous_id continuous_const ?_
    intro x hx; simp [hx]
  have heq : pmlStretch1D δ ω C_pml = fun x ↦ if x ≤ 0 then fLeft x else fRight x := by
    ext x
    rw [pmlStretch1D_def]
    dsimp only [fLeft, fRight]
    split_ifs with h1 h2 h3 h4 <;> try (exfalso; linarith)
    · rfl
    · have hx0 : x = 0 := by linarith
      subst hx0; simp
    · rfl
    · rfl
  rw [heq]
  refine Continuous.if_le hfLeft hfRight continuous_id continuous_const ?_
  intro x hx; simp [fLeft, fRight, hx]

/-- The modulus of `pmlStretch1D δ ω C_pml x` is at least $1$ everywhere on $\mathbb{R}$. -/
theorem norm_pmlStretch1D_ge_one (δ ω C_pml x : ℝ) :
    1 ≤ ‖pmlStretch1D δ ω C_pml x‖ := by
  have hre : |(pmlStretch1D δ ω C_pml x).re| = 1 := by rw [re_pmlStretch1D]; norm_num
  exact hre.symm.trans_le (Complex.abs_re_le_norm _)

/-- The inverse PML stretching factor has modulus at most $1$ everywhere on $\mathbb{R}$. -/
theorem norm_inv_pmlStretch1D_le_one (δ ω C_pml x : ℝ) :
    ‖(pmlStretch1D δ ω C_pml x)⁻¹‖ ≤ 1 := by
  rw [norm_inv]
  exact inv_le_one_of_one_le₀ (norm_pmlStretch1D_ge_one δ ω C_pml x)

end PMLStretch1D

/-! ### 2. 1D Unstretched and PML-Stretched Finite-Difference Helmholtz Matrices -/

section Helmholtz1D

private lemma sum_ite_unique_le {m : ℕ} (p : Fin m → Prop) [DecidablePred p]
    (hp : ∀ a b : Fin m, p a → p b → a = b) {c : ℝ} (hc : 0 ≤ c) :
    (∑ i : Fin m, if p i then c else 0) ≤ c := by
  have hcard : (Finset.univ.filter p).card ≤ 1 :=
    Finset.card_le_one.mpr fun a ha b hb ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
      exact hp a b ha hb
  calc (∑ i : Fin m, if p i then c else 0)
      = ∑ _ ∈ Finset.univ.filter p, c := by rw [← Finset.sum_filter]
    _ = ((Finset.univ.filter p).card : ℝ) * c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * c := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hc
    _ = c := one_mul c

private lemma sum_tridiag_indicator_le {m : ℕ} (j : Fin m) {a b : ℝ} (hb : 0 ≤ b) :
    (∑ i : Fin m, ((if i = j then a + 2 * b else 0) +
      (if i.1 + 1 = j.1 then b else 0) + (if j.1 + 1 = i.1 then b else 0))) ≤ 4 * b + a := by
  have h1 : (∑ i : Fin m, if i = j then a + 2 * b else 0) = a + 2 * b := by simp
  have h2 : (∑ i : Fin m, if i.1 + 1 = j.1 then b else 0) ≤ b :=
    sum_ite_unique_le (fun i ↦ i.1 + 1 = j.1) (fun x y hx hy ↦ Fin.ext (by omega)) hb
  have h3 : (∑ i : Fin m, if j.1 + 1 = i.1 then b else 0) ≤ b :=
    sum_ite_unique_le (fun i ↦ j.1 + 1 = i.1) (fun x y hx hy ↦ Fin.ext (by omega)) hb
  simp_rw [Finset.sum_add_distrib]
  linarith

/-- One-dimensional 3-point finite-difference Helmholtz matrix
$A = \omega^2 I - L_{m,h}$ on `Fin m` with mesh width `h` and wavenumber `ω`. -/
noncomputable def helmholtz1D (m : ℕ) (h ω : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  ((ω ^ 2 : ℝ) : ℂ) • 1 - (Matrix.dirichletLaplacian1D m h).map Complex.ofReal

/-- Definitional unfolding of `helmholtz1D`. -/
theorem helmholtz1D_def (m : ℕ) (h ω : ℝ) :
    helmholtz1D m h ω =
      ((ω ^ 2 : ℝ) : ℂ) • 1 - (Matrix.dirichletLaplacian1D m h).map Complex.ofReal := by
  simp only [helmholtz1D]

/-- One-dimensional 3-point finite-difference PML-stretched Helmholtz matrix discretizing
$\omega^2 u + s^{-1} \frac{\mathrm{d}}{\mathrm{d}x} (s^{-1} \frac{\mathrm{d}u}{\mathrm{d}x})$
with grid-center stretching factors `sCenter` and half-grid stretching factors `sHalf`. -/
noncomputable def helmholtzPML1D (m : ℕ) (h ω : ℝ) (sCenter : Fin m → ℂ)
    (sHalf : Fin (m + 1) → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j ↦
    if i = j then
      ((ω ^ 2 : ℝ) : ℂ) -
        ((1 / h ^ 2 : ℝ) : ℂ) * (sCenter i)⁻¹ * ((sHalf i.castSucc)⁻¹ + (sHalf i.succ)⁻¹)
    else if i.1 + 1 = j.1 then
      ((1 / h ^ 2 : ℝ) : ℂ) * (sCenter i)⁻¹ * (sHalf i.succ)⁻¹
    else if j.1 + 1 = i.1 then
      ((1 / h ^ 2 : ℝ) : ℂ) * (sCenter i)⁻¹ * (sHalf i.castSucc)⁻¹
    else 0

/-- Definitional unfolding of `helmholtzPML1D`. -/
theorem helmholtzPML1D_def (m : ℕ) (h ω : ℝ) (sCenter : Fin m → ℂ)
    (sHalf : Fin (m + 1) → ℂ) :
    helmholtzPML1D m h ω sCenter sHalf =
      Matrix.of fun i j ↦
        if i = j then
          ((ω ^ 2 : ℝ) : ℂ) -
            ((1 / h ^ 2 : ℝ) : ℂ) * (sCenter i)⁻¹ * ((sHalf i.castSucc)⁻¹ + (sHalf i.succ)⁻¹)
        else if i.1 + 1 = j.1 then
          ((1 / h ^ 2 : ℝ) : ℂ) * (sCenter i)⁻¹ * (sHalf i.succ)⁻¹
        else if j.1 + 1 = i.1 then
          ((1 / h ^ 2 : ℝ) : ℂ) * (sCenter i)⁻¹ * (sHalf i.castSucc)⁻¹
        else 0 := by
  simp only [helmholtzPML1D]

/-- When both stretching profiles `sCenter` and `sHalf` equal `1`, `helmholtzPML1D` reduces to
the unstretched finite-difference Helmholtz matrix `helmholtz1D`. -/
theorem helmholtzPML1D_eq_helmholtz1D_of_one (m : ℕ) (h ω : ℝ) {sCenter : Fin m → ℂ}
    {sHalf : Fin (m + 1) → ℂ} (hsCenter : sCenter = 1) (hsHalf : sHalf = 1) :
    helmholtzPML1D m h ω sCenter sHalf = helmholtz1D m h ω := by
  subst hsCenter hsHalf
  ext i j
  rw [helmholtzPML1D_def, helmholtz1D_def, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.map_apply, Matrix.dirichletLaplacian1D_apply, Matrix.poissonTridiag_apply]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte, Matrix.one_apply_eq, mul_one, Pi.one_apply, inv_one]
    push_cast; ring
  · have hval : i.1 ≠ j.1 := fun hval ↦ hij (Fin.ext hval)
    by_cases h1 : i.1 + 1 = j.1
    · simp [hij, hval, h1]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [hij, hval, h1, h2]

private lemma helmholtzPML1D_apply_eq_zero_of_one_lt_natAbs {m : ℕ} (h ω : ℝ)
    (sCenter : Fin m → ℂ) (sHalf : Fin (m + 1) → ℂ) {i j : Fin m}
    (hij : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))) :
    helmholtzPML1D m h ω sCenter sHalf i j = 0 := by
  have hne : i ≠ j := fun heq ↦ by omega
  have h1 : ¬ (i.1 + 1 = j.1) := by omega
  have h2 : ¬ (j.1 + 1 = i.1) := by omega
  rw [helmholtzPML1D_def, Matrix.of_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

/-- **Single-step SpMV support propagation for `helmholtzPML1D`**: if $v$ vanishes outside grid
radius $R$ around $i_0$, then `helmholtzPML1D m h ω sCenter sHalf *ᵥ v` vanishes outside radius
$R + 1$ around $i_0$. -/
theorem helmholtzPML1D_mulVec_eq_zero_of_natAbs_gt {m : ℕ} (h ω : ℝ) (sCenter : Fin m → ℂ)
    (sHalf : Fin (m + 1) → ℂ) {v : Fin m → ℂ} {i₀ : Fin m} {R : ℕ}
    (hv : ∀ i : Fin m, R < Int.natAbs ((i : ℤ) - (i₀ : ℤ)) → v i = 0)
    (i : Fin m) (hi : R + 1 < Int.natAbs ((i : ℤ) - (i₀ : ℤ))) :
    (helmholtzPML1D m h ω sCenter sHalf *ᵥ v) i = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  by_cases hij : 1 < Int.natAbs ((i : ℤ) - (j : ℤ))
  · rw [helmholtzPML1D_apply_eq_zero_of_one_lt_natAbs h ω sCenter sHalf hij, zero_mul]
  · rw [hv j (by omega), mul_zero]

/-- **Iterated SpMV support propagation for `helmholtzPML1D`**: after $k$ matrix-vector products,
`(helmholtzPML1D m h ω sCenter sHalf) ^ k *ᵥ v` vanishes outside grid radius $R + k$ around
$i_0$. -/
theorem helmholtzPML1D_pow_mulVec_eq_zero_of_natAbs_gt {m : ℕ} (h ω : ℝ) (sCenter : Fin m → ℂ)
    (sHalf : Fin (m + 1) → ℂ) {v : Fin m → ℂ} {i₀ : Fin m} {R : ℕ}
    (hv : ∀ i : Fin m, R < Int.natAbs ((i : ℤ) - (i₀ : ℤ)) → v i = 0)
    (k : ℕ) (i : Fin m) (hi : R + k < Int.natAbs ((i : ℤ) - (i₀ : ℤ))) :
    ((helmholtzPML1D m h ω sCenter sHalf) ^ k *ᵥ v) i = 0 := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_mulVec]
    exact hv i (by simpa using hi)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact helmholtzPML1D_mulVec_eq_zero_of_natAbs_gt h ω sCenter sHalf (fun j hj ↦ ih j hj) i
      (by omega)

private lemma norm_helmholtzPML1D_apply_le {m : ℕ} {h : ℝ} (hh : 0 < h) (ω : ℝ)
    {sCenter : Fin m → ℂ} {sHalf : Fin (m + 1) → ℂ}
    (hsCenter : ∀ i : Fin m, 1 ≤ ‖sCenter i‖) (hsHalf : ∀ l : Fin (m + 1), 1 ≤ ‖sHalf l‖)
    (i j : Fin m) :
    ‖helmholtzPML1D m h ω sCenter sHalf i j‖ ≤
      (if i = j then ω ^ 2 + 2 * (1 / h ^ 2) else 0) +
        (if i.1 + 1 = j.1 then 1 / h ^ 2 else 0) +
        (if j.1 + 1 = i.1 then 1 / h ^ 2 else 0) := by
  have hh2_pos : 0 < h ^ 2 := sq_pos_of_pos hh
  have hinv_nonneg : 0 ≤ 1 / h ^ 2 := div_nonneg zero_le_one hh2_pos.le
  have hnorm_inv_c : ∀ k : Fin m, ‖(sCenter k)⁻¹‖ ≤ 1 := fun k ↦ by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hsCenter k)
  have hnorm_inv_h : ∀ l : Fin (m + 1), ‖(sHalf l)⁻¹‖ ≤ 1 := fun l ↦ by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (hsHalf l)
  have hnorm_h2 : ‖((1 / h ^ 2 : ℝ) : ℂ)‖ = 1 / h ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg hinv_nonneg]
  have hnorm_w2 : ‖((ω ^ 2 : ℝ) : ℂ)‖ = ω ^ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ω)]
  rw [helmholtzPML1D_def, Matrix.of_apply]
  split_ifs with hij h1 h2 <;> try (exfalso; subst hij; omega)
  · rw [add_zero, add_zero]
    refine (norm_sub_le _ _).trans ?_
    rw [hnorm_w2, norm_mul, norm_mul, hnorm_h2]
    have hsum_h : ‖(sHalf i.castSucc)⁻¹ + (sHalf i.succ)⁻¹‖ ≤ 2 :=
      (norm_add_le _ _).trans (by linarith [hnorm_inv_h i.castSucc, hnorm_inv_h i.succ])
    have hprod1 : (1 / h ^ 2) * ‖(sCenter i)⁻¹‖ ≤ 1 / h ^ 2 :=
      (mul_le_mul_of_nonneg_left (hnorm_inv_c i) hinv_nonneg).trans_eq (mul_one _)
    have hprod2 : (1 / h ^ 2) * ‖(sCenter i)⁻¹‖ *
        ‖(sHalf i.castSucc)⁻¹ + (sHalf i.succ)⁻¹‖ ≤ (1 / h ^ 2) * 2 :=
      mul_le_mul hprod1 hsum_h (norm_nonneg _) hinv_nonneg
    linarith
  · exfalso; omega
  · rw [zero_add, add_zero, norm_mul, norm_mul, hnorm_h2]
    have hprod1 : (1 / h ^ 2) * ‖(sCenter i)⁻¹‖ ≤ 1 / h ^ 2 :=
      (mul_le_mul_of_nonneg_left (hnorm_inv_c i) hinv_nonneg).trans_eq (mul_one _)
    exact (mul_le_mul hprod1 (hnorm_inv_h i.succ) (norm_nonneg _) hinv_nonneg).trans_eq
      (mul_one _)
  · rw [zero_add, zero_add, norm_mul, norm_mul, hnorm_h2]
    have hprod1 : (1 / h ^ 2) * ‖(sCenter i)⁻¹‖ ≤ 1 / h ^ 2 :=
      (mul_le_mul_of_nonneg_left (hnorm_inv_c i) hinv_nonneg).trans_eq (mul_one _)
    exact (mul_le_mul hprod1 (hnorm_inv_h i.castSucc) (norm_nonneg _) hinv_nonneg).trans_eq
      (mul_one _)
  · simp

/-- **Column $\ell_1$-norm estimate for `helmholtzPML1D`**: when $h > 0$ and the stretching
profiles satisfy $1 \le \|s_{\mathrm{center}, i}\|$ and $1 \le \|s_{\mathrm{half}, l}\|$, every
column $j$ has $\ell_1$-norm bounded by $4 / h^2 + \omega^2$. -/
theorem sum_norm_col_helmholtzPML1D_le {m : ℕ} {h : ℝ} (hh : 0 < h) (ω : ℝ)
    {sCenter : Fin m → ℂ} {sHalf : Fin (m + 1) → ℂ}
    (hsCenter : ∀ i : Fin m, 1 ≤ ‖sCenter i‖) (hsHalf : ∀ l : Fin (m + 1), 1 ≤ ‖sHalf l‖)
    (j : Fin m) :
    (∑ i : Fin m, ‖helmholtzPML1D m h ω sCenter sHalf i j‖) ≤ 4 / h ^ 2 + ω ^ 2 := by
  have hinv_nonneg : 0 ≤ 1 / h ^ 2 := div_nonneg zero_le_one (sq_nonneg h)
  exact ((Finset.sum_le_sum fun i _ ↦ norm_helmholtzPML1D_apply_le hh ω hsCenter hsHalf i j).trans
    (sum_tridiag_indicator_le j (a := ω ^ 2) hinv_nonneg)).trans_eq (by ring)

/-- **Column $\ell_1$-norm estimate for `helmholtzPML1D` instantiated with `pmlStretch1D`**:
for any $h > 0$ and any grid and half-grid evaluation points, every column has $\ell_1$-norm
at most $4 / h^2 + \omega^2$. -/
theorem sum_norm_col_helmholtzPML1D_pmlStretch1D_le {m : ℕ} {h : ℝ} (hh : 0 < h)
    (δ ω C_pml : ℝ) (xCenter : Fin m → ℝ) (xHalf : Fin (m + 1) → ℝ) (j : Fin m) :
    (∑ i : Fin m,
      ‖helmholtzPML1D m h ω
        (fun i ↦ pmlStretch1D δ ω C_pml (xCenter i))
        (fun l ↦ pmlStretch1D δ ω C_pml (xHalf l)) i j‖) ≤
      4 / h ^ 2 + ω ^ 2 :=
  sum_norm_col_helmholtzPML1D_le hh ω
    (fun i ↦ norm_pmlStretch1D_ge_one δ ω C_pml (xCenter i))
    (fun l ↦ norm_pmlStretch1D_ge_one δ ω C_pml (xHalf l)) j

/-- **Fixed-$\mathtt{ppw}$ column $\ell_1$-norm scaling for `helmholtzPML1D`**: when
$\mathtt{ppw} = 2 \pi / (\omega h)$ with $\omega > 0$ and $h > 0$, every column has
$\ell_1$-norm bounded by $(\mathtt{ppw}^2 / \pi^2 + 1) \omega^2$. -/
theorem sum_norm_col_helmholtzPML1D_le_of_ppw {m : ℕ} {h ω ppw : ℝ} (hh : 0 < h) (hω : 0 < ω)
    (hppw : ppw = 2 * Real.pi / (ω * h)) {sCenter : Fin m → ℂ} {sHalf : Fin (m + 1) → ℂ}
    (hsCenter : ∀ i : Fin m, 1 ≤ ‖sCenter i‖) (hsHalf : ∀ l : Fin (m + 1), 1 ≤ ‖sHalf l‖)
    (j : Fin m) :
    (∑ i : Fin m, ‖helmholtzPML1D m h ω sCenter sHalf i j‖) ≤
      (ppw ^ 2 / Real.pi ^ 2 + 1) * ω ^ 2 := by
  have hbase := sum_norm_col_helmholtzPML1D_le hh ω hsCenter hsHalf j
  have hh_ne : h ≠ 0 := hh.ne'
  have hω_ne : ω ≠ 0 := hω.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have heq : 4 / h ^ 2 + ω ^ 2 = (ppw ^ 2 / Real.pi ^ 2 + 1) * ω ^ 2 := by
    rw [hppw]; field_simp; ring
  exact hbase.trans_eq heq

/-- **Single-step SpMV support propagation for `helmholtz1D`**: if $v$ vanishes outside grid radius
$R$ around $i_0$, then `helmholtz1D m h ω *ᵥ v` vanishes outside radius $R + 1$ around $i_0$. -/
theorem helmholtz1D_mulVec_eq_zero_of_natAbs_gt {m : ℕ} (h ω : ℝ) {v : Fin m → ℂ}
    {i₀ : Fin m} {R : ℕ} (hv : ∀ i : Fin m, R < Int.natAbs ((i : ℤ) - (i₀ : ℤ)) → v i = 0)
    (i : Fin m) (hi : R + 1 < Int.natAbs ((i : ℤ) - (i₀ : ℤ))) :
    (helmholtz1D m h ω *ᵥ v) i = 0 := by
  rw [← helmholtzPML1D_eq_helmholtz1D_of_one m h ω rfl rfl]
  exact helmholtzPML1D_mulVec_eq_zero_of_natAbs_gt h ω 1 1 hv i hi

/-- **Iterated SpMV support propagation for `helmholtz1D`**: after $k$ matrix-vector products,
`(helmholtz1D m h ω) ^ k *ᵥ v` vanishes outside grid radius $R + k$ around $i_0$. -/
theorem helmholtz1D_pow_mulVec_eq_zero_of_natAbs_gt {m : ℕ} (h ω : ℝ) {v : Fin m → ℂ}
    {i₀ : Fin m} {R : ℕ} (hv : ∀ i : Fin m, R < Int.natAbs ((i : ℤ) - (i₀ : ℤ)) → v i = 0)
    (k : ℕ) (i : Fin m) (hi : R + k < Int.natAbs ((i : ℤ) - (i₀ : ℤ))) :
    ((helmholtz1D m h ω) ^ k *ᵥ v) i = 0 := by
  rw [← helmholtzPML1D_eq_helmholtz1D_of_one m h ω rfl rfl]
  exact helmholtzPML1D_pow_mulVec_eq_zero_of_natAbs_gt h ω 1 1 hv k i hi

/-- **Column $\ell_1$-norm estimate for `helmholtz1D`**: for any $h > 0$ and column $j$,
$\sum_{i=0}^{m-1} |A_{i, j}| \le 4 / h^2 + \omega^2$. -/
theorem sum_norm_col_helmholtz1D_le {m : ℕ} {h : ℝ} (hh : 0 < h) (ω : ℝ) (j : Fin m) :
    (∑ i : Fin m, ‖helmholtz1D m h ω i j‖) ≤ 4 / h ^ 2 + ω ^ 2 := by
  rw [← helmholtzPML1D_eq_helmholtz1D_of_one m h ω rfl rfl]
  exact sum_norm_col_helmholtzPML1D_le hh ω (fun _ ↦ by simp) (fun _ ↦ by simp) j

end Helmholtz1D

/-! ### 3. Unitary DST-I Spectral Diagonalization and Concrete `Fin 2` Shifted Helmholtz Witness -/

section Witness

private lemma isUnit_diagonal_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℂ} :
    IsUnit (Matrix.diagonal d) ↔ ∀ k : ι, d k ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero,
    Finset.prod_ne_zero_iff]
  simp

private lemma isUnit_conj_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {X B : Matrix ι ι ℂ}
    (hX : IsUnit X) :
    IsUnit (X * B * X⁻¹) ↔ IsUnit B := by
  have hdetX : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hX
  have hdet : (X * B * X⁻¹).det = B.det := by
    calc (X * B * X⁻¹).det
        = X.det * B.det * (X⁻¹).det := by rw [Matrix.det_mul, Matrix.det_mul]
      _ = B.det * (X.det * (X⁻¹).det) := by ring
      _ = B.det * (X * X⁻¹).det := by rw [← Matrix.det_mul]
      _ = B.det := by rw [Matrix.mul_nonsing_inv X hdetX, Matrix.det_one, mul_one]
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, hdet]

/-- Complexified `m × m` orthonormal DST-I matrix `Q_m` viewed over `ℂ`. -/
noncomputable def dstOneComplex (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.dstOneMatrix m).map Complex.ofRealHom

/-- Definitional unfolding of `dstOneComplex`. -/
theorem dstOneComplex_def (m : ℕ) :
    dstOneComplex m = (Matrix.dstOneMatrix m).map Complex.ofRealHom := by
  simp only [dstOneComplex]

@[simp]
theorem dstOneComplex_mul_self (m : ℕ) : dstOneComplex m * dstOneComplex m = 1 := by
  rw [dstOneComplex_def, ← Matrix.map_mul, Matrix.dstOneMatrix_mul_self,
    Matrix.map_one Complex.ofRealHom (map_zero _) (map_one _)]

@[simp]
theorem dstOneComplex_conjTranspose (m : ℕ) : (dstOneComplex m)ᴴ = dstOneComplex m := by
  ext i j
  rw [dstOneComplex_def, Matrix.conjTranspose_apply, Matrix.map_apply, Matrix.map_apply]
  have hsym : Matrix.dstOneMatrix m j i = Matrix.dstOneMatrix m i j :=
    congr_fun (congr_fun (Matrix.isSymm_dstOneMatrix m) i) j
  simp only [Complex.ofRealHom_eq_coe, Complex.star_def, Complex.conj_ofReal, hsym]

/-- `dstOneComplex m` belongs to the complex unitary group `U(m)`. -/
theorem dstOneComplex_mem_unitaryGroup (m : ℕ) :
    dstOneComplex m ∈ Matrix.unitaryGroup (Fin m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  change dstOneComplex m * (dstOneComplex m)ᴴ = 1
  rw [dstOneComplex_conjTranspose, dstOneComplex_mul_self]

/-- `dstOneComplex m` is invertible (`IsUnit`). -/
theorem isUnit_dstOneComplex (m : ℕ) : IsUnit (dstOneComplex m) :=
  ⟨⟨dstOneComplex m, dstOneComplex m, dstOneComplex_mul_self m, dstOneComplex_mul_self m⟩, rfl⟩

@[simp]
theorem dstOneComplex_inv (m : ℕ) : (dstOneComplex m)⁻¹ = dstOneComplex m :=
  Matrix.inv_eq_right_inv (dstOneComplex_mul_self m)

@[simp]
theorem l2CondNumber_dstOneComplex (m : ℕ) [NeZero m] : (dstOneComplex m).l2CondNumber = 1 :=
  Matrix.l2CondNumber_eq_one_of_mem_unitaryGroup (dstOneComplex_mem_unitaryGroup m)

/-- Exact real `k`-th eigenvalue $\omega^2 - h^{-2} \lambda_k(T_m)$ of `helmholtz1D m h ω`. -/
noncomputable def helmholtz1DEig (m : ℕ) (h ω : ℝ) (k : Fin m) : ℝ :=
  ω ^ 2 - (1 / h ^ 2) * Matrix.poissonTridiagEig m k

/-- Definitional unfolding of `helmholtz1DEig`. -/
theorem helmholtz1DEig_def (m : ℕ) (h ω : ℝ) (k : Fin m) :
    helmholtz1DEig m h ω k = ω ^ 2 - (1 / h ^ 2) * Matrix.poissonTridiagEig m k := by
  simp only [helmholtz1DEig]

/-- **Exact DST-I unitary diagonalization of `helmholtz1D`**:
`helmholtz1D m h ω = Q_m * diagonal (helmholtz1DEig m h ω) * Q_m⁻¹`. -/
theorem helmholtz1D_eq_dstOneComplex_mul_diagonal (m : ℕ) (h ω : ℝ) :
    helmholtz1D m h ω =
      dstOneComplex m * Matrix.diagonal (fun k ↦ (helmholtz1DEig m h ω k : ℂ)) *
        (dstOneComplex m)⁻¹ := by
  have hlap : (Matrix.dirichletLaplacian1D m h).map Complex.ofReal =
      dstOneComplex m *
        Matrix.diagonal (fun k ↦ (((1 / h ^ 2) * Matrix.poissonTridiagEig m k : ℝ) : ℂ)) *
        dstOneComplex m := by
    change (Matrix.dirichletLaplacian1D m h).map Complex.ofRealHom = _
    rw [Matrix.dirichletLaplacian1D_eq_dstOneMatrix_mul_diagonal, Matrix.map_mul, Matrix.map_mul,
      ← dstOneComplex_def]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hid : ((ω ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) =
      dstOneComplex m * Matrix.diagonal (fun _ ↦ ((ω ^ 2 : ℝ) : ℂ)) * dstOneComplex m := by
    have hd : Matrix.diagonal (fun _ : Fin m ↦ ((ω ^ 2 : ℝ) : ℂ)) = ((ω ^ 2 : ℝ) : ℂ) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hd, mul_smul_comm, smul_mul_assoc, Matrix.mul_one, dstOneComplex_mul_self]
  rw [helmholtz1D_def, dstOneComplex_inv, hid, hlap, ← Matrix.sub_mul, ← Matrix.mul_sub]
  congr 2
  ext k j
  by_cases hkj : k = j
  · subst hkj; simp [helmholtz1DEig_def]
  · simp [Matrix.diagonal_apply_ne _ hkj]

/-- **Exact DST-I unitary diagonalization of `shiftedOperator (helmholtz1D m h ω) 1 ω s`**. -/
theorem shiftedOperator_helmholtz1D_one_eq_dstOneComplex_mul_diagonal (m : ℕ) (h ω s : ℝ) :
    shiftedOperator (helmholtz1D m h ω) 1 ω s =
      dstOneComplex m *
        Matrix.diagonal (fun k ↦
          (helmholtz1DEig m h ω k : ℂ) + Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) *
        (dstOneComplex m)⁻¹ := by
  have hshift : (Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) • (1 : Matrix (Fin m) (Fin m) ℂ) =
      dstOneComplex m *
        Matrix.diagonal (fun _ ↦ Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) *
        (dstOneComplex m)⁻¹ := by
    have hd : Matrix.diagonal (fun _ : Fin m ↦ Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) =
        (Complex.I * ((ω ^ 2 * s : ℝ) : ℂ)) • 1 := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [dstOneComplex_inv, hd, mul_smul_comm, smul_mul_assoc, Matrix.mul_one,
      dstOneComplex_mul_self]
  rw [shiftedOperator_def, helmholtz1D_eq_dstOneComplex_mul_diagonal, hshift, ← Matrix.add_mul,
    ← Matrix.mul_add, ← Matrix.diagonal_add]

/-- Concrete `2 × 2` complex-shifted 1D finite-difference Helmholtz operator
$A_s = A + i \omega^2 s I$ on `Fin 2` with $h = 1 / 3$, $\omega = 2$, and $s = 1 / 2$. -/
noncomputable def witnessShiftedHelmholtz1D : Matrix (Fin 2) (Fin 2) ℂ :=
  shiftedOperator (helmholtz1D 2 (1 / 3) 2) 1 2 (1 / 2)

/-- Definitional unfolding of `witnessShiftedHelmholtz1D`. -/
theorem witnessShiftedHelmholtz1D_def :
    witnessShiftedHelmholtz1D = shiftedOperator (helmholtz1D 2 (1 / 3) 2) 1 2 (1 / 2) := by
  simp only [witnessShiftedHelmholtz1D]

private noncomputable def witnessEig (k : Fin 2) : ℂ :=
  (helmholtz1DEig 2 (1 / 3) 2 k : ℂ) + 2 * Complex.I

private lemma witnessShiftedHelmholtz1D_eq_conj :
    witnessShiftedHelmholtz1D =
      dstOneComplex 2 * Matrix.diagonal witnessEig * (dstOneComplex 2)⁻¹ := by
  rw [witnessShiftedHelmholtz1D_def, shiftedOperator_helmholtz1D_one_eq_dstOneComplex_mul_diagonal]
  congr 2
  refine congrArg Matrix.diagonal (funext fun k ↦ ?_)
  dsimp [witnessEig]; norm_num; ring

private lemma im_witnessEig (k : Fin 2) : (witnessEig k).im = 2 := by simp [witnessEig]

/-- `witnessShiftedHelmholtz1D` admits an explicit nonzero DST-I eigenpair on `Fin 2`. -/
theorem exists_eigenpair_witnessShiftedHelmholtz1D :
    ∃ (v : Fin 2 → ℂ) (μ : ℂ), v ≠ 0 ∧ witnessShiftedHelmholtz1D *ᵥ v = μ • v := by
  let v : Fin 2 → ℂ := fun i ↦ dstOneComplex 2 i 0
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hmul : (dstOneComplex 2 * dstOneComplex 2) 0 0 = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj : dstOneComplex 2 j 0 = 0 := congr_fun hv0 j
      have hsym : dstOneComplex 2 0 j = dstOneComplex 2 j 0 := by
        have hs := congr_fun (congr_fun (Matrix.isSymm_dstOneMatrix 2) 0) j
        rw [Matrix.transpose_apply] at hs
        rw [dstOneComplex_def, Matrix.map_apply, Matrix.map_apply, hs.symm]
      rw [hsym, hj, mul_zero]
    rw [dstOneComplex_mul_self, Matrix.one_apply_eq] at hmul
    exact one_ne_zero hmul
  refine ⟨v, witnessEig 0, hv_ne, ?_⟩
  have hveq : v = dstOneComplex 2 *ᵥ Pi.single 0 1 := by ext i; simp [v, Matrix.mulVec_single]
  have hdiag : Matrix.diagonal witnessEig *ᵥ Pi.single 0 1 = witnessEig 0 • Pi.single 0 1 := by
    ext k
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]
  rw [witnessShiftedHelmholtz1D_eq_conj, dstOneComplex_inv, hveq, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (dstOneComplex 2 * Matrix.diagonal witnessEig), dstOneComplex_mul_self,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_smul]

/-- Every eigenpair of `witnessShiftedHelmholtz1D` has imaginary part $\mathrm{Im}(\mu) = 2 > 0$. -/
theorem im_eigenvalue_witnessShiftedHelmholtz1D {v : Fin 2 → ℂ} {μ : ℂ}
    (heig : witnessShiftedHelmholtz1D *ᵥ v = μ • v) (hv : v ≠ 0) :
    μ.im = 2 ∧ 0 < μ.im := by
  let y : Fin 2 → ℂ := dstOneComplex 2 *ᵥ v
  have hy_ne : y ≠ 0 := by
    intro hy0; apply hv
    calc v = (dstOneComplex 2 * dstOneComplex 2) *ᵥ v := by
            rw [dstOneComplex_mul_self, Matrix.one_mulVec]
      _ = dstOneComplex 2 *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hy_ne
  have hdy : Matrix.diagonal witnessEig *ᵥ y = μ • y := by
    have hconj : witnessShiftedHelmholtz1D =
        dstOneComplex 2 * Matrix.diagonal witnessEig * dstOneComplex 2 := by
      rw [witnessShiftedHelmholtz1D_eq_conj, dstOneComplex_inv]
    dsimp [y]
    rw [Matrix.mulVec_mulVec, ← Matrix.one_mul (Matrix.diagonal witnessEig * dstOneComplex 2),
      ← dstOneComplex_mul_self 2, Matrix.mul_assoc (dstOneComplex 2),
      ← Matrix.mul_assoc (dstOneComplex 2) (Matrix.diagonal witnessEig),
      ← Matrix.mulVec_mulVec, ← hconj, heig, Matrix.mulVec_smul]
  have hk_eq : witnessEig k * y k = μ * y k := by
    simpa [Matrix.mulVec_diagonal] using congr_fun hdy k
  have hμ : μ = witnessEig k := (mul_left_inj' hk).mp hk_eq.symm
  rw [hμ, im_witnessEig]
  exact ⟨rfl, by norm_num⟩

/-- `witnessShiftedHelmholtz1D` is invertible (`IsUnit`). -/
theorem isUnit_witnessShiftedHelmholtz1D : IsUnit witnessShiftedHelmholtz1D := by
  rw [witnessShiftedHelmholtz1D_eq_conj, isUnit_conj_iff (isUnit_dstOneComplex 2),
    isUnit_diagonal_iff]
  intro k hk0
  have him := congr_arg Complex.im hk0
  rw [im_witnessEig, Complex.zero_im] at him
  norm_num at him

/-- The fixed-point matrix $I - \exp(i A_s)$ at $t = 1$ for `witnessShiftedHelmholtz1D` is
invertible (`IsUnit`). -/
theorem isUnit_fixedPointMatrix_witnessShiftedHelmholtz1D :
    IsUnit (fixedPointMatrix witnessShiftedHelmholtz1D 1) :=
  isUnit_fixedPointMatrix_of_im_pos (isUnit_dstOneComplex 2) witnessShiftedHelmholtz1D_eq_conj
    zero_lt_one fun k ↦ by rw [im_witnessEig]; norm_num

/-- Concrete instantiation of the GMRES residual bounds (`sInf` polynomial bound and exponential
contraction $\exp(-2 n)$) on `witnessShiftedHelmholtz1D` at $t = 1$. -/
theorem gmres_residual_witnessShiftedHelmholtz1D (b v₀ : EuclideanSpace ℂ (Fin 2)) (n : ℕ) :
    let F := fixedPointMatrix witnessShiftedHelmholtz1D 1
    let lam : Fin 2 → ℂ := fun k ↦ (helmholtz1DEig 2 (1 / 3) 2 k : ℂ) + 2 * Complex.I
    ‖b - F.toEuclideanLin (F.gmresIterate b v₀ n)‖ ≤
        (dstOneComplex 2).l2CondNumber *
          sInf ((fun p : Polynomial ℂ ↦
            sSup (Set.range fun k : Fin 2 ↦
              ‖p.eval (1 - Complex.exp (Complex.I * (1 : ℂ) * lam k))‖)) ''
            Polynomial.residualPolySet ℂ n) *
          ‖b - F.toEuclideanLin v₀‖ ∧
      ‖b - F.toEuclideanLin (F.gmresIterate b v₀ n)‖ ≤
        Real.exp (-2 * (n : ℝ)) * ‖b - F.toEuclideanLin v₀‖ := by
  refine ⟨norm_sub_gmresIterate_fixedPointMatrix_le_sInf (isUnit_dstOneComplex 2)
    witnessShiftedHelmholtz1D_eq_conj 1 b v₀ n, ?_⟩
  have hexp := norm_sub_gmresIterate_fixedPointMatrix_le_exp (lamStar := 2)
    (isUnit_dstOneComplex 2) witnessShiftedHelmholtz1D_eq_conj zero_le_one
    (fun k ↦ by rw [im_witnessEig]) b v₀ n
  rw [l2CondNumber_dstOneComplex, one_mul, show -(n : ℝ) * 1 * 2 = -2 * (n : ℝ) by ring] at hexp
  exact hexp

/-- Concrete instantiation of exact inverse recovery and 2-step inner-GMRES termination for
`algPrecondExact` and `algPrecondGMRES` on `witnessShiftedHelmholtz1D` at $t = 1$. -/
theorem algPrecond_witnessShiftedHelmholtz1D (r : EuclideanSpace ℂ (Fin 2)) :
    (-Complex.I) • algPrecondExact witnessShiftedHelmholtz1D 1 r =
        witnessShiftedHelmholtz1D⁻¹.toEuclideanLin r ∧
      algPrecondExact witnessShiftedHelmholtz1D 1 r =
        Complex.I • witnessShiftedHelmholtz1D⁻¹.toEuclideanLin r ∧
      algPrecondGMRES witnessShiftedHelmholtz1D 1 2 r =
        algPrecondExact witnessShiftedHelmholtz1D 1 r := by
  have hsmul := smul_algPrecondExact_eq_inv isUnit_witnessShiftedHelmholtz1D
    isUnit_fixedPointMatrix_witnessShiftedHelmholtz1D r
  have hdiv := algPrecondExact_eq_smul_inv isUnit_witnessShiftedHelmholtz1D
    isUnit_fixedPointMatrix_witnessShiftedHelmholtz1D one_ne_zero r
  simp only [Complex.ofReal_one, mul_one, div_one] at hsmul hdiv
  exact ⟨hsmul, hdiv, algPrecondGMRES_eq_algPrecondExact_of_card_le
    isUnit_fixedPointMatrix_witnessShiftedHelmholtz1D (by simp) r⟩

end Witness

end Papers.arxiv_2506_03617
