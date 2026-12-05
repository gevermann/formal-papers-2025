module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Borui Miao, Yi Zhu, "Zero-energy Edge
   States of Tight-Binding Models for Generalized Honeycomb-Structured Materials",
   arXiv:2504.09565 (v2), https://arxiv.org/abs/2504.09565. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09565.TypeIZeroStates
public import Papers.arxiv_2504_09565.SpectralSplitting

/-!
# Type-I Linear Dirac-Cone Crossing near $k = 0$

Sign-definite product structure of the real Type-I zero-energy mode, nonvanishing off-diagonal
first-order perturbation matrix element $\langle \mathbf{u}^A, \widehat{H}_{\mathrm{I}}^{(1)}
\mathbf{u}^B \rangle \ne 0$, linear Dirac-cone splitting $E_{\mathrm{I},\pm}(k) = \pm
E_{\mathrm{I}}^{(1)} |k| + O(k^2)$ with $E_{\mathrm{I}}^{(1)} = \|\langle \mathbf{u}^A,
\widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^B \rangle\| > 0$ (`thm:CrossingCurveI`), and
concrete non-vacuity witness in Borui Miao and Yi Zhu, *Zero-energy Edge States of Tight-Binding
Models for Generalized Honeycomb-Structured Materials* (`arXiv:2504.09565v2`,
`Manuscript_rev2.tex`, Subsection 3.4, `L817–950`).

## Main declarations

* `Papers.«arxiv-2504.09565».typeI_zero_mode_prod_neg`: strict negativity
  $u_{6,n} u_{4,n+1} < 0$ for every $n \in \mathbb{Z}$.
* `Papers.«arxiv-2504.09565».inner_uA_hamIDeriv0_uA`,
  `Papers.«arxiv-2504.09565».inner_uB_hamIDeriv0_uB`,
  `Papers.«arxiv-2504.09565».inner_uA_hamIDeriv0_uB_ne_zero`: first-order perturbation matrix
  elements on the two-fold zero-mode basis.
* `Papers.«arxiv-2504.09565».thm_CrossingCurveI_of_basis`: linear crossing theorem with explicit
  slope $E_{\mathrm{I}}^{(1)} = \|\langle \mathbf{u}^A, \widehat{H}_{\mathrm{I}}^{(1)}
  \mathbf{u}^B \rangle\| > 0$.
* `Papers.«arxiv-2504.09565».thm_CrossingCurveI`: main linear crossing theorem near $k = 0$.
* `Papers.«arxiv-2504.09565».thm_CrossingCurveI_witness`: joint satisfiability witness at
  concrete hopping parameters.

## Source correspondence

Corresponds to `Manuscript_rev2.tex`, Subsection 3.4 (`L817–950`,
`\label{thm:CrossingCurveI}`, including the slope identity $E_{\mathrm{I}}^{(1)} = |\langle
\mathbf{u}^A, \widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^B \rangle|$ at `L944–947`).

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter Matrix Metric Topology
open scoped ENNReal InnerProduct InnerProductSpace lp

namespace Papers.arxiv_2504_09565

/-! ### 1. Transfer-matrix algebra and strict sign lemma `typeI_zero_mode_prod_neg` -/

private lemma neg_inv_matA2_mul_matA1_zero {b ε : ℝ} (hb : b ≠ 0) :
    -((matA2 b ε 0)⁻¹ * matA1 b ε 0) =
      Matrix.of ![![(((b + ε) / b - 1 : ℝ) : ℂ), ((((b + ε) / b) ^ 2 : ℝ) : ℂ)],
        ![-1, -(((b + ε) / b : ℝ) : ℂ)]] := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![(((b + ε) / b - 1 : ℝ) : ℂ), ((((b + ε) / b) ^ 2 : ℝ) : ℂ)],
      ![-1, -(((b + ε) / b : ℝ) : ℂ)]]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hmul : matA2 b ε 0 * (-M) = matA1 b ε 0 := by
    ext i j
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, matA2_def, matA1_def,
        Matrix.of_apply, mul_zero, Complex.exp_zero, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; field_simp [hbC]; ring
  calc -((matA2 b ε 0)⁻¹ * matA1 b ε 0)
      = -((matA2 b ε 0)⁻¹ * (matA2 b ε 0 * (-M))) := by rw [hmul]
    _ = -(((matA2 b ε 0)⁻¹ * matA2 b ε 0) * (-M)) := by rw [Matrix.mul_assoc]
    _ = M := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_matA2 hb ε 0), Matrix.one_mul, neg_neg]

private lemma neg_inv_matA5_mul_matA6_zero {b ε : ℝ} (hb : b ≠ 0) :
    -((matA5 b ε 0)⁻¹ * matA6 b ε 0) =
      Matrix.of ![![-(((b + ε) / b : ℝ) : ℂ), -1],
        ![((((b + ε) / b) ^ 2 : ℝ) : ℂ), (((b + ε) / b - 1 : ℝ) : ℂ)]] := by
  set M : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![-(((b + ε) / b : ℝ) : ℂ), -1],
      ![((((b + ε) / b) ^ 2 : ℝ) : ℂ), (((b + ε) / b - 1 : ℝ) : ℂ)]]
  have hbC : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb
  have hmul : matA5 b ε 0 * (-M) = matA6 b ε 0 := by
    ext i j
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
      rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl <;>
    · simp only [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply, matA5_def, matA6_def,
        Matrix.of_apply, mul_zero, Complex.exp_zero, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      push_cast; field_simp [hbC]; ring
  calc -((matA5 b ε 0)⁻¹ * matA6 b ε 0)
      = -((matA5 b ε 0)⁻¹ * (matA5 b ε 0 * (-M))) := by rw [hmul]
    _ = -(((matA5 b ε 0)⁻¹ * matA5 b ε 0) * (-M)) := by rw [Matrix.mul_assoc]
    _ = M := by rw [Matrix.nonsing_inv_mul _ (isUnit_det_matA5 hb ε 0), Matrix.one_mul, neg_neg]

private lemma prod_transfer_factor_eq {t f : ℝ} (ht : t ≠ 0) (hf : f ≠ 0)
    (hsum : f + f⁻¹ = -((t ^ 2 + t + 2) / t)) :
    ((t - 1) + t ^ 2 * f) * (t ^ 2 + (t - 1) * f) = f := by
  have h1 : t * (f ^ 2 + 1) + (t ^ 2 + t + 2) * f = 0 := by
    field_simp [ht, hf] at hsum; linarith
  have h2 : ((t - 1) + t ^ 2 * f) * (t ^ 2 + (t - 1) * f) - f =
      t * (t - 1) * (t * (f ^ 2 + 1) + (t ^ 2 + t + 2) * f) := by ring
  rw [h1, mul_zero] at h2
  linarith

private lemma pow_mulVec_eigvec {P : Matrix (Fin 2) (Fin 2) ℂ} {lam : ℂ} {v : Fin 2 → ℂ}
    (h : P *ᵥ v = lam • v) : ∀ m : ℕ, P ^ m *ᵥ v = lam ^ m • v
  | 0 => by simp
  | m + 1 => by
    rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, pow_mulVec_eigvec h m,
      smul_smul, mul_comm, ← pow_succ]

private lemma inv_mulVec_eigvec {P : Matrix (Fin 2) (Fin 2) ℂ} (hP : IsUnit P.det)
    {lam : ℂ} (hlam : lam ≠ 0) {v : Fin 2 → ℂ} (h : P *ᵥ v = lam • v) :
    P⁻¹ *ᵥ v = lam⁻¹ • v := by
  have h1 := congrArg (P⁻¹ *ᵥ ·) h
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul P hP, Matrix.one_mulVec,
    Matrix.mulVec_smul] at h1
  have h2 := congrArg (lam⁻¹ • ·) h1
  rw [smul_smul, inv_mul_cancel₀ hlam, one_smul] at h2
  exact h2.symm

private lemma typeI_zero_mode_pos_even_vec {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hc : 0 < c) (hbdP : 0 < bPlus + δPlus) (hδP : δPlus ≠ 0)
    {uA : EdgeState} (hdec : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c 0 (fun n j ↦ uA n j))
    {g₆ : ℝ} (huA_0 : uA 0 3 = (g₆ : ℂ))
    (huA_m1 : uA (-1) 5 = ((g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus : ℝ) : ℂ)) :
    ((matA1 bPlus δPlus 0)⁻¹ *ᵥ (matA1Tilde bPlus c 0 *ᵥ ![uA 0 3, uA (-1) 5]) =
      (g₆ : ℂ) • ![1, (f1I bPlus δPlus : ℂ)]) ∧
    (∀ m : ℕ, 1 ≤ m → ![uA (2 * (m : ℤ)) 3, uA (2 * (m : ℤ) - 1) 5] =
      ((g₆ * (lam1I bPlus δPlus) ^ m : ℝ) : ℂ) • ![1, (f1I bPlus δPlus : ℂ)]) := by
  have heP := thm_PMatrixEigV hbP hbdP hδP
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hbdPC : (bPlus : ℂ) + (δPlus : ℂ) ≠ 0 := by exact_mod_cast hbdP.ne'
  have hinitP : (matA1 bPlus δPlus 0)⁻¹ *ᵥ (matA1Tilde bPlus c 0 *ᵥ ![uA 0 3, uA (-1) 5]) =
      (g₆ : ℂ) • ![1, (f1I bPlus δPlus : ℂ)] := by
    rw [Matrix.mulVec_mulVec, matA1_inv_mul_matA1Tilde hbP.ne' hbdP.ne', huA_0, huA_m1]
    ext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp [Matrix.mulVec_diagonal]
    · simp only [Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.smul_apply, smul_eq_mul]
      push_cast; field_simp [hcC, hbdPC]
  refine ⟨hinitP, fun m hm ↦ ?_⟩
  rw [decoupled_prop_pos hbP.ne' hbdP.ne' hdec hm, hinitP, Matrix.mulVec_smul,
    pow_mulVec_eigvec heP.2.2.2.2.1 m, smul_smul]
  push_cast; ring_nf

private lemma typeI_zero_mode_neg_even_vec {bPlus δPlus bMinus δMinus c : ℝ}
    (hbM : 0 < bMinus) (hc : 0 < c) (hbdM : 0 < bMinus + δMinus) (hδM : δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2)
    {uA : EdgeState} (hdec : IsDecoupledZeroModeI bPlus δPlus bMinus δMinus c 0 (fun n j ↦ uA n j))
    {g₆ : ℝ} (huA_0 : uA 0 3 = (g₆ : ℂ))
    (huA_m1 : uA (-1) 5 = ((g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus : ℝ) : ℂ)) :
    let g₇ : ℝ := g₆ * (c / (bMinus + δMinus))
    ((matA6 bMinus δMinus 0)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![uA 0 3, uA (-1) 5]) =
      (g₇ : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)]) ∧
    (∀ m : ℕ, 1 ≤ m → ![uA (-2 * (m : ℤ)) 3, uA (-2 * (m : ℤ) - 1) 5] =
      ((g₇ * (lam1I bMinus δMinus) ^ m : ℝ) : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)]) := by
  intro g₇
  have heM := thm_PMatrixEigV hbM hbdM hδM
  have hfM_ne := f1I_ne_zero hbM hbdM hδM
  have hinitM : (matA6 bMinus δMinus 0)⁻¹ *ᵥ (matA6Tilde bMinus c *ᵥ ![uA 0 3, uA (-1) 5]) =
      (g₇ : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] := by
    rw [Matrix.mulVec_mulVec, matA6_inv_mul_matA6Tilde hbM.ne' hbdM.ne', huA_0, huA_m1]
    ext i; rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · simp only [g₇, Matrix.mulVec_diagonal, Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul,
        mul_one]
      push_cast; ring
    · simp only [g₇, Matrix.mulVec_diagonal, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        one_mul, Pi.smul_apply, smul_eq_mul]
      have hR : g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus =
          g₆ * (c / (bMinus + δMinus)) * (f1I bMinus δMinus)⁻¹ := by
        field_simp [hc.ne', hbdM.ne', hfM_ne]; linear_combination g₆ * hmatch
      exact_mod_cast hR
  have hlam2_ne : (lam2I bMinus δMinus : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by linarith [heM.2.2.2.1])
  have hinv_eig : (propMatI bMinus δMinus 0)⁻¹ *ᵥ ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] =
      (lam1I bMinus δMinus : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)] := by
    have h1 := inv_mulVec_eigvec (isUnit_det_propMatI hbM.ne' hbdM.ne' 0) hlam2_ne
      heM.2.2.2.2.2.1
    rw [heM.2.2.1] at h1
    simpa only [Complex.ofReal_inv, inv_inv] using h1
  refine ⟨hinitM, fun m hm ↦ ?_⟩
  rw [decoupled_prop_neg hbM.ne' hbdM.ne' hdec hm, hinitM, Matrix.mulVec_smul,
    pow_mulVec_eigvec hinv_eig m, smul_smul]
  push_cast; ring_nf

/-- Strict negativity of the real Type-I zero-mode nearest-neighbor product $u_{6,n} u_{4,n+1} < 0$
for all $n \in \mathbb{Z}$. -/
theorem typeI_zero_mode_prod_neg {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2)
    {uA : EdgeState} (huA_mem : uA ∈ kerISubA bPlus δPlus bMinus δMinus c 0)
    {g₆ : ℝ} (hg₆ : 0 < g₆) (huA_0 : uA 0 3 = (g₆ : ℂ))
    (huA_m1 : uA (-1) 5 = ((g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus : ℝ) : ℂ)) :
    ∀ n : ℤ, (uA n 5).re * (uA (n + 1) 3).re < 0 := by
  obtain ⟨hdec, _⟩ := (mem_kerISubA_iff_decoupled _ _ _ _ _ _ _).mp huA_mem
  have heP := thm_PMatrixEigV hbP hbdP hδP
  have heM := thm_PMatrixEigV hbM hbdM hδM
  have hfP_neg := f1I_neg hbP hbdP hδP
  have hfM_neg := f1I_neg hbM hbdM hδM
  obtain ⟨hinitP, hposP⟩ := typeI_zero_mode_pos_even_vec hbP hc hbdP hδP hdec huA_0 huA_m1
  obtain ⟨hinitM, hnegM⟩ := typeI_zero_mode_neg_even_vec hbM hc hbdM hδM hmatch hdec huA_0 huA_m1
  set g₇ : ℝ := g₆ * (c / (bMinus + δMinus))
  have hg₇ : 0 < g₇ := mul_pos hg₆ (div_pos hc hbdM)
  set tP : ℝ := (bPlus + δPlus) / bPlus
  set tM : ℝ := (bMinus + δMinus) / bMinus
  have htP : tP ≠ 0 := (div_pos hbdP hbP).ne'
  have htM : tM ≠ 0 := (div_pos hbdM hbM).ne'
  have hodd_pos : ∀ m : ℕ, 1 ≤ m →
      (uA (2 * (m : ℤ) - 1) 5).re * (uA (2 * (m : ℤ)) 3).re < 0 := fun m hm ↦ by
    have h0 := congrFun (hposP m hm) 0
    have h1 := congrFun (hposP m hm) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul, mul_one] at h0 h1
    rw [h0, h1, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq : 0 < (g₆ * (lam1I bPlus δPlus) ^ m) ^ 2 :=
      sq_pos_of_pos (mul_pos hg₆ (pow_pos heP.1 m))
    nlinarith
  have heven_pos : ∀ m : ℕ,
      (uA (2 * (m : ℤ)) 5).re * (uA (2 * (m : ℤ) + 1) 3).re < 0 := fun m ↦ by
    have h5 : uA (2 * (m : ℤ)) 5 =
        ((g₆ * (lam1I bPlus δPlus) ^ m * ((tP - 1) + tP ^ 2 * f1I bPlus δPlus) : ℝ) : ℂ) := by
      have hv : ![uA (2 * (m : ℤ)) 5, uA (2 * (m : ℤ)) 4] =
          -((matA2 bPlus δPlus 0)⁻¹ * matA1 bPlus δPlus 0) *ᵥ
            (((g₆ * (lam1I bPlus δPlus) ^ m : ℝ) : ℂ) • ![1, (f1I bPlus δPlus : ℂ)]) := by
        rcases m with _ | m
        · have hs := decoupled_step_zero hbP.ne' hdec
          have h1 := isUnit_det_matA1 hbP.ne' hbdP.ne' 0
          have hrep : matA1Tilde bPlus c 0 *ᵥ ![uA 0 3, uA (-1) 5] =
              matA1 bPlus δPlus 0 *ᵥ ((g₆ : ℂ) • ![1, (f1I bPlus δPlus : ℂ)]) := by
            rw [← hinitP, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1, Matrix.one_mulVec]
          rw [hrep] at hs
          simpa [Matrix.neg_mulVec, Matrix.mulVec_mulVec] using hs.symm
        · have hs := decoupled_step_even_pos hbP.ne' hdec (Nat.succ_pos m)
          rw [hposP (m + 1) (Nat.succ_pos m)] at hs
          simpa [Matrix.neg_mulVec, Matrix.mulVec_mulVec] using hs.symm
      have h0 := congrFun hv 0
      rw [neg_inv_matA2_mul_matA1_zero hbP.ne', Matrix.mulVec_smul] at h0
      simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one] at h0
      rw [h0]; dsimp only [tP]; push_cast; ring
    have h3 : uA (2 * (m : ℤ) + 1) 3 =
        ((g₆ * (lam1I bPlus δPlus) ^ (m + 1) * (tP ^ 2 + (tP - 1) * f1I bPlus δPlus) : ℝ) : ℂ) := by
      have hv := decoupled_step_odd_snd_inv hbP.ne' hbdP.ne' hdec m
      have hidx1 : 2 * (m : ℤ) + 2 = 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have hidx2 : 2 * (m : ℤ) + 1 = 2 * ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      have hpair : ![uA (2 * (m : ℤ) + 2) 3, uA (2 * (m : ℤ) + 1) 5] =
          ((g₆ * (lam1I bPlus δPlus) ^ (m + 1) : ℝ) : ℂ) • ![1, (f1I bPlus δPlus : ℂ)] := by
        rw [hidx1, hidx2]; exact hposP (m + 1) (Nat.succ_pos m)
      rw [hpair, Matrix.mulVec_mulVec, ← Matrix.neg_mulVec,
        neg_inv_matA5_mul_matA6_zero hbP.ne', Matrix.mulVec_smul] at hv
      have h1 := congrFun hv 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        mul_one] at h1
      rw [h1]; dsimp only [tP]; push_cast; ring
    rw [h5, h3, Complex.ofReal_re, Complex.ofReal_re]
    have hfac := prod_transfer_factor_eq htP hfP_neg.ne (f1I_add_inv hbP hbdP hδP)
    have hprod : g₆ * (lam1I bPlus δPlus) ^ m * ((tP - 1) + tP ^ 2 * f1I bPlus δPlus) *
        (g₆ * (lam1I bPlus δPlus) ^ (m + 1) * (tP ^ 2 + (tP - 1) * f1I bPlus δPlus)) =
        g₆ ^ 2 * (lam1I bPlus δPlus) ^ (2 * m + 1) * f1I bPlus δPlus := by
      calc _ = g₆ ^ 2 * (lam1I bPlus δPlus) ^ (2 * m + 1) *
              (((tP - 1) + tP ^ 2 * f1I bPlus δPlus) * (tP ^ 2 + (tP - 1) * f1I bPlus δPlus)) := by
            rw [show 2 * m + 1 = m + (m + 1) by omega, pow_add]; ring
        _ = _ := by rw [hfac]
    rw [hprod]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hg₆) (pow_pos heP.1 _)) hfP_neg
  have hodd_neg : ∀ m : ℕ, 1 ≤ m →
      (uA (-2 * (m : ℤ) - 1) 5).re * (uA (-2 * (m : ℤ)) 3).re < 0 := fun m hm ↦ by
    have h0 := congrFun (hnegM m hm) 0
    have h1 := congrFun (hnegM m hm) 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply,
      smul_eq_mul, mul_one] at h0 h1
    rw [h0, h1, Complex.ofReal_re, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsq : 0 < (g₇ * (lam1I bMinus δMinus) ^ m) ^ 2 :=
      sq_pos_of_pos (mul_pos hg₇ (pow_pos heM.1 m))
    have hinv_neg : (f1I bMinus δMinus)⁻¹ < 0 := inv_lt_zero.mpr hfM_neg
    nlinarith
  have heven_neg : ∀ m : ℕ,
      (uA (-2 * (m : ℤ) - 2) 5).re * (uA (-2 * (m : ℤ) - 1) 3).re < 0 := fun m ↦ by
    have h5 : uA (-2 * (m : ℤ) - 2) 5 =
        ((g₇ * (lam1I bMinus δMinus) ^ (m + 1) *
          ((tM - 1) + tM ^ 2 * (f1I bMinus δMinus)⁻¹) : ℝ) : ℂ) := by
      have hs := decoupled_back_step_even_nonpos hbM.ne' hbdM.ne' hdec m
      have h1 := isUnit_det_matA1 hbM.ne' hbdM.ne' 0
      have h2 := isUnit_det_matA2 hbM.ne' δMinus 0
      have hv : ![uA (-2 * (m : ℤ) - 2) 5, uA (-2 * (m : ℤ) - 2) 4] =
          -((matA2 bMinus δMinus 0)⁻¹ * matA1 bMinus δMinus 0) *ᵥ
            ![uA (-2 * (m : ℤ) - 2) 3, uA (-2 * (m : ℤ) - 3) 5] := by
        have ha : matA2 bMinus δMinus 0 *ᵥ ![uA (-2 * (m : ℤ) - 2) 5, uA (-2 * (m : ℤ) - 2) 4] =
            -(matA1 bMinus δMinus 0 *ᵥ ![uA (-2 * (m : ℤ) - 2) 3, uA (-2 * (m : ℤ) - 3) 5]) := by
          rw [← hs, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h1,
            Matrix.one_mulVec, neg_neg]
        rw [← Matrix.one_mulVec ![uA (-2 * (m : ℤ) - 2) 5, uA (-2 * (m : ℤ) - 2) 4],
          ← Matrix.nonsing_inv_mul _ h2, ← Matrix.mulVec_mulVec, ha, Matrix.mulVec_neg,
          Matrix.mulVec_mulVec, Matrix.neg_mulVec]
      have hidx1 : -2 * (m : ℤ) - 2 = -2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
      have hidx2 : -2 * (m : ℤ) - 3 = -2 * ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
      rw [hidx1, hidx2, hnegM (m + 1) (Nat.succ_pos m), neg_inv_matA2_mul_matA1_zero hbM.ne',
        Matrix.mulVec_smul] at hv
      have h0 := congrFun hv 0
      simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_one] at h0
      rw [← hidx1] at h0
      rw [h0]; dsimp only [tM]; push_cast; ring
    have h3 : uA (-2 * (m : ℤ) - 1) 3 =
        ((g₇ * (lam1I bMinus δMinus) ^ m *
          (tM ^ 2 + (tM - 1) * (f1I bMinus δMinus)⁻¹) : ℝ) : ℂ) := by
      have hv : ![uA (-2 * (m : ℤ) - 1) 4, uA (-2 * (m : ℤ) - 1) 3] =
          -((matA5 bMinus δMinus 0)⁻¹ * matA6 bMinus δMinus 0) *ᵥ
            (((g₇ * (lam1I bMinus δMinus) ^ m : ℝ) : ℂ) •
              ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)]) := by
        rcases m with _ | m
        · have hs := decoupled_back_step_neg_one hbM.ne' hdec
          have h6 := isUnit_det_matA6 hbM.ne' hbdM.ne' 0
          have hrep : matA6Tilde bMinus c *ᵥ ![uA 0 3, uA (-1) 5] =
              matA6 bMinus δMinus 0 *ᵥ ((g₇ : ℂ) • ![1, ((f1I bMinus δMinus)⁻¹ : ℂ)]) := by
            rw [← hinitM, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h6, Matrix.one_mulVec]
          rw [hrep] at hs
          simpa [Matrix.neg_mulVec, Matrix.mulVec_mulVec] using hs.symm
        · have hs := decoupled_back_step_even_neg hbM.ne' hdec (Nat.succ_pos m)
          rw [hnegM (m + 1) (Nat.succ_pos m)] at hs
          simpa [Matrix.neg_mulVec, Matrix.mulVec_mulVec] using hs.symm
      have h1 := congrFun hv 1
      rw [neg_inv_matA5_mul_matA6_zero hbM.ne', Matrix.mulVec_smul] at h1
      simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        mul_one] at h1
      rw [h1]; dsimp only [tM]; push_cast; ring
    rw [h5, h3, Complex.ofReal_re, Complex.ofReal_re]
    have hsumM : (f1I bMinus δMinus)⁻¹ + ((f1I bMinus δMinus)⁻¹)⁻¹ = -((tM ^ 2 + tM + 2) / tM) := by
      rw [inv_inv, add_comm]; exact f1I_add_inv hbM hbdM hδM
    have hfac := prod_transfer_factor_eq htM (inv_ne_zero hfM_neg.ne) hsumM
    have hprod : g₇ * (lam1I bMinus δMinus) ^ (m + 1) *
          ((tM - 1) + tM ^ 2 * (f1I bMinus δMinus)⁻¹) *
        (g₇ * (lam1I bMinus δMinus) ^ m * (tM ^ 2 + (tM - 1) * (f1I bMinus δMinus)⁻¹)) =
        g₇ ^ 2 * (lam1I bMinus δMinus) ^ (2 * m + 1) * (f1I bMinus δMinus)⁻¹ := by
      calc _ = g₇ ^ 2 * (lam1I bMinus δMinus) ^ (2 * m + 1) *
              (((tM - 1) + tM ^ 2 * (f1I bMinus δMinus)⁻¹) *
                (tM ^ 2 + (tM - 1) * (f1I bMinus δMinus)⁻¹)) := by
            rw [show 2 * m + 1 = (m + 1) + m by omega, pow_add]; ring
        _ = _ := by rw [hfac]
    rw [hprod]
    exact mul_neg_of_pos_of_neg (mul_pos (sq_pos_of_pos hg₇) (pow_pos heM.1 _))
      (inv_lt_zero.mpr hfM_neg)
  intro n
  by_cases hn0 : 0 ≤ n
  · rcases Nat.even_or_odd n.toNat with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hn : n = 2 * (m : ℤ) := by omega
      rw [hn]; exact heven_pos m
    · have hn : n = 2 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
      have hn1 : n + 1 = 2 * ((m + 1 : ℕ) : ℤ) := by omega
      rw [hn1, hn]; exact hodd_pos (m + 1) (Nat.succ_pos m)
  · by_cases hnm1 : n = -1
    · subst hnm1
      rw [neg_add_cancel, huA_m1, huA_0, Complex.ofReal_re, Complex.ofReal_re]
      have hpos : 0 < g₆ * ((bPlus + δPlus) / c) * g₆ :=
        mul_pos (mul_pos hg₆ (div_pos hbdP hc)) hg₆
      nlinarith
    · rcases Nat.even_or_odd (-n - 2).toNat with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hn : n = -2 * (m : ℤ) - 2 := by omega
        have hn1 : n + 1 = -2 * (m : ℤ) - 1 := by omega
        rw [hn1, hn]; exact heven_neg m
      · have hn : n = -2 * ((m + 1 : ℕ) : ℤ) - 1 := by omega
        have hn1 : n + 1 = -2 * ((m + 1 : ℕ) : ℤ) := by omega
        rw [hn1, hn]; exact hodd_neg (m + 1) (Nat.succ_pos m)

/-! ### 2. First-order perturbation matrix elements of $\widehat{H}_{\mathrm{I}}^{(1)}$ -/

/-- Vanishing diagonal perturbation matrix element $\langle \mathbf{u}^A,
\widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^A \rangle = 0$. -/
theorem inner_uA_hamIDeriv0_uA {bPlus δPlus bMinus δMinus c : ℝ} {uA : EdgeState}
    (huA : uA ∈ kerISubA bPlus δPlus bMinus δMinus c 0) :
    ⟪uA, hamIDeriv0 bPlus δPlus bMinus δMinus c uA⟫_ℂ = 0 := by
  have h012 := ((mem_kerISubA_iff _ _ _ _ _ _ _).mp huA).2
  have hz : ∀ n : ℤ, ⟪uA n, hamIDeriv0 bPlus δPlus bMinus δMinus c uA n⟫_ℂ = 0 := fun n ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    have hD := hamIDeriv0_apply bPlus δPlus bMinus δMinus c uA n
    simp [hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2, (h012 n).1, (h012 n).2.1, (h012 n).2.2,
      (h012 (n + 1)).1]
  rw [lp.inner_eq_tsum]; simp [hz]

/-- Vanishing diagonal perturbation matrix element $\langle \mathbf{u}^B,
\widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^B \rangle = 0$. -/
theorem inner_uB_hamIDeriv0_uB {bPlus δPlus bMinus δMinus c : ℝ} {uB : EdgeState}
    (huB : uB ∈ kerISubB bPlus δPlus bMinus δMinus c 0) :
    ⟪uB, hamIDeriv0 bPlus δPlus bMinus δMinus c uB⟫_ℂ = 0 := by
  have h345 := ((mem_kerISubB_iff _ _ _ _ _ _ _).mp huB).2
  have hz : ∀ n : ℤ, ⟪uB n, hamIDeriv0 bPlus δPlus bMinus δMinus c uB n⟫_ℂ = 0 := fun n ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    have hD := hamIDeriv0_apply bPlus δPlus bMinus δMinus c uB n
    simp [hD.1, hD.2.1, hD.2.2.1, (h345 n).1, (h345 n).2.1, (h345 n).2.2, (h345 (n - 1)).2.2]
  rw [lp.inner_eq_tsum]; simp [hz]

private def siteBasis0 (j : Fin 6) : EdgeState :=
  ⟨fun n ↦ if n = 0 then WithLp.toLp 2 (fun i : Fin 6 ↦ if i = j then (1 : ℂ) else 0) else 0, by
    change Memℓp _ 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
      have hn0 : n ≠ 0 := by simpa using hn
      simp [hn0]⟩

private lemma siteBasis0_apply (j : Fin 6) (n : ℤ) (i : Fin 6) :
    siteBasis0 j n i = if n = 0 ∧ i = j then 1 else 0 := by
  change (if n = 0 then WithLp.toLp 2 (fun i : Fin 6 ↦ if i = j then (1 : ℂ) else 0) else 0) i = _
  split_ifs <;> simp_all

private lemma siteBasis0_mem_kerISubA_zero {j : Fin 6} (hj : 3 ≤ j.1) :
    siteBasis0 j ∈ kerISubA 0 0 0 0 0 0 := by
  rw [mem_kerISubA_iff]
  refine ⟨?_, fun n ↦ ⟨?_, ?_, ?_⟩⟩
  · change hamI 0 0 0 0 0 0 (siteBasis0 j) = 0
    ext n i
    have hH := hamI_apply 0 0 0 0 0 0 (siteBasis0 j) n
    have hb0 : bI 0 0 n = 0 := by rw [bI_def]; split_ifs <;> rfl
    have hc0 : ∀ m : ℤ, cI 0 0 0 0 0 m = 0 := fun m ↦ by
      rw [cI_def, aI_def]; split_ifs <;> norm_num
    have hd0 : dI 0 0 0 0 n = 0 := by rw [dI_def]; split_ifs <;> norm_num
    simp only [lp.coeFn_zero, Pi.zero_apply, PiLp.zero_apply]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · simp [hH.1, hb0, hc0]
    · simp [hH.2.1, hb0, hd0]
    · simp [hH.2.2.1, hb0, hc0]
    · simp [hH.2.2.2.1, hb0, hc0]
    · simp [hH.2.2.2.2.1, hb0, hd0]
    · simp [hH.2.2.2.2.2, hb0, hc0]
  · rw [siteBasis0_apply]; split_ifs with h <;> [omega; rfl]
  · rw [siteBasis0_apply]; split_ifs with h <;> [omega; rfl]
  · rw [siteBasis0_apply]; split_ifs with h <;> [omega; rfl]

private lemma swapSublattice_zero_eq : swapSublattice 0 = 3 := by
  by_contra hne
  let u := siteBasis0 3
  have huB := ((mem_kerISubB_iff 0 0 0 0 0 0 _).mp (by
    simpa only [Complex.ofReal_zero] using typeITimeRev_mem_kerISubB 0 0 0 0 0 0
      (by simpa only [Complex.ofReal_zero] using
        siteBasis0_mem_kerISubA_zero (j := 3) (by omega)))).2
  have hv0 : typeITimeRev 0 u 0 0 = 0 := by
    rw [typeITimeRev_apply, siteBasis0_apply]; simp [hne]
  have hv_ne0 : ∀ n : ℤ, n ≠ 0 → ∀ i : Fin 6, typeITimeRev 0 u n i = 0 := fun n hn i ↦ by
    rw [typeITimeRev_apply, siteBasis0_apply]; simp [hn]
  have hH_zero : ∀ i : Fin 6, hamI 0 0 0 0 1 0 (typeITimeRev 0 u) (-1) i = 0 := fun i ↦ by
    have hH := hamI_apply 0 0 0 0 1 0 (typeITimeRev 0 u) (-1)
    have hb0 : bI 0 0 (-1) = 0 := by rw [bI_def]; split_ifs <;> rfl
    have hd0 : dI 0 0 0 0 (-1) = 0 := by rw [dI_def]; split_ifs <;> norm_num
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hH.1, hb0, (huB (-1 - 1)).2.2]; simp
    · rw [hH.2.1, hb0, hd0]; simp
    · rw [hH.2.2.1, hb0, neg_add_cancel, (huB 0).1]; simp
    · rw [hH.2.2.2.1, hb0, hv_ne0 (-1 - 1) (by omega)]; simp
    · rw [hH.2.2.2.2.1, hb0, hd0]; simp
    · rw [hH.2.2.2.2.2, hb0, neg_add_cancel, hv0]; simp
  have h1 := congrArg (fun x : EdgeState ↦ x (-1) (swapSublattice 2))
    (hamI_comm_typeITimeRev 0 0 0 0 1 0 u)
  rw [Complex.ofReal_zero, hH_zero, typeITimeRev_apply, swapSublattice_involutive,
    (hamI_apply 0 0 0 0 1 0 u (-1)).2.2.1] at h1
  have hb0 : bI 0 0 (-1) = 0 := by rw [bI_def]; split_ifs <;> rfl
  simp only [u, hb0, cI_neg_one, neg_add_cancel, siteBasis0_apply, and_self, ↓reduceIte] at h1
  norm_num at h1

private lemma swapSublattice_one_eq : swapSublattice 1 = 4 := by
  by_contra hne
  let u := siteBasis0 4
  have huB := ((mem_kerISubB_iff 0 0 0 0 0 0 _).mp (by
    simpa only [Complex.ofReal_zero] using typeITimeRev_mem_kerISubB 0 0 0 0 0 0
      (by simpa only [Complex.ofReal_zero] using
        siteBasis0_mem_kerISubA_zero (j := 4) (by omega)))).2
  have hv1 : typeITimeRev 0 u 0 1 = 0 := by
    rw [typeITimeRev_apply, siteBasis0_apply]; simp [hne]
  have hv_ne0 : ∀ n : ℤ, n ≠ 0 → ∀ i : Fin 6, typeITimeRev 0 u n i = 0 := fun n hn i ↦ by
    rw [typeITimeRev_apply, siteBasis0_apply]; simp [hn]
  have hH0 : ∀ i : Fin 6, hamI 0 1 0 0 0 0 (typeITimeRev 0 u) 0 i = 0 := fun i ↦ by
    have hH := hamI_apply 0 1 0 0 0 0 (typeITimeRev 0 u) 0
    have hb0 : bI 0 0 0 = 0 := by rw [bI_def]; split_ifs <;> rfl
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hH.1, hb0, zero_sub, (huB (-1)).2.2]; simp
    · rw [hH.2.1, hb0, (huB 0).2.1]; simp
    · rw [hH.2.2.1, hb0, zero_add, (huB 1).1]; simp
    · rw [hH.2.2.2.1, hb0, zero_sub, cI_neg_one]; simp
    · rw [hH.2.2.2.2.1, hb0, hv1]; simp
    · rw [hH.2.2.2.2.2, hb0, zero_add, hv_ne0 1 (by omega)]; simp
  have h1 := congrArg (fun x : EdgeState ↦ x 0 (swapSublattice 1))
    (hamI_comm_typeITimeRev 0 1 0 0 0 0 u)
  rw [Complex.ofReal_zero, hH0, typeITimeRev_apply, swapSublattice_involutive,
    (hamI_apply 0 1 0 0 0 0 u 0).2.1] at h1
  have hb0 : bI 0 0 0 = 0 := by rw [bI_def]; split_ifs <;> rfl
  simp only [u, hb0, dI_of_nonneg _ _ _ _ (le_refl 0), siteBasis0_apply, and_self,
    ↓reduceIte, mul_zero, Complex.exp_zero] at h1
  norm_num at h1

private lemma dI_pos {bPlus δPlus bMinus δMinus : ℝ}
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus) (n : ℤ) :
    0 < dI bPlus δPlus bMinus δMinus n := by
  rw [dI_def]; split_ifs <;> assumption

private lemma cI_pos {bPlus δPlus bMinus δMinus c : ℝ} (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus) (n : ℤ) :
    0 < cI bPlus δPlus bMinus δMinus c n := by
  by_cases hn0 : 0 ≤ n
  · rw [cI_of_nonneg _ _ _ _ _ hn0]; exact hbdP
  · by_cases hnm1 : n = -1
    · subst hnm1; rw [cI_neg_one]; exact hc
    · rw [cI_of_le_neg_two _ _ _ _ _ (by omega)]; exact hbdM

/-- Nonvanishing off-diagonal perturbation matrix element $\langle \mathbf{u}^A,
\widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^B \rangle \ne 0$. -/
theorem inner_uA_hamIDeriv0_uB_ne_zero {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2)
    {uA uB : EdgeState} (huA_mem : uA ∈ kerISubA bPlus δPlus bMinus δMinus c 0)
    (huB_eq : uB = typeITimeRev 0 uA) (huA_real : ∀ n j, (uA n j).im = 0)
    {g₆ : ℝ} (hg₆ : 0 < g₆) (huA_0 : uA 0 3 = (g₆ : ℂ))
    (huA_m1 : uA (-1) 5 = ((g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus : ℝ) : ℂ)) :
    ⟪uA, hamIDeriv0 bPlus δPlus bMinus δMinus c uB⟫_ℂ ≠ 0 := by
  have h012 := ((mem_kerISubA_iff _ _ _ _ _ _ _).mp huA_mem).2
  have hprod := typeI_zero_mode_prod_neg hbP hbM hc hbdP hbdM hδP hδM hmatch huA_mem hg₆
    huA_0 huA_m1
  have huA_ofReal : ∀ n j, uA n j = ((uA n j).re : ℂ) := fun n j ↦
    Complex.ext rfl (by simp [huA_real n j])
  have huB_0 : ∀ n, uB n 0 = ((uA n 3).re : ℂ) := fun n ↦ by
    rw [huB_eq, typeITimeRev_apply, swapSublattice_zero_eq]
    conv_lhs => rw [huA_ofReal n 3]
    simp
  have huB_1 : ∀ n, uB n 1 = ((uA n 4).re : ℂ) := fun n ↦ by
    rw [huB_eq, typeITimeRev_apply, swapSublattice_one_eq]
    conv_lhs => rw [huA_ofReal n 4]
    simp
  have hterm : ∀ n : ℤ,
      (⟪uA n, hamIDeriv0 bPlus δPlus bMinus δMinus c uB n⟫_ℂ).im =
        dI bPlus δPlus bMinus δMinus n * (uA n 4).re ^ 2 -
          cI bPlus δPlus bMinus δMinus c n * (uA n 5).re * (uA (n + 1) 3).re := fun n ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_six]
    have hD := hamIDeriv0_apply bPlus δPlus bMinus δMinus c uB n
    have h4 : (hamIDeriv0 bPlus δPlus bMinus δMinus c uB n 4) * star (uA n 4) =
        Complex.I * ((dI bPlus δPlus bMinus δMinus n * (uA n 4).re ^ 2 : ℝ) : ℂ) := by
      rw [hD.2.2.2.2.1, huB_1 n]
      conv_lhs => arg 2; rw [huA_ofReal n 4]
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have h5 : (hamIDeriv0 bPlus δPlus bMinus δMinus c uB n 5) * star (uA n 5) =
        Complex.I * (-(cI bPlus δPlus bMinus δMinus c n *
          (uA n 5).re * (uA (n + 1) 3).re : ℝ) : ℂ) := by
      rw [hD.2.2.2.2.2, huB_0 (n + 1)]
      conv_lhs => arg 2; rw [huA_ofReal n 5]
      simp only [Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    simp only [Pi.star_apply, (h012 n).1, (h012 n).2.1, (h012 n).2.2, hD.2.2.2.1, star_zero,
      mul_zero, zero_mul, zero_add, h4, h5]
    rw [← mul_add, ← Complex.ofReal_neg, ← Complex.ofReal_add, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hterm_pos : ∀ n : ℤ,
      0 < (⟪uA n, hamIDeriv0 bPlus δPlus bMinus δMinus c uB n⟫_ℂ).im := fun n ↦ by
    rw [hterm n]
    have hd : 0 ≤ dI bPlus δPlus bMinus δMinus n * (uA n 4).re ^ 2 :=
      mul_nonneg (dI_pos hbdP hbdM n).le (sq_nonneg _)
    have hc_prod : cI bPlus δPlus bMinus δMinus c n * (uA n 5).re * (uA (n + 1) 3).re < 0 := by
      rw [mul_assoc]
      exact mul_neg_of_pos_of_neg (cI_pos hc hbdP hbdM n) (hprod n)
    linarith
  have hsumC : Summable fun n : ℤ ↦ ⟪uA n, hamIDeriv0 bPlus δPlus bMinus δMinus c uB n⟫_ℂ :=
    lp.summable_inner uA (hamIDeriv0 bPlus δPlus bMinus δMinus c uB)
  have hsumIm : Summable fun n : ℤ ↦
      (⟪uA n, hamIDeriv0 bPlus δPlus bMinus δMinus c uB n⟫_ℂ).im :=
    (Complex.imCLM.hasSum
      (lp.hasSum_inner uA (hamIDeriv0 bPlus δPlus bMinus δMinus c uB))).summable
  have him_eq : (⟪uA, hamIDeriv0 bPlus δPlus bMinus δMinus c uB⟫_ℂ).im =
      ∑' n : ℤ, (⟪uA n, hamIDeriv0 bPlus δPlus bMinus δMinus c uB n⟫_ℂ).im := by
    rw [lp.inner_eq_tsum]
    exact Complex.imCLM.map_tsum hsumC
  have him_pos : 0 < (⟪uA, hamIDeriv0 bPlus δPlus bMinus δMinus c uB⟫_ℂ).im := by
    rw [him_eq]
    exact hsumIm.tsum_pos (fun n ↦ (hterm_pos n).le) 0 (hterm_pos 0)
  intro h0
  rw [h0, Complex.zero_im] at him_pos
  exact lt_irrefl 0 him_pos

/-! ### 3. Main Theorem `thm:CrossingCurveI` and Non-Vacuity Witness -/

/-- **Linear Dirac-cone crossing near $k = 0$ with explicit slope formula.**
Given the normalized real zero-mode basis $\mathbf{u}^A, \mathbf{u}^B$ of
$\ker \widehat{H}_{\mathrm{I}}(0)$, the asymptotic slope is
$E_{\mathrm{I}}^{(1)} = \|\langle \mathbf{u}^A, \widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^B
\rangle\| > 0$. -/
theorem thm_CrossingCurveI_of_basis {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hmatch : (bPlus + δPlus) * (bMinus + δMinus) * f1I bPlus δPlus * f1I bMinus δMinus = c ^ 2)
    {uA uB : EdgeState} (huA_mem : uA ∈ kerISubA bPlus δPlus bMinus δMinus c 0)
    (huB_eq : uB = typeITimeRev 0 uA) (huA_norm : ‖uA‖ = 1) (huB_norm : ‖uB‖ = 1)
    (huAB_orth : ⟪uA, uB⟫_ℂ = 0)
    (hKer_span : LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap =
      Submodule.span ℂ {uA, uB})
    (huA_real : ∀ n j, (uA n j).im = 0)
    {g₆ : ℝ} (hg₆ : 0 < g₆) (huA_0 : uA 0 3 = (g₆ : ℂ))
    (huA_m1 : uA (-1) 5 = ((g₆ * ((bPlus + δPlus) / c) * f1I bPlus δPlus : ℝ) : ℂ)) :
    let E₁ : ℝ := ‖⟪uA, hamIDeriv0 bPlus δPlus bMinus δMinus c uB⟫_ℂ‖
    0 < E₁ ∧ ∃ δ > 0, ∃ Eminus Eplus : ℝ → ℝ,
      (∀ k ∈ Metric.ball (0 : ℝ) δ,
        ∃ vminus vplus : EdgeState,
          vminus ≠ 0 ∧ vplus ≠ 0 ∧
          hamI bPlus δPlus bMinus δMinus c (k : ℂ) vminus = (Eminus k : ℂ) • vminus ∧
          hamI bPlus δPlus bMinus δMinus c (k : ℂ) vplus = (Eplus k : ℂ) • vplus) ∧
      (∀ k : ℝ, 0 < |k| → |k| < δ → Eminus k < 0 ∧ 0 < Eplus k) ∧
      (fun k : ℝ ↦ Eminus k - (-E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) ∧
      (fun k : ℝ ↦ Eplus k - (E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
  have huB_mem : uB ∈ kerISubB bPlus δPlus bMinus δMinus c 0 := by
    rw [huB_eq]
    simpa only [Complex.ofReal_zero] using typeITimeRev_mem_kerISubB bPlus δPlus bMinus δMinus c 0
      (by simpa only [Complex.ofReal_zero] using huA_mem)
  have hOff := inner_uA_hamIDeriv0_uB_ne_zero hbP hbM hc hbdP hbdM hδP hδM hmatch
    huA_mem huB_eq huA_real hg₆ huA_0 huA_m1
  exact ⟨norm_pos_iff.mpr hOff,
    linear_dirac_splitting_of_twofold_ker
      (hamI bPlus δPlus bMinus δMinus c) (hamIDeriv0 bPlus δPlus bMinus δMinus c) uA uB
      (analyticOnNhd_hamI bPlus δPlus bMinus δMinus c)
      (hasDerivAt_hamI_zero bPlus δPlus bMinus δMinus c)
      (isSelfAdjoint_hamI bPlus δPlus bMinus δMinus c)
      (isolated_zero_spectrum_hamI_zero_of_matching hbP hbM hc hbdP hbdM hδP hδM hmatch)
      hKer_span huA_norm huB_norm huAB_orth
      (inner_uA_hamIDeriv0_uA huA_mem) (inner_uB_hamIDeriv0_uB huB_mem) hOff⟩

/-- **Linear Dirac-cone crossing near $k = 0$ for Type-I interfaces.**
When $\widehat{H}_{\mathrm{I}}(0)$ has a two-fold zero eigenvalue, there exist $E_1 > 0$,
$\delta > 0$, and two real point-spectrum branches $E_-(k) < 0 < E_+(k)$ ($0 < |k| < \delta$)
with genuine nonzero eigenvectors satisfying $E_{\pm}(k) = \pm E_1 |k| + O(k^2)$ as $k \to 0$,
with slope $E_1 = \|\langle \mathbf{u}^A, \widehat{H}_{\mathrm{I}}^{(1)} \mathbf{u}^B
\rangle\|$. -/
theorem thm_CrossingCurveI {bPlus δPlus bMinus δMinus c : ℝ}
    (hbP : 0 < bPlus) (hbM : 0 < bMinus) (hc : 0 < c)
    (hbdP : 0 < bPlus + δPlus) (hbdM : 0 < bMinus + δMinus)
    (hδP : δPlus ≠ 0) (hδM : δMinus ≠ 0)
    (hker : Module.finrank ℂ
      (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap) = 2) :
    ∃ E₁ > 0, ∃ δ > 0, ∃ Eminus Eplus : ℝ → ℝ,
      (∀ k ∈ Metric.ball (0 : ℝ) δ,
        ∃ vminus vplus : EdgeState,
          vminus ≠ 0 ∧ vplus ≠ 0 ∧
          hamI bPlus δPlus bMinus δMinus c (k : ℂ) vminus = (Eminus k : ℂ) • vminus ∧
          hamI bPlus δPlus bMinus δMinus c (k : ℂ) vplus = (Eplus k : ℂ) • vplus) ∧
      (∀ k : ℝ, 0 < |k| → |k| < δ → Eminus k < 0 ∧ 0 < Eplus k) ∧
      (fun k : ℝ ↦ Eminus k - (-E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) ∧
      (fun k : ℝ ↦ Eplus k - (E₁ * |k|)) =O[𝓝 0] (fun k : ℝ ↦ k ^ 2) := by
  have hmatch := (thm_MatchingZero hbP hbM hc hbdP hbdM hδP hδM).mp hker
  obtain ⟨uA, uB, huA_mem, huB_eq, _, huA_norm, huB_norm, huAB_orth, hKer_span,
    huA_real, g₆, hg₆, huA_0, huA_m1⟩ :=
    exists_real_orthonormal_ker_hamI_zero hbP hbM hc hbdP hbdM hδP hδM hmatch
  exact ⟨‖⟪uA, hamIDeriv0 bPlus δPlus bMinus δMinus c uB⟫_ℂ‖,
    thm_CrossingCurveI_of_basis hbP hbM hc hbdP hbdM hδP hδM hmatch huA_mem huB_eq
      huA_norm huB_norm huAB_orth hKer_span huA_real hg₆ huA_0 huA_m1⟩

/-- Concrete non-vacuity witness showing all hypotheses of `thm_CrossingCurveI` are jointly
satisfiable at $(b_+, \delta_+, b_-, \delta_-, c) = (60, 30, 60, -30, c_{\mathrm{I}}^*)$. -/
theorem thm_CrossingCurveI_witness :
    ∃ bPlus δPlus bMinus δMinus c : ℝ,
      0 < bPlus ∧ 0 < bMinus ∧ 0 < c ∧ 0 < bPlus + δPlus ∧ 0 < bMinus + δMinus ∧
      δPlus ≠ 0 ∧ δMinus ≠ 0 ∧
      Module.finrank ℂ (LinearMap.ker (hamI bPlus δPlus bMinus δMinus c 0).toLinearMap) = 2 := by
  refine ⟨60, 30, 60, -30, cStarI 60 30 60 (-30), by norm_num, by norm_num, ?_,
    by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  · exact cStarI_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · have hc := cStarI_pos (bPlus := 60) (δPlus := 30) (bMinus := 60) (δMinus := -30)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact (thm_MatchingZero (by norm_num) (by norm_num) hc (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).mpr
      (cStarI_sq (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).symm

end Papers.arxiv_2504_09565

end
