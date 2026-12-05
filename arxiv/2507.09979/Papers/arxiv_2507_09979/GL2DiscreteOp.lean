module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2Eisenstein
public import Papers.arxiv_2507_09979.GL2Quotient

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeriesComplex
import Papers.arxiv_2507_09979.GL2BorelCosets
import Papers.arxiv_2507_09979.GL2ZDistribution

/-!
# Discrete $\mathrm{GL}_2(\mathbb{Z})$ Hecke Operators and Eisenstein Eigenfunction Identity

This module formalizes the finite-index Hecke operators $T_n$, the discrete Hecke--Baxter
operator $Q_s^{\mathrm{GL}_2(\mathbb{Z})}$, the spectral zeta factor
$\zeta^{\mathrm{GL}_2}(s \mid \gamma)$, and the eigenfunction identity for
$Q_s^{\mathrm{GL}_2(\mathbb{Z})}$ on spherical principal series $\mathrm{GL}_2$-Eisenstein
functions (`gl2Eisenstein`) from Section 4 of Anton A. Gerasimov, Dmitry R. Lebedev, and
Sergey V. Oblezin, *Global $\mathrm{GL}_2$ Hecke-Baxter operator* (`arXiv:2507.09979v2`).
All declarations are verified under standard Lean axioms. See `GL2ZDistribution` for the
Borel-quotient presentation of $\Phi_\gamma$ and the $\mathrm{GL}_2(\mathbb{Z})$-invariant
distribution $\phi^\vee_{\mathrm{GL}_2(\mathbb{Z})}$.

## Main declarations

- **Discrete Hecke operators $T_n$ and $Q_s^{\mathrm{GL}_2(\mathbb{Z})}$**:
  `HeckeBaxter.gl2HeckeOp`, `HeckeBaxter.gl2HeckeOp_const_one`,
  `HeckeBaxter.gl2HeckeOp_eq_sum_divisors`, `HeckeBaxter.gl2HeckeOp_gl2Z_mul`,
  `HeckeBaxter.gl2HeckeOp_mul_orthogonal`, `HeckeBaxter.gl2DiscreteOp`,
  `HeckeBaxter.gl2DiscreteOp_const_one`, `HeckeBaxter.gl2DiscreteOp_eq_tsum_gl2HeckeOp`,
  `HeckeBaxter.gl2DiscreteOp_gl2Z_mul`, `HeckeBaxter.gl2DiscreteOp_mul_orthogonal`.
- **Spectral zeta factor $\zeta^{\mathrm{GL}_2}(s \mid \gamma)$ and Eisenstein eigenfunction**:
  `HeckeBaxter.gl2ZetaGamma`, `HeckeBaxter.gl2ZetaGamma_swap`,
  `HeckeBaxter.gl2ZetaGamma_trivialRep`, `HeckeBaxter.gl2HeckeOp_gl2Eisenstein`,
  `HeckeBaxter.summable_gl2DiscreteOp_gl2Eisenstein`, `HeckeBaxter.gl2DiscreteOp_gl2Eisenstein`,
  `HeckeBaxter.gl2DiscreteOp_gl2Eisenstein_three_twoI_zero_ne_zero`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 4, eqs. `(4.4)` (`\label{HA2}`), `(4.12)`–`(4.16)` (`\label{HBZ0}`):
    `HeckeBaxter.gl2HeckeOp`, `HeckeBaxter.gl2HeckeOp_eq_sum_divisors`,
    `HeckeBaxter.gl2DiscreteOp`, `HeckeBaxter.gl2DiscreteOp_eq_tsum_gl2HeckeOp`.
  - Section 4, Proposition 4.1 (`\label{HBZ}`, `\label{Act456}`, `\label{CompGLzeta}`,
    lines 1719–1880): `HeckeBaxter.gl2ZetaGamma`, `HeckeBaxter.gl2HeckeOp_gl2Eisenstein`,
    `HeckeBaxter.summable_gl2DiscreteOp_gl2Eisenstein`,
    `HeckeBaxter.gl2DiscreteOp_gl2Eisenstein`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open Matrix
open scoped Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Discrete Hecke operators $T_n$ and $Q_s^{\mathrm{GL}_2(\mathbb{Z})}$ -/

/-- The index-`n` $\mathrm{GL}_2(\mathbb{Z})$ Hecke averaging operator $T_n$, summing left
translates over upper-triangular coset representatives of
$\mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{Mat}_2^{(n)}(\mathbb{Z})$. -/
def gl2HeckeOp (n : ℕ+) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  ∑ t : UpperTriRepIndex n, f (upperTriRepGL t * g)

/-- Function-level defining equation for `gl2HeckeOp`. -/
theorem gl2HeckeOp_def (n : ℕ+) (f : GL (Fin 2) ℝ → ℂ) :
    gl2HeckeOp n f = fun g ↦ ∑ t : UpperTriRepIndex n, f (upperTriRepGL t * g) := by rfl

/-- Pointwise evaluation of `gl2HeckeOp`. -/
@[simp]
theorem gl2HeckeOp_apply (n : ℕ+) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) :
    gl2HeckeOp n f g = ∑ t : UpperTriRepIndex n, f (upperTriRepGL t * g) := by rfl

/-- Action of `gl2HeckeOp n` on the constant function `1` yields the divisor sum $\sigma(n)$. -/
theorem gl2HeckeOp_const_one (n : ℕ+) (g : GL (Fin 2) ℝ) :
    gl2HeckeOp n (fun _ ↦ 1) g = ∑ d ∈ (n : ℕ).divisors, (d : ℂ) := by
  rw [gl2HeckeOp_apply, Finset.sum_const, Finset.card_univ, card_upperTriRepIndex, nsmul_one,
    Nat.cast_sum]

/-- Explicit divisor-and-residue sum formula for `gl2HeckeOp n` via `upperTriRepIndexEquiv n`. -/
theorem gl2HeckeOp_eq_sum_divisors (n : ℕ+) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) :
    gl2HeckeOp n f g =
      ∑ d : (n : ℕ).divisors, ∑ b : Fin d.1,
        f (upperTriRepGL ((upperTriRepIndexEquiv n).symm ⟨d, b⟩) * g) := by
  rw [gl2HeckeOp_apply, ← (upperTriRepIndexEquiv n).symm.sum_comp, Fintype.sum_sigma]

private lemma upperTriRepMat_mul_gl2Z_det_natAbs {n : ℕ+} (t : UpperTriRepIndex n)
    (δ : GL (Fin 2) ℤ) :
    (upperTriRepMat t * (δ : Matrix (Fin 2) (Fin 2) ℤ)).det.natAbs = n := by
  rw [Matrix.det_mul, Int.natAbs_mul, upperTriRepMat_det,
    ← Matrix.GeneralLinearGroup.val_det_apply, HeckeBaxter.int_unit_natAbs, mul_one,
    Int.natAbs_natCast]

private def upperTriRightAct (n : ℕ+) (δ : GL (Fin 2) ℤ) (t : UpperTriRepIndex n) :
    UpperTriRepIndex n :=
  (existsUnique_gl2Z_mul_upperTriRep n (upperTriRepMat t * (δ : Matrix (Fin 2) (Fin 2) ℤ))
    (upperTriRepMat_mul_gl2Z_det_natAbs t δ)).choose

private lemma upperTriRightAct_spec (n : ℕ+) (δ : GL (Fin 2) ℤ) (t : UpperTriRepIndex n) :
    ∃ γ : GL (Fin 2) ℤ,
      upperTriRepMat t * (δ : Matrix (Fin 2) (Fin 2) ℤ) =
        (γ : Matrix (Fin 2) (Fin 2) ℤ) * upperTriRepMat (upperTriRightAct n δ t) := by
  obtain ⟨γ, hγ, _⟩ := (existsUnique_gl2Z_mul_upperTriRep n
    (upperTriRepMat t * (δ : Matrix (Fin 2) (Fin 2) ℤ))
    (upperTriRepMat_mul_gl2Z_det_natAbs t δ)).choose_spec.1
  exact ⟨γ, hγ⟩

private lemma upperTriRightAct_eq_of {n : ℕ+} {δ : GL (Fin 2) ℤ} {t t' : UpperTriRepIndex n}
    {γ : GL (Fin 2) ℤ}
    (h : upperTriRepMat t * (δ : Matrix (Fin 2) (Fin 2) ℤ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ) * upperTriRepMat t') :
    upperTriRightAct n δ t = t' := by
  refine ((existsUnique_gl2Z_mul_upperTriRep n
    (upperTriRepMat t * (δ : Matrix (Fin 2) (Fin 2) ℤ))
    (upperTriRepMat_mul_gl2Z_det_natAbs t δ)).choose_spec.2 t' ⟨γ, h, fun γ₁ h₁ ↦ ?_⟩).symm
  have hδ := HeckeBaxter.gl2Z_cancel_left (h.symm.trans h₁)
  rw [← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul, upperTriRepMat_def] at hδ
  exact inv_mul_eq_one.mp (HeckeBaxter.upperTriRep_unique_aux t'.2.1 t'.2.2.1 t'.2.2.2.2
    t'.2.1 t'.2.2.1 t'.2.2.2.2 hδ).2.2.2

private lemma upperTriRightAct_one (n : ℕ+) (t : UpperTriRepIndex n) :
    upperTriRightAct n 1 t = t :=
  upperTriRightAct_eq_of (γ := 1) (by simp)

private lemma upperTriRightAct_mul (n : ℕ+) (δ₁ δ₂ : GL (Fin 2) ℤ) (t : UpperTriRepIndex n) :
    upperTriRightAct n (δ₁ * δ₂) t = upperTriRightAct n δ₂ (upperTriRightAct n δ₁ t) := by
  obtain ⟨γ₁, h₁⟩ := upperTriRightAct_spec n δ₁ t
  obtain ⟨γ₂, h₂⟩ := upperTriRightAct_spec n δ₂ (upperTriRightAct n δ₁ t)
  refine upperTriRightAct_eq_of (γ := γ₁ * γ₂) ?_
  rw [Matrix.GeneralLinearGroup.coe_mul, ← Matrix.mul_assoc, h₁, Matrix.mul_assoc, h₂,
    ← Matrix.mul_assoc, ← Matrix.GeneralLinearGroup.coe_mul]

private def upperTriRightPerm (n : ℕ+) (δ : GL (Fin 2) ℤ) : Equiv.Perm (UpperTriRepIndex n) where
  toFun := upperTriRightAct n δ
  invFun := upperTriRightAct n δ⁻¹
  left_inv t := by rw [← upperTriRightAct_mul, mul_inv_cancel, upperTriRightAct_one]
  right_inv t := by rw [← upperTriRightAct_mul, inv_mul_cancel, upperTriRightAct_one]

private lemma upperTriRepGL_mul_gl2Z {n : ℕ+} (t : UpperTriRepIndex n) (δ : GL (Fin 2) ℤ) :
    ∃ γ : GL (Fin 2) ℤ,
      upperTriRepGL t * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) δ =
        Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ *
          upperTriRepGL (upperTriRightPerm n δ t) := by
  obtain ⟨γ, hγ⟩ := upperTriRightAct_spec n δ t
  refine ⟨γ, ?_⟩
  rw [upperTriRepGL_def, upperTriRepGL_def, ← mat2StarToGL2R_gl2Z_coe δ,
    ← mat2StarToGL2R_gl2Z_coe γ, ← mat2StarToGL2R_mul, ← mat2StarToGL2R_mul]
  apply Units.ext
  simpa only [mat2StarToGL2R_coe, upperTriRightPerm, Equiv.coe_fn_mk] using
    congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X.map (Int.cast : ℤ → ℝ)) hγ

/-- The Hecke operator `gl2HeckeOp n` preserves left `GL (Fin 2) ℤ`-invariance. -/
theorem gl2HeckeOp_gl2Z_mul (n : ℕ+) {f : GL (Fin 2) ℝ → ℂ}
    (hf : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      f (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = f h)
    (δ : GL (Fin 2) ℤ) (g : GL (Fin 2) ℝ) :
    gl2HeckeOp n f (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) δ * g) =
      gl2HeckeOp n f g := by
  rw [gl2HeckeOp_apply, gl2HeckeOp_apply]
  conv_rhs => rw [← Equiv.sum_comp (upperTriRightPerm n δ) (fun t ↦ f (upperTriRepGL t * g))]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  obtain ⟨γ, hγ⟩ := upperTriRepGL_mul_gl2Z t δ
  rw [← mul_assoc, hγ, mul_assoc, hf]

/-- The Hecke operator `gl2HeckeOp n` preserves right `O₂(ℝ)`-invariance. -/
theorem gl2HeckeOp_mul_orthogonal (n : ℕ+) {f : GL (Fin 2) ℝ → ℂ}
    (hf : ∀ (h k : GL (Fin 2) ℝ),
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (h * k) = f h)
    (g k : GL (Fin 2) ℝ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    gl2HeckeOp n f (g * k) = gl2HeckeOp n f g := by
  rw [gl2HeckeOp_apply, gl2HeckeOp_apply]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [← mul_assoc, hf _ k hk]

/-- The discrete $\mathrm{GL}_2(\mathbb{Z})$ Hecke--Baxter operator
$Q_s^{\mathrm{GL}_2(\mathbb{Z})}$, summing $|\det \alpha|^{-(s + 1/2)} f(\alpha g)$ over
$\alpha \in \mathrm{GL}_2(\mathbb{Z}) \backslash \mathrm{Mat}_2^*(\mathbb{Z})$. -/
def gl2DiscreteOp (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  ∑' t : Mat2StarRepIndex,
    ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) * f (mat2StarRepGL t * g)

/-- Function-level defining equation for `gl2DiscreteOp`. -/
theorem gl2DiscreteOp_def (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) :
    gl2DiscreteOp s f = fun g ↦ ∑' t : Mat2StarRepIndex,
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) * f (mat2StarRepGL t * g) := by rfl

/-- Pointwise evaluation of `gl2DiscreteOp`. -/
@[simp] theorem gl2DiscreteOp_apply (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ) :
    gl2DiscreteOp s f g = ∑' t : Mat2StarRepIndex,
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) * f (mat2StarRepGL t * g) := by rfl

/-- Action of `gl2DiscreteOp s` on the constant function `1` recovers `gl2Zeta s`. -/
theorem gl2DiscreteOp_const_one (s : ℂ) (g : GL (Fin 2) ℝ) :
    gl2DiscreteOp s (fun _ ↦ 1) g = gl2Zeta s := by simp [gl2DiscreteOp_apply, gl2Zeta_def]

/-- Generating-series expansion $Q_s^{\mathrm{GL}_2(\mathbb{Z})} = \sum_{n=1}^\infty
n^{-(s + 1/2)} T_n$ when the representative series is summable. -/
theorem gl2DiscreteOp_eq_tsum_gl2HeckeOp (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (g : GL (Fin 2) ℝ)
    (hsum : Summable fun t : Mat2StarRepIndex ↦
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) * f (mat2StarRepGL t * g)) :
    gl2DiscreteOp s f g = ∑' n : ℕ+, (n : ℂ) ^ (-(s + 1 / 2)) * gl2HeckeOp n f g := by
  rw [gl2DiscreteOp_apply, ← mat2StarRepIndexEquivSigma.symm.tsum_eq]
  have hs_sig := mat2StarRepIndexEquivSigma.symm.summable_iff.mpr hsum
  dsimp only [Function.comp_def] at hs_sig; rw [hs_sig.tsum_sigma]
  refine tsum_congr fun n ↦ ?_
  rw [tsum_fintype, gl2HeckeOp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mat2StarRepGL_equivSigma_symm]
  change ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) * f (upperTriRepGL t * g) = _
  rw [t.2.2.2.1]

private def mat2StarRightPerm (δ : GL (Fin 2) ℤ) : Equiv.Perm Mat2StarRepIndex :=
  mat2StarRepIndexEquivSigma.trans <|
    (Equiv.sigmaCongrRight fun n ↦ upperTriRightPerm n δ).trans mat2StarRepIndexEquivSigma.symm

/-- The discrete Hecke--Baxter operator `gl2DiscreteOp s` preserves left
`GL (Fin 2) ℤ`-invariance. -/
theorem gl2DiscreteOp_gl2Z_mul (s : ℂ) {f : GL (Fin 2) ℝ → ℂ}
    (hf : ∀ (γ : GL (Fin 2) ℤ) (h : GL (Fin 2) ℝ),
      f (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) γ * h) = f h)
    (δ : GL (Fin 2) ℤ) (g : GL (Fin 2) ℝ) :
    gl2DiscreteOp s f (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) δ * g) =
      gl2DiscreteOp s f g := by
  rw [gl2DiscreteOp_apply, gl2DiscreteOp_apply]
  conv_rhs => rw [← (mat2StarRightPerm δ).tsum_eq]
  refine tsum_congr fun t ↦ ?_
  set x := mat2StarRepIndexEquivSigma t
  have hperm_eq : mat2StarRightPerm δ t =
      mat2StarRepIndexEquivSigma.symm ⟨x.1, upperTriRightPerm x.1 δ x.2⟩ := rfl
  have hdet_eq : (mat2StarRightPerm δ t).1.1 * (mat2StarRightPerm δ t).1.2.2 =
      t.1.1 * t.1.2.2 := by
    rw [hperm_eq]
    change (upperTriRightPerm x.1 δ x.2).1.1 * (upperTriRightPerm x.1 δ x.2).1.2.2 = _
    rw [(upperTriRightPerm x.1 δ x.2).2.2.2.1]; rfl
  have hgl_t : mat2StarRepGL t = upperTriRepGL x.2 := by
    rw [← mat2StarRepIndexEquivSigma.symm_apply_apply t, mat2StarRepGL_equivSigma_symm]
  have hgl_p : mat2StarRepGL (mat2StarRightPerm δ t) =
      upperTriRepGL (upperTriRightPerm x.1 δ x.2) := by
    rw [hperm_eq, mat2StarRepGL_equivSigma_symm]
  obtain ⟨γ, hγ⟩ := upperTriRepGL_mul_gl2Z x.2 δ
  rw [hdet_eq, hgl_t, hgl_p, ← mul_assoc, hγ, mul_assoc, hf]

/-- The discrete Hecke--Baxter operator `gl2DiscreteOp s` preserves right
`O₂(ℝ)`-invariance. -/
theorem gl2DiscreteOp_mul_orthogonal (s : ℂ) {f : GL (Fin 2) ℝ → ℂ}
    (hf : ∀ (h k : GL (Fin 2) ℝ),
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → f (h * k) = f h)
    (g k : GL (Fin 2) ℝ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    gl2DiscreteOp s f (g * k) = gl2DiscreteOp s f g := by
  rw [gl2DiscreteOp_apply, gl2DiscreteOp_apply]
  exact tsum_congr fun t ↦ by rw [← mul_assoc, hf _ k hk]

/-! ### 2. Spectral zeta factor $\zeta^{\mathrm{GL}_2}(s \mid \gamma)$ and Eisenstein eigenvalue -/

/-- The spectral $\mathrm{GL}_2(\mathbb{Z})$ zeta factor
$\zeta^{\mathrm{GL}_2}(s \mid \gamma) = \zeta(s - \imath \gamma_1)\,\zeta(s - \imath \gamma_2)$. -/
def gl2ZetaGamma (s γ₁ γ₂ : ℂ) : ℂ :=
  riemannZeta (s - Complex.I * γ₁) * riemannZeta (s - Complex.I * γ₂)

/-- Defining equation for `gl2ZetaGamma`. -/
theorem gl2ZetaGamma_def (s γ₁ γ₂ : ℂ) :
    gl2ZetaGamma s γ₁ γ₂ =
      riemannZeta (s - Complex.I * γ₁) * riemannZeta (s - Complex.I * γ₂) := by rfl

/-- Weyl permutation symmetry $\zeta^{\mathrm{GL}_2}(s \mid (\gamma_2, \gamma_1)) =
\zeta^{\mathrm{GL}_2}(s \mid (\gamma_1, \gamma_2))$. -/
theorem gl2ZetaGamma_swap (s γ₁ γ₂ : ℂ) :
    gl2ZetaGamma s γ₂ γ₁ = gl2ZetaGamma s γ₁ γ₂ := mul_comm _ _

/-- At the trivial representation parameters $(\gamma_1, \gamma_2) = (-\imath/2, \imath/2)$ and
$\mathrm{Re}(s) > 3/2$, `gl2ZetaGamma` specializes to `gl2Zeta s`. -/
theorem gl2ZetaGamma_trivialRep {s : ℂ} (hs : 3 / 2 < s.re) :
    gl2ZetaGamma s (-Complex.I / 2) (Complex.I / 2) = gl2Zeta s := by
  have h1 : s - Complex.I * (-Complex.I / 2) = s - 1 / 2 := by linear_combination Complex.I_sq / 2
  have h2 : s - Complex.I * (Complex.I / 2) = s + 1 / 2 := by linear_combination -Complex.I_sq / 2
  rw [gl2ZetaGamma_def, gl2Zeta_eq_riemannZeta_mul hs, h1, h2, mul_comm]

private def lowerTriBorelGL (q p : ℕ+) (r : Fin q) : GL (Fin 2) ℝ :=
  mat2StarToGL2R (Matrix.of ![![(q : ℤ), 0], ![(r : ℤ), (p : ℤ)]]) (by
    rw [Matrix.det_fin_two_of, zero_mul, sub_zero]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr q.ne_zero) (Nat.cast_ne_zero.mpr p.ne_zero))

private lemma sphericalInduced_lowerTriBorelGL_mul (γ₁ γ₂ : ℂ) (q p : ℕ+) (r : Fin q)
    (h : GL (Fin 2) ℝ) :
    sphericalInduced γ₁ γ₂ (lowerTriBorelGL q p r * h) =
      (q : ℂ) ^ (Complex.I * γ₁ - 1 / 2) * (p : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        sphericalInduced γ₁ γ₂ h := by
  have hb01 : (lowerTriBorelGL q p r : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
    simp [lowerTriBorelGL]
  rw [isInPrincipalSeries_sphericalInduced γ₁ γ₂ _ hb01 h, borelChar_def]
  simp [lowerTriBorelGL]

private lemma sphericalInduced_mat2StarBorelLeftEquiv (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    (t : Mat2StarRepIndex) (u : PrimitivePair) :
    let y := mat2StarBorelLeftEquiv (t, u)
    sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep u) *
        (mat2StarRepGL t * g)) =
      (y.1.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2) * (y.1.2.1 : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        sphericalInduced γ₁ γ₂
          (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) * g) := by
  intro y
  obtain ⟨b, hb⟩ := mat2StarBorelLeftEquiv_spec t u
  have hgl : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep u) * mat2StarRepGL t =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 *
        lowerTriBorelGL y.1.1 y.1.2.1 y.1.2.2 *
        Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) := by
    rw [mat2StarRepGL_def, lowerTriBorelGL,
      ← mat2StarToGL2R_gl2Z_coe (leftBorelRep u), ← mat2StarToGL2R_gl2Z_coe b.1,
      ← mat2StarToGL2R_gl2Z_coe (leftBorelRep y.2),
      ← mat2StarToGL2R_mul, ← mat2StarToGL2R_mul, ← mat2StarToGL2R_mul]
    apply Units.ext
    simpa only [mat2StarToGL2R_coe] using
      congrArg (fun X : Matrix (Fin 2) (Fin 2) ℤ ↦ X.map (Int.cast : ℤ → ℝ)) hb
  have hmul : Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep u) *
      (mat2StarRepGL t * g) =
      Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) b.1 *
        (lowerTriBorelGL y.1.1 y.1.2.1 y.1.2.2 *
          (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) * g)) := by
    rw [← mul_assoc, hgl, mul_assoc, mul_assoc]
  rw [hmul, sphericalInduced_borelGL2Z_mul, sphericalInduced_lowerTriBorelGL_mul]

private def primitivePairEquiv : PrimitivePair ≃ { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } where
  toFun u := ⟨u.1, (isPrimitiveRep_iff u.1.1 u.1.2).mpr u.2⟩
  invFun p := ⟨p.1, (isPrimitiveRep_iff p.1.1 p.1.2).mp p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma gl2Eisenstein_eq_tsum_leftBorelRep (γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ) :
    gl2Eisenstein γ₁ γ₂ g =
      ∑' u : PrimitivePair,
        sphericalInduced γ₁ γ₂
          (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep u) * g) := by
  rw [gl2Eisenstein_eq_tsum_sphericalInduced γ₁ γ₂ g
    (fun p ↦ leftBorelRep (primitivePairEquiv.symm p))
    (fun p ↦ ⟨leftBorelRep_zero_zero _, leftBorelRep_zero_one _⟩),
    ← primitivePairEquiv.tsum_eq]
  rfl

private lemma summable_leftBorelRep_sphericalInduced {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (g : GL (Fin 2) ℝ) :
    Summable fun u : PrimitivePair ↦
      sphericalInduced γ₁ γ₂
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep u) * g) := by
  rw [← primitivePairEquiv.symm.summable_iff]
  exact (summable_gl2EisensteinTerm γ₁ γ₂ hγ g).congr fun p ↦
    (sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm γ₁ γ₂ g
      (leftBorelRep (primitivePairEquiv.symm p))
      (leftBorelRep_zero_zero _) (leftBorelRep_zero_one _)).symm

private def upperTriBorelLeftEquiv1 (n : ℕ+) :
    UpperTriRepIndex n × PrimitivePair ≃
      { x : Mat2StarRepIndex × PrimitivePair // x.1.1.1 * x.1.1.2.2 = (n : ℕ) } where
  toFun := fun ⟨t, u⟩ ↦ ⟨(mat2StarRepIndexEquivSigma.symm ⟨n, t⟩, u), t.2.2.2.1⟩
  invFun := fun ⟨⟨t, u⟩, ht⟩ ↦ (⟨t.1, t.2.1, t.2.2.1, ht, t.2.2.2⟩, u)
  left_inv := fun ⟨_, _⟩ ↦ by ext <;> rfl
  right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> rfl

private def upperTriBorelLeftEquiv3 (n : ℕ+) :
    { y : (Σ q : ℕ+, ℕ+ × Fin q) × PrimitivePair //
        (y.1.1 : ℕ) * (y.1.2.1 : ℕ) = (n : ℕ) } ≃
      (Σ d : (n : ℕ).divisors, Fin d.1) × PrimitivePair where
  toFun := fun ⟨⟨⟨q, p, r⟩, u⟩, hqp⟩ ↦
    (⟨⟨q.1, Nat.mem_divisors.mpr ⟨⟨p.1, hqp.symm⟩, n.ne_zero⟩⟩, r⟩, u)
  invFun := fun ⟨⟨⟨d, hd⟩, r⟩, u⟩ ↦
    ⟨(⟨⟨d, Nat.pos_of_mem_divisors hd⟩,
        ⟨(n : ℕ) / d, Nat.div_pos (Nat.le_of_dvd n.pos (Nat.dvd_of_mem_divisors hd))
          (Nat.pos_of_mem_divisors hd)⟩, r⟩, u),
      Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)⟩
  left_inv := fun ⟨⟨⟨q, p, _⟩, _⟩, hqp⟩ ↦ by
    apply Subtype.ext; dsimp only at hqp ⊢
    exact Prod.ext (Sigma.ext rfl (heq_of_eq (Prod.ext
      (PNat.coe_injective (Nat.div_eq_of_eq_mul_right q.pos hqp.symm)) rfl))) rfl
  right_inv := fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

private def upperTriBorelLeftEquiv (n : ℕ+) :
    UpperTriRepIndex n × PrimitivePair ≃
      (Σ d : (n : ℕ).divisors, Fin d.1) × PrimitivePair :=
  (upperTriBorelLeftEquiv1 n).trans <|
    (mat2StarBorelLeftEquiv.subtypeEquiv fun x ↦ by
      rw [mat2StarBorelLeftEquiv_det x.1 x.2]).trans (upperTriBorelLeftEquiv3 n)

private lemma upperTriBorelLeftEquiv_fst_snd (n : ℕ+) (t : UpperTriRepIndex n)
    (u : PrimitivePair) :
    ((upperTriBorelLeftEquiv n (t, u)).1.1 : ℕ) =
        ((mat2StarBorelLeftEquiv (mat2StarRepIndexEquivSigma.symm ⟨n, t⟩, u)).1.1 : ℕ) ∧
      (upperTriBorelLeftEquiv n (t, u)).2 =
        (mat2StarBorelLeftEquiv (mat2StarRepIndexEquivSigma.symm ⟨n, t⟩, u)).2 := ⟨rfl, rfl⟩

/-- Eigenfunction identity for the finite-index Hecke operator $T_n$ on $\Phi_\gamma$:
for $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$, $T_n \Phi_\gamma =
\bigl(\sum_{d \mid n} d^{\imath \gamma_1 + 1/2} (n/d)^{\imath \gamma_2 + 1/2}\bigr) \Phi_\gamma$. -/
theorem gl2HeckeOp_gl2Eisenstein {γ₁ γ₂ : ℂ} (hγ : 1 < (γ₁ - γ₂).im)
    (n : ℕ+) (g : GL (Fin 2) ℝ) :
    gl2HeckeOp n (gl2Eisenstein γ₁ γ₂) g =
      (∑ d ∈ (n : ℕ).divisors,
        (d : ℂ) ^ (Complex.I * γ₁ + 1 / 2) *
          (((n : ℕ) / d : ℕ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) *
        gl2Eisenstein γ₁ γ₂ g := by
  set F : UpperTriRepIndex n × PrimitivePair → ℂ := fun ⟨t, u⟩ ↦
    sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep u) * (upperTriRepGL t * g))
  set G : (Σ d : (n : ℕ).divisors, Fin d.1) × PrimitivePair → ℂ := fun y ↦
    ((y.1.1.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
      (((n : ℕ) / y.1.1.1 : ℕ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) *
      sphericalInduced γ₁ γ₂
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) * g)
  have hFG : ∀ x, F x = G (upperTriBorelLeftEquiv n x) := fun ⟨t, u⟩ ↦ by
    set t' : Mat2StarRepIndex := mat2StarRepIndexEquivSigma.symm ⟨n, t⟩
    obtain ⟨hd, hu⟩ := upperTriBorelLeftEquiv_fst_snd n t u
    have hp_eq : (n : ℕ) / ((mat2StarBorelLeftEquiv (t', u)).1.1 : ℕ) =
        ((mat2StarBorelLeftEquiv (t', u)).1.2.1 : ℕ) :=
      Nat.div_eq_of_eq_mul_right (mat2StarBorelLeftEquiv (t', u)).1.1.pos
        ((mat2StarBorelLeftEquiv_det t' u).trans t.2.2.2.1).symm
    dsimp only [F, G]
    rw [hd, hu, hp_eq, ← mat2StarRepGL_equivSigma_symm ⟨n, t⟩,
      sphericalInduced_mat2StarBorelLeftEquiv γ₁ γ₂ g t' u]
  have hsum_u := summable_leftBorelRep_sphericalInduced hγ g
  have hsum_G : Summable G :=
    ((hasSum_fintype (fun s : Σ d : (n : ℕ).divisors, Fin d.1 ↦
      (s.1.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2) *
        (((n : ℕ) / s.1.1 : ℕ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2))).summable.norm.mul_of_nonneg
      hsum_u.norm (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded fun ⟨_, _⟩ ↦
      (norm_mul _ _).le
  have hsum_F : Summable F :=
    ((upperTriBorelLeftEquiv n).summable_iff.mpr hsum_G).congr fun x ↦ (hFG x).symm
  rw [gl2HeckeOp_apply, show (∑ t : UpperTriRepIndex n, gl2Eisenstein γ₁ γ₂ (upperTriRepGL t * g)) =
      ∑' x : UpperTriRepIndex n × PrimitivePair, F x by
    rw [hsum_F.tsum_prod, tsum_fintype]
    exact Finset.sum_congr rfl fun t _ ↦ gl2Eisenstein_eq_tsum_leftBorelRep γ₁ γ₂ _,
    show (∑' x, F x) = ∑' x, G (upperTriBorelLeftEquiv n x) from tsum_congr hFG,
    (upperTriBorelLeftEquiv n).tsum_eq, hsum_G.tsum_prod,
    gl2Eisenstein_eq_tsum_leftBorelRep γ₁ γ₂ g]
  simp only [G, tsum_mul_left, tsum_fintype, Fintype.sum_sigma, ← Finset.sum_mul]
  congr 1
  rw [← Finset.sum_coe_sort (n : ℕ).divisors (fun d ↦
    (d : ℂ) ^ (Complex.I * γ₁ + 1 / 2) * (((n : ℕ) / d : ℕ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  have hd_ne : (d.1 : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors d.2).ne'
  congr 1
  calc (d.1 : ℂ) * (d.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2)
      = (d.1 : ℂ) ^ (1 : ℂ) * (d.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2) := by rw [Complex.cpow_one]
    _ = (d.1 : ℂ) ^ (Complex.I * γ₁ + 1 / 2) := by
      rw [← Complex.cpow_add _ _ hd_ne]; congr 1; ring

private lemma summable_pnat_cpow {w : ℂ} (hw : 1 < w.re) :
    Summable (fun n : ℕ+ ↦ ‖(n : ℂ) ^ (-w)‖) := by
  refine ((Real.summable_one_div_nat_rpow.mpr hw).comp_injective PNat.coe_injective).congr
    fun n ↦ ?_
  dsimp [Function.comp_def]
  rw [Complex.norm_natCast_cpow_of_pos n.pos, Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg _),
    one_div]

private lemma tsum_pnat_cpow {w : ℂ} (hw : 1 < w.re) :
    ∑' n : ℕ+, (n : ℂ) ^ (-w) = riemannZeta w := by
  have hs : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ w) := Complex.summable_one_div_nat_cpow.mpr hw
  have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hw; linarith
  have h0 : (1 / ((0 : ℕ) : ℂ) ^ w) = 0 := by simp [Complex.zero_cpow hw_ne]
  have hpnat : ∑' n : ℕ+, 1 / ((n : ℕ) : ℂ) ^ w = ∑' n : ℕ, 1 / (n : ℂ) ^ w := by
    rw [hs.tsum_eq_zero_add, h0, zero_add]
    exact tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ 1 / (n : ℂ) ^ w)
  rw [zeta_eq_tsum_one_div_nat_cpow hw, ← hpnat]
  exact tsum_congr fun n ↦ by rw [one_div, Complex.cpow_neg]

private def discreteBorelTerm (s γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    (y : (Σ q : ℕ+, ℕ+ × Fin q) × PrimitivePair) : ℂ :=
  ((y.1.1 : ℂ) ^ (-(s - Complex.I * γ₁) - 1) * (y.1.2.1 : ℂ) ^ (-(s - Complex.I * γ₂))) *
    sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) * g)

private lemma discreteBorelTerm_eq (s γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    (x : Mat2StarRepIndex × PrimitivePair) :
    ((x.1.1.1 * x.1.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
        sphericalInduced γ₁ γ₂
          (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep x.2) *
            (mat2StarRepGL x.1 * g)) =
      discreteBorelTerm s γ₁ γ₂ g (mat2StarBorelLeftEquiv x) := by
  rcases x with ⟨t, u⟩
  rw [sphericalInduced_mat2StarBorelLeftEquiv γ₁ γ₂ g t u,
    ← mat2StarBorelLeftEquiv_det t u, Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  set y := mat2StarBorelLeftEquiv (t, u)
  have hq : (y.1.1 : ℂ) ^ (-(s + 1 / 2)) * (y.1.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2) =
      (y.1.1 : ℂ) ^ (-(s - Complex.I * γ₁) - 1) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr y.1.1.ne_zero)]; congr 1; ring
  have hp : (y.1.2.1 : ℂ) ^ (-(s + 1 / 2)) * (y.1.2.1 : ℂ) ^ (Complex.I * γ₂ + 1 / 2) =
      (y.1.2.1 : ℂ) ^ (-(s - Complex.I * γ₂)) := by
    rw [← Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr y.1.2.1.ne_zero)]; congr 1; ring
  dsimp [discreteBorelTerm]
  calc ((y.1.1 : ℂ) ^ (-(s + 1 / 2)) * (y.1.2.1 : ℂ) ^ (-(s + 1 / 2))) *
        ((y.1.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2) * (y.1.2.1 : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
          sphericalInduced γ₁ γ₂
            (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) * g))
      = ((y.1.1 : ℂ) ^ (-(s + 1 / 2)) * (y.1.1 : ℂ) ^ (Complex.I * γ₁ - 1 / 2)) *
          ((y.1.2.1 : ℂ) ^ (-(s + 1 / 2)) * (y.1.2.1 : ℂ) ^ (Complex.I * γ₂ + 1 / 2)) *
          sphericalInduced γ₁ γ₂
            (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep y.2) * g) := by ring
    _ = _ := by rw [hq, hp]

private lemma summable_discreteBorelFactor {s γ₁ γ₂ : ℂ}
    (h₁ : 1 < (s - Complex.I * γ₁).re) (h₂ : 1 < (s - Complex.I * γ₂).re) :
    Summable fun w : Σ q : ℕ+, ℕ+ × Fin q ↦
      (w.1 : ℂ) ^ (-(s - Complex.I * γ₁) - 1) * (w.2.1 : ℂ) ^ (-(s - Complex.I * γ₂)) := by
  set z₁ : ℂ := s - Complex.I * γ₁; set z₂ : ℂ := s - Complex.I * γ₂
  apply Summable.of_norm
  rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
  have hp_norm := summable_pnat_cpow h₂; have hq_norm := summable_pnat_cpow h₁
  have hpr : ∀ q : ℕ+, Summable fun pr : ℕ+ × Fin q ↦
      ‖(q : ℂ) ^ (-z₁ - 1) * (pr.1 : ℂ) ^ (-z₂)‖ := fun q ↦
    (hp_norm.mul_of_nonneg (hasSum_fintype (fun _ : Fin q ↦ ‖(q : ℂ) ^ (-z₁ - 1)‖)).summable
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).congr fun ⟨_, _⟩ ↦ by rw [norm_mul, mul_comm]
  refine ⟨hpr, (hq_norm.mul_left (∑' p : ℕ+, ‖(p : ℂ) ^ (-z₂)‖)).congr fun q ↦ ?_⟩
  rw [(hpr q).tsum_prod]
  simp_rw [norm_mul, tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, tsum_mul_left]
  rw [Complex.norm_natCast_cpow_of_pos q.pos, Complex.norm_natCast_cpow_of_pos q.pos]
  have hexp : (-z₁).re = 1 + (-z₁ - 1).re := by simp
  rw [hexp, Real.rpow_add (Nat.cast_pos.mpr q.pos), Real.rpow_one]; ring

private lemma summable_discreteBorelTerm {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (g : GL (Fin 2) ℝ) :
    Summable (discreteBorelTerm s γ₁ γ₂ g) :=
  (((summable_discreteBorelFactor h₁ h₂).norm).mul_of_nonneg
    (summable_leftBorelRep_sphericalInduced hγ g).norm
    (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)).of_norm_bounded fun ⟨_, _⟩ ↦
    (norm_mul _ _).le

private def discreteRawTerm (s γ₁ γ₂ : ℂ) (g : GL (Fin 2) ℝ)
    (x : Mat2StarRepIndex × PrimitivePair) : ℂ :=
  ((x.1.1.1 * x.1.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
    sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (leftBorelRep x.2) *
        (mat2StarRepGL x.1 * g))

private lemma summable_discreteRawTerm {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (g : GL (Fin 2) ℝ) :
    Summable (discreteRawTerm s γ₁ γ₂ g) := by
  rw [show discreteRawTerm s γ₁ γ₂ g =
    fun x ↦ discreteBorelTerm s γ₁ γ₂ g (mat2StarBorelLeftEquiv x) from
      funext (discreteBorelTerm_eq s γ₁ γ₂ g)]
  exact mat2StarBorelLeftEquiv.summable_iff.mpr (summable_discreteBorelTerm hγ h₁ h₂ g)

/-- Absolute summability of the discrete Hecke--Baxter series applied to `gl2Eisenstein γ₁ γ₂`
for `1 < (γ₁ - γ₂).im`, `1 < (s - I * γ₁).re`, and `1 < (s - I * γ₂).re`. -/
theorem summable_gl2DiscreteOp_gl2Eisenstein {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (g : GL (Fin 2) ℝ) :
    Summable fun t : Mat2StarRepIndex ↦
      ((t.1.1 * t.1.2.2 : ℕ) : ℂ) ^ (-(s + 1 / 2)) *
        gl2Eisenstein γ₁ γ₂ (mat2StarRepGL t * g) := by
  have hF_prod := (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mp
    (summable_discreteRawTerm hγ h₁ h₂ g).norm
  refine hF_prod.2.of_norm_bounded fun t ↦ ?_
  rw [gl2Eisenstein_eq_tsum_leftBorelRep γ₁ γ₂ (mat2StarRepGL t * g), ← tsum_mul_left]
  exact norm_tsum_le_tsum_norm (hF_prod.1 t)

/-- Eigenfunction identity for the discrete $\mathrm{GL}_2(\mathbb{Z})$ Hecke--Baxter operator on
$\mathrm{GL}_2$-Eisenstein functions:
$(Q_s^{\mathrm{GL}_2(\mathbb{Z})} \cdot \Phi_\gamma)(g) =
\zeta^{\mathrm{GL}_2}(s \mid \gamma)\,\Phi_\gamma(g)$. -/
theorem gl2DiscreteOp_gl2Eisenstein {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 1 < (s - Complex.I * γ₁).re)
    (h₂ : 1 < (s - Complex.I * γ₂).re) (g : GL (Fin 2) ℝ) :
    gl2DiscreteOp s (gl2Eisenstein γ₁ γ₂) g =
      gl2ZetaGamma s γ₁ γ₂ * gl2Eisenstein γ₁ γ₂ g := by
  have h1 : gl2DiscreteOp s (gl2Eisenstein γ₁ γ₂) g = ∑' x, discreteRawTerm s γ₁ γ₂ g x := by
    rw [gl2DiscreteOp_apply, (summable_discreteRawTerm hγ h₁ h₂ g).tsum_prod]
    exact tsum_congr fun t ↦ by
      rw [gl2Eisenstein_eq_tsum_leftBorelRep γ₁ γ₂ (mat2StarRepGL t * g), ← tsum_mul_left]; rfl
  rw [h1, show discreteRawTerm s γ₁ γ₂ g =
    fun x ↦ discreteBorelTerm s γ₁ γ₂ g (mat2StarBorelLeftEquiv x) from
      funext (discreteBorelTerm_eq s γ₁ γ₂ g),
    mat2StarBorelLeftEquiv.tsum_eq, (summable_discreteBorelTerm hγ h₁ h₂ g).tsum_prod]
  have hw_sum := summable_discreteBorelFactor h₁ h₂
  dsimp [discreteBorelTerm]; simp_rw [tsum_mul_left]
  rw [tsum_mul_right, gl2Eisenstein_eq_tsum_leftBorelRep γ₁ γ₂ g]; congr 1
  rw [hw_sum.tsum_sigma]
  have hfiber : ∀ q : ℕ+,
      (∑' pr : ℕ+ × Fin q,
        (q : ℂ) ^ (-(s - Complex.I * γ₁) - 1) * (pr.1 : ℂ) ^ (-(s - Complex.I * γ₂))) =
        (q : ℂ) ^ (-(s - Complex.I * γ₁)) * riemannZeta (s - Complex.I * γ₂) := fun q ↦ by
    rw [(hw_sum.sigma_factor q).tsum_prod]
    simp only [tsum_fintype, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [tsum_mul_left, tsum_mul_left, tsum_pnat_cpow h₂]
    have hq_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr q.ne_zero
    calc (q : ℂ) * ((q : ℂ) ^ (-(s - Complex.I * γ₁) - 1) * riemannZeta (s - Complex.I * γ₂))
        = ((q : ℂ) ^ (1 : ℂ) * (q : ℂ) ^ (-(s - Complex.I * γ₁) - 1)) *
            riemannZeta (s - Complex.I * γ₂) := by rw [Complex.cpow_one]; ring
      _ = (q : ℂ) ^ (-(s - Complex.I * γ₁)) * riemannZeta (s - Complex.I * γ₂) := by
          rw [← Complex.cpow_add _ _ hq_ne]; congr 2; ring
  simp_rw [hfiber, tsum_mul_right, tsum_pnat_cpow h₁, gl2ZetaGamma_def]

private lemma riemannZeta_ofReal_ne_zero_of_one_lt {x : ℝ} (hx : 1 < x) :
    riemannZeta (x : ℂ) ≠ 0 := by
  have hx_re : 1 < (x : ℂ).re := by simpa using hx
  have hs : Summable (fun n : ℕ ↦ (1 / (n : ℂ) ^ (x : ℂ))) :=
    Complex.summable_one_div_nat_cpow.mpr hx_re
  have hreal : ∀ n : ℕ, 0 ≤ (1 / (n : ℂ) ^ (x : ℂ)).re := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [Nat.cast_zero, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (by linarith))]
      simp
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n), one_div,
        ← Complex.ofReal_inv, Complex.ofReal_re]; positivity
  have hhas : HasSum (fun n : ℕ ↦ (1 / (n : ℂ) ^ (x : ℂ)).re)
      (∑' b : ℕ, 1 / (b : ℂ) ^ (x : ℂ)).re := by
    simpa [Function.comp_def, Complex.reCLM_apply] using
      hs.hasSum.map Complex.reCLM Complex.reCLM.continuous
  have hre_ge : 1 ≤ (riemannZeta (x : ℂ)).re := by
    rw [zeta_eq_tsum_one_div_nat_cpow hx_re, ← hhas.tsum_eq,
      ← (by simp : (1 / ((1 : ℕ) : ℂ) ^ (x : ℂ)).re = 1)]
    simpa using hhas.summable.sum_le_tsum {1} (fun n _ ↦ hreal n)
  intro h0; rw [h0, Complex.zero_re] at hre_ge; linarith

/-- Non-vacuity witness at `(s, γ₁, γ₂, g) = (3, 2 * I, 0, 1)`: all convergence hypotheses of
`gl2DiscreteOp_gl2Eisenstein` hold jointly and the resulting value is nonzero. -/
theorem gl2DiscreteOp_gl2Eisenstein_three_twoI_zero_ne_zero :
    1 < ((2 * Complex.I : ℂ) - 0).im ∧ 1 < ((3 : ℂ) - Complex.I * (2 * Complex.I)).re ∧
      1 < ((3 : ℂ) - Complex.I * 0).re ∧
      gl2DiscreteOp 3 (gl2Eisenstein (2 * Complex.I) 0) 1 ≠ 0 := by
  have hγ : 1 < ((2 * Complex.I : ℂ) - 0).im := by simp
  have h5 : (3 : ℂ) - Complex.I * (2 * Complex.I) = ((5 : ℝ) : ℂ) := by
    calc (3 : ℂ) - Complex.I * (2 * Complex.I) = 5 := by linear_combination -2 * Complex.I_sq
      _ = ((5 : ℝ) : ℂ) := by norm_num
  have h3 : (3 : ℂ) - Complex.I * 0 = ((3 : ℝ) : ℂ) := by simp
  have h₁ : 1 < ((3 : ℂ) - Complex.I * (2 * Complex.I)).re := by rw [h5]; norm_num
  have h₂ : 1 < ((3 : ℂ) - Complex.I * 0).re := by rw [h3]; norm_num
  refine ⟨hγ, h₁, h₂, ?_⟩
  rw [gl2DiscreteOp_gl2Eisenstein hγ h₁ h₂ 1, gl2ZetaGamma_def, h5, h3]
  exact mul_ne_zero (mul_ne_zero (riemannZeta_ofReal_ne_zero_of_one_lt (by norm_num))
    (riemannZeta_ofReal_ne_zero_of_one_lt (by norm_num))) gl2Eisenstein_ne_zero_of_imag

end HeckeBaxter
end Papers.arxiv_2507_09979
