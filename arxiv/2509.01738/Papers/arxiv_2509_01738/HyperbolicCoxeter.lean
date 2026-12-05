module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Fring, "A Calogero Model with root
   string representatives of infinite order Coxeter orbits", arXiv:2509.01738,
   https://arxiv.org/abs/2509.01738, DOI: https://doi.org/10.1088/1742-6596/3152/1/012001.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2509_01738.RootSystem

/-!
# Hyperbolic Coxeter Element, Spectral Power Decomposition, and Closed Orbits

Hyperbolic Coxeter element $\hat{\sigma} = \sigma_{-1}\sigma_2\sigma_0\sigma_1\sigma_3$ of the
extended $\mathbf{A}_3^{(1)}$ Lorentzian Weyl group, its unimodular root-coordinate matrix
$\hat{M} \in \mathrm{GL}_5(\mathbb{Z})$ and explicit integer inverse, characteristic polynomial
$X^5 - 3 X^3 - 3 X^2 + 1$ and five-term integer recurrence, nested-radical eigenvalues
$(\lambda_1, \lambda_2, \lambda_+, \lambda_-, \lambda_5)$ and infinite order of $\hat{\sigma}$,
spectral matrices $(M_1, M_1^*, M_+, M_-, M_5)$ with exact all-$k \in \mathbb{Z}$ power formula,
disproof and sharp repair of the odd-$k$ omission of $\lambda_5^k = (-1)^k$ in the printed closed
orbit formula, and explicit integer root-orbit formulas for $k = \pm 1, \pm 2$.

## Main declarations

- `hyperbolicCoxeter`, `hyperbolicCoxeterMat`,
  `hyperbolicCoxeterMatInv`, `hyperbolicCoxeterMatUnit`,
  `hypCoeff`, `hyperbolicCoxeter_zpow_rootComb`,
  `hyperbolicCoxeter_zpow_rootComb_eq_sum`: hyperbolic Coxeter element
  $\hat{\sigma}$, $\mathrm{GL}_5(\mathbb{Z})$ matrix $\hat{M}$, power coefficients
  $\hat{a}_{\nu\mu}(k)$, and root-lattice action.
- `hyperbolicCoxeterMat_charpoly`,
  `hyperbolicCoxeterMat_cayley_hamilton`, `hypCoeff_recurrence`,
  `kappaPlus`, `kappaMinus`, `hypLambda1`,
  `hypLambda2`, `hypLambdaPlus`, `hypLambdaMinus`,
  `hypLambda5`, `hyperbolicCoxeterMat_charpoly_map_complex`,
  `hypEigenval_injective`, `one_lt_hypLambdaPlus`,
  `hyperbolicCoxeter_zpow_eq_one_iff`,
  `not_isOfFinOrder_hyperbolicCoxeter`: characteristic polynomial, five-step
  recurrence, eigenvalues, pairwise distinctness, and infinite order of $\hat{\sigma}$.
- `kappa1`, `kappa2`, `kappa3`,
  `kappa4`, `tau1Plus`, `tau1Minus`,
  `tau2Plus`, `tau2Minus`, `tau3Plus`,
  `tau3Minus`, `tau4`, `tau5`,
  `hypMat1`, `hypMat1Conj`, `hypMatPlus`,
  `hypMatMinus`, `hypMat5`, `hypMat_sum_eq_one`,
  `hyperbolicCoxeterMatUnit_zpow_eq_spectral`,
  `hypCoeff_eq_spectral`: spectral matrices and exact power formula for all
  $k \in \mathbb{Z}$.
- `paperHypSpectralMat`, `paperHypOrbitClosed`,
  `hypSpectralMat`, `hypOrbitClosed`,
  `hyperbolicCoxeter_zpow_one_rootVec_ne_paperHypOrbitClosed`,
  `hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_of_even`,
  `hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_iff`,
  `hyperbolicCoxeter_zpow_rootVec_eq_hypOrbitClosed`,
  `hyperbolicCoxeter_zpow_neg_two_rootVec`,
  `hyperbolicCoxeter_zpow_neg_one_rootVec`,
  `hyperbolicCoxeter_rootVec`, `hyperbolicCoxeter_sq_rootVec`:
  odd-$k$ disproof, sharp repaired closed orbit formula, and $k = \pm 1, \pm 2$ integer formulas.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 2 (lines 213–304): hyperbolic Coxeter
  element `\label{Coxel}` (line 215), matrix power expansion (lines 219–228), characteristic
  polynomial and eigenvalues (lines 231–240), spectral coefficient decomposition (lines 243–288),
  displayed closed orbit formula (line 291), and small-power root formulas (lines 296–301).

## Formalization Notes

- **Erratum 2 (`AffineWeyl.tex`, line 291)**: Line 243 correctly writes the fifth spectral term of
  $\hat{a}(k)$ as $M_5 \lambda_5^k$ with $\lambda_5 = -1$, whereas the displayed closed orbit
  formula on line 291 omits $\lambda_5^k = (-1)^k$ on $M_5$. Line 291 as printed fails whenever
  $k$ is odd and $l \neq n$; at $k = 1$ and $\alpha_1 = (0, 0, 1, 0, 0) \in \Delta_{\mathbf{g}}$,
  it differs from $\hat{\sigma}(\alpha_1)$ by $\alpha_1 - \alpha_3 \neq 0$
  (`hyperbolicCoxeter_zpow_one_rootVec_ne_paperHypOrbitClosed`). Restoring
  $\lambda_5^k M_5 = (-1)^k M_5$ yields the exact closed orbit formula for all $k \in \mathbb{Z}$
  (`hyperbolicCoxeter_zpow_rootVec_eq_hypOrbitClosed`), while the printed formula
  holds for even $k$
  (`hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_of_even`). Minor slips
  also appear in lines 296–297 ($\beta_i$ written for $\alpha_i$) and line 300 (a stray $+$ inside
  $q + 4r - 3l + 4m - 3n$).
-/

@[expose] public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2509_01738

/-! ### Section 1: Hyperbolic Coxeter Element and Root-Coordinate Matrix -/

/-- The hyperbolic Coxeter element $\hat{\sigma} = \sigma_{-1}\sigma_2\sigma_0\sigma_1\sigma_3$
(`weylRefl 0 * weylRefl 3 * weylRefl 1 * weylRefl 2 * weylRefl 4`) on `Fin 6 → ℝ`. -/
def hyperbolicCoxeter : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  weylRefl 0 * weylRefl 3 * weylRefl 1 * weylRefl 2 * weylRefl 4
/-- Definitional unfolding of `hyperbolicCoxeter`. -/
theorem hyperbolicCoxeter_def : hyperbolicCoxeter =
    weylRefl 0 * weylRefl 3 * weylRefl 1 * weylRefl 2 * weylRefl 4 := rfl

/-- Pointwise evaluation of `hyperbolicCoxeter` as five reflections. -/
@[simp] theorem hyperbolicCoxeter_apply (x : Fin 6 → ℝ) : hyperbolicCoxeter x =
    weylRefl 0 (weylRefl 3 (weylRefl 1 (weylRefl 2 (weylRefl 4 x)))) := by
  rw [hyperbolicCoxeter_def]; simp only [mul_apply_eq_comp]

/-- `LinearEquiv.symm` inverse of `hyperbolicCoxeter`. -/
@[simp] theorem hyperbolicCoxeter_symm : hyperbolicCoxeter.symm =
    weylRefl 4 * weylRefl 2 * weylRefl 1 * weylRefl 3 * weylRefl 0 := by
  ext x j
  have h : hyperbolicCoxeter
      (weylRefl 4 (weylRefl 2 (weylRefl 1 (weylRefl 3 (weylRefl 0 x))))) = x := by simp
  have hinv := congrArg (fun v ↦ (hyperbolicCoxeter⁻¹) v) h.symm
  rw [← mul_apply_eq_comp, inv_mul_cancel] at hinv
  simpa [LinearEquiv.coe_inv, mul_apply_eq_comp] using congrFun hinv j

/-- Group inverse of `hyperbolicCoxeter` as the reversed reflection product. -/
theorem hyperbolicCoxeter_inv : hyperbolicCoxeter⁻¹ =
    weylRefl 4 * weylRefl 2 * weylRefl 1 * weylRefl 3 * weylRefl 0 := hyperbolicCoxeter_symm

/-- `hyperbolicCoxeter` belongs to `hyperbolicWeylSubgroup`. -/
theorem hyperbolicCoxeter_mem_hyperbolicWeylSubgroup :
    hyperbolicCoxeter ∈ hyperbolicWeylSubgroup := by
  rw [hyperbolicCoxeter_def]
  exact mul_mem (mul_mem (mul_mem (mul_mem (weylRefl_mem_hyperbolicWeylSubgroup 0)
    (weylRefl_mem_hyperbolicWeylSubgroup 3)) (weylRefl_mem_hyperbolicWeylSubgroup 1))
    (weylRefl_mem_hyperbolicWeylSubgroup 2)) (weylRefl_mem_hyperbolicWeylSubgroup 4)

/-- Every integer power `hyperbolicCoxeter ^ k` belongs to `hyperbolicWeylSubgroup`. -/
theorem hyperbolicCoxeter_zpow_mem_hyperbolicWeylSubgroup (k : ℤ) :
    hyperbolicCoxeter ^ k ∈ hyperbolicWeylSubgroup :=
  zpow_mem hyperbolicCoxeter_mem_hyperbolicWeylSubgroup k

/-- `hyperbolicCoxeter` preserves `lorentzForm`. -/
theorem lorentzForm_hyperbolicCoxeter (x y : Fin 6 → ℝ) :
    lorentzForm (hyperbolicCoxeter x) (hyperbolicCoxeter y) = lorentzForm x y :=
  lorentzForm_apply_of_mem_hyperbolicWeylSubgroup hyperbolicCoxeter_mem_hyperbolicWeylSubgroup x y

/-- Every integer power `hyperbolicCoxeter ^ k` preserves `lorentzForm`. -/
@[simp high] theorem lorentzForm_hyperbolicCoxeter_zpow (k : ℤ) (x y : Fin 6 → ℝ) :
    lorentzForm ((hyperbolicCoxeter ^ k) x) ((hyperbolicCoxeter ^ k) y) = lorentzForm x y :=
  lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
    (hyperbolicCoxeter_zpow_mem_hyperbolicWeylSubgroup k) x y

/-- `extRealRoots` is invariant under every integer power of `hyperbolicCoxeter`. -/
theorem mem_extRealRoots_hyperbolicCoxeter_zpow (k : ℤ) {α : Fin 6 → ℝ} (hα : α ∈ extRealRoots) :
    (hyperbolicCoxeter ^ k) α ∈ extRealRoots :=
  mem_extRealRoots_of_mem_hyperbolicWeylSubgroup
    (hyperbolicCoxeter_zpow_mem_hyperbolicWeylSubgroup k) hα

/-- The $5 \times 5$ integer matrix $\hat{M}$ representing `hyperbolicCoxeter` in
the simple-root coordinates $(q, r, l, m, n)$ of $(\alpha_{-1}, \alpha_0, \alpha_1, \alpha_2,
\alpha_3)$. -/
def hyperbolicCoxeterMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 1, -1, 2, -1; 1, 1, -1, 2, -1; 0, 1, -1, 1, 0; 0, 2, -1, 1, -1; 0, 1, 0, 1, -1]
/-- Definitional unfolding of `hyperbolicCoxeterMat`. -/
theorem hyperbolicCoxeterMat_def : hyperbolicCoxeterMat =
    !![0, 1, -1, 2, -1; 1, 1, -1, 2, -1; 0, 1, -1, 1, 0; 0, 2, -1, 1, -1; 0, 1, 0, 1, -1] := rfl

/-- Explicit $5 \times 5$ integer inverse matrix $\hat{M}^{-1}$ of `hyperbolicCoxeterMat`. -/
def hyperbolicCoxeterMatInv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 1, 0, 0, 0; -1, 0, 1, 0, 1; -1, 0, 1, -1, 2; 0, 0, 1, -1, 1; -1, 0, 2, -1, 1]
/-- Definitional unfolding of `hyperbolicCoxeterMatInv`. -/
theorem hyperbolicCoxeterMatInv_def : hyperbolicCoxeterMatInv =
    !![-1, 1, 0, 0, 0; -1, 0, 1, 0, 1; -1, 0, 1, -1, 2; 0, 0, 1, -1, 1; -1, 0, 2, -1, 1] := rfl

/-- Right-inverse identity $\hat{M} \hat{M}^{-1} = I_5$ over $\mathbb{Z}$. -/
@[simp] theorem hyperbolicCoxeterMat_mul_inv :
    hyperbolicCoxeterMat * hyperbolicCoxeterMatInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hyperbolicCoxeterMat_def, hyperbolicCoxeterMatInv_def, Matrix.mul_apply,
      Fin.sum_univ_five]

/-- Left-inverse identity $\hat{M}^{-1} \hat{M} = I_5$ over $\mathbb{Z}$. -/
@[simp] theorem hyperbolicCoxeterMatInv_mul :
    hyperbolicCoxeterMatInv * hyperbolicCoxeterMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [hyperbolicCoxeterMat_def, hyperbolicCoxeterMatInv_def, Matrix.mul_apply,
      Fin.sum_univ_five]

/-- `hyperbolicCoxeterMat` bundled as a unit in
$(\mathrm{Matrix}\;(\mathrm{Fin}\;5)\;(\mathrm{Fin}\;5)\;\mathbb{Z})^\times$. -/
def hyperbolicCoxeterMatUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ :=
  ⟨hyperbolicCoxeterMat, hyperbolicCoxeterMatInv,
    hyperbolicCoxeterMat_mul_inv, hyperbolicCoxeterMatInv_mul⟩
/-- Definitional unfolding of `hyperbolicCoxeterMatUnit`. -/
theorem hyperbolicCoxeterMatUnit_def : hyperbolicCoxeterMatUnit =
    ⟨hyperbolicCoxeterMat, hyperbolicCoxeterMatInv,
      hyperbolicCoxeterMat_mul_inv, hyperbolicCoxeterMatInv_mul⟩ := rfl
/-- Coercion of `hyperbolicCoxeterMatUnit` to `Matrix (Fin 5) (Fin 5) ℤ`. -/
@[simp, grind =] theorem coe_hyperbolicCoxeterMatUnit :
    (hyperbolicCoxeterMatUnit : Matrix (Fin 5) (Fin 5) ℤ) = hyperbolicCoxeterMat := rfl
/-- Coercion of `hyperbolicCoxeterMatUnit⁻¹` to `hyperbolicCoxeterMatInv`. -/
theorem coe_hyperbolicCoxeterMatUnit_inv :
    (↑hyperbolicCoxeterMatUnit⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) = hyperbolicCoxeterMatInv := rfl
/-- Natural-number power coercion of `hyperbolicCoxeterMatUnit`. -/
@[simp] theorem coe_hyperbolicCoxeterMatUnit_pow (n : ℕ) :
    ((hyperbolicCoxeterMatUnit ^ n : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) =
      hyperbolicCoxeterMat ^ n := Units.val_pow_eq_pow_val hyperbolicCoxeterMatUnit n

/-- Entrywise integer power coefficient $\hat{a}_{\nu\mu}(k) = (\hat{M}^k)_{\nu\mu}$ of
`hyperbolicCoxeterMatUnit` for $\nu, \mu \in \mathrm{Fin}\;5$ and $k \in \mathbb{Z}$.
-/
def hypCoeff (ν μ : Fin 5) (k : ℤ) : ℤ :=
  ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) ν μ
/-- Definitional unfolding of `hypCoeff`. -/
theorem hypCoeff_def (ν μ : Fin 5) (k : ℤ) : hypCoeff ν μ k =
    ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
      Matrix (Fin 5) (Fin 5) ℤ) ν μ := rfl
/-- Evaluation of `hypCoeff` at $k = 0$. -/
@[simp, grind =] theorem hypCoeff_zero (ν μ : Fin 5) :
    hypCoeff ν μ 0 = (1 : Matrix (Fin 5) (Fin 5) ℤ) ν μ := rfl
/-- Evaluation of `hypCoeff` at $k = 1$. -/
@[simp, grind =] theorem hypCoeff_one (ν μ : Fin 5) :
    hypCoeff ν μ 1 = hyperbolicCoxeterMat ν μ := by simp [hypCoeff_def]
/-- Evaluation of `hypCoeff` at $k = -1$. -/
@[simp, grind =] theorem hypCoeff_neg_one (ν μ : Fin 5) :
    hypCoeff ν μ (-1) = hyperbolicCoxeterMatInv ν μ := by
  rw [hypCoeff_def, zpow_neg_one, coe_hyperbolicCoxeterMatUnit_inv]
/-- Evaluation of `hypCoeff` at a natural number $n \in \mathbb{N}$. -/
@[simp] theorem hypCoeff_natCast (ν μ : Fin 5) (n : ℕ) :
    hypCoeff ν μ n = (hyperbolicCoxeterMat ^ n) ν μ := by simp [hypCoeff_def]

/-- Explicit integer root-coordinate formula for $\hat{\sigma}(\alpha)$ (`k = 1`). -/
theorem hyperbolicCoxeter_rootVec (q r l m n : ℤ) :
    hyperbolicCoxeter (rootVec q r l m n) =
      rootVec (r - l + 2 * m - n) (q + r - l + 2 * m - n) (r - l + m)
        (2 * r - l + m - n) (r + m - n) := by
  rw [hyperbolicCoxeter_apply, weylRefl_four_rootVec, weylRefl_two_rootVec, weylRefl_one_rootVec,
    weylRefl_three_rootVec, weylRefl_zero_rootVec, rootVec_inj]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- `hyperbolicCoxeter` acts on `rootComb c` via `hyperbolicCoxeterMat.mulVec c`. -/
theorem hyperbolicCoxeter_rootComb (c : Fin 5 → ℤ) :
    hyperbolicCoxeter (rootComb c) = rootComb (hyperbolicCoxeterMat.mulVec c) := by
  have hc : c = ![c 0, c 1, c 2, c 3, c 4] := by ext i; fin_cases i <;> rfl
  nth_rw 1 [hc]; rw [← rootVec_def, hyperbolicCoxeter_rootVec, rootVec_def]
  congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hyperbolicCoxeterMat_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

/-- For every $k \in \mathbb{Z}$ and $c \in \mathbb{Z}^5$, `hyperbolicCoxeter ^ k` acts on
`rootComb c` via `hyperbolicCoxeterMatUnit ^ k`. -/
theorem hyperbolicCoxeter_zpow_rootComb (k : ℤ) (c : Fin 5 → ℤ) :
    (hyperbolicCoxeter ^ k) (rootComb c) =
      rootComb (((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ).mulVec c) := by
  have hnat : ∀ n : ℕ, ∀ d : Fin 5 → ℤ,
      (hyperbolicCoxeter ^ n) (rootComb d) = rootComb ((hyperbolicCoxeterMat ^ n).mulVec d) := by
    intro n; induction n with
    | zero => intro d; simp
    | succ n ih =>
      intro d; rw [pow_succ', mul_apply_eq_comp, ih, hyperbolicCoxeter_rootComb,
        Matrix.mulVec_mulVec, ← pow_succ']
  cases k with
  | ofNat n => simpa [coe_hyperbolicCoxeterMatUnit_pow] using hnat n c
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    set U : (Matrix (Fin 5) (Fin 5) ℤ)ˣ := hyperbolicCoxeterMatUnit ^ (n + 1)
    have hfwd : (hyperbolicCoxeter ^ (n + 1))
        (rootComb ((↑U⁻¹ : Matrix (Fin 5) (Fin 5) ℤ).mulVec c)) = rootComb c := by
      rw [hnat, ← coe_hyperbolicCoxeterMatUnit_pow, Matrix.mulVec_mulVec, Units.mul_inv,
        Matrix.one_mulVec]
    have hinv := congrArg (fun v ↦ ((hyperbolicCoxeter ^ (n + 1))⁻¹) v) hfwd.symm
    rw [← mul_apply_eq_comp, inv_mul_cancel] at hinv; exact hinv

/-- Double-sum expansion $\hat{\sigma}^k(\alpha) = \sum_{\nu, \mu} \hat{a}_{\nu\mu}(k)\, c_\mu\,
\alpha_\nu$ of `(hyperbolicCoxeter ^ k) (rootComb c)` for all $k \in \mathbb{Z}$. -/
theorem hyperbolicCoxeter_zpow_rootComb_eq_sum (k : ℤ) (c : Fin 5 → ℤ) :
    (hyperbolicCoxeter ^ k) (rootComb c) =
      ∑ ν : Fin 5, (∑ μ : Fin 5, (hypCoeff ν μ k : ℝ) * (c μ : ℝ)) • simpleRoot ν := by
  rw [hyperbolicCoxeter_zpow_rootComb, rootComb_def]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1; simp [Matrix.mulVec, dotProduct, hypCoeff_def]

/-! ### Section 2: Characteristic Polynomial, Five-Step Recurrence, and Eigenvalues -/

private lemma det_fin_four {R : Type*} [CommRing R] (B : Matrix (Fin 4) (Fin 4) R) :
    B.det =
      B 0 0 * (B 1 1 * (B 2 2 * B 3 3 - B 2 3 * B 3 2) -
        B 1 2 * (B 2 1 * B 3 3 - B 2 3 * B 3 1) + B 1 3 * (B 2 1 * B 3 2 - B 2 2 * B 3 1)) -
      B 0 1 * (B 1 0 * (B 2 2 * B 3 3 - B 2 3 * B 3 2) -
        B 1 2 * (B 2 0 * B 3 3 - B 2 3 * B 3 0) + B 1 3 * (B 2 0 * B 3 2 - B 2 2 * B 3 0)) +
      B 0 2 * (B 1 0 * (B 2 1 * B 3 3 - B 2 3 * B 3 1) -
        B 1 1 * (B 2 0 * B 3 3 - B 2 3 * B 3 0) + B 1 3 * (B 2 0 * B 3 1 - B 2 1 * B 3 0)) -
      B 0 3 * (B 1 0 * (B 2 1 * B 3 2 - B 2 2 * B 3 1) -
        B 1 1 * (B 2 0 * B 3 2 - B 2 2 * B 3 0) + B 1 2 * (B 2 0 * B 3 1 - B 2 1 * B 3 0)) := by
  have hval : ∀ p : Fin 4, (-1 : R) ^ (p : ℕ) = ![1, -1, 1, -1] p := by
    intro p; fin_cases p <;> norm_num
  have hsub : ∀ (p : Fin 4) (i j : Fin 3), B i.succ (p.succAbove j) =
      B (![1, 2, 3] i) (![![1, 2, 3], ![0, 2, 3], ![0, 1, 3], ![0, 1, 2]] p j) := by
    intro p i j; fin_cases p <;> fin_cases i <;> fin_cases j <;> rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, hval, hsub, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma det_fin_five_of_col_zero {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R)
    (h2 : A 2 0 = 0) (h3 : A 3 0 = 0) (h4 : A 4 0 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det -
      A 1 0 * (A.submatrix (Fin.succAbove 1) Fin.succ).det := by
  have hs0 : (Fin.succAbove (0 : Fin 5)) = Fin.succ := funext fun _ ↦ rfl
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_five, hs0, h2, h3, h4]
  change (-1) ^ 0 * A 0 0 * (A.submatrix Fin.succ Fin.succ).det +
    (-1) ^ 1 * A 1 0 * (A.submatrix (Fin.succAbove 1) Fin.succ).det +
    (-1) ^ 2 * 0 * (A.submatrix (Fin.succAbove 2) Fin.succ).det +
    (-1) ^ 3 * 0 * (A.submatrix (Fin.succAbove 3) Fin.succ).det +
    (-1) ^ 4 * 0 * (A.submatrix (Fin.succAbove 4) Fin.succ).det = _
  ring

/-- `hyperbolicCoxeterMat` has determinant $-1$. -/
theorem hyperbolicCoxeterMat_det : hyperbolicCoxeterMat.det = -1 := by
  have h1 : (Fin.succAbove (1 : Fin 5)) = ![0, 2, 3, 4] := by ext i; fin_cases i <;> rfl
  rw [det_fin_five_of_col_zero hyperbolicCoxeterMat rfl rfl rfl, h1, det_fin_four, det_fin_four]
  simp [hyperbolicCoxeterMat_def]

/-- Characteristic polynomial of `hyperbolicCoxeterMat`:
$\det(X I_5 - \hat{M}) = X^5 - 3 X^3 - 3 X^2 + 1$ in $\mathbb{Z}[X]$. -/
theorem hyperbolicCoxeterMat_charpoly :
    hyperbolicCoxeterMat.charpoly = X ^ 5 - 3 * X ^ 3 - 3 * X ^ 2 + 1 := by
  let Cmat : Matrix (Fin 5) (Fin 5) ℤ[X] :=
    !![X, -1, 1, -2, 1; -1, X - 1, 1, -2, 1; 0, -1, X + 1, -1, 0;
       0, -2, 1, X - 1, 1; 0, -1, 0, -1, X + 1]
  have hcm : hyperbolicCoxeterMat.charmatrix = Cmat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Cmat, Matrix.charmatrix, Matrix.diagonal, hyperbolicCoxeterMat_def]
  have h1 : (Fin.succAbove (1 : Fin 5)) = ![0, 2, 3, 4] := by ext i; fin_cases i <;> rfl
  rw [Matrix.charpoly, hcm, det_fin_five_of_col_zero Cmat rfl rfl rfl, h1, det_fin_four,
    det_fin_four]
  simp only [Cmat, Matrix.submatrix_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 4).succ = 3 from rfl, show (3 : Fin 4).succ = 4 from rfl, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

/-- Cayley–Hamilton identity $\hat{M}^5 - 3\hat{M}^3 - 3\hat{M}^2 + I_5 = 0$ for
`hyperbolicCoxeterMat`. -/
theorem hyperbolicCoxeterMat_cayley_hamilton :
    hyperbolicCoxeterMat ^ 5 - 3 • hyperbolicCoxeterMat ^ 3 - 3 • hyperbolicCoxeterMat ^ 2 + 1 =
      0 := by
  have h := Matrix.aeval_self_charpoly hyperbolicCoxeterMat
  rw [hyperbolicCoxeterMat_charpoly] at h
  simpa [map_add, map_sub, map_mul, map_pow, map_ofNat, Algebra.algebraMap_eq_smul_one] using h

/-- Five-step integer linear recurrence
$\hat{a}_{\nu\mu}(k + 5) = 3\hat{a}_{\nu\mu}(k + 3) + 3\hat{a}_{\nu\mu}(k + 2) -
\hat{a}_{\nu\mu}(k)$ satisfied by `hypCoeff` for all $k \in \mathbb{Z}$. -/
theorem hypCoeff_recurrence (ν μ : Fin 5) (k : ℤ) :
    hypCoeff ν μ (k + 5) =
      3 * hypCoeff ν μ (k + 3) + 3 * hypCoeff ν μ (k + 2) - hypCoeff ν μ k := by
  have hpow (n : ℕ) :
      ((hyperbolicCoxeterMatUnit ^ (k + n) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) =
      ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) * hyperbolicCoxeterMat ^ n := by
    rw [zpow_add, zpow_natCast, Units.val_mul, coe_hyperbolicCoxeterMatUnit_pow]
  have hmat :
      ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) *
        (hyperbolicCoxeterMat ^ 5 - 3 • hyperbolicCoxeterMat ^ 3 -
          3 • hyperbolicCoxeterMat ^ 2 + 1) = 0 := by
    rw [hyperbolicCoxeterMat_cayley_hamilton, mul_zero]
  have hentry := congrArg (fun A ↦ A ν μ) hmat
  simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one, ← hpow 5, ← hpow 3, ← hpow 2,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply] at hentry
  change hypCoeff ν μ (k + 5) - 3 * hypCoeff ν μ (k + 3) - 3 * hypCoeff ν μ (k + 2) +
    hypCoeff ν μ k = 0 at hentry; omega

/-- Positive nested radical $\kappa_+ = \sqrt{2\sqrt{17} + 2}$. -/
noncomputable def kappaPlus : ℝ := Real.sqrt (2 * Real.sqrt 17 + 2)
/-- Definitional unfolding of `kappaPlus`. -/
theorem kappaPlus_def : kappaPlus = Real.sqrt (2 * Real.sqrt 17 + 2) := rfl
/-- Positive nested radical $\kappa_- = \sqrt{2\sqrt{17} - 2}$. -/
noncomputable def kappaMinus : ℝ := Real.sqrt (2 * Real.sqrt 17 - 2)
/-- Definitional unfolding of `kappaMinus`. -/
theorem kappaMinus_def : kappaMinus = Real.sqrt (2 * Real.sqrt 17 - 2) := rfl
/-- First complex unit-circle eigenvalue $\lambda_1 = \frac{1}{4}(1 - \sqrt{17} - i\kappa_-)$. -/
noncomputable def hypLambda1 : ℂ := ((1 - Real.sqrt 17 : ℝ) - Complex.I * kappaMinus) / 4
/-- Definitional unfolding of `hypLambda1`. -/
theorem hypLambda1_def : hypLambda1 = ((1 - Real.sqrt 17 : ℝ) - Complex.I * kappaMinus) / 4 := rfl
/-- Second complex unit-circle eigenvalue $\lambda_2 = \lambda_1^*$. -/
noncomputable def hypLambda2 : ℂ := star hypLambda1
/-- Definitional unfolding of `hypLambda2`. -/
theorem hypLambda2_def : hypLambda2 = star hypLambda1 := rfl
/-- Dominant Salem-type real eigenvalue $\lambda_+ = \frac{1}{4}(1 + \sqrt{17} + \kappa_+)$. -/
noncomputable def hypLambdaPlus : ℝ := (1 + Real.sqrt 17 + kappaPlus) / 4
/-- Definitional unfolding of `hypLambdaPlus`. -/
theorem hypLambdaPlus_def : hypLambdaPlus = (1 + Real.sqrt 17 + kappaPlus) / 4 := rfl
/-- Reciprocal Salem-type real eigenvalue $\lambda_- = \frac{1}{4}(1 + \sqrt{17} - \kappa_+)$. -/
noncomputable def hypLambdaMinus : ℝ := (1 + Real.sqrt 17 - kappaPlus) / 4
/-- Definitional unfolding of `hypLambdaMinus`. -/
theorem hypLambdaMinus_def : hypLambdaMinus = (1 + Real.sqrt 17 - kappaPlus) / 4 := rfl
/-- Fifth eigenvalue $\lambda_5 = -1$ of `hyperbolicCoxeterMat`. -/
noncomputable def hypLambda5 : ℂ := -1
/-- Definitional unfolding of `hypLambda5`. -/
theorem hypLambda5_def : hypLambda5 = -1 := rfl

private lemma sq_sqrt_seventeen : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
private lemma four_lt_sqrt_seventeen : 4 < Real.sqrt 17 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma sqrt_seventeen_lt_five : Real.sqrt 17 < 5 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
private lemma sq_kappaPlus : kappaPlus ^ 2 = 2 * Real.sqrt 17 + 2 := by
  rw [kappaPlus_def]; exact Real.sq_sqrt (by linarith [four_lt_sqrt_seventeen])
private lemma three_lt_kappaPlus : 3 < kappaPlus := by
  rw [kappaPlus_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [four_lt_sqrt_seventeen])
private lemma kappaPlus_lt_four : kappaPlus < 4 := by
  rw [kappaPlus_def, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
  exact Real.sqrt_lt_sqrt (by linarith [four_lt_sqrt_seventeen])
    (by linarith [sqrt_seventeen_lt_five])
private lemma sq_kappaMinus : kappaMinus ^ 2 = 2 * Real.sqrt 17 - 2 := by
  rw [kappaMinus_def]; exact Real.sq_sqrt (by linarith [four_lt_sqrt_seventeen])

/-- Strict positivity $0 < \kappa_+$ of `kappaPlus`. -/
theorem kappaPlus_pos : 0 < kappaPlus := by
  rw [kappaPlus_def]; exact Real.sqrt_pos.mpr (by linarith [four_lt_sqrt_seventeen])
/-- Strict positivity $0 < \kappa_-$ of `kappaMinus`. -/
theorem kappaMinus_pos : 0 < kappaMinus := by
  rw [kappaMinus_def]; exact Real.sqrt_pos.mpr (by linarith [four_lt_sqrt_seventeen])

/-- Explicit formula $\lambda_2 = \frac{1}{4}(1 - \sqrt{17} + i\kappa_-)$ for `hypLambda2`. -/
theorem hypLambda2_eq : hypLambda2 = ((1 - Real.sqrt 17 : ℝ) + Complex.I * kappaMinus) / 4 := by
  rw [hypLambda2_def, hypLambda1_def, Complex.star_def]
  simp only [map_div₀, map_sub, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring

/-- Unit-modulus product identity $\lambda_1 \lambda_2 = 1$. -/
theorem hypLambda1_mul_hypLambda2 : hypLambda1 * hypLambda2 = 1 := by
  rw [hypLambda1_def, hypLambda2_eq]
  have hs : ((Real.sqrt 17 : ℝ) : ℂ) ^ 2 = 17 := by exact_mod_cast sq_sqrt_seventeen
  have hkm : (kappaMinus : ℂ) ^ 2 = 2 * ((Real.sqrt 17 : ℝ) : ℂ) - 2 := by
    exact_mod_cast sq_kappaMinus
  push_cast
  linear_combination (1 : ℂ) / 16 * hs + (1 : ℂ) / 16 * hkm -
    (kappaMinus : ℂ) ^ 2 / 16 * Complex.I_sq

/-- Reciprocal product identity $\lambda_+ \lambda_- = 1$ in $\mathbb{R}$. -/
theorem hypLambdaPlus_mul_hypLambdaMinus : hypLambdaPlus * hypLambdaMinus = 1 := by
  rw [hypLambdaPlus_def, hypLambdaMinus_def]
  linear_combination (1 : ℝ) / 16 * sq_sqrt_seventeen - (1 : ℝ) / 16 * sq_kappaPlus

/-- Strict lower bound $1 < \lambda_+$ witnessing an eigenvalue outside the unit disk. -/
theorem one_lt_hypLambdaPlus : 1 < hypLambdaPlus := by
  rw [hypLambdaPlus_def]; linarith [four_lt_sqrt_seventeen, three_lt_kappaPlus]
/-- Strict positivity $0 < \lambda_+$ of `hypLambdaPlus`. -/
theorem hypLambdaPlus_pos : 0 < hypLambdaPlus := zero_lt_one.trans one_lt_hypLambdaPlus
/-- Strict positivity $0 < \lambda_-$ of `hypLambdaMinus`. -/
theorem hypLambdaMinus_pos : 0 < hypLambdaMinus := by
  rw [hypLambdaMinus_def]; linarith [four_lt_sqrt_seventeen, kappaPlus_lt_four]
/-- Strict upper bound $\lambda_- < 1$ on `hypLambdaMinus`. -/
theorem hypLambdaMinus_lt_one : hypLambdaMinus < 1 := by
  rw [hypLambdaMinus_def]; linarith [sqrt_seventeen_lt_five, three_lt_kappaPlus]
/-- `hypLambda1` is nonzero. -/
theorem hypLambda1_ne_zero : hypLambda1 ≠ 0 :=
  left_ne_zero_of_mul_eq_one hypLambda1_mul_hypLambda2
/-- `hypLambda2` is nonzero. -/
theorem hypLambda2_ne_zero : hypLambda2 ≠ 0 :=
  right_ne_zero_of_mul_eq_one hypLambda1_mul_hypLambda2
/-- `(hypLambdaPlus : ℂ)` is nonzero. -/
theorem hypLambdaPlus_ne_zero : (hypLambdaPlus : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hypLambdaPlus_pos.ne'
/-- `(hypLambdaMinus : ℂ)` is nonzero. -/
theorem hypLambdaMinus_ne_zero : (hypLambdaMinus : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hypLambdaMinus_pos.ne'
/-- `hypLambda5` is nonzero. -/
theorem hypLambda5_ne_zero : hypLambda5 ≠ 0 := by rw [hypLambda5_def]; norm_num

private lemma X_sub_C_mul_X_sub_C (a b : ℂ) :
    (X - C a) * (X - C b) = X ^ 2 - C (a + b) * X + C (a * b) := by
  simp only [map_add, map_mul]; ring

/-- Complete linear factorization of `hyperbolicCoxeterMat.charpoly` over $\mathbb{C}$ into its
five roots $\lambda_1, \lambda_2, \lambda_+, \lambda_-, \lambda_5$. -/
theorem hyperbolicCoxeterMat_charpoly_map_complex :
    Polynomial.map (Int.castRingHom ℂ) hyperbolicCoxeterMat.charpoly =
      (X - C hypLambda1) * (X - C hypLambda2) * (X - C (hypLambdaPlus : ℂ)) *
        (X - C (hypLambdaMinus : ℂ)) * (X - C hypLambda5) := by
  rw [hyperbolicCoxeterMat_charpoly]
  let s : ℂ := ((Real.sqrt 17 : ℝ) : ℂ)
  have hsum12 : hypLambda1 + hypLambda2 = (1 - s) / 2 := by
    rw [hypLambda1_def, hypLambda2_eq]; push_cast; ring
  have hsumPM : (hypLambdaPlus : ℂ) + (hypLambdaMinus : ℂ) = (1 + s) / 2 := by
    rw [hypLambdaPlus_def, hypLambdaMinus_def]; push_cast; ring
  have hmulPM : (hypLambdaPlus : ℂ) * (hypLambdaMinus : ℂ) = 1 := by
    exact_mod_cast hypLambdaPlus_mul_hypLambdaMinus
  have hs : s ^ 2 = 17 := by dsimp only [s]; exact_mod_cast sq_sqrt_seventeen
  have hq12 : (X - C hypLambda1) * (X - C hypLambda2) = X ^ 2 - C ((1 - s) / 2) * X + 1 := by
    rw [X_sub_C_mul_X_sub_C, hsum12, hypLambda1_mul_hypLambda2, map_one]
  have hqPM : (X - C (hypLambdaPlus : ℂ)) * (X - C (hypLambdaMinus : ℂ)) =
      X ^ 2 - C ((1 + s) / 2) * X + 1 := by
    rw [X_sub_C_mul_X_sub_C, hsumPM, hmulPM, map_one]
  have hprodSum : C ((1 - s) / 2) + C ((1 + s) / 2) = (1 : ℂ[X]) := by
    rw [← map_add]; have hc : (1 - s) / 2 + (1 + s) / 2 = 1 := by ring
    rw [hc, map_one]
  have hprodMul : C ((1 - s) / 2) * C ((1 + s) / 2) = -(4 : ℂ[X]) := by
    rw [← map_mul]; have hc : ((1 - s) / 2) * ((1 + s) / 2) = -4 := by
      linear_combination -(1 : ℂ) / 4 * hs
    rw [hc, map_neg, map_ofNat]
  rw [mul_assoc ((X - C hypLambda1) * (X - C hypLambda2)), hq12, hqPM, hypLambda5_def]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, Polynomial.map_X, Polynomial.map_ofNat, map_neg, map_one]
  linear_combination (X + 1) * (X * (X ^ 2 + 1) * hprodSum - X ^ 2 * hprodMul)

/-- Tuple `![hypLambda1, hypLambda2, hypLambdaPlus, hypLambdaMinus, hypLambda5]` indexing all five
complex eigenvalues of `hyperbolicCoxeterMat`. -/
noncomputable def hypEigenval : Fin 5 → ℂ :=
  ![hypLambda1, hypLambda2, (hypLambdaPlus : ℂ), (hypLambdaMinus : ℂ), hypLambda5]
/-- Definitional unfolding of `hypEigenval`. -/
theorem hypEigenval_def : hypEigenval =
    ![hypLambda1, hypLambda2, (hypLambdaPlus : ℂ), (hypLambdaMinus : ℂ), hypLambda5] := rfl
/-- First eigenvalue entry `hypEigenval 0 = hypLambda1`. -/
@[simp, grind =] theorem hypEigenval_zero : hypEigenval 0 = hypLambda1 := rfl
/-- Second eigenvalue entry `hypEigenval 1 = hypLambda2`. -/
@[simp, grind =] theorem hypEigenval_one : hypEigenval 1 = hypLambda2 := rfl
/-- Third eigenvalue entry `hypEigenval 2 = hypLambdaPlus`. -/
@[simp, grind =] theorem hypEigenval_two : hypEigenval 2 = (hypLambdaPlus : ℂ) := rfl
/-- Fourth eigenvalue entry `hypEigenval 3 = hypLambdaMinus`. -/
@[simp, grind =] theorem hypEigenval_three : hypEigenval 3 = (hypLambdaMinus : ℂ) := rfl
/-- Fifth eigenvalue entry `hypEigenval 4 = hypLambda5`. -/
@[simp, grind =] theorem hypEigenval_four : hypEigenval 4 = hypLambda5 := rfl

/-- Every eigenvalue `hypEigenval i` satisfies $\lambda^5 - 3\lambda^3 - 3\lambda^2 + 1 = 0$. -/
theorem hypEigenval_charpoly_eq_zero (i : Fin 5) :
    hypEigenval i ^ 5 - 3 * hypEigenval i ^ 3 - 3 * hypEigenval i ^ 2 + 1 = 0 := by
  have hev : (Polynomial.map (Int.castRingHom ℂ) hyperbolicCoxeterMat.charpoly).eval
      (hypEigenval i) =
      hypEigenval i ^ 5 - 3 * hypEigenval i ^ 3 - 3 * hypEigenval i ^ 2 + 1 := by
    rw [hyperbolicCoxeterMat_charpoly]; simp
  rw [← hev, hyperbolicCoxeterMat_charpoly_map_complex]; fin_cases i <;> simp

/-- `hypLambda1` satisfies $\lambda_1^5 - 3\lambda_1^3 - 3\lambda_1^2 + 1 = 0$. -/
theorem hypLambda1_charpoly_eq_zero :
    hypLambda1 ^ 5 - 3 * hypLambda1 ^ 3 - 3 * hypLambda1 ^ 2 + 1 = 0 :=
  hypEigenval_charpoly_eq_zero 0
/-- `hypLambda2` satisfies $\lambda_2^5 - 3\lambda_2^3 - 3\lambda_2^2 + 1 = 0$. -/
theorem hypLambda2_charpoly_eq_zero :
    hypLambda2 ^ 5 - 3 * hypLambda2 ^ 3 - 3 * hypLambda2 ^ 2 + 1 = 0 :=
  hypEigenval_charpoly_eq_zero 1
/-- `hypLambdaPlus` satisfies $\lambda_+^5 - 3\lambda_+^3 - 3\lambda_+^2 + 1 = 0$. -/
theorem hypLambdaPlus_charpoly_eq_zero :
    hypLambdaPlus ^ 5 - 3 * hypLambdaPlus ^ 3 - 3 * hypLambdaPlus ^ 2 + 1 = 0 := by
  have h := hypEigenval_charpoly_eq_zero 2; rw [hypEigenval_two] at h; exact_mod_cast h
/-- `hypLambdaMinus` satisfies
$\lambda_-^5 - 3\lambda_-^3 - 3\lambda_-^2 + 1 = 0$. -/
theorem hypLambdaMinus_charpoly_eq_zero :
    hypLambdaMinus ^ 5 - 3 * hypLambdaMinus ^ 3 - 3 * hypLambdaMinus ^ 2 + 1 = 0 := by
  have h := hypEigenval_charpoly_eq_zero 3; rw [hypEigenval_three] at h; exact_mod_cast h
/-- `hypLambda5` satisfies $\lambda_5^5 - 3\lambda_5^3 - 3\lambda_5^2 + 1 = 0$. -/
theorem hypLambda5_charpoly_eq_zero :
    hypLambda5 ^ 5 - 3 * hypLambda5 ^ 3 - 3 * hypLambda5 ^ 2 + 1 = 0 :=
  hypEigenval_charpoly_eq_zero 4

/-- All five eigenvalues of `hyperbolicCoxeterMat` are pairwise distinct. -/
theorem hypEigenval_injective : Function.Injective hypEigenval := by
  have him1 : hypLambda1.im = -kappaMinus / 4 := by
    rw [hypLambda1_def]
    simp only [sub_div, Complex.sub_im, Complex.div_ofNat_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]; ring
  have him2 : hypLambda2.im = kappaMinus / 4 := by
    rw [hypLambda2_def, Complex.star_def, Complex.conj_im, him1]; ring
  have hkm := kappaMinus_pos; have hp1 := one_lt_hypLambdaPlus
  have hm0 := hypLambdaMinus_pos; have hm1 := hypLambdaMinus_lt_one
  intro i j hij
  have him := congrArg Complex.im hij; have hre := congrArg Complex.re hij
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hypEigenval_zero, hypEigenval_one,
      hypEigenval_two, hypEigenval_three, hypEigenval_four, Complex.ofReal_im, Complex.ofReal_re,
      him1, him2, hypLambda5_def, Complex.neg_im, Complex.one_im, Complex.neg_re, Complex.one_re,
      neg_zero] at him hre ⊢ <;> linarith

/-- Pairwise inequality formulation of distinctness of the five eigenvalues `hypEigenval`. -/
theorem hypEigenval_pairwise_ne : Pairwise fun i j : Fin 5 ↦ hypEigenval i ≠ hypEigenval j :=
  fun _ _ hij h ↦ hij (hypEigenval_injective h)

/-! ### Section 3: Spectral Coefficient Matrices and Exact All-$k \in \mathbb{Z}$ Power Formula -/

/-- Spectral constant $\kappa_1 = \frac{1}{2}(-1 + \sqrt{17} - i\sqrt{10\sqrt{17} - 26})$. -/
noncomputable def kappa1 : ℂ :=
  ((-1 + Real.sqrt 17 : ℝ) - Complex.I * Real.sqrt (10 * Real.sqrt 17 - 26)) / 2
/-- Definitional unfolding of `kappa1`. -/
theorem kappa1_def : kappa1 =
    ((-1 + Real.sqrt 17 : ℝ) - Complex.I * Real.sqrt (10 * Real.sqrt 17 - 26)) / 2 := rfl
/-- Spectral constant $\kappa_2 = \sqrt{\sqrt{17} - 4}$. -/
noncomputable def kappa2 : ℝ := Real.sqrt (Real.sqrt 17 - 4)
/-- Definitional unfolding of `kappa2`. -/
theorem kappa2_def : kappa2 = Real.sqrt (Real.sqrt 17 - 4) := rfl
/-- Spectral constant $\kappa_3 = \frac{1}{4}(-3 + \sqrt{17} - i\sqrt{2(25\sqrt{17} - 103)})$. -/
noncomputable def kappa3 : ℂ :=
  ((-3 + Real.sqrt 17 : ℝ) - Complex.I * Real.sqrt (2 * (25 * Real.sqrt 17 - 103))) / 4
/-- Definitional unfolding of `kappa3`. -/
theorem kappa3_def : kappa3 =
    ((-3 + Real.sqrt 17 : ℝ) - Complex.I * Real.sqrt (2 * (25 * Real.sqrt 17 - 103))) / 4 := rfl
/-- Spectral constant $\kappa_4 = \sqrt{(5\sqrt{17} - 19) / 2}$. -/
noncomputable def kappa4 : ℝ := Real.sqrt ((5 * Real.sqrt 17 - 19) / 2)
/-- Definitional unfolding of `kappa4`. -/
theorem kappa4_def : kappa4 = Real.sqrt ((5 * Real.sqrt 17 - 19) / 2) := rfl
/-- Spectral constant $(\tau_1)_+ = \frac{1}{4}(3 + (\sqrt{17} + \sqrt{206 + 50\sqrt{17}}))$. -/
noncomputable def tau1Plus : ℝ := (3 + (Real.sqrt 17 + Real.sqrt (206 + 50 * Real.sqrt 17))) / 4
/-- Definitional unfolding of `tau1Plus`. -/
theorem tau1Plus_def : tau1Plus =
    (3 + (Real.sqrt 17 + Real.sqrt (206 + 50 * Real.sqrt 17))) / 4 := rfl
/-- Spectral constant $(\tau_1)_- = \frac{1}{4}(3 + (\sqrt{17} - \sqrt{206 + 50\sqrt{17}}))$. -/
noncomputable def tau1Minus : ℝ := (3 + (Real.sqrt 17 - Real.sqrt (206 + 50 * Real.sqrt 17))) / 4
/-- Definitional unfolding of `tau1Minus`. -/
theorem tau1Minus_def : tau1Minus =
    (3 + (Real.sqrt 17 - Real.sqrt (206 + 50 * Real.sqrt 17))) / 4 := rfl
/-- Spectral constant $(\tau_2)_+ = \frac{1}{2}(-1 + (\sqrt{17} + \sqrt{38 + 10\sqrt{17}}))$. -/
noncomputable def tau2Plus : ℝ := (-1 + (Real.sqrt 17 + Real.sqrt (38 + 10 * Real.sqrt 17))) / 2
/-- Definitional unfolding of `tau2Plus`. -/
theorem tau2Plus_def : tau2Plus =
    (-1 + (Real.sqrt 17 + Real.sqrt (38 + 10 * Real.sqrt 17))) / 2 := rfl
/-- Spectral constant $(\tau_2)_- = \frac{1}{2}(-1 + (\sqrt{17} - \sqrt{38 + 10\sqrt{17}}))$. -/
noncomputable def tau2Minus : ℝ := (-1 + (Real.sqrt 17 - Real.sqrt (38 + 10 * Real.sqrt 17))) / 2
/-- Definitional unfolding of `tau2Minus`. -/
theorem tau2Minus_def : tau2Minus =
    (-1 + (Real.sqrt 17 - Real.sqrt (38 + 10 * Real.sqrt 17))) / 2 := rfl
/-- Spectral constant $(\tau_3)_+ = \frac{1}{2}(1 + (\sqrt{17} + \sqrt{26 + 10\sqrt{17}}))$. -/
noncomputable def tau3Plus : ℝ := (1 + (Real.sqrt 17 + Real.sqrt (26 + 10 * Real.sqrt 17))) / 2
/-- Definitional unfolding of `tau3Plus`. -/
theorem tau3Plus_def : tau3Plus =
    (1 + (Real.sqrt 17 + Real.sqrt (26 + 10 * Real.sqrt 17))) / 2 := rfl
/-- Spectral constant $(\tau_3)_- = \frac{1}{2}(1 + (\sqrt{17} - \sqrt{26 + 10\sqrt{17}}))$. -/
noncomputable def tau3Minus : ℝ := (1 + (Real.sqrt 17 - Real.sqrt (26 + 10 * Real.sqrt 17))) / 2
/-- Definitional unfolding of `tau3Minus`. -/
theorem tau3Minus_def : tau3Minus =
    (1 + (Real.sqrt 17 - Real.sqrt (26 + 10 * Real.sqrt 17))) / 2 := rfl
/-- Spectral constant $\tau_4 = \sqrt{(19 + 5\sqrt{17}) / 2}$. -/
noncomputable def tau4 : ℝ := Real.sqrt ((19 + 5 * Real.sqrt 17) / 2)
/-- Definitional unfolding of `tau4`. -/
theorem tau4_def : tau4 = Real.sqrt ((19 + 5 * Real.sqrt 17) / 2) := rfl
/-- Spectral constant $\tau_5 = \sqrt{4 + \sqrt{17}}$. -/
noncomputable def tau5 : ℝ := Real.sqrt (4 + Real.sqrt 17)
/-- Definitional unfolding of `tau5`. -/
theorem tau5_def : tau5 = Real.sqrt (4 + Real.sqrt 17) := rfl

/-- Strict positivity $0 < \kappa_2$ of `kappa2`. -/
theorem kappa2_pos : 0 < kappa2 := by
  rw [kappa2_def]; exact Real.sqrt_pos.mpr (by linarith [four_lt_sqrt_seventeen])
/-- Strict positivity $0 < \kappa_4$ of `kappa4`. -/
theorem kappa4_pos : 0 < kappa4 := by
  rw [kappa4_def]; exact Real.sqrt_pos.mpr (by linarith [four_lt_sqrt_seventeen])
/-- Strict positivity $0 < \tau_4$ of `tau4`. -/
theorem tau4_pos : 0 < tau4 := by
  rw [tau4_def]; exact Real.sqrt_pos.mpr (by linarith [four_lt_sqrt_seventeen])
/-- Strict positivity $0 < \tau_5$ of `tau5`. -/
theorem tau5_pos : 0 < tau5 := by
  rw [tau5_def]; exact Real.sqrt_pos.mpr (by linarith [four_lt_sqrt_seventeen])

/-- Spectral coefficient matrix $M_1 \in M_5(\mathbb{C})$ associated with $\lambda_1$. -/
noncomputable def hypMat1 : Matrix (Fin 5) (Fin 5) ℂ := ((1 : ℂ) / (2 * Real.sqrt 17)) •
  !![((3 + Real.sqrt 17 : ℝ) + Complex.I * kappaMinus) / 2, -2 - Complex.I * kappaPlus,
      1 + Complex.I * kappa2, -2 + Complex.I * kappaMinus, 1 + Complex.I * kappa2;
    Complex.I * kappaMinus, kappa1, 2 * Complex.I * kappa2, -2 - 2 * Complex.I * kappa2,
      2 * Complex.I * kappa2;
    1 - Complex.I * kappa2, -1 - Complex.I * kappa2, kappa3, Complex.I * kappa4, kappa3;
    -Complex.I * kappaPlus, -2 + Complex.I * kappaMinus, -Complex.I * kappa4,
      (kappaPlus : ℂ) ^ 2 / 4 + Complex.I * kappa4, -Complex.I * kappa4;
    1 - Complex.I * kappa2, -1 - Complex.I * kappa2, kappa3, Complex.I * kappa4, kappa3]
/-- Definitional unfolding of `hypMat1`. -/
theorem hypMat1_def : hypMat1 = ((1 : ℂ) / (2 * Real.sqrt 17)) •
  !![((3 + Real.sqrt 17 : ℝ) + Complex.I * kappaMinus) / 2, -2 - Complex.I * kappaPlus,
      1 + Complex.I * kappa2, -2 + Complex.I * kappaMinus, 1 + Complex.I * kappa2;
    Complex.I * kappaMinus, kappa1, 2 * Complex.I * kappa2, -2 - 2 * Complex.I * kappa2,
      2 * Complex.I * kappa2;
    1 - Complex.I * kappa2, -1 - Complex.I * kappa2, kappa3, Complex.I * kappa4, kappa3;
    -Complex.I * kappaPlus, -2 + Complex.I * kappaMinus, -Complex.I * kappa4,
      (kappaPlus : ℂ) ^ 2 / 4 + Complex.I * kappa4, -Complex.I * kappa4;
    1 - Complex.I * kappa2, -1 - Complex.I * kappa2, kappa3, Complex.I * kappa4, kappa3] := rfl

/-- Complex-conjugate spectral coefficient matrix $M_1^* \in M_5(\mathbb{C})$. -/
noncomputable def hypMat1Conj : Matrix (Fin 5) (Fin 5) ℂ := hypMat1.map star
/-- Definitional unfolding of `hypMat1Conj`. -/
theorem hypMat1Conj_def : hypMat1Conj = hypMat1.map star := rfl
/-- Entrywise evaluation of `hypMat1Conj`. -/
@[simp, grind =] theorem hypMat1Conj_apply (ν μ : Fin 5) :
    hypMat1Conj ν μ = star (hypMat1 ν μ) := rfl

/-- Spectral coefficient matrix $M_+ \in M_5(\mathbb{C})$ associated with $\lambda_+$
(corresponding to the lower sign choice in $M_\mp$). -/
noncomputable def hypMatPlus : Matrix (Fin 5) (Fin 5) ℂ := ((1 : ℂ) / (2 * Real.sqrt 17)) •
  !![2 * (hypLambdaPlus : ℂ) - 2, 2 + (kappaMinus : ℂ), -1 - (tau5 : ℂ),
      2 + (kappaPlus : ℂ), -1 - (tau5 : ℂ);
    (kappaPlus : ℂ), (tau3Plus : ℂ), -2 * (tau5 : ℂ), 2 + 2 * (tau5 : ℂ), -2 * (tau5 : ℂ);
    -1 + (tau5 : ℂ), 1 + (tau5 : ℂ), (tau1Minus : ℂ), (tau4 : ℂ), (tau1Minus : ℂ);
    (kappaMinus : ℂ), 2 + (kappaPlus : ℂ), -(tau4 : ℂ), (tau2Plus : ℂ), -(tau4 : ℂ);
    -1 + (tau5 : ℂ), 1 + (tau5 : ℂ), (tau1Minus : ℂ), (tau4 : ℂ), (tau1Minus : ℂ)]
/-- Definitional unfolding of `hypMatPlus`. -/
theorem hypMatPlus_def : hypMatPlus = ((1 : ℂ) / (2 * Real.sqrt 17)) •
  !![2 * (hypLambdaPlus : ℂ) - 2, 2 + (kappaMinus : ℂ), -1 - (tau5 : ℂ),
      2 + (kappaPlus : ℂ), -1 - (tau5 : ℂ);
    (kappaPlus : ℂ), (tau3Plus : ℂ), -2 * (tau5 : ℂ), 2 + 2 * (tau5 : ℂ), -2 * (tau5 : ℂ);
    -1 + (tau5 : ℂ), 1 + (tau5 : ℂ), (tau1Minus : ℂ), (tau4 : ℂ), (tau1Minus : ℂ);
    (kappaMinus : ℂ), 2 + (kappaPlus : ℂ), -(tau4 : ℂ), (tau2Plus : ℂ), -(tau4 : ℂ);
    -1 + (tau5 : ℂ), 1 + (tau5 : ℂ), (tau1Minus : ℂ), (tau4 : ℂ), (tau1Minus : ℂ)] := rfl

/-- Spectral coefficient matrix $M_- \in M_5(\mathbb{C})$ associated with $\lambda_-$
(corresponding to the upper sign choice in $M_\mp$). -/
noncomputable def hypMatMinus : Matrix (Fin 5) (Fin 5) ℂ := ((1 : ℂ) / (2 * Real.sqrt 17)) •
  !![2 * (hypLambdaMinus : ℂ) - 2, 2 - (kappaMinus : ℂ), -1 + (tau5 : ℂ),
      2 - (kappaPlus : ℂ), -1 + (tau5 : ℂ);
    -(kappaPlus : ℂ), (tau3Minus : ℂ), 2 * (tau5 : ℂ), 2 - 2 * (tau5 : ℂ), 2 * (tau5 : ℂ);
    -1 - (tau5 : ℂ), 1 - (tau5 : ℂ), (tau1Plus : ℂ), -(tau4 : ℂ), (tau1Plus : ℂ);
    -(kappaMinus : ℂ), 2 - (kappaPlus : ℂ), (tau4 : ℂ), (tau2Minus : ℂ), (tau4 : ℂ);
    -1 - (tau5 : ℂ), 1 - (tau5 : ℂ), (tau1Plus : ℂ), -(tau4 : ℂ), (tau1Plus : ℂ)]
/-- Definitional unfolding of `hypMatMinus`. -/
theorem hypMatMinus_def : hypMatMinus = ((1 : ℂ) / (2 * Real.sqrt 17)) •
  !![2 * (hypLambdaMinus : ℂ) - 2, 2 - (kappaMinus : ℂ), -1 + (tau5 : ℂ),
      2 - (kappaPlus : ℂ), -1 + (tau5 : ℂ);
    -(kappaPlus : ℂ), (tau3Minus : ℂ), 2 * (tau5 : ℂ), 2 - 2 * (tau5 : ℂ), 2 * (tau5 : ℂ);
    -1 - (tau5 : ℂ), 1 - (tau5 : ℂ), (tau1Plus : ℂ), -(tau4 : ℂ), (tau1Plus : ℂ);
    -(kappaMinus : ℂ), 2 - (kappaPlus : ℂ), (tau4 : ℂ), (tau2Minus : ℂ), (tau4 : ℂ);
    -1 - (tau5 : ℂ), 1 - (tau5 : ℂ), (tau1Plus : ℂ), -(tau4 : ℂ), (tau1Plus : ℂ)] := rfl

/-- Spectral coefficient matrix $M_5 \in M_5(\mathbb{C})$ associated with $\lambda_5 = -1$. -/
noncomputable def hypMat5 : Matrix (Fin 5) (Fin 5) ℂ :=
  ((1 : ℂ) / 2) • !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, -1; 0, 0, 0, 0, 0; 0, 0, -1, 0, 1]
/-- Definitional unfolding of `hypMat5`. -/
theorem hypMat5_def : hypMat5 = ((1 : ℂ) / 2) •
    !![0, 0, 0, 0, 0; 0, 0, 0, 0, 0; 0, 0, 1, 0, -1; 0, 0, 0, 0, 0; 0, 0, -1, 0, 1] := rfl

private lemma sqrt_eq_mul_kappaPlus {x c : ℝ} (hc : 0 ≤ c)
    (hsq : c ^ 2 * (2 * Real.sqrt 17 + 2) = x) : Real.sqrt x = c * kappaPlus := by
  have hx : 0 ≤ x := hsq ▸ mul_nonneg (sq_nonneg c) (by linarith [four_lt_sqrt_seventeen])
  rw [Real.sqrt_eq_iff_eq_sq hx (mul_nonneg hc kappaPlus_pos.le), mul_pow, sq_kappaPlus, hsq]

private lemma kappaMinus_eq_mul_kappaPlus : kappaMinus = (Real.sqrt 17 - 1) / 4 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (-1 / 8 + 1 / 8 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma kappa2_eq_mul_kappaPlus : kappa2 = (5 - Real.sqrt 17) / 8 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [sqrt_seventeen_lt_five])
    (by linear_combination (-9 / 32 + 1 / 32 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma tau5_eq_mul_kappaPlus : tau5 = (3 + Real.sqrt 17) / 8 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (7 / 32 + 1 / 32 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma kappa4_eq_mul_kappaPlus : kappa4 = (Real.sqrt 17 - 3) / 4 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (-5 / 8 + 1 / 8 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma tau4_eq_mul_kappaPlus : tau4 = (Real.sqrt 17 + 7) / 8 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (15 / 32 + 1 / 32 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma sqrt_10s_sub_26 :
    Real.sqrt (10 * Real.sqrt 17 - 26) = (9 - Real.sqrt 17) / 4 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [sqrt_seventeen_lt_five])
    (by linear_combination (-17 / 8 + 1 / 8 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma sqrt_two_mul_25s_sub_103 :
    Real.sqrt (2 * (25 * Real.sqrt 17 - 103)) = (Real.sqrt 17 - 4) * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (-14 + 2 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma sqrt_206_add_50s :
    Real.sqrt (206 + 50 * Real.sqrt 17) = (13 + 3 * Real.sqrt 17) / 4 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (87 / 8 + 9 / 8 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma sqrt_38_add_10s :
    Real.sqrt (38 + 10 * Real.sqrt 17) = (Real.sqrt 17 + 7) / 4 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (15 / 8 + 1 / 8 * Real.sqrt 17) * sq_sqrt_seventeen)
private lemma sqrt_26_add_10s :
    Real.sqrt (26 + 10 * Real.sqrt 17) = (Real.sqrt 17 + 1) / 2 * kappaPlus :=
  sqrt_eq_mul_kappaPlus (by linarith [four_lt_sqrt_seventeen])
    (by linear_combination (3 / 2 + 1 / 2 * Real.sqrt 17) * sq_sqrt_seventeen)

private lemma two_sqrt17_ne_zero : (2 * ((Real.sqrt 17 : ℝ) : ℂ)) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (by linarith [four_lt_sqrt_seventeen]))
private lemma two_sqrt17_smul_inv_smul (A : Matrix (Fin 5) (Fin 5) ℂ) :
    (2 * ((Real.sqrt 17 : ℝ) : ℂ)) • (((1 : ℂ) / (2 * ((Real.sqrt 17 : ℝ) : ℂ))) • A) = A := by
  rw [smul_smul, mul_one_div_cancel two_sqrt17_ne_zero, one_smul]
private lemma complex_sq_sqrt_seventeen : (((Real.sqrt 17 : ℝ) : ℂ)) ^ 2 = 17 := by
  exact_mod_cast sq_sqrt_seventeen
private lemma complex_cube_sqrt_seventeen :
    (((Real.sqrt 17 : ℝ) : ℂ)) ^ 3 = 17 * ((Real.sqrt 17 : ℝ) : ℂ) := by
  linear_combination (((Real.sqrt 17 : ℝ) : ℂ)) * complex_sq_sqrt_seventeen
private lemma complex_sq_kappaPlus :
    (kappaPlus : ℂ) ^ 2 = 2 * ((Real.sqrt 17 : ℝ) : ℂ) + 2 := by exact_mod_cast sq_kappaPlus

/-- The five spectral matrices sum to the $5 \times 5$ identity matrix:
$M_1 + M_1^* + M_+ + M_- + M_5 = I_5$. -/
theorem hypMat_sum_eq_one :
    hypMat1 + hypMat1Conj + hypMatPlus + hypMatMinus + hypMat5 = 1 := by
  suffices hscaled : (2 * ((Real.sqrt 17 : ℝ) : ℂ)) •
      (hypMat1 + hypMat1Conj + hypMatPlus + hypMatMinus + hypMat5) =
      (2 * ((Real.sqrt 17 : ℝ) : ℂ)) • (1 : Matrix (Fin 5) (Fin 5) ℂ) by
    rw [← one_smul ℂ (hypMat1 + hypMat1Conj + hypMatPlus + hypMatMinus + hypMat5),
      ← inv_mul_cancel₀ two_sqrt17_ne_zero, ← smul_smul, hscaled, smul_smul,
      inv_mul_cancel₀ two_sqrt17_ne_zero, one_smul]
  have h1c : (2 * ((Real.sqrt 17 : ℝ) : ℂ)) • hypMat1Conj =
      ((2 * ((Real.sqrt 17 : ℝ) : ℂ)) • hypMat1).map star := by
    ext i j; simp only [hypMat1Conj_def, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Complex.star_def, map_mul, map_ofNat, Complex.conj_ofReal]
  simp only [smul_add, h1c]
  rw [hypMat1_def, hypMatPlus_def, hypMatMinus_def, hypMat5_def]
  simp only [two_sqrt17_smul_inv_smul]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.add_apply, Matrix.map_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, reduceIte, kappa1_def, kappa3_def,
      hypLambdaPlus_def, hypLambdaMinus_def, tau1Plus_def, tau1Minus_def, tau2Plus_def,
      tau2Minus_def, tau3Plus_def, tau3Minus_def, complex_sq_kappaPlus, Complex.star_def,
      map_div₀, map_add, map_sub, map_mul, map_neg, map_one, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I] <;> push_cast <;> ring

private lemma mul_smul_eq_smul_of_mul_eq {A : Matrix (Fin 5) (Fin 5) ℂ} {c μ : ℂ}
    (h : hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * A = μ • A) :
    hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * (c • A) = μ • (c • A) := by
  rw [Matrix.mul_smul, h, smul_comm]

/-- Left-eigenspace identity $\hat{M} M_1 = \lambda_1 M_1$ over $\mathbb{C}$. -/
theorem hyperbolicCoxeterMat_mul_hypMat1 :
    hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * hypMat1 = hypLambda1 • hypMat1 := by
  rw [hypMat1_def]; refine mul_smul_eq_smul_of_mul_eq ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Fin.sum_univ_five,
      hyperbolicCoxeterMat_def, Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hypLambda1_def, kappa1_def, kappa3_def, kappaMinus_eq_mul_kappaPlus, kappa2_eq_mul_kappaPlus,
      kappa4_eq_mul_kappaPlus, sqrt_10s_sub_26, sqrt_two_mul_25s_sub_103, complex_sq_kappaPlus] <;>
    push_cast <;> ring_nf <;> simp only [Complex.I_sq, complex_sq_kappaPlus] <;> ring_nf <;>
    simp only [complex_sq_sqrt_seventeen, complex_cube_sqrt_seventeen] <;> ring

/-- Left-eigenspace identity $\hat{M} M_1^* = \lambda_2 M_1^*$ over $\mathbb{C}$. -/
theorem hyperbolicCoxeterMat_mul_hypMat1Conj :
    hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * hypMat1Conj = hypLambda2 • hypMat1Conj := by
  have hconj := congrArg (fun A ↦ A.map (starRingEnd ℂ)) hyperbolicCoxeterMat_mul_hypMat1
  have hM : (hyperbolicCoxeterMat.map (Int.castRingHom ℂ)).map (starRingEnd ℂ) =
      hyperbolicCoxeterMat.map (Int.castRingHom ℂ) := by ext i j; simp
  have hR : (hypLambda1 • hypMat1).map (starRingEnd ℂ) = hypLambda2 • hypMat1Conj := by
    ext i j; simp [hypLambda2_def, hypMat1Conj_def, Complex.star_def]
  rw [Matrix.map_mul, hM] at hconj; exact hconj.trans hR

/-- Left-eigenspace identity $\hat{M} M_+ = \lambda_+ M_+$ over $\mathbb{C}$. -/
theorem hyperbolicCoxeterMat_mul_hypMatPlus :
    hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * hypMatPlus =
      (hypLambdaPlus : ℂ) • hypMatPlus := by
  rw [hypMatPlus_def]; refine mul_smul_eq_smul_of_mul_eq ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Fin.sum_univ_five,
      hyperbolicCoxeterMat_def, Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hypLambdaPlus_def, tau1Minus_def, tau2Plus_def, tau3Plus_def, kappaMinus_eq_mul_kappaPlus,
      tau4_eq_mul_kappaPlus, tau5_eq_mul_kappaPlus, sqrt_206_add_50s, sqrt_38_add_10s,
      sqrt_26_add_10s] <;> push_cast <;> ring_nf <;> simp only [complex_sq_kappaPlus] <;>
    ring_nf <;> simp only [complex_sq_sqrt_seventeen] <;> ring

/-- Left-eigenspace identity $\hat{M} M_- = \lambda_- M_-$ over $\mathbb{C}$. -/
theorem hyperbolicCoxeterMat_mul_hypMatMinus :
    hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * hypMatMinus =
      (hypLambdaMinus : ℂ) • hypMatMinus := by
  rw [hypMatMinus_def]; refine mul_smul_eq_smul_of_mul_eq ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Fin.sum_univ_five,
      hyperbolicCoxeterMat_def, Matrix.map_apply, Int.coe_castRingHom, Matrix.smul_apply,
      smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hypLambdaMinus_def, tau1Plus_def, tau2Minus_def, tau3Minus_def, kappaMinus_eq_mul_kappaPlus,
      tau4_eq_mul_kappaPlus, tau5_eq_mul_kappaPlus, sqrt_206_add_50s, sqrt_38_add_10s,
      sqrt_26_add_10s] <;> push_cast <;> ring_nf <;> simp only [complex_sq_kappaPlus] <;>
    ring_nf <;> simp only [complex_sq_sqrt_seventeen] <;> ring

/-- Left-eigenspace identity $\hat{M} M_5 = \lambda_5 M_5$ over $\mathbb{C}$. -/
theorem hyperbolicCoxeterMat_mul_hypMat5 :
    hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * hypMat5 = hypLambda5 • hypMat5 := by
  rw [hypMat5_def]; refine mul_smul_eq_smul_of_mul_eq ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mul_apply, Fin.sum_univ_five,
      hyperbolicCoxeterMat_def, hypLambda5_def, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

private lemma zpow_map_mul_eq_zpow_smul {B : Matrix (Fin 5) (Fin 5) ℂ} {μ : ℂ} (hμ : μ ≠ 0)
    (hMB : hyperbolicCoxeterMat.map (Int.castRingHom ℂ) * B = μ • B) (k : ℤ) :
    ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℂ) * B = (μ ^ k) • B := by
  let φ : Matrix (Fin 5) (Fin 5) ℤ →+* Matrix (Fin 5) (Fin 5) ℂ := (Int.castRingHom ℂ).mapMatrix
  let Uℂ : (Matrix (Fin 5) (Fin 5) ℂ)ˣ := Units.map φ.toMonoidHom hyperbolicCoxeterMatUnit
  have hU0 : (Uℂ : Matrix (Fin 5) (Fin 5) ℂ) = hyperbolicCoxeterMat.map (Int.castRingHom ℂ) := rfl
  have hUval : ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
      Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℂ) =
      ((Uℂ ^ k : (Matrix (Fin 5) (Fin 5) ℂ)ˣ) : Matrix (Fin 5) (Fin 5) ℂ) := by
    rw [← map_zpow]; rfl
  rw [hUval]
  have hnat : ∀ n : ℕ, ((Uℂ ^ n : (Matrix (Fin 5) (Fin 5) ℂ)ˣ) : Matrix (Fin 5) (Fin 5) ℂ) * B =
      (μ ^ n) • B := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Units.val_mul, mul_assoc, ih, Matrix.mul_smul, hU0, hMB, smul_smul, ← pow_succ]
  cases k with
  | ofNat n => simpa using hnat n
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    have hμn : μ ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hμ
    rw [← one_smul ℂ ((↑(Uℂ ^ (n + 1))⁻¹ : Matrix (Fin 5) (Fin 5) ℂ) * B),
      ← inv_mul_cancel₀ hμn, ← smul_smul, ← Matrix.mul_smul, ← hnat (n + 1), ← mul_assoc,
      Units.inv_mul, one_mul]

/-- Exact spectral matrix power decomposition
$\hat{M}^k = \lambda_1^k M_1 + \lambda_2^k M_1^* + \lambda_+^k M_+ + \lambda_-^k M_- +
\lambda_5^k M_5$ for all $k \in \mathbb{Z}$. -/
theorem hyperbolicCoxeterMatUnit_zpow_eq_spectral (k : ℤ) :
    ((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℂ) =
      hypLambda1 ^ k • hypMat1 + hypLambda2 ^ k • hypMat1Conj +
        (hypLambdaPlus : ℂ) ^ k • hypMatPlus + (hypLambdaMinus : ℂ) ^ k • hypMatMinus +
        hypLambda5 ^ k • hypMat5 := by
  rw [← mul_one (((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
      Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℂ)), ← hypMat_sum_eq_one]
  simp only [mul_add,
    zpow_map_mul_eq_zpow_smul hypLambda1_ne_zero hyperbolicCoxeterMat_mul_hypMat1,
    zpow_map_mul_eq_zpow_smul hypLambda2_ne_zero hyperbolicCoxeterMat_mul_hypMat1Conj,
    zpow_map_mul_eq_zpow_smul hypLambdaPlus_ne_zero hyperbolicCoxeterMat_mul_hypMatPlus,
    zpow_map_mul_eq_zpow_smul hypLambdaMinus_ne_zero hyperbolicCoxeterMat_mul_hypMatMinus,
    zpow_map_mul_eq_zpow_smul hypLambda5_ne_zero hyperbolicCoxeterMat_mul_hypMat5]

/-- Entrywise spectral power formula
$\hat{a}_{\nu\mu}(k) = \lambda_1^k (M_1)_{\nu\mu} + \lambda_2^k (M_1^*)_{\nu\mu} +
\lambda_+^k (M_+)_{\nu\mu} + \lambda_-^k (M_-)_{\nu\mu} + \lambda_5^k (M_5)_{\nu\mu}$
for all $\nu, \mu \in \mathrm{Fin}\;5$ and all $k \in \mathbb{Z}$. -/
theorem hypCoeff_eq_spectral (ν μ : Fin 5) (k : ℤ) :
    (hypCoeff ν μ k : ℂ) =
      hypLambda1 ^ k * hypMat1 ν μ + hypLambda2 ^ k * hypMat1Conj ν μ +
        (hypLambdaPlus : ℂ) ^ k * hypMatPlus ν μ + (hypLambdaMinus : ℂ) ^ k * hypMatMinus ν μ +
        hypLambda5 ^ k * hypMat5 ν μ := by
  simpa [hypCoeff_def] using congrArg (fun A ↦ A ν μ) (hyperbolicCoxeterMatUnit_zpow_eq_spectral k)

/-- `hyperbolicCoxeterMatUnit ^ k = 1` holds if and only if `k = 0`. -/
@[simp] theorem hyperbolicCoxeterMatUnit_zpow_eq_one_iff (k : ℤ) :
    hyperbolicCoxeterMatUnit ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, zpow_zero]⟩
  have hmul := zpow_map_mul_eq_zpow_smul hypLambdaPlus_ne_zero hyperbolicCoxeterMat_mul_hypMatPlus k
  have hone : (1 : Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℂ) = 1 :=
    map_one (Int.castRingHom ℂ).mapMatrix
  rw [hk, Units.val_one, hone, one_mul] at hmul
  have h10 := congrArg (fun A ↦ A 1 0) hmul
  simp only [Matrix.smul_apply, smul_eq_mul] at h10
  have hp10 : hypMatPlus 1 0 ≠ 0 := by
    rw [hypMatPlus_def]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    exact mul_ne_zero (one_div_ne_zero two_sqrt17_ne_zero)
      (Complex.ofReal_ne_zero.mpr kappaPlus_pos.ne')
  have hpowC : (hypLambdaPlus : ℂ) ^ k = 1 :=
    mul_right_cancel₀ hp10 (by simpa [one_mul] using h10.symm)
  have hpowR : hypLambdaPlus ^ k = 1 := by exact_mod_cast hpowC
  exact (zpow_eq_one_iff_right₀ hypLambdaPlus_pos.le one_lt_hypLambdaPlus.ne').mp hpowR

/-- An integer power `hyperbolicCoxeter ^ k` equals `1` if and only if `k = 0`. -/
@[simp] theorem hyperbolicCoxeter_zpow_eq_one_iff (k : ℤ) :
    hyperbolicCoxeter ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, zpow_zero]⟩
  have hunit : hyperbolicCoxeterMatUnit ^ k = 1 := by
    ext i j; have hact := hyperbolicCoxeter_zpow_rootComb k (Pi.single j 1); rw [hk] at hact
    have hvec := rootComb_injective hact.symm
    by_cases hij : i = j <;> simpa [Matrix.mulVec_single_one, hij] using congrFun hvec i
  exact (hyperbolicCoxeterMatUnit_zpow_eq_one_iff k).mp hunit

/-- `hyperbolicCoxeter` has infinite order in `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
theorem not_isOfFinOrder_hyperbolicCoxeter : ¬ IsOfFinOrder hyperbolicCoxeter := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have hn0 : (n : ℤ) = 0 :=
    (hyperbolicCoxeter_zpow_eq_one_iff n).mp (by simpa [zpow_natCast] using hpow)
  omega

/-! ### Section 4: Erratum 2 Disproof, Repaired Orbit Formula, and Small-Power Formulas -/

/-- Unweighted-$M_5$ spectral matrix sum
$M_1 \lambda_1^k + M_1^* \lambda_2^k + M_+ \lambda_+^k + M_- \lambda_-^k + M_5$ omitting the
alternating factor $\lambda_5^k = (-1)^k$ on $M_5$. -/
noncomputable def paperHypSpectralMat (k : ℤ) : Matrix (Fin 5) (Fin 5) ℂ :=
  hypLambda1 ^ k • hypMat1 + hypLambda2 ^ k • hypMat1Conj +
    (hypLambdaPlus : ℂ) ^ k • hypMatPlus + (hypLambdaMinus : ℂ) ^ k • hypMatMinus + hypMat5
/-- Definitional unfolding of `paperHypSpectralMat`. -/
theorem paperHypSpectralMat_def (k : ℤ) : paperHypSpectralMat k =
    hypLambda1 ^ k • hypMat1 + hypLambda2 ^ k • hypMat1Conj +
      (hypLambdaPlus : ℂ) ^ k • hypMatPlus + (hypLambdaMinus : ℂ) ^ k • hypMatMinus +
      hypMat5 := rfl

/-- Vector in `Fin 6 → ℝ` obtained by applying `paperHypSpectralMat k` to integer root
coordinates $(q, r, l, m, n) \in \mathbb{Z}^5$ in the simple-root basis. -/
noncomputable def paperHypOrbitClosed (k q r l m n : ℤ) : Fin 6 → ℝ :=
  ∑ ν : Fin 5,
    ((paperHypSpectralMat k).mulVec ![(q : ℂ), (r : ℂ), (l : ℂ), (m : ℂ), (n : ℂ)] ν).re •
      simpleRoot ν
/-- Definitional unfolding of `paperHypOrbitClosed`. -/
theorem paperHypOrbitClosed_def (k q r l m n : ℤ) : paperHypOrbitClosed k q r l m n =
    ∑ ν : Fin 5,
      ((paperHypSpectralMat k).mulVec ![(q : ℂ), (r : ℂ), (l : ℂ), (m : ℂ), (n : ℂ)] ν).re •
        simpleRoot ν := rfl

/-- Repaired spectral matrix
$M_1 \lambda_1^k + M_1^* \lambda_2^k + M_+ \lambda_+^k + M_- \lambda_-^k + M_5 \lambda_5^k$
restoring $\lambda_5^k = (-1)^k$ on $M_5$. -/
noncomputable def hypSpectralMat (k : ℤ) : Matrix (Fin 5) (Fin 5) ℂ :=
  hypLambda1 ^ k • hypMat1 + hypLambda2 ^ k • hypMat1Conj +
    (hypLambdaPlus : ℂ) ^ k • hypMatPlus + (hypLambdaMinus : ℂ) ^ k • hypMatMinus +
    hypLambda5 ^ k • hypMat5
/-- Definitional unfolding of `hypSpectralMat`. -/
theorem hypSpectralMat_def (k : ℤ) : hypSpectralMat k =
    hypLambda1 ^ k • hypMat1 + hypLambda2 ^ k • hypMat1Conj +
      (hypLambdaPlus : ℂ) ^ k • hypMatPlus + (hypLambdaMinus : ℂ) ^ k • hypMatMinus +
      hypLambda5 ^ k • hypMat5 := rfl

/-- Repaired closed-form orbit expression for `(hyperbolicCoxeter ^ k) (rootVec q r l m n)` valid
for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
noncomputable def hypOrbitClosed (k q r l m n : ℤ) : Fin 6 → ℝ :=
  ∑ ν : Fin 5,
    ((hypSpectralMat k).mulVec ![(q : ℂ), (r : ℂ), (l : ℂ), (m : ℂ), (n : ℂ)] ν).re •
      simpleRoot ν
/-- Definitional unfolding of `hypOrbitClosed`. -/
theorem hypOrbitClosed_def (k q r l m n : ℤ) : hypOrbitClosed k q r l m n =
    ∑ ν : Fin 5,
      ((hypSpectralMat k).mulVec ![(q : ℂ), (r : ℂ), (l : ℂ), (m : ℂ), (n : ℂ)] ν).re •
        simpleRoot ν := rfl

/-- Sharp repaired closed-form orbit theorem: `(hyperbolicCoxeter ^ k) (rootVec q r l m n)` equals
`hypOrbitClosed k q r l m n` for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
theorem hyperbolicCoxeter_zpow_rootVec_eq_hypOrbitClosed (k q r l m n : ℤ) :
    (hyperbolicCoxeter ^ k) (rootVec q r l m n) = hypOrbitClosed k q r l m n := by
  rw [rootVec_def, hyperbolicCoxeter_zpow_rootComb, rootComb_def, hypOrbitClosed_def,
    hypSpectralMat_def, ← hyperbolicCoxeterMatUnit_zpow_eq_spectral]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1
  have hvec : ![(q : ℂ), (r : ℂ), (l : ℂ), (m : ℂ), (n : ℂ)] =
      fun μ ↦ (![q, r, l, m, n] μ : ℂ) := by ext μ; fin_cases μ <;> rfl
  rw [hvec]
  have hcast :
      ((((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
          Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℂ)).mulVec
        (fun μ ↦ (![q, r, l, m, n] μ : ℂ)) ν) =
      ((((hyperbolicCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
          Matrix (Fin 5) (Fin 5) ℤ).mulVec ![q, r, l, m, n] ν : ℤ) : ℂ) := by
    simp [Matrix.mulVec, dotProduct]
  rw [hcast, Complex.intCast_re]

/-- Exact error identity comparing `paperHypOrbitClosed` against the true orbit
`(hyperbolicCoxeter ^ k) (rootVec q r l m n)` for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
theorem paperHypOrbitClosed_eq_add_error (k q r l m n : ℤ) :
    paperHypOrbitClosed k q r l m n =
      (hyperbolicCoxeter ^ k) (rootVec q r l m n) +
        ((1 - (-1 : ℝ) ^ k) / 2 * ((l : ℝ) - (n : ℝ))) • (simpleRoot 2 - simpleRoot 4) := by
  rw [hyperbolicCoxeter_zpow_rootVec_eq_hypOrbitClosed, paperHypOrbitClosed_def,
    hypOrbitClosed_def]
  set c : ℝ := (1 - (-1 : ℝ) ^ k) / 2
  have hdiff : paperHypSpectralMat k = hypSpectralMat k + (2 * (c : ℂ)) • hypMat5 := by
    rw [paperHypSpectralMat_def, hypSpectralMat_def, hypLambda5_def]
    have hc : 2 * (c : ℂ) = 1 - (-1 : ℂ) ^ k := by simp only [c]; push_cast; ring
    rw [hc, sub_smul, one_smul]; abel
  rw [hdiff]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Complex.add_re, add_smul, Finset.sum_add_distrib]
  congr 1
  have h5 (ν : Fin 5) :
      (2 * (c : ℂ) * hypMat5.mulVec ![(q : ℂ), (r : ℂ), (l : ℂ), (m : ℂ), (n : ℂ)] ν).re =
        ![0, 0, c * ((l : ℝ) - (n : ℝ)), 0, -(c * ((l : ℝ) - (n : ℝ)))] ν := by
    rw [hypMat5_def, Matrix.smul_mulVec]
    fin_cases ν <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
        Fin.sum_univ_five, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.intCast_re, Complex.intCast_im] <;> ring
  simp only [h5, Fin.sum_univ_five, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zero_smul, neg_smul, zero_add, add_zero, smul_sub]; abel

/-- The simple root $\alpha_1 = \mathrm{rootVec}\;0\;0\;1\;0\;0$ belongs to `extRealRoots`. -/
theorem rootVec_zero_zero_one_zero_zero_mem_extRealRoots :
    rootVec 0 0 1 0 0 ∈ extRealRoots := by
  have h : rootVec 0 0 1 0 0 = simpleRoot 2 := by simp [rootVec_eq_linear_comb]
  exact h ▸ simpleRoot_mem_extRealRoots 2

/-- Counterexample for odd $k$: at $k = 1$ on the real root
$\alpha_1 = \mathrm{rootVec}\;0\;0\;1\;0\;0 \in \mathrm{extRealRoots}$,
`(hyperbolicCoxeter ^ (1 : ℤ)) (rootVec 0 0 1 0 0) ≠ paperHypOrbitClosed 1 0 0 1 0 0`. -/
theorem hyperbolicCoxeter_zpow_one_rootVec_ne_paperHypOrbitClosed :
    (hyperbolicCoxeter ^ (1 : ℤ)) (rootVec 0 0 1 0 0) ≠ paperHypOrbitClosed 1 0 0 1 0 0 := by
  intro h; have herr := paperHypOrbitClosed_eq_add_error 1 0 0 1 0 0
  rw [← h] at herr; have h0 := congrFun herr 0; simp at h0

/-- The expression `paperHypOrbitClosed` agrees with
`(hyperbolicCoxeter ^ k) (rootVec q r l m n)` whenever $k$ is even. -/
theorem hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_of_even {k : ℤ} (hk : Even k)
    (q r l m n : ℤ) :
    (hyperbolicCoxeter ^ k) (rootVec q r l m n) = paperHypOrbitClosed k q r l m n := by
  rw [paperHypOrbitClosed_eq_add_error, hk.neg_one_zpow]; simp

/-- Necessary and sufficient condition for `paperHypOrbitClosed` to agree with
`(hyperbolicCoxeter ^ k) (rootVec q r l m n)`: either $k$ is even or $l = n$. -/
theorem hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_iff (k q r l m n : ℤ) :
    (hyperbolicCoxeter ^ k) (rootVec q r l m n) = paperHypOrbitClosed k q r l m n ↔
      Even k ∨ l = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hk : Even k
    · exact Or.inl hk
    · right
      have hodd : Odd k := Int.not_even_iff_odd.mp hk
      have herr := paperHypOrbitClosed_eq_add_error k q r l m n
      rw [← h, hodd.neg_one_zpow] at herr
      have h0 := congrFun herr 0
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, simpleRoot_two,
        simpleRoot_four, Matrix.cons_val_zero] at h0
      exact_mod_cast (by linarith : (l : ℝ) = (n : ℝ))
  · rcases h with hk | hln
    · exact hyperbolicCoxeter_zpow_rootVec_eq_paperHypOrbitClosed_of_even hk q r l m n
    · rw [paperHypOrbitClosed_eq_add_error, hln]; simp

/-- Explicit integer root-coordinate formula for $\hat{\sigma}^{-2}(\alpha)$ (`k = -2`). -/
theorem hyperbolicCoxeter_zpow_neg_two_rootVec (q r l m n : ℤ) :
    (hyperbolicCoxeter ^ (-2 : ℤ)) (rootVec q r l m n) =
      rootVec (l + n - r) (3 * l - 2 * m + 3 * n - q - r)
        (4 * l - 2 * m + 3 * n - 2 * q - r) (2 * l - m + 2 * n - 2 * q)
        (3 * l - 2 * (m - 2 * n + q) - r) := by
  rw [rootVec_def, hyperbolicCoxeter_zpow_rootComb, rootVec_def]; congr 1
  have hmat : ((hyperbolicCoxeterMatUnit ^ (-2 : ℤ) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
      Matrix (Fin 5) (Fin 5) ℤ) = hyperbolicCoxeterMatInv * hyperbolicCoxeterMatInv := by
    change ((hyperbolicCoxeterMatUnit⁻¹ ^ (2 : ℕ) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
      Matrix (Fin 5) (Fin 5) ℤ) = _
    rw [Units.val_pow_eq_pow_val, coe_hyperbolicCoxeterMatUnit_inv, sq]
  rw [hmat]; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Fin.sum_univ_five, hyperbolicCoxeterMatInv_def, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Explicit integer root-coordinate formula for $\hat{\sigma}^{-1}(\alpha)$ (`k = -1`). -/
theorem hyperbolicCoxeter_zpow_neg_one_rootVec (q r l m n : ℤ) :
    (hyperbolicCoxeter ^ (-1 : ℤ)) (rootVec q r l m n) =
      rootVec (r - q) (l + n - q) (l - m + 2 * n - q) (l - m + n) (2 * l - m + n - q) := by
  rw [rootVec_def, hyperbolicCoxeter_zpow_rootComb, zpow_neg_one,
    coe_hyperbolicCoxeterMatUnit_inv, rootVec_def]; congr 1
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.mulVec, dotProduct,
      Fin.sum_univ_five, hyperbolicCoxeterMatInv_def, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- Explicit integer root-coordinate formula for $\hat{\sigma}^2(\alpha)$ (`k = 2`). -/
theorem hyperbolicCoxeter_sq_rootVec (q r l m n : ℤ) :
    (hyperbolicCoxeter ^ 2) (rootVec q r l m n) =
      rootVec (q + 3 * r - 2 * l + 2 * m - 2 * n) (q + 4 * r - 3 * l + 4 * m - 3 * n)
        (q + 2 * r - l + 2 * m - 2 * n) (2 * q + 2 * r - 2 * l + 3 * m - 2 * n)
        (q + 2 * r - 2 * l + 2 * m - n) := by
  rw [sq, mul_apply_eq_comp, hyperbolicCoxeter_rootVec, hyperbolicCoxeter_rootVec, rootVec_inj]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

end Papers.arxiv_2509_01738
