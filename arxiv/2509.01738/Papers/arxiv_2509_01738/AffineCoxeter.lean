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

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2509_01738.RootSystem

/-!
# Affine $\mathbf{A}_3^{(1)}$ Coxeter Element, Four-Step Recurrence, and Closed Orbits

Affine Coxeter element $\sigma = \sigma_2\sigma_0\sigma_1\sigma_3$ of the $\mathbf{A}_3^{(1)}$
affine Weyl subgroup, its unimodular root-coordinate matrix $M \in \mathrm{SL}_5(\mathbb{Z})$ and
explicit integer inverse, characteristic polynomials on $\mathbb{Z}^5$ and the affine $\mathbb{Z}^4$
subspace, four-step recurrence and unique $(A, B, C, D)$ polynomial-exponential matrix
decomposition, infinite order of $\sigma$, and disproof with sharp repair of the closed orbit
formula, all formalized under standard Lean axioms.

## Main declarations

- `affineCoxeter`, `affineCoxeter_coord`, `affineCoxeter_symm_coord`, `affineCoxeterMat`,
  `affineCoxeterMatInv`, `affineCoxeterMatUnit`, `affCoeff`, `affineCoxeter_zpow_rootComb`,
  `affineCoxeter_zpow_rootComb_eq_sum`: affine Coxeter element $\sigma$, coordinate and
  root-lattice actions, $\mathrm{SL}_5(\mathbb{Z})$ matrix $M$, and power coefficients
  $a_{\nu\mu}(k)$.
- `affineCoxeterMat_det`, `affineCoxeterMat_charpoly`, `affineCoxeterMat_submatrix_succ_charpoly`,
  `affineRecurrencePoly`, `affineRecurrencePoly_factor`, `affineCoxeterMat_four_step`,
  `affCoeff_recurrence`, `affMatA`, `affMatB`, `affMatC`, `affMatD`, `affMat_abcd_unique`,
  `affineCoxeterMatUnit_zpow_eq_abcd`, `affCoeff_eq_abcd`, `affineCoxeter_zpow_eq_one_iff`,
  `not_isOfFinOrder_affineCoxeter`: characteristic polynomials, four-step recurrence, unique
  $(A, B, C, D)$ decomposition, closed power formula for all $k \in \mathbb{Z}$, and infinite
  order of $\sigma$.
- `paperAffOrbitClosed`, `affOrbitClosed`, `affineCoxeter_zpow_rootVec_eq_affOrbitClosed`,
  `affineCoxeter_zpow_rootVec`, `paperAffOrbitClosed_eq_add_error`,
  `affineCoxeter_zpow_zero_rootVec_ne_paperAffOrbitClosed`,
  `affineCoxeter_zpow_one_rootVec_ne_paperAffOrbitClosed`: disproof of the printed closed orbit
  formula on $\alpha_0 \in \Delta$ at $k = 0, 1$ and exact repaired closed formulas over
  $\mathbb{R}$ and $\mathbb{Z}$.

## Source correspondence

- `AffineWeyl.tex` (`arXiv:2509.01738`, formalized under
  standard Lean axioms), Section 2
  (lines 122–163): affine Coxeter element `\label{Coxelaff}` (line 124), root-coordinate matrix
  $M$ `\label{Cox12}` (lines 128–136), four-step recurrence and characteristic equation
  (lines 140–146), $(A, B, C, D)$ power expansion `\label{ABCD}` and coupled initial-condition
  equations (lines 148–156), and closed orbit formula `\label{sigmacl}` (lines 159–162).

## Formalization Notes

- **Erratum 1 (`AffineWeyl.tex`, line 159)**: In the $\alpha_0$ coefficient of
  the printed closed orbit formula, a `+` sign was dropped between $q$ and $(2r - 2m - q)(-1)^k$
  (producing $q(2r - 2m - q)(-1)^k$ instead of $q + (2r - 2m - q)(-1)^k$), and $+ r$ was
  duplicated inside $4(r - l + m - n + r)k$. On the affine simple root $\alpha_0 = (0, 1, 0, 0, 0)
  \in \Delta$, the printed formula gives $\frac{1}{2}\alpha_0 \neq \alpha_0$ at $k = 0$
  (`affineCoxeter_zpow_zero_rootVec_ne_paperAffOrbitClosed`) and fails at $k = 1$
  (`affineCoxeter_zpow_one_rootVec_ne_paperAffOrbitClosed`). Restoring the `+` sign and removing
  the duplicate $+ r$ yields the exact closed orbit formula for all $k, q, r, l, m, n \in
  \mathbb{Z}$ (`affineCoxeter_zpow_rootVec_eq_affOrbitClosed`).
-/

@[expose] public section

open scoped Matrix
open Polynomial

namespace Papers.arxiv_2509_01738

/-! ### Section 1: Affine Coxeter Element and Unimodular Root-Coordinate Matrix -/

/-- The affine $\mathbf{A}_3^{(1)}$ Coxeter element $\sigma = \sigma_2\sigma_0\sigma_1\sigma_3$
(`weylRefl 3 * weylRefl 1 * weylRefl 2 * weylRefl 4`) on `Fin 6 → ℝ`. -/
def affineCoxeter : (Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ) :=
  weylRefl 3 * weylRefl 1 * weylRefl 2 * weylRefl 4
/-- Definitional unfolding of `affineCoxeter`. -/
theorem affineCoxeter_def :
    affineCoxeter = weylRefl 3 * weylRefl 1 * weylRefl 2 * weylRefl 4 := rfl

/-- Pointwise evaluation of `affineCoxeter` as four affine reflections. -/
@[simp] theorem affineCoxeter_apply (x : Fin 6 → ℝ) :
    affineCoxeter x = weylRefl 3 (weylRefl 1 (weylRefl 2 (weylRefl 4 x))) := by
  rw [affineCoxeter_def]; simp only [mul_apply_eq_comp]

/-- `LinearEquiv.symm` inverse of `affineCoxeter`. -/
@[simp] theorem affineCoxeter_symm :
    affineCoxeter.symm = weylRefl 4 * weylRefl 2 * weylRefl 1 * weylRefl 3 := by
  ext x j
  have h : affineCoxeter (weylRefl 4 (weylRefl 2 (weylRefl 1 (weylRefl 3 x)))) = x := by simp
  have hinv := congrArg (fun v ↦ (affineCoxeter⁻¹) v) h.symm
  rw [← mul_apply_eq_comp, inv_mul_cancel] at hinv
  simpa [LinearEquiv.coe_inv, mul_apply_eq_comp] using congrFun hinv j

/-- Group inverse of `affineCoxeter` as the reversed reflection product. -/
theorem affineCoxeter_inv :
    affineCoxeter⁻¹ = weylRefl 4 * weylRefl 2 * weylRefl 1 * weylRefl 3 := affineCoxeter_symm

/-- Explicit ambient coordinate formula for `affineCoxeter` on `Fin 6 → ℝ`. -/
theorem affineCoxeter_coord (q : Fin 6 → ℝ) :
    affineCoxeter q = ![q 2 - q 5, q 3, q 0, q 1 + q 5, q 1 - q 2 + q 4 + q 5, q 5] := by
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, affineCoxeter_apply, weylRefl_apply,
      lorentzForm_apply, simpleRoot_one, simpleRoot_two, simpleRoot_three, simpleRoot_four,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

/-- Explicit ambient coordinate formula for `affineCoxeter.symm` on `Fin 6 → ℝ`. -/
theorem affineCoxeter_symm_coord (q : Fin 6 → ℝ) :
    affineCoxeter.symm q = ![q 2, q 3 - q 5, q 0 + q 5, q 1, q 0 - q 3 + q 4 + q 5, q 5] := by
  ext j; fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, affineCoxeter_symm, mul_apply_eq_comp,
      weylRefl_apply, lorentzForm_apply, simpleRoot_one, simpleRoot_two, simpleRoot_three,
      simpleRoot_four, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val] <;> ring

/-- `affineCoxeter` belongs to `affineWeylSubgroup`. -/
theorem affineCoxeter_mem_affineWeylSubgroup : affineCoxeter ∈ affineWeylSubgroup := by
  rw [affineCoxeter_def]
  exact mul_mem (mul_mem (mul_mem (weylRefl_succ_mem_affineWeylSubgroup 2)
    (weylRefl_succ_mem_affineWeylSubgroup 0)) (weylRefl_succ_mem_affineWeylSubgroup 1))
    (weylRefl_succ_mem_affineWeylSubgroup 3)

/-- Every integer power `affineCoxeter ^ k` belongs to `affineWeylSubgroup`. -/
theorem affineCoxeter_zpow_mem_affineWeylSubgroup (k : ℤ) :
    affineCoxeter ^ k ∈ affineWeylSubgroup := zpow_mem affineCoxeter_mem_affineWeylSubgroup k

/-- `affineCoxeter` preserves `lorentzForm`. -/
theorem lorentzForm_affineCoxeter (x y : Fin 6 → ℝ) :
    lorentzForm (affineCoxeter x) (affineCoxeter y) = lorentzForm x y :=
  lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
    (affineWeylSubgroup_le_hyperbolicWeylSubgroup affineCoxeter_mem_affineWeylSubgroup) x y

/-- Every integer power `affineCoxeter ^ k` preserves `lorentzForm`. -/
@[simp high] theorem lorentzForm_affineCoxeter_zpow (k : ℤ) (x y : Fin 6 → ℝ) :
    lorentzForm ((affineCoxeter ^ k) x) ((affineCoxeter ^ k) y) = lorentzForm x y :=
  lorentzForm_apply_of_mem_hyperbolicWeylSubgroup
    (affineWeylSubgroup_le_hyperbolicWeylSubgroup (affineCoxeter_zpow_mem_affineWeylSubgroup k)) x y

/-- `affineRealRoots` is invariant under every integer power of `affineCoxeter`. -/
theorem mem_affineRealRoots_affineCoxeter_zpow (k : ℤ) {α : Fin 6 → ℝ}
    (hα : α ∈ affineRealRoots) : (affineCoxeter ^ k) α ∈ affineRealRoots :=
  mem_affineRealRoots_of_mem_affineWeylSubgroup (affineCoxeter_zpow_mem_affineWeylSubgroup k) hα

/-- `extRealRoots` is invariant under every integer power of `affineCoxeter`. -/
theorem mem_extRealRoots_affineCoxeter_zpow (k : ℤ) {α : Fin 6 → ℝ} (hα : α ∈ extRealRoots) :
    (affineCoxeter ^ k) α ∈ extRealRoots :=
  mem_extRealRoots_of_mem_hyperbolicWeylSubgroup
    (affineWeylSubgroup_le_hyperbolicWeylSubgroup (affineCoxeter_zpow_mem_affineWeylSubgroup k)) hα

/-- Explicit integer root-coordinate formula for `affineCoxeter (rootVec q r l m n)`. -/
theorem affineCoxeter_rootVec (q r l m n : ℤ) :
    affineCoxeter (rootVec q r l m n) =
      rootVec q (q + r - l + 2 * m - n) (r - l + m) (2 * r - l + m - n) (r + m - n) := by
  rw [affineCoxeter_apply, weylRefl_four_rootVec, weylRefl_two_rootVec, weylRefl_one_rootVec,
    weylRefl_three_rootVec, rootVec_inj]
  exact ⟨rfl, by ring, by ring, by ring, by ring⟩

/-- Explicit integer root-coordinate formula for `affineCoxeter (affRootVec r l m n)`. -/
theorem affineCoxeter_affRootVec (r l m n : ℤ) :
    affineCoxeter (affRootVec r l m n) =
      affRootVec (r - l + 2 * m - n) (r - l + m) (2 * r - l + m - n) (r + m - n) := by
  rw [affRootVec_def, affRootVec_def, affineCoxeter_rootVec, rootVec_inj]
  exact ⟨rfl, by ring, rfl, rfl, rfl⟩

/-- The $5 \times 5$ integer matrix $M$ representing `affineCoxeter` in the
simple-root coordinates $(q, r, l, m, n)$ of $(\alpha_{-1}, \alpha_0, \alpha_1, \alpha_2,
\alpha_3)$. -/
def affineCoxeterMat : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 1, 1, -1, 2, -1; 0, 1, -1, 1, 0; 0, 2, -1, 1, -1; 0, 1, 0, 1, -1]
/-- Definitional unfolding of `affineCoxeterMat`. -/
theorem affineCoxeterMat_def : affineCoxeterMat =
    !![1, 0, 0, 0, 0; 1, 1, -1, 2, -1; 0, 1, -1, 1, 0; 0, 2, -1, 1, -1; 0, 1, 0, 1, -1] := rfl

/-- Explicit $5 \times 5$ integer inverse matrix $M^{-1}$ of `affineCoxeterMat`. -/
def affineCoxeterMatInv : Matrix (Fin 5) (Fin 5) ℤ :=
  !![1, 0, 0, 0, 0; 1, -1, 1, 0, 1; 1, -1, 1, -1, 2; 0, 0, 1, -1, 1; 1, -1, 2, -1, 1]
/-- Definitional unfolding of `affineCoxeterMatInv`. -/
theorem affineCoxeterMatInv_def : affineCoxeterMatInv =
    !![1, 0, 0, 0, 0; 1, -1, 1, 0, 1; 1, -1, 1, -1, 2; 0, 0, 1, -1, 1; 1, -1, 2, -1, 1] := rfl

/-- Right-inverse identity $M M^{-1} = I_5$ over $\mathbb{Z}$. -/
@[simp] theorem affineCoxeterMat_mul_inv : affineCoxeterMat * affineCoxeterMatInv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [affineCoxeterMat_def, affineCoxeterMatInv_def, Matrix.mul_apply, Fin.sum_univ_five]

/-- Left-inverse identity $M^{-1} M = I_5$ over $\mathbb{Z}$. -/
@[simp] theorem affineCoxeterMatInv_mul : affineCoxeterMatInv * affineCoxeterMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [affineCoxeterMat_def, affineCoxeterMatInv_def, Matrix.mul_apply, Fin.sum_univ_five]

/-- `affineCoxeterMat` bundled as a unit in `(Matrix (Fin 5) (Fin 5) ℤ)ˣ`. -/
def affineCoxeterMatUnit : (Matrix (Fin 5) (Fin 5) ℤ)ˣ :=
  ⟨affineCoxeterMat, affineCoxeterMatInv, affineCoxeterMat_mul_inv, affineCoxeterMatInv_mul⟩
/-- Definitional unfolding of `affineCoxeterMatUnit`. -/
theorem affineCoxeterMatUnit_def : affineCoxeterMatUnit =
    ⟨affineCoxeterMat, affineCoxeterMatInv, affineCoxeterMat_mul_inv,
      affineCoxeterMatInv_mul⟩ := rfl

@[simp, grind =] theorem coe_affineCoxeterMatUnit :
    (affineCoxeterMatUnit : Matrix (Fin 5) (Fin 5) ℤ) = affineCoxeterMat := rfl
/-- Coercion of `affineCoxeterMatUnit⁻¹` to `affineCoxeterMatInv`. -/
theorem coe_affineCoxeterMatUnit_inv :
    (↑affineCoxeterMatUnit⁻¹ : Matrix (Fin 5) (Fin 5) ℤ) = affineCoxeterMatInv := rfl
@[simp] theorem coe_affineCoxeterMatUnit_pow (n : ℕ) :
    ((affineCoxeterMatUnit ^ n : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) =
      affineCoxeterMat ^ n := Units.val_pow_eq_pow_val affineCoxeterMatUnit n

/-- Entrywise integer power coefficient $a_{\nu\mu}(k) = (M^k)_{\nu\mu}$ for $k \in \mathbb{Z}$. -/
def affCoeff (ν μ : Fin 5) (k : ℤ) : ℤ :=
  ((affineCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) ν μ
/-- Definitional unfolding of `affCoeff`. -/
theorem affCoeff_def (ν μ : Fin 5) (k : ℤ) : affCoeff ν μ k =
    ((affineCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) : Matrix (Fin 5) (Fin 5) ℤ) ν μ := rfl

@[simp, grind =] theorem affCoeff_zero (ν μ : Fin 5) :
    affCoeff ν μ 0 = (1 : Matrix (Fin 5) (Fin 5) ℤ) ν μ := rfl
@[simp, grind =] theorem affCoeff_one (ν μ : Fin 5) :
    affCoeff ν μ 1 = affineCoxeterMat ν μ := by simp [affCoeff_def]
@[simp, grind =] theorem affCoeff_neg_one (ν μ : Fin 5) :
    affCoeff ν μ (-1) = affineCoxeterMatInv ν μ := by
  rw [affCoeff_def, zpow_neg_one, coe_affineCoxeterMatUnit_inv]
@[simp] theorem affCoeff_natCast (ν μ : Fin 5) (n : ℕ) :
    affCoeff ν μ n = (affineCoxeterMat ^ n) ν μ := by simp [affCoeff_def]

/-- `affineCoxeter` acts on `rootComb c` via `affineCoxeterMat.mulVec c`. -/
theorem affineCoxeter_rootComb (c : Fin 5 → ℤ) :
    affineCoxeter (rootComb c) = rootComb (affineCoxeterMat.mulVec c) := by
  have hc : c = ![c 0, c 1, c 2, c 3, c 4] := by ext i; fin_cases i <;> rfl
  nth_rw 1 [hc]; rw [← rootVec_def, affineCoxeter_rootVec, rootVec_def]
  congr 1; ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, affineCoxeterMat_def, Matrix.mulVec,
      dotProduct, Fin.sum_univ_five, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] <;> ring

/-- For every $k \in \mathbb{Z}$ and $c \in \mathbb{Z}^5$, `affineCoxeter ^ k` acts on `rootComb c`
via `affineCoxeterMatUnit ^ k`. -/
theorem affineCoxeter_zpow_rootComb (k : ℤ) (c : Fin 5 → ℤ) :
    (affineCoxeter ^ k) (rootComb c) =
      rootComb (((affineCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ).mulVec c) := by
  have hnat : ∀ n : ℕ, ∀ d : Fin 5 → ℤ,
      (affineCoxeter ^ n) (rootComb d) = rootComb ((affineCoxeterMat ^ n).mulVec d) := by
    intro n; induction n with
    | zero => intro d; simp
    | succ n ih =>
      intro d; rw [pow_succ', mul_apply_eq_comp, ih, affineCoxeter_rootComb,
        Matrix.mulVec_mulVec, ← pow_succ']
  cases k with
  | ofNat n => simpa [coe_affineCoxeterMatUnit_pow] using hnat n c
  | negSucc n =>
    rw [zpow_negSucc, zpow_negSucc]
    set U : (Matrix (Fin 5) (Fin 5) ℤ)ˣ := affineCoxeterMatUnit ^ (n + 1)
    have hfwd : (affineCoxeter ^ (n + 1))
        (rootComb ((↑U⁻¹ : Matrix (Fin 5) (Fin 5) ℤ).mulVec c)) = rootComb c := by
      rw [hnat, ← coe_affineCoxeterMatUnit_pow, Matrix.mulVec_mulVec, Units.mul_inv,
        Matrix.one_mulVec]
    have hinv := congrArg (fun v ↦ ((affineCoxeter ^ (n + 1))⁻¹) v) hfwd.symm
    rw [← mul_apply_eq_comp, inv_mul_cancel] at hinv; exact hinv

/-- Double-sum expansion $\sigma^k(\alpha) = \sum_{\nu, \mu} a_{\nu\mu}(k)\, c_\mu\, \alpha_\nu$
of `(affineCoxeter ^ k) (rootComb c)` for all $k \in \mathbb{Z}$. -/
theorem affineCoxeter_zpow_rootComb_eq_sum (k : ℤ) (c : Fin 5 → ℤ) :
    (affineCoxeter ^ k) (rootComb c) =
      ∑ ν : Fin 5, (∑ μ : Fin 5, (affCoeff ν μ k : ℝ) * (c μ : ℝ)) • simpleRoot ν := by
  rw [affineCoxeter_zpow_rootComb, rootComb_def]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  congr 1; simp [Matrix.mulVec, dotProduct, affCoeff_def]

/-! ### Section 2: Characteristic Polynomial, Four-Step Recurrence, and $(A, B, C, D)$ Matrices -/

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

private lemma det_fin_five_of_row_zero {R : Type*} [CommRing R] (A : Matrix (Fin 5) (Fin 5) R)
    (h1 : A 0 1 = 0) (h2 : A 0 2 = 0) (h3 : A 0 3 = 0) (h4 : A 0 4 = 0) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det := by
  have hs0 : (Fin.succAbove (0 : Fin 5)) = Fin.succ := funext fun _ ↦ rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five, hs0, h1, h2, h3, h4]
  change (-1) ^ 0 * A 0 0 * (A.submatrix Fin.succ Fin.succ).det +
    (-1) ^ 1 * 0 * (A.submatrix Fin.succ (Fin.succAbove 1)).det +
    (-1) ^ 2 * 0 * (A.submatrix Fin.succ (Fin.succAbove 2)).det +
    (-1) ^ 3 * 0 * (A.submatrix Fin.succ (Fin.succAbove 3)).det +
    (-1) ^ 4 * 0 * (A.submatrix Fin.succ (Fin.succAbove 4)).det = _
  ring

/-- `affineCoxeterMat` is unimodular of determinant $1$. -/
theorem affineCoxeterMat_det : affineCoxeterMat.det = 1 := by
  rw [det_fin_five_of_row_zero affineCoxeterMat rfl rfl rfl rfl, det_fin_four]
  simp [affineCoxeterMat_def]

/-- Characteristic polynomial of the $4 \times 4$ affine root-coordinate submatrix of $M$:
$\det(X I_4 - M_{\mathrm{aff}}) = (X + 1)^2 (X - 1)^2$ in $\mathbb{Z}[X]$. -/
theorem affineCoxeterMat_submatrix_succ_charpoly :
    (affineCoxeterMat.submatrix Fin.succ Fin.succ).charpoly = (X + 1) ^ 2 * (X - 1) ^ 2 := by
  let Bmat : Matrix (Fin 4) (Fin 4) ℤ[X] :=
    !![X - 1, 1, -2, 1; -1, X + 1, -1, 0; -2, 1, X - 1, 1; -1, 0, -1, X + 1]
  have hcm : (affineCoxeterMat.submatrix Fin.succ Fin.succ).charmatrix = Bmat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Bmat, Matrix.charmatrix, Matrix.diagonal, affineCoxeterMat_def]
  rw [Matrix.charpoly, hcm, det_fin_four]
  simp only [Bmat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Characteristic polynomial of `affineCoxeterMat`:
$\det(X I_5 - M) = (X + 1)^2 (X - 1)^3$ in $\mathbb{Z}[X]$. -/
theorem affineCoxeterMat_charpoly :
    affineCoxeterMat.charpoly = (X + 1) ^ 2 * (X - 1) ^ 3 := by
  let Cmat : Matrix (Fin 5) (Fin 5) ℤ[X] :=
    !![X - 1, 0, 0, 0, 0; -1, X - 1, 1, -2, 1; 0, -1, X + 1, -1, 0;
       0, -2, 1, X - 1, 1; 0, -1, 0, -1, X + 1]
  have hcm : affineCoxeterMat.charmatrix = Cmat := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Cmat, Matrix.charmatrix, Matrix.diagonal, affineCoxeterMat_def]
  have hsub : Cmat.submatrix Fin.succ Fin.succ =
      (affineCoxeterMat.submatrix Fin.succ Fin.succ).charmatrix := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Cmat, Matrix.charmatrix, Matrix.diagonal, affineCoxeterMat_def]
  rw [Matrix.charpoly, hcm, det_fin_five_of_row_zero Cmat rfl rfl rfl rfl, hsub, ← Matrix.charpoly,
    affineCoxeterMat_submatrix_succ_charpoly]
  simp only [Cmat, Matrix.of_apply, Matrix.cons_val_zero]; ring

/-- Characteristic polynomial $X^4 - 2 X^3 + 2 X - 1 \in \mathbb{Z}[X]$ of the four-step recurrence
for `affCoeff`. -/
noncomputable def affineRecurrencePoly : ℤ[X] := X ^ 4 - 2 * X ^ 3 + 2 * X - 1
/-- Definitional unfolding of `affineRecurrencePoly`. -/
theorem affineRecurrencePoly_def : affineRecurrencePoly = X ^ 4 - 2 * X ^ 3 + 2 * X - 1 := rfl

/-- Factorization `affineRecurrencePoly = (X + 1) * (X - 1) ^ 3` with roots $-1$ and $1, 1, 1$. -/
theorem affineRecurrencePoly_factor : affineRecurrencePoly = (X + 1) * (X - 1) ^ 3 := by
  rw [affineRecurrencePoly_def]; ring

/-- Relation `affineCoxeterMat.charpoly = (X + 1) * affineRecurrencePoly` in $\mathbb{Z}[X]$. -/
theorem affineCoxeterMat_charpoly_eq_mul_affineRecurrencePoly :
    affineCoxeterMat.charpoly = (X + 1) * affineRecurrencePoly := by
  rw [affineCoxeterMat_charpoly, affineRecurrencePoly_factor]; ring

/-- Annihilating identity $M^4 - 2 M^3 + 2 M - I_5 = 0$ for `affineCoxeterMat`. -/
theorem affineCoxeterMat_four_step :
    affineCoxeterMat ^ 4 - 2 • affineCoxeterMat ^ 3 + 2 • affineCoxeterMat - 1 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pow_succ, affineCoxeterMat_def]

/-- Four-step integer linear recurrence
$a_{\nu\mu}(k + 1) = 2 a_{\nu\mu}(k) - 2 a_{\nu\mu}(k - 2) + a_{\nu\mu}(k - 3)$ satisfied by
`affCoeff` for all $\nu, \mu \in \mathrm{Fin}\;5$ and $k \in \mathbb{Z}$. -/
theorem affCoeff_recurrence (ν μ : Fin 5) (k : ℤ) :
    affCoeff ν μ (k + 1) =
      2 * affCoeff ν μ k - 2 * affCoeff ν μ (k - 2) + affCoeff ν μ (k - 3) := by
  have hpow (n : ℕ) :
      ((affineCoxeterMatUnit ^ (k - 3 + n) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) =
      ((affineCoxeterMatUnit ^ (k - 3) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) * affineCoxeterMat ^ n := by
    rw [zpow_add, zpow_natCast, Units.val_mul, coe_affineCoxeterMatUnit_pow]
  have hmat :
      ((affineCoxeterMatUnit ^ (k - 3) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) *
        (affineCoxeterMat ^ 4 - 2 • affineCoxeterMat ^ 3 + 2 • affineCoxeterMat - 1) = 0 := by
    rw [affineCoxeterMat_four_step, mul_zero]
  have hentry := congrArg (fun A ↦ A ν μ) hmat
  have hk4 := hpow 4; have hk3 := hpow 3; have hk1 :
      ((affineCoxeterMatUnit ^ (k - 3 + (1 : ℕ)) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) =
      ((affineCoxeterMatUnit ^ (k - 3) : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ) * affineCoxeterMat := by simpa using hpow 1
  simp only [mul_add, mul_sub, Matrix.mul_smul, mul_one, ← hk4, ← hk3, ← hk1,
    Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.zero_apply] at hentry
  change affCoeff ν μ (k - 3 + 4) - 2 * affCoeff ν μ (k - 3 + 3) +
    2 * affCoeff ν μ (k - 3 + 1) - affCoeff ν μ (k - 3) = 0 at hentry
  rw [show k - 3 + 4 = k + 1 by omega, show k - 3 + 3 = k by omega,
    show k - 3 + 1 = k - 2 by omega] at hentry
  omega

/-- Alternating $(-1)^k$ coefficient matrix $A \in M_5(\mathbb{R})$ of `affCoeff`. -/
noncomputable def affMatA : Matrix (Fin 5) (Fin 5) ℝ := ((1 : ℝ) / 4) •
  !![0, 0, 0, 0, 0; -1, 2, 0, -2, 0; 0, 0, 2, 0, -2; 1, -2, 0, 2, 0; 0, 0, -2, 0, 2]
/-- Definitional unfolding of `affMatA`. -/
theorem affMatA_def : affMatA = ((1 : ℝ) / 4) •
    !![0, 0, 0, 0, 0; -1, 2, 0, -2, 0; 0, 0, 2, 0, -2; 1, -2, 0, 2, 0; 0, 0, -2, 0, 2] := rfl

/-- Constant coefficient matrix $B \in M_5(\mathbb{R})$ of `affCoeff`. -/
noncomputable def affMatB : Matrix (Fin 5) (Fin 5) ℝ := ((1 : ℝ) / 4) •
  !![4, 0, 0, 0, 0; 1, 2, 0, 2, 0; 0, 0, 2, 0, 2; -1, 2, 0, 2, 0; 0, 0, 2, 0, 2]
/-- Definitional unfolding of `affMatB`. -/
theorem affMatB_def : affMatB = ((1 : ℝ) / 4) •
    !![4, 0, 0, 0, 0; 1, 2, 0, 2, 0; 0, 0, 2, 0, 2; -1, 2, 0, 2, 0; 0, 0, 2, 0, 2] := rfl

/-- Linear-$k$ coefficient matrix $C \in M_5(\mathbb{R})$ of `affCoeff`. -/
noncomputable def affMatC : Matrix (Fin 5) (Fin 5) ℝ := ((1 : ℝ) / 2) •
  !![0, 0, 0, 0, 0; 0, 2, -2, 2, -2; -1, 2, -2, 2, -2; 0, 2, -2, 2, -2; -1, 2, -2, 2, -2]
/-- Definitional unfolding of `affMatC`. -/
theorem affMatC_def : affMatC = ((1 : ℝ) / 2) •
    !![0, 0, 0, 0, 0; 0, 2, -2, 2, -2; -1, 2, -2, 2, -2; 0, 2, -2, 2, -2; -1, 2, -2, 2, -2] := rfl

/-- Quadratic-$k^2$ coefficient matrix $D \in M_5(\mathbb{R})$ of `affCoeff`. -/
noncomputable def affMatD : Matrix (Fin 5) (Fin 5) ℝ := ((1 : ℝ) / 2) •
  !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0]
/-- Definitional unfolding of `affMatD`. -/
theorem affMatD_def : affMatD = ((1 : ℝ) / 2) •
    !![0, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0; 1, 0, 0, 0, 0] := rfl

/-- First coupled initial-condition equation $I_5 = A + B$ at $k = 0$. -/
theorem affMatA_add_affMatB : affMatA + affMatB = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [affMatA_def, affMatB_def] <;> ring

/-- Second coupled initial-condition equation $M = -A + B + C + D$ at $k = 1$. -/
theorem affineCoxeterMat_eq_abcd :
    affineCoxeterMat.map (Int.castRingHom ℝ) = -affMatA + affMatB + affMatC + affMatD := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [affineCoxeterMat_def, affMatA_def, affMatB_def, affMatC_def, affMatD_def] <;> ring

/-- Third coupled initial-condition equation $M^2 = A + B + 2C + 4D$ at $k = 2$. -/
theorem affineCoxeterMat_sq_eq_abcd :
    (affineCoxeterMat ^ 2).map (Int.castRingHom ℝ) =
      affMatA + affMatB + 2 • affMatC + 4 • affMatD := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [sq, affineCoxeterMat_def, affMatA_def, affMatB_def, affMatC_def, affMatD_def] <;> ring

/-- Fourth coupled initial-condition equation $M^3 = -A + B + 3C + 9D$ at $k = 3$. -/
theorem affineCoxeterMat_cube_eq_abcd :
    (affineCoxeterMat ^ 3).map (Int.castRingHom ℝ) =
      -affMatA + affMatB + 3 • affMatC + 9 • affMatD := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [pow_succ, affineCoxeterMat_def, affMatA_def, affMatB_def, affMatC_def, affMatD_def] <;>
    ring

/-- Any quadruple of real $5 \times 5$ matrices $(A, B, C, D)$ satisfying the four coupled
initial-condition equations at $k = 0, 1, 2, 3$ equals
`(affMatA, affMatB, affMatC, affMatD)`. -/
theorem affMat_abcd_unique {A B C D : Matrix (Fin 5) (Fin 5) ℝ}
    (h0 : A + B = 1)
    (h1 : affineCoxeterMat.map (Int.castRingHom ℝ) = -A + B + C + D)
    (h2 : (affineCoxeterMat ^ 2).map (Int.castRingHom ℝ) = A + B + 2 • C + 4 • D)
    (h3 : (affineCoxeterMat ^ 3).map (Int.castRingHom ℝ) = -A + B + 3 • C + 9 • D) :
    A = affMatA ∧ B = affMatB ∧ C = affMatC ∧ D = affMatD := by
  have h0' := affMatA_add_affMatB
  have h1' := h1.symm.trans affineCoxeterMat_eq_abcd
  have h2' := h2.symm.trans affineCoxeterMat_sq_eq_abcd
  have h3' := h3.symm.trans affineCoxeterMat_cube_eq_abcd
  have hentry (i j : Fin 5) :
      A i j = affMatA i j ∧ B i j = affMatB i j ∧ C i j = affMatC i j ∧ D i j = affMatD i j := by
    have e0 := congrArg (fun X ↦ X i j) (h0.trans h0'.symm)
    have e1 := congrArg (fun X ↦ X i j) h1'
    have e2 := congrArg (fun X ↦ X i j) h2'
    have e3 := congrArg (fun X ↦ X i j) h3'
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul, Nat.cast_ofNat] at e0 e1 e2 e3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  exact ⟨Matrix.ext fun i j ↦ (hentry i j).1, Matrix.ext fun i j ↦ (hentry i j).2.1,
    Matrix.ext fun i j ↦ (hentry i j).2.2.1, Matrix.ext fun i j ↦ (hentry i j).2.2.2⟩

private lemma eq_of_four_step_recurrence {f g : ℤ → ℝ}
    (hf : ∀ k : ℤ, f (k + 4) - 2 * f (k + 3) + 2 * f (k + 1) - f k = 0)
    (hg : ∀ k : ℤ, g (k + 4) - 2 * g (k + 3) + 2 * g (k + 1) - g k = 0)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) (h3 : f 3 = g 3) : ∀ k : ℤ, f k = g k := by
  have hstep (k : ℤ) : (f (k + 4) - g (k + 4)) - 2 * (f (k + 3) - g (k + 3)) +
      2 * (f (k + 1) - g (k + 1)) - (f k - g k) = 0 := by linarith [hf k, hg k]
  have hpos : ∀ n : ℕ, f n = g n ∧ f (n + 1) = g (n + 1) ∧ f (n + 2) = g (n + 2) ∧
      f (n + 3) = g (n + 3) := by
    intro n; induction n with
    | zero => simpa using ⟨h0, h1, h2, h3⟩
    | succ n ih =>
      refine ⟨ih.2.1, by simpa [add_assoc] using ih.2.2.1, by simpa [add_assoc] using ih.2.2.2, ?_⟩
      have hs := hstep n
      rw [show (n : ℤ) + 4 = ↑(n + 1) + 3 by push_cast; ring] at hs
      linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2]
  have hneg : ∀ n : ℕ, f (-(n : ℤ)) = g (-(n : ℤ)) ∧ f (-(n : ℤ) + 1) = g (-(n : ℤ) + 1) ∧
      f (-(n : ℤ) + 2) = g (-(n : ℤ) + 2) ∧ f (-(n : ℤ) + 3) = g (-(n : ℤ) + 3) := by
    intro n; induction n with
    | zero => simpa using ⟨h0, h1, h2, h3⟩
    | succ n ih =>
      have hs := hstep (-↑(n + 1))
      have e1 : -(↑(n + 1) : ℤ) + 1 = -(n : ℤ) := by push_cast; ring
      have e3 : -(↑(n + 1) : ℤ) + 3 = -(n : ℤ) + 2 := by push_cast; ring
      have e4 : -(↑(n + 1) : ℤ) + 4 = -(n : ℤ) + 3 := by push_cast; ring
      rw [e1, e3, e4] at hs
      exact ⟨by linarith [ih.1, ih.2.1, ih.2.2.1, ih.2.2.2], e1 ▸ ih.1,
        by rw [show -(↑(n + 1) : ℤ) + 2 = -(n : ℤ) + 1 by push_cast; ring]; exact ih.2.1,
        e3 ▸ ih.2.2.1⟩
  intro k; cases k with
  | ofNat n => exact (hpos n).1
  | negSucc n => simpa [Int.negSucc_eq] using (hneg (n + 1)).1

/-- Closed entrywise power formula
$a_{\nu\mu}(k) = A_{\nu\mu}(-1)^k + B_{\nu\mu} + C_{\nu\mu} k + D_{\nu\mu} k^2$ for all
$\nu, \mu \in \mathrm{Fin}\;5$ and all $k \in \mathbb{Z}$. -/
theorem affCoeff_eq_abcd (ν μ : Fin 5) (k : ℤ) :
    (affCoeff ν μ k : ℝ) = affMatA ν μ * (-1 : ℝ) ^ k + affMatB ν μ +
      affMatC ν μ * (k : ℝ) + affMatD ν μ * (k : ℝ) ^ 2 := by
  refine eq_of_four_step_recurrence
    (f := fun t ↦ (affCoeff ν μ t : ℝ))
    (g := fun t ↦ affMatA ν μ * (-1 : ℝ) ^ t + affMatB ν μ + affMatC ν μ * (t : ℝ) +
      affMatD ν μ * (t : ℝ) ^ 2) ?_ ?_ ?_ ?_ ?_ ?_ k
  · intro t
    have hr := congrArg (Int.cast : ℤ → ℝ) (affCoeff_recurrence ν μ (t + 3))
    rw [show t + 3 + 1 = t + 4 by omega, show t + 3 - 2 = t + 1 by omega,
      show t + 3 - 3 = t by omega] at hr
    push_cast at hr; linarith
  · intro t
    have hp : ∀ n : ℕ, (-1 : ℝ) ^ (t + n) = (-1 : ℝ) ^ t * (-1 : ℝ) ^ n := fun n ↦ by
      rw [zpow_add₀ (by norm_num), zpow_natCast]
    rw [show t + 4 = t + (4 : ℕ) by rfl, show t + 3 = t + (3 : ℕ) by rfl,
      show t + 1 = t + (1 : ℕ) by rfl, hp 4, hp 3, hp 1]
    push_cast; ring
  · have h := congrArg (fun X ↦ X ν μ) affMatA_add_affMatB.symm
    simpa [affCoeff_zero, Matrix.one_apply] using h
  · have h := congrArg (fun X ↦ X ν μ) affineCoxeterMat_eq_abcd
    simpa [affCoeff_one] using h
  · have h := congrArg (fun X ↦ X ν μ) affineCoxeterMat_sq_eq_abcd
    have hc : affCoeff ν μ (2 : ℕ) = (affineCoxeterMat ^ 2) ν μ := affCoeff_natCast ν μ 2
    norm_num at hc ⊢; rw [hc]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat] at h
    linarith
  · have h := congrArg (fun X ↦ X ν μ) affineCoxeterMat_cube_eq_abcd
    have hc : affCoeff ν μ (3 : ℕ) = (affineCoxeterMat ^ 3) ν μ := affCoeff_natCast ν μ 3
    norm_num at hc ⊢; rw [hc]
    simp only [← Nat.cast_smul_eq_nsmul ℝ, Matrix.map_apply, Int.coe_castRingHom,
      Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ofNat] at h
    linarith

/-- Matrix-level closed power formula
$M^k = (-1)^k A + B + k C + k^2 D$ in $M_5(\mathbb{R})$ for all $k \in \mathbb{Z}$. -/
theorem affineCoxeterMatUnit_zpow_eq_abcd (k : ℤ) :
    ((affineCoxeterMatUnit ^ k : (Matrix (Fin 5) (Fin 5) ℤ)ˣ) :
        Matrix (Fin 5) (Fin 5) ℤ).map (Int.castRingHom ℝ) =
      ((-1 : ℝ) ^ k) • affMatA + affMatB + (k : ℝ) • affMatC + ((k : ℝ) ^ 2) • affMatD := by
  ext ν μ
  simpa [affCoeff_def, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_comm] using
    affCoeff_eq_abcd ν μ k

/-- `affineCoxeterMatUnit ^ k = 1` holds if and only if `k = 0`. -/
@[simp] theorem affineCoxeterMatUnit_zpow_eq_one_iff (k : ℤ) :
    affineCoxeterMatUnit ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, zpow_zero]⟩
  have h21 : (affCoeff 2 1 k : ℝ) = (k : ℝ) := by
    rw [affCoeff_eq_abcd]; simp [affMatA_def, affMatB_def, affMatC_def, affMatD_def]
  have hz : affCoeff 2 1 k = 0 := by
    rw [affCoeff_def, hk, Units.val_one]; decide
  rw [hz, Int.cast_zero] at h21
  exact_mod_cast h21.symm

/-- An integer power `affineCoxeter ^ k` equals `1` if and only if `k = 0`. -/
@[simp] theorem affineCoxeter_zpow_eq_one_iff (k : ℤ) :
    affineCoxeter ^ k = 1 ↔ k = 0 := by
  refine ⟨fun hk ↦ ?_, fun hk ↦ by rw [hk, zpow_zero]⟩
  have hunit : affineCoxeterMatUnit ^ k = 1 := by
    ext i j; have hact := affineCoxeter_zpow_rootComb k (Pi.single j 1); rw [hk] at hact
    have hvec := rootComb_injective hact.symm
    by_cases hij : i = j <;> simpa [Matrix.mulVec_single_one, hij] using congrFun hvec i
  exact (affineCoxeterMatUnit_zpow_eq_one_iff k).mp hunit

/-- `affineCoxeter` has infinite order in `(Fin 6 → ℝ) ≃ₗ[ℝ] (Fin 6 → ℝ)`. -/
theorem not_isOfFinOrder_affineCoxeter : ¬ IsOfFinOrder affineCoxeter := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨n, hn, hpow⟩
  have hn0 : (n : ℤ) = 0 :=
    (affineCoxeter_zpow_eq_one_iff n).mp (by simpa [zpow_natCast] using hpow)
  omega

/-! ### Section 3: Closed Orbit Formula and Erratum 1 Disproof -/

private lemma cast_negOnePow_real (k : ℤ) : ((k.negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ k := by
  rcases Int.even_or_odd k with hk | hk
  · rw [Int.negOnePow_even k hk, hk.neg_one_zpow]; simp
  · rw [Int.negOnePow_odd k hk, hk.neg_one_zpow]; simp

private lemma cast_ediv_eq_div {a b : ℤ} (hb : (b : ℝ) ≠ 0) (h : b ∣ a) :
    ((a / b : ℤ) : ℝ) = (a : ℝ) / (b : ℝ) := by
  obtain ⟨c, rfl⟩ := h
  rw [Int.mul_ediv_cancel_left c (by exact_mod_cast hb)]
  push_cast; exact (mul_div_cancel_left₀ (c : ℝ) hb).symm

/-- Unrepaired closed-form vector expression in `Fin 6 → ℝ` for $\sigma^k(\alpha)$ with the
unseparated $q(2r - 2m - q)(-1)^k$ and duplicated $+ r$ terms in the $\alpha_0$ coefficient. -/
noncomputable def paperAffOrbitClosed (k q r l m n : ℤ) : Fin 6 → ℝ :=
  (q : ℝ) • simpleRoot 0 +
    ((1 / 4 : ℝ) * (2 * r + 2 * m + q * (2 * r - 2 * m - q) * (-1 : ℝ) ^ k +
      4 * (r - l + m - n + r) * k + 2 * q * k ^ 2)) • simpleRoot 1 +
    ((1 / 2 : ℝ) * (l + n + (l - n) * (-1 : ℝ) ^ k +
      (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 2 +
    ((1 / 4 : ℝ) * (2 * m - q + 2 * r + (2 * m + q - 2 * r) * (-1 : ℝ) ^ k +
      4 * (r - l + m - n) * k + 2 * q * k ^ 2)) • simpleRoot 3 +
    ((1 / 2 : ℝ) * (l + n + (-l + n) * (-1 : ℝ) ^ k +
      (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 4
/-- Definitional unfolding of `paperAffOrbitClosed`. -/
theorem paperAffOrbitClosed_def (k q r l m n : ℤ) : paperAffOrbitClosed k q r l m n =
    (q : ℝ) • simpleRoot 0 +
      ((1 / 4 : ℝ) * (2 * r + 2 * m + q * (2 * r - 2 * m - q) * (-1 : ℝ) ^ k +
        4 * (r - l + m - n + r) * k + 2 * q * k ^ 2)) • simpleRoot 1 +
      ((1 / 2 : ℝ) * (l + n + (l - n) * (-1 : ℝ) ^ k +
        (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 2 +
      ((1 / 4 : ℝ) * (2 * m - q + 2 * r + (2 * m + q - 2 * r) * (-1 : ℝ) ^ k +
        4 * (r - l + m - n) * k + 2 * q * k ^ 2)) • simpleRoot 3 +
      ((1 / 2 : ℝ) * (l + n + (-l + n) * (-1 : ℝ) ^ k +
        (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 4 := rfl

/-- Repaired closed-form orbit expression for `(affineCoxeter ^ k) (rootVec q r l m n)` over
$\mathbb{R}$, valid for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
noncomputable def affOrbitClosed (k q r l m n : ℤ) : Fin 6 → ℝ :=
  (q : ℝ) • simpleRoot 0 +
    ((1 / 4 : ℝ) * (2 * r + 2 * m + q + (2 * r - 2 * m - q) * (-1 : ℝ) ^ k +
      4 * (r - l + m - n) * k + 2 * q * k ^ 2)) • simpleRoot 1 +
    ((1 / 2 : ℝ) * (l + n + (l - n) * (-1 : ℝ) ^ k +
      (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 2 +
    ((1 / 4 : ℝ) * (2 * m - q + 2 * r + (2 * m + q - 2 * r) * (-1 : ℝ) ^ k +
      4 * (r - l + m - n) * k + 2 * q * k ^ 2)) • simpleRoot 3 +
    ((1 / 2 : ℝ) * (l + n + (-l + n) * (-1 : ℝ) ^ k +
      (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 4
/-- Definitional unfolding of `affOrbitClosed`. -/
theorem affOrbitClosed_def (k q r l m n : ℤ) : affOrbitClosed k q r l m n =
    (q : ℝ) • simpleRoot 0 +
      ((1 / 4 : ℝ) * (2 * r + 2 * m + q + (2 * r - 2 * m - q) * (-1 : ℝ) ^ k +
        4 * (r - l + m - n) * k + 2 * q * k ^ 2)) • simpleRoot 1 +
      ((1 / 2 : ℝ) * (l + n + (l - n) * (-1 : ℝ) ^ k +
        (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 2 +
      ((1 / 4 : ℝ) * (2 * m - q + 2 * r + (2 * m + q - 2 * r) * (-1 : ℝ) ^ k +
        4 * (r - l + m - n) * k + 2 * q * k ^ 2)) • simpleRoot 3 +
      ((1 / 2 : ℝ) * (l + n + (-l + n) * (-1 : ℝ) ^ k +
        (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2)) • simpleRoot 4 := rfl

/-- Sharp repaired closed orbit formula: `(affineCoxeter ^ k) (rootVec q r l m n)` equals
`affOrbitClosed k q r l m n` for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
theorem affineCoxeter_zpow_rootVec_eq_affOrbitClosed (k q r l m n : ℤ) :
    (affineCoxeter ^ k) (rootVec q r l m n) = affOrbitClosed k q r l m n := by
  rw [rootVec_def, affineCoxeter_zpow_rootComb_eq_sum, Fin.sum_univ_five, affOrbitClosed_def]
  simp only [affCoeff_eq_abcd, Fin.sum_univ_five, affMatA_def, affMatB_def, affMatC_def,
    affMatD_def, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- Exact divisibility by $4$ of the $\alpha_0$ numerator in `affineCoxeter_zpow_rootVec`. -/
theorem four_dvd_affOrbitNum_one (k q r l m n : ℤ) :
    4 ∣ (2 * r + 2 * m + q + (2 * r - 2 * m - q) * (k.negOnePow : ℤ) +
      4 * (r - l + m - n) * k + 2 * q * k ^ 2) := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring, Int.negOnePow_two_mul, Units.val_one]
    exact ⟨r + 2 * (r - l + m - n) * t + 2 * q * t ^ 2, by ring⟩
  · rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one]
    exact ⟨m + q + (r - l + m - n) * (2 * t + 1) + q * (2 * t ^ 2 + 2 * t), by ring⟩

/-- Exact divisibility by $2$ of the $\alpha_1$ numerator in `affineCoxeter_zpow_rootVec`. -/
theorem two_dvd_affOrbitNum_two (k q r l m n : ℤ) :
    2 ∣ (l + n + (l - n) * (k.negOnePow : ℤ) +
      (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2) := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring, Int.negOnePow_two_mul, Units.val_one]
    exact ⟨l + (2 * r - 2 * l + 2 * m - 2 * n - q) * t + 2 * q * t ^ 2, by ring⟩
  · rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one]
    exact ⟨n + (r - l + m - n) * (2 * t + 1) + q * (2 * t ^ 2 + t), by ring⟩

/-- Exact divisibility by $4$ of the $\alpha_2$ numerator in `affineCoxeter_zpow_rootVec`. -/
theorem four_dvd_affOrbitNum_three (k q r l m n : ℤ) :
    4 ∣ (2 * m - q + 2 * r + (2 * m + q - 2 * r) * (k.negOnePow : ℤ) +
      4 * (r - l + m - n) * k + 2 * q * k ^ 2) := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring, Int.negOnePow_two_mul, Units.val_one]
    exact ⟨m + 2 * (r - l + m - n) * t + 2 * q * t ^ 2, by ring⟩
  · rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one]
    exact ⟨r + (r - l + m - n) * (2 * t + 1) + q * (2 * t ^ 2 + 2 * t), by ring⟩

/-- Exact divisibility by $2$ of the $\alpha_3$ numerator in `affineCoxeter_zpow_rootVec`. -/
theorem two_dvd_affOrbitNum_four (k q r l m n : ℤ) :
    2 ∣ (l + n + (-l + n) * (k.negOnePow : ℤ) +
      (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2) := by
  rcases Int.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [show t + t = 2 * t by ring, Int.negOnePow_two_mul, Units.val_one]
    exact ⟨n + (2 * r - 2 * l + 2 * m - 2 * n - q) * t + 2 * q * t ^ 2, by ring⟩
  · rw [Int.negOnePow_two_mul_add_one, Units.val_neg, Units.val_one]
    exact ⟨l + (r - l + m - n) * (2 * t + 1) + q * (2 * t ^ 2 + t), by ring⟩

/-- Exact integer `rootVec` closed formula for `(affineCoxeter ^ k) (rootVec q r l m n)` using
`Int.negOnePow k` for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
theorem affineCoxeter_zpow_rootVec (k q r l m n : ℤ) :
    (affineCoxeter ^ k) (rootVec q r l m n) =
      rootVec q
        ((2 * r + 2 * m + q + (2 * r - 2 * m - q) * (k.negOnePow : ℤ) +
          4 * (r - l + m - n) * k + 2 * q * k ^ 2) / 4)
        ((l + n + (l - n) * (k.negOnePow : ℤ) +
          (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2) / 2)
        ((2 * m - q + 2 * r + (2 * m + q - 2 * r) * (k.negOnePow : ℤ) +
          4 * (r - l + m - n) * k + 2 * q * k ^ 2) / 4)
        ((l + n + (-l + n) * (k.negOnePow : ℤ) +
          (2 * r - 2 * l + 2 * m - 2 * n - q) * k + q * k ^ 2) / 2) := by
  rw [affineCoxeter_zpow_rootVec_eq_affOrbitClosed, affOrbitClosed_def, rootVec_eq_linear_comb,
    cast_ediv_eq_div (by norm_num) (four_dvd_affOrbitNum_one k q r l m n),
    cast_ediv_eq_div (by norm_num) (two_dvd_affOrbitNum_two k q r l m n),
    cast_ediv_eq_div (by norm_num) (four_dvd_affOrbitNum_three k q r l m n),
    cast_ediv_eq_div (by norm_num) (two_dvd_affOrbitNum_four k q r l m n)]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat, cast_negOnePow_real]; ring

/-- Exact error identity comparing `paperAffOrbitClosed` against the true orbit
`(affineCoxeter ^ k) (rootVec q r l m n)` for all $k, q, r, l, m, n \in \mathbb{Z}$. -/
theorem paperAffOrbitClosed_eq_add_error (k q r l m n : ℤ) :
    paperAffOrbitClosed k q r l m n = (affineCoxeter ^ k) (rootVec q r l m n) +
      (((1 / 4 : ℝ) * (-q + (q - 1) * (2 * r - 2 * m - q) * (-1 : ℝ) ^ k)) + r * k) •
        simpleRoot 1 := by
  rw [affineCoxeter_zpow_rootVec_eq_affOrbitClosed, paperAffOrbitClosed_def, affOrbitClosed_def]
  ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The affine simple root $\alpha_0 = \mathrm{rootVec}\;0\;1\;0\;0\;0$ is in `affineRealRoots`. -/
theorem rootVec_zero_one_zero_zero_zero_mem_affineRealRoots :
    rootVec 0 1 0 0 0 ∈ affineRealRoots := by
  have h : rootVec 0 1 0 0 0 = simpleRoot 1 := by simp [rootVec_eq_linear_comb]
  exact h ▸ simpleRoot_succ_mem_affineRealRoots 0

/-- Disproof of the printed closed orbit formula at $k = 0$ on $\alpha_0 \in \Delta$. -/
theorem affineCoxeter_zpow_zero_rootVec_ne_paperAffOrbitClosed :
    (affineCoxeter ^ (0 : ℤ)) (rootVec 0 1 0 0 0) ≠ paperAffOrbitClosed 0 0 1 0 0 0 := by
  intro h; have herr := paperAffOrbitClosed_eq_add_error 0 0 1 0 0 0
  rw [← h] at herr; have h4 := congrFun herr 4; simp at h4

/-- Disproof of the printed closed orbit formula at $k = 1$ on $\alpha_0 \in \Delta$. -/
theorem affineCoxeter_zpow_one_rootVec_ne_paperAffOrbitClosed :
    (affineCoxeter ^ (1 : ℤ)) (rootVec 0 1 0 0 0) ≠ paperAffOrbitClosed 1 0 1 0 0 0 := by
  intro h; have herr := paperAffOrbitClosed_eq_add_error 1 0 1 0 0 0; rw [← h] at herr
  have h4 := congrFun herr 4
  simp only [zpow_one, Int.cast_zero, Int.cast_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    simpleRoot_one, Matrix.cons_val] at h4; linarith


end Papers.arxiv_2509_01738
