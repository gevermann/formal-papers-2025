module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Dufresne-Piché, Siva Nadarajah,
   "Linearly Stable Generalizations of ESFR Schemes", arXiv:2510.15043,
   https://arxiv.org/abs/2510.15043. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.LegendreProjection
public import Papers.arxiv_2510_15043.ReferenceElement

/-!
# Canonical Legendre Polynomial Basis and Discretization Operators

Formalizes the canonical Legendre basis $\bm{\psi} = \{\psi_0, \dots, \psi_p\}$ and its exact
discretization operators (Sections 2.2–3.2 of Dufresne-Piché and Nadarajah, `arXiv:2510.15043v1`):

* Diagonal elemental mass matrix $\mathbf{M}_{ij} = \delta_{ij} \frac{2}{2i+1}$ and its explicit
  inverse $\mathbf{M}^{-1}_{ij} = \delta_{ij} \frac{2i+1}{2}$.
* Strictly upper-triangular differentiation matrix $\mathbf{D}_{ij} = 2i+1$ for $i < j$ with
  $j - i$ odd, and nilpotency $\mathbf{D}^{p+1} = 0$.
* Boundary evaluation vectors $\mathbf{r}_i = 1$, $\mathbf{l}_i = (-1)^i$, and parity
  reflection matrix $\mathbf{J}_{ij} = \delta_{ij}(-1)^i$ satisfying $\mathbf{J}^2 = \mathbf{I}$
  and $\mathbf{l} = \mathbf{J}\mathbf{r}$.
* Leading Legendre derivative constant $k_p = (2p)! / (2^p p!)$ and exact diagonal identities
  for $(\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$ and $(\mathbf{D}^{p-1})^T \mathbf{M}
  \mathbf{D}^{p-1}$.

## Main declarations

* `legendrePolyBasis`, `legendreMassMatrix`, `legendreDiffMatrix`, `legendreRightVec`,
  `legendreLeftVec`, `legendreParityMat`.
* `legendreMassMatrix_eq_diagonal`, `legendreMassMatrix_posDef`, `legendreMassMatrix_inv`,
  `legendreDiffMatrix_pow_succ_eq_zero`.
* `legendreLeadDerivConst`, `iterate_derivative_legendre_self`,
  `iterate_derivative_legendre_pred`, `transpose_diffPow_p_mul_mass_mul_diffPow_p`,
  `transpose_diffPow_pred_mul_mass_mul_diffPow_pred`.

## Source correspondence

* `paper.tex` (`sec:preliminaries`, `sec:gen`, Eqs. (21)–(36)).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Matrix Nat Polynomial

namespace Papers.arxiv_2510_15043

private lemma continuous_poly_eval (P : ℝ[X]) : Continuous fun ξ => P.eval ξ := by
  rw [show (fun ξ => P.eval ξ) =
      fun ξ => ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * ξ ^ i from
    funext fun ξ => P.eval_eq_sum_range ξ]
  fun_prop

/-! ## Canonical Legendre Polynomial Basis and Operators -/

/-- Exact coefficients of $\frac{d}{d\xi} P_n(\xi)$ in the Legendre basis:
$P_n' = \sum_{i < n,\, n - i \text{ odd}} (2i + 1) P_i$. -/
theorem derivative_legendre_eq_sum (n : ℕ) :
    Polynomial.derivative (Polynomial.legendre n) =
      ∑ i ∈ Finset.range n,
        (if Odd (n - i) then (2 * (i : ℝ) + 1) else 0) • Polynomial.legendre i := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp
    · simp [Polynomial.legendre_one, Polynomial.legendre_zero]
    · have hrec := Polynomial.derivative_legendre_succ_two_sub m
      have hderiv : Polynomial.derivative (Polynomial.legendre (m + 2)) =
          Polynomial.derivative (Polynomial.legendre m) +
            Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.legendre (m + 1) := by
        linear_combination hrec
      rw [hderiv, ih m (by omega), Finset.sum_range_succ, Finset.sum_range_succ]
      have hodd1 : Odd (m + 2 - (m + 1)) := by
        rw [show m + 2 - (m + 1) = 1 by omega]; exact odd_one
      have hnotodd0 : ¬ Odd (m + 2 - m) := by
        rw [show m + 2 - m = 2 by omega]; decide
      simp only [hodd1, hnotodd0, ↓reduceIte, zero_smul, add_zero, Polynomial.smul_eq_C_mul]
      have hcast : (2 * ((m + 1 : ℕ) : ℝ) + 1) = 2 * (m : ℝ) + 3 := by push_cast; ring
      rw [hcast]
      congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have him : i < m := Finset.mem_range.mp hi
      have hpar : Odd (m + 2 - i) ↔ Odd (m - i) := by
        rw [show m + 2 - i = (m - i) + 2 by omega, Nat.odd_add]
        simp
      by_cases ho : Odd (m - i)
      · have ho2 : Odd (m + 2 - i) := hpar.mpr ho
        simp [ho, ho2]
      · have ho2 : ¬ Odd (m + 2 - i) := fun h => ho (hpar.mp h)
        simp [ho, ho2]

/-- Entrywise formula for the Legendre differentiation matrix $\mathbf{D}$:
$\mathbf{D}_{ij} = 2i + 1$ if $i < j$ and $j - i$ is odd, else $0$. -/
def legendreDiffEntry (i j : ℕ) : ℝ :=
  if i < j ∧ Odd (j - i) then 2 * (i : ℝ) + 1 else 0

/-- Canonical Legendre basis $\{\psi_0, \dots, \psi_p\}$ on $[-1, 1]$. -/
def legendrePolyBasis (p : ℕ) : PolyBasis p where
  poly i := Polynomial.legendre i.1
  degree_le i := by rw [Polynomial.natDegree_legendre]; exact Nat.le_of_lt_succ i.2
  linearIndependent := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hcoeff := congr_arg
      (fun q : ℝ[X] => ∫ ξ in (-1 : ℝ)..1, q.eval ξ * (Polynomial.legendre i.1).eval ξ) hc
    simp only [Polynomial.eval_zero, zero_mul, intervalIntegral.integral_zero,
      Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
      Polynomial.eval_C, Finset.sum_mul] at hcoeff
    rw [intervalIntegral.integral_finsetSum] at hcoeff
    · have hterm : ∀ k ∈ (Finset.univ : Finset (Fin (p + 1))),
          (∫ ξ in (-1 : ℝ)..1, c k * (Polynomial.legendre k.1).eval ξ *
            (Polynomial.legendre i.1).eval ξ) =
            if k = i then c i * (2 / (2 * (i.1 : ℝ) + 1)) else 0 := by
        intro k _
        have hassoc :
            (fun ξ => c k * (Polynomial.legendre k.1).eval ξ * (Polynomial.legendre i.1).eval ξ) =
              fun ξ => c k * ((Polynomial.legendre k.1).eval ξ *
                (Polynomial.legendre i.1).eval ξ) := by
          ext ξ; ring
        rw [hassoc, intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
        by_cases hki : k = i
        · subst hki; simp
        · have hne : k.1 ≠ i.1 := fun h => hki (Fin.ext h)
          simp [hki, hne]
      rw [Finset.sum_congr rfl hterm] at hcoeff
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hcoeff
      have hpos : (2 / (2 * (i.1 : ℝ) + 1)) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hcoeff).resolve_right hpos
    · intro k _
      exact ((continuous_const.mul (continuous_poly_eval (Polynomial.legendre k.1))).mul
        (continuous_poly_eval (Polynomial.legendre i.1))).intervalIntegrable _ _
  derivMatrix := Matrix.of fun i j => legendreDiffEntry i.1 j.1
  deriv_eq j := by
    rw [derivative_legendre_eq_sum j.1]
    dsimp only [Matrix.of_apply]
    have hsum :
        (∑ i : Fin (p + 1), legendreDiffEntry i.1 j.1 • Polynomial.legendre i.1) =
          ∑ i ∈ Finset.range (p + 1), legendreDiffEntry i j.1 • Polynomial.legendre i := by
      simpa using (Fin.sum_univ_eq_sum_range
        (fun i => legendreDiffEntry i j.1 • Polynomial.legendre i) (p + 1))
    have hlhs :
        (∑ i ∈ Finset.range j.1,
          (if Odd (j.1 - i) then (2 * (i : ℝ) + 1) else 0) • Polynomial.legendre i) =
          ∑ i ∈ Finset.range j.1, legendreDiffEntry i j.1 • Polynomial.legendre i :=
      Finset.sum_congr rfl fun i hi => by simp [legendreDiffEntry, Finset.mem_range.mp hi]
    rw [hlhs, hsum]
    exact Finset.sum_subset (Finset.range_mono j.2.le) fun i _ hi => by
      have hge : j.1 ≤ i := not_lt.mp (by simpa [Finset.mem_range] using hi)
      simp [legendreDiffEntry, hge]

/-- Legendre mass matrix $\mathbf{M} = \mathrm{diag}(2, \frac{2}{3}, \dots, \frac{2}{2p+1})$. -/
def legendreMassMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (legendrePolyBasis p).massMatrix

/-- Legendre differentiation matrix $\mathbf{D}$. -/
def legendreDiffMatrix (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  (legendrePolyBasis p).derivMatrix

/-- Legendre right boundary vector $\mathbf{r} = (1, 1, \dots, 1)^T$. -/
def legendreRightVec (p : ℕ) : Fin (p + 1) → ℝ :=
  (legendrePolyBasis p).rightVec

/-- Legendre left boundary vector $\mathbf{l}_i = (-1)^i$. -/
def legendreLeftVec (p : ℕ) : Fin (p + 1) → ℝ :=
  (legendrePolyBasis p).leftVec

/-- Parity reflection matrix $\mathbf{J}_{ij} = \delta_{ij}(-1)^i$ (Eq. 27, 0-indexed). -/
def legendreParityMat (p : ℕ) : Matrix (Fin (p + 1)) (Fin (p + 1)) ℝ :=
  Matrix.diagonal fun i : Fin (p + 1) => (-1 : ℝ) ^ i.1

theorem legendreMassMatrix_eq_diagonal (p : ℕ) :
    legendreMassMatrix p = Matrix.diagonal fun i : Fin (p + 1) => 2 / (2 * (i.1 : ℝ) + 1) := by
  ext i j
  simp only [legendreMassMatrix, PolyBasis.massMatrix_apply, legendrePolyBasis,
    Polynomial.integral_legendre_mul_legendre, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
    simp [hij, hne]

@[simp]
theorem legendreMassMatrix_apply (p : ℕ) (i j : Fin (p + 1)) :
    legendreMassMatrix p i j = if i = j then 2 / (2 * (i.1 : ℝ) + 1) else 0 := by
  rw [legendreMassMatrix_eq_diagonal, Matrix.diagonal_apply]

theorem legendreMassMatrix_posDef (p : ℕ) : (legendreMassMatrix p).PosDef :=
  (legendrePolyBasis p).massMatrix_posDef

theorem legendreMassMatrix_isUnit_det (p : ℕ) : IsUnit (legendreMassMatrix p).det :=
  (legendreMassMatrix_posDef p).det_pos.ne'.isUnit

theorem legendreMassMatrix_inv (p : ℕ) :
    (legendreMassMatrix p)⁻¹ =
      Matrix.diagonal fun i : Fin (p + 1) => (2 * (i.1 : ℝ) + 1) / 2 := by
  have hmul :
      legendreMassMatrix p *
        Matrix.diagonal (fun i : Fin (p + 1) => (2 * (i.1 : ℝ) + 1) / 2) = 1 := by
    rw [legendreMassMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    simp only [Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with hij
    · have hpos : (2 * (i.1 : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hpos]
    · rfl
  exact Matrix.inv_eq_right_inv hmul

@[simp]
theorem legendreDiffMatrix_apply (p : ℕ) (i j : Fin (p + 1)) :
    legendreDiffMatrix p i j =
      if i.1 < j.1 ∧ Odd (j.1 - i.1) then 2 * (i.1 : ℝ) + 1 else 0 := by
  dsimp only [legendreDiffMatrix, legendrePolyBasis, Matrix.of_apply]
  rfl

@[simp]
theorem legendreRightVec_apply (p : ℕ) (i : Fin (p + 1)) :
    legendreRightVec p i = 1 := by
  rw [legendreRightVec, PolyBasis.rightVec_apply]
  exact Polynomial.legendre_eval_one i.1

@[simp]
theorem legendreLeftVec_apply (p : ℕ) (i : Fin (p + 1)) :
    legendreLeftVec p i = (-1 : ℝ) ^ i.1 := by
  rw [legendreLeftVec, PolyBasis.leftVec_apply]
  exact Polynomial.legendre_eval_neg_one i.1

@[simp]
theorem legendreParityMat_apply (p : ℕ) (i j : Fin (p + 1)) :
    legendreParityMat p i j = if i = j then (-1 : ℝ) ^ i.1 else 0 :=
  Matrix.diagonal_apply _ i j

theorem legendreParityMat_sq (p : ℕ) : legendreParityMat p * legendreParityMat p = 1 := by
  rw [legendreParityMat, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply, ← pow_add, ← two_mul, pow_mul]
  norm_num

theorem legendreParityMat_transpose (p : ℕ) : (legendreParityMat p)ᵀ = legendreParityMat p := by
  simp [legendreParityMat]

theorem legendreLeftVec_eq_parity_mulVec_right (p : ℕ) :
    legendreLeftVec p = (legendreParityMat p).mulVec (legendreRightVec p) := by
  ext i
  simp [legendreParityMat, Matrix.mulVec_diagonal]

theorem legendreRightVec_eq_parity_mulVec_left (p : ℕ) :
    legendreRightVec p = (legendreParityMat p).mulVec (legendreLeftVec p) := by
  rw [legendreLeftVec_eq_parity_mulVec_right, Matrix.mulVec_mulVec, legendreParityMat_sq,
    Matrix.one_mulVec]

/-! ## Iterated Derivatives of Legendre Polynomials and
$(\mathbf{D}^m)^T \mathbf{M} \mathbf{D}^m$ -/

/-- Leading derivative constant $k_p := \frac{(2p)!}{2^p p!}$ (Eq. 23). -/
def legendreLeadDerivConst (p : ℕ) : ℝ :=
  ((2 * p).factorial : ℝ) / ((2 : ℝ) ^ p * (p.factorial : ℝ))

lemma legendreLeadDerivConst_pos (p : ℕ) : 0 < legendreLeadDerivConst p := by
  unfold legendreLeadDerivConst
  positivity

lemma legendreLeadDerivConst_ne_zero (p : ℕ) : legendreLeadDerivConst p ≠ 0 :=
  (legendreLeadDerivConst_pos p).ne'

@[simp]
lemma legendreLeadDerivConst_zero : legendreLeadDerivConst 0 = 1 := by
  simp [legendreLeadDerivConst]

lemma legendreLeadDerivConst_succ (p : ℕ) :
    legendreLeadDerivConst (p + 1) = (2 * (p : ℝ) + 1) * legendreLeadDerivConst p := by
  unfold legendreLeadDerivConst
  have h2p : (2 * (p + 1)).factorial = (2 * p + 2) * ((2 * p + 1) * (2 * p).factorial) := by
    rw [show 2 * (p + 1) = (2 * p + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  rw [h2p, Nat.factorial_succ, pow_succ]
  push_cast
  have hne : (2 : ℝ) ^ p * (p.factorial : ℝ) * (p + 1) ≠ 0 := by positivity
  field_simp [hne]

/-- Expansion of $P_j^{(m)}$ in the Legendre basis via $\mathbf{D}^m$. -/
theorem iterate_derivative_legendre_eq_sum (p m : ℕ) (j : Fin (p + 1)) :
    (Polynomial.derivative^[m]) (Polynomial.legendre j.1) =
      ∑ i : Fin (p + 1), ((legendreDiffMatrix p ^ m) i j) • Polynomial.legendre i.1 := by
  induction m with
  | zero =>
    simp [Matrix.one_apply]
  | succ m ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative m, ih, map_sum]
    calc ∑ k : Fin (p + 1),
          Polynomial.derivative (((legendreDiffMatrix p ^ m) k j) • Polynomial.legendre k.1)
        = ∑ k : Fin (p + 1), ((legendreDiffMatrix p ^ m) k j) •
            ∑ i : Fin (p + 1), legendreDiffMatrix p i k • Polynomial.legendre i.1 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Polynomial.derivative_smul]
            congr 1
            exact (legendrePolyBasis p).deriv_eq k
      _ = ∑ i : Fin (p + 1),
            (∑ k : Fin (p + 1), legendreDiffMatrix p i k * (legendreDiffMatrix p ^ m) k j) •
              Polynomial.legendre i.1 := by
            simp only [Finset.smul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_smul]
            exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
      _ = ∑ i : Fin (p + 1), ((legendreDiffMatrix p ^ (m + 1)) i j) • Polynomial.legendre i.1 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [pow_succ', Matrix.mul_apply]

/-- Nilpotency $\mathbf{D}^{p+1} = 0$. -/
theorem legendreDiffMatrix_pow_succ_eq_zero (p : ℕ) :
    legendreDiffMatrix p ^ (p + 1) = 0 := by
  ext i j
  have h0 : (Polynomial.derivative^[p + 1]) (Polynomial.legendre j.1) = 0 := by
    apply Polynomial.iterate_derivative_eq_zero
    rw [Polynomial.natDegree_legendre]
    exact j.2
  rw [iterate_derivative_legendre_eq_sum] at h0
  exact Fintype.linearIndependent_iff.mp (legendrePolyBasis p).linearIndependent _ h0 i

/-- Matrix-integral identity
$\left((\mathbf{D}^m)^T \mathbf{M} \mathbf{D}^m\right)_{ij} =
\int_{-1}^{1} P_i^{(m)}(\xi) P_j^{(m)}(\xi)\,d\xi$. -/
theorem transpose_diffPow_mul_mass_mul_diffPow_apply (p m : ℕ) (i j : Fin (p + 1)) :
    ((legendreDiffMatrix p ^ m)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ m) i j =
      ∫ ξ in (-1 : ℝ)..1,
        ((Polynomial.derivative^[m]) (Polynomial.legendre i.1)).eval ξ *
          ((Polynomial.derivative^[m]) (Polynomial.legendre j.1)).eval ξ := by
  rw [iterate_derivative_legendre_eq_sum p m i, iterate_derivative_legendre_eq_sum p m j]
  have hint : ∀ a b : Fin (p + 1),
      IntervalIntegrable
        (fun ξ => ((legendreDiffMatrix p ^ m) a i * (Polynomial.legendre a.1).eval ξ) *
          ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ))
        MeasureTheory.volume (-1) 1 := fun a b =>
    ((continuous_const.mul (continuous_poly_eval (Polynomial.legendre a.1))).mul
      (continuous_const.mul (continuous_poly_eval (Polynomial.legendre b.1)))).intervalIntegrable
      _ _
  have heq :
      (fun ξ => (∑ a : Fin (p + 1), (legendreDiffMatrix p ^ m) a i *
        (Polynomial.legendre a.1).eval ξ) *
        (∑ b : Fin (p + 1), (legendreDiffMatrix p ^ m) b j *
          (Polynomial.legendre b.1).eval ξ)) =
        fun ξ => ∑ a : Fin (p + 1), ∑ b : Fin (p + 1),
          ((legendreDiffMatrix p ^ m) a i * (Polynomial.legendre a.1).eval ξ) *
            ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ) := by
    ext ξ
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
  simp only [Polynomial.eval_finsetSum, Polynomial.smul_eq_C_mul, Polynomial.eval_mul,
    Polynomial.eval_C]
  rw [heq, intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_finsetSum
      (f := fun b ξ => ((legendreDiffMatrix p ^ m) _ i * (Polynomial.legendre _).eval ξ) *
        ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ))
      (fun b _ => hint _ b)]
    rw [Finset.sum_comm]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, legendreMassMatrix,
      PolyBasis.massMatrix_apply, legendrePolyBasis, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    have hconst :
        (fun ξ => ((legendreDiffMatrix p ^ m) a i * (Polynomial.legendre a.1).eval ξ) *
          ((legendreDiffMatrix p ^ m) b j * (Polynomial.legendre b.1).eval ξ)) =
          fun ξ => ((legendreDiffMatrix p ^ m) a i * (legendreDiffMatrix p ^ m) b j) *
            ((Polynomial.legendre a.1).eval ξ * (Polynomial.legendre b.1).eval ξ) := by
      ext ξ; ring
    rw [hconst, intervalIntegral.integral_const_mul]; ring
  · intro a _
    exact (continuous_finsetSum Finset.univ fun b _ =>
      (continuous_const.mul (continuous_poly_eval (Polynomial.legendre a.1))).mul
        (continuous_const.mul (continuous_poly_eval (Polynomial.legendre b.1)))).intervalIntegrable
      _ _

private lemma iterate_derivative_add (k : ℕ) (P Q : ℝ[X]) :
    (Polynomial.derivative^[k]) (P + Q) =
      (Polynomial.derivative^[k]) P + (Polynomial.derivative^[k]) Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative k, ih, Polynomial.derivative_add,
      ← Function.iterate_succ_apply' Polynomial.derivative k,
      ← Function.iterate_succ_apply' Polynomial.derivative k]

private lemma iterate_derivative_C_mul (k : ℕ) (c : ℝ) (P : ℝ[X]) :
    (Polynomial.derivative^[k]) (Polynomial.C c * P) =
      Polynomial.C c * (Polynomial.derivative^[k]) P := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply' Polynomial.derivative k, ih, Polynomial.derivative_C_mul,
      ← Function.iterate_succ_apply' Polynomial.derivative k]

/-- Top derivative of $P_n$ equals the constant polynomial $k_n$:
$P_n^{(n)} = k_n$. -/
theorem iterate_derivative_legendre_self (n : ℕ) :
    (Polynomial.derivative^[n]) (Polynomial.legendre n) =
      Polynomial.C (legendreLeadDerivConst n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Polynomial.derivative^[n + 1] (Polynomial.legendre (n + 1)) =
        Polynomial.derivative^[n] (Polynomial.derivative (Polynomial.legendre (n + 1))) :=
      Function.iterate_succ_apply Polynomial.derivative n _
    rw [h1]
    rcases n with _ | m
    · simp [Polynomial.legendre_one, legendreLeadDerivConst_succ]
    · have hrec' := Polynomial.derivative_legendre_succ_two_sub m
      have hsplit : Polynomial.derivative (Polynomial.legendre (m + 2)) =
          Polynomial.derivative (Polynomial.legendre m) +
            Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.legendre (m + 1) := by
        linear_combination hrec'
      rw [hsplit, iterate_derivative_add]
      have hzero :
          (Polynomial.derivative^[m + 1]) (Polynomial.derivative (Polynomial.legendre m)) = 0 := by
        rw [← Function.iterate_succ_apply Polynomial.derivative (m + 1)]
        apply Polynomial.iterate_derivative_eq_zero
        rw [Polynomial.natDegree_legendre]
        omega
      rw [hzero, zero_add, iterate_derivative_C_mul, ih, ← Polynomial.C_mul]
      congr 1
      rw [legendreLeadDerivConst_succ (m + 1)]
      push_cast; ring

/-- $(n-1)$-st derivative of $P_n$ equals $k_n X = k_n P_1$ for $n \ge 1$:
$P_n^{(n-1)} = k_n X$. -/
theorem iterate_derivative_legendre_pred {n : ℕ} (hn : 1 ≤ n) :
    (Polynomial.derivative^[n - 1]) (Polynomial.legendre n) =
      Polynomial.C (legendreLeadDerivConst n) * Polynomial.X := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  dsimp only [Nat.succ_sub_one]
  induction m with
  | zero => simp [Polynomial.legendre_one, legendreLeadDerivConst_succ]
  | succ m ih =>
    have hrec := Polynomial.derivative_legendre_succ_two_sub m
    have hsplit : Polynomial.derivative (Polynomial.legendre (m + 2)) =
        Polynomial.derivative (Polynomial.legendre m) +
          Polynomial.C (2 * (m : ℝ) + 3) * Polynomial.legendre (m + 1) := by
      linear_combination hrec
    have hstep : (Polynomial.derivative^[m + 1]) (Polynomial.legendre (m + 2)) =
        (Polynomial.derivative^[m]) (Polynomial.derivative (Polynomial.legendre (m + 2))) :=
      Function.iterate_succ_apply Polynomial.derivative m _
    rw [hstep, hsplit, iterate_derivative_add]
    have hzero :
        (Polynomial.derivative^[m]) (Polynomial.derivative (Polynomial.legendre m)) = 0 := by
      rw [← Function.iterate_succ_apply Polynomial.derivative m]
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [hzero, zero_add, iterate_derivative_C_mul, ih (by omega), ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    rw [legendreLeadDerivConst_succ (m + 1)]
    push_cast; ring

/-- Exact diagonal form of $(\mathbf{D}^p)^T \mathbf{M} \mathbf{D}^p$ in the Legendre basis:
only entry $(p, p)$ is nonzero and equals $2 k_p^2$ (Eqs. 22–23). -/
theorem transpose_diffPow_p_mul_mass_mul_diffPow_p (p : ℕ) :
    (legendreDiffMatrix p ^ p)ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ p =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p then 2 * (legendreLeadDerivConst p) ^ 2 else 0 := by
  ext i j
  rw [transpose_diffPow_mul_mass_mul_diffPow_apply, Matrix.diagonal_apply]
  by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
  · have hij : i = j := Fin.ext (hi.trans hj.symm)
    rw [hi, hj, iterate_derivative_legendre_self]
    simp only [hij, ↓reduceIte, Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
    norm_num; ring
  · have hij : i ≠ j := fun h => hj ((congr_arg Fin.val h).symm.trans hi)
    have h0 : (Polynomial.derivative^[p]) (Polynomial.legendre j.1) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [h0]
    simp [hij]
  · have hij : i ≠ j := fun h => hi (congr_arg Fin.val h ▸ hj)
    have h0 : (Polynomial.derivative^[p]) (Polynomial.legendre i.1) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [h0]
    simp [hij]
  · have h0 : (Polynomial.derivative^[p]) (Polynomial.legendre i.1) = 0 := by
      apply Polynomial.iterate_derivative_eq_zero
      rw [Polynomial.natDegree_legendre]; omega
    rw [h0]
    simp [hi]

/-- Exact diagonal form of $(\mathbf{D}^{p-1})^T \mathbf{M} \mathbf{D}^{p-1}$ in the Legendre basis
for $p \ge 1$: diagonal with $(p-1, p-1)$ entry $2 k_{p-1}^2$ and $(p, p)$ entry $\frac{2}{3} k_p^2$
(Eqs. 32–33). -/
theorem transpose_diffPow_pred_mul_mass_mul_diffPow_pred {p : ℕ} (hp : 1 ≤ p) :
    (legendreDiffMatrix p ^ (p - 1))ᵀ * legendreMassMatrix p * legendreDiffMatrix p ^ (p - 1) =
      Matrix.diagonal fun i : Fin (p + 1) =>
        if i.1 = p - 1 then 2 * (legendreLeadDerivConst (p - 1)) ^ 2
        else if i.1 = p then (2 / 3 : ℝ) * (legendreLeadDerivConst p) ^ 2
        else 0 := by
  have hint01 : ∫ ξ in (-1 : ℝ)..1,
      (Polynomial.legendre 0).eval ξ * (Polynomial.legendre 1).eval ξ = 0 := by
    rw [Polynomial.integral_legendre_mul_legendre]; simp
  have hint11 : ∫ ξ in (-1 : ℝ)..1,
      (Polynomial.legendre 1).eval ξ * (Polynomial.legendre 1).eval ξ = 2 / 3 := by
    rw [Polynomial.integral_legendre_mul_legendre]; norm_num
  ext i j
  rw [transpose_diffPow_mul_mass_mul_diffPow_apply, Matrix.diagonal_apply]
  by_cases hi1 : i.1 = p - 1
  · rw [hi1, iterate_derivative_legendre_self]
    by_cases hj1 : j.1 = p - 1
    · have hij : i = j := Fin.ext (hi1.trans hj1.symm)
      rw [hj1, iterate_derivative_legendre_self]
      simp only [hij, ↓reduceIte, Polynomial.eval_C, intervalIntegral.integral_const, smul_eq_mul]
      norm_num; ring
    · by_cases hj2 : j.1 = p
      · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
        rw [hj2, iterate_derivative_legendre_pred hp]
        have heq :
            (fun ξ => (Polynomial.C (legendreLeadDerivConst (p - 1))).eval ξ *
              (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ) =
              fun ξ => (legendreLeadDerivConst (p - 1) * legendreLeadDerivConst p) *
                ((Polynomial.legendre 0).eval ξ * (Polynomial.legendre 1).eval ξ) := by
          ext ξ; simp [Polynomial.legendre_zero, Polynomial.legendre_one]; ring
        rw [heq, intervalIntegral.integral_const_mul, hint01, mul_zero]
        simp [hij]
      · have hij : i ≠ j := fun h => hj1 (congr_arg Fin.val h ▸ hi1)
        have h0 : (Polynomial.derivative^[p - 1]) (Polynomial.legendre j.1) = 0 := by
          apply Polynomial.iterate_derivative_eq_zero; rw [Polynomial.natDegree_legendre]; omega
        rw [h0]
        simp [hij]
  · by_cases hi2 : i.1 = p
    · rw [hi2, iterate_derivative_legendre_pred hp]
      by_cases hj1 : j.1 = p - 1
      · have hij : i ≠ j := fun h => by have := congr_arg Fin.val h; omega
        rw [hj1, iterate_derivative_legendre_self]
        have heq :
            (fun ξ => (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ *
              (Polynomial.C (legendreLeadDerivConst (p - 1))).eval ξ) =
              fun ξ => (legendreLeadDerivConst p * legendreLeadDerivConst (p - 1)) *
                ((Polynomial.legendre 0).eval ξ * (Polynomial.legendre 1).eval ξ) := by
          ext ξ; simp [Polynomial.legendre_zero, Polynomial.legendre_one]; ring
        rw [heq, intervalIntegral.integral_const_mul, hint01, mul_zero]
        simp [hij]
      · by_cases hj2 : j.1 = p
        · have hij : i = j := Fin.ext (hi2.trans hj2.symm)
          have hne : p ≠ p - 1 := by omega
          rw [hj2, iterate_derivative_legendre_pred hp]
          have heq :
              (fun ξ => (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ *
                (Polynomial.C (legendreLeadDerivConst p) * Polynomial.X).eval ξ) =
                fun ξ => (legendreLeadDerivConst p) ^ 2 *
                  ((Polynomial.legendre 1).eval ξ * (Polynomial.legendre 1).eval ξ) := by
            ext ξ; simp [Polynomial.legendre_one]; ring
          rw [heq, intervalIntegral.integral_const_mul, hint11]
          simp only [hij, ↓reduceIte, hne]
          ring
        · have hij : i ≠ j := fun h => hj2 (congr_arg Fin.val h ▸ hi2)
          have h0 : (Polynomial.derivative^[p - 1]) (Polynomial.legendre j.1) = 0 := by
            apply Polynomial.iterate_derivative_eq_zero; rw [Polynomial.natDegree_legendre]; omega
          rw [h0]
          simp [hij]
    · have h0 : (Polynomial.derivative^[p - 1]) (Polynomial.legendre i.1) = 0 := by
        apply Polynomial.iterate_derivative_eq_zero; rw [Polynomial.natDegree_legendre]; omega
      rw [h0]
      simp [hi1, hi2]

end Papers.arxiv_2510_15043
