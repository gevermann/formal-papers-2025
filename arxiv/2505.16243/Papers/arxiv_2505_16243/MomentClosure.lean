module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James A. Rossmanith, Christine Vaughan, "A
   novel splitting method for Vlasov-Ampere", arXiv:2505.16243v1,
   https://arxiv.org/abs/2505.16243v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_16243.VelocityBands
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import Mathlib.Data.Matrix.Basic
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spectral-Element 5-Moment Closure, Legendre Exactness, and Eigenstructure

Formalizes the five-moment spectral-element closure on each velocity band $[v_{j-1/2}, v_{j+1/2}]$,
the flux Jacobian matrix $\underline{\underline{A}}^{(j)} \in \mathbb{R}^{5 \times 5}$, the
source vector $\underline{S}^{(j)}$, the interface trace vectors $\underline{S}_\pm^{(j)}$,
exactness of the closure for polynomials of degree at most $4$ via shifted Legendre orthogonality,
and full diagonalizability of $\underline{\underline{A}}^{(j)}$ over $\mathbb{R}$ with five
distinct real eigenvalues located at the five Gauss–Legendre quadrature nodes in
$(v_{j-1/2}, v_{j+1/2})$.

## Main declarations

- `Papers.arxiv_2505_16243.closureCoeff51` through `Papers.arxiv_2505_16243.closureCoeff55`:
  the five moment-closure coefficients $A_{51}, \dots, A_{55}$ in terms of $\Delta v$ and $v_j$.
- `Papers.arxiv_2505_16243.bandFluxMatrix`: the $5 \times 5$ companion-form flux matrix
  $\underline{\underline{A}}^{(j)}$.
- `Papers.arxiv_2505_16243.bandSourceVec`: the $5$-component moment source vector
  $\underline{S}^{(j)} = (0, \mathbb{M}_0^{(j)}, 2\mathbb{M}_1^{(j)}, 3\mathbb{M}_2^{(j)},
  4\mathbb{M}_3^{(j)})^\top$.
- `Papers.arxiv_2505_16243.bandLowerTraceVec`, `Papers.arxiv_2505_16243.bandUpperTraceVec`:
  the velocity-interface trace vectors $\underline{S}_-^{(j)}$ and $\underline{S}_+^{(j)}$.
- `Papers.arxiv_2505_16243.bandUpperTraceVec_eq_bandLowerTraceVec_succ`: telescoping interface
  coincidence $\underline{S}_+^{(j)} = \underline{S}_-^{(j+1)}$.
- `Papers.arxiv_2505_16243.momentClosure_exact_of_natDegree_le_four`: the closure relation
  $\mathbb{M}_5^{(j)} = \sum_{\ell=0}^4 A_{5,\ell+1}\,\mathbb{M}_\ell^{(j)}$ holds with zero
  truncation error for every polynomial velocity profile of degree $\le 4$.
- `Papers.arxiv_2505_16243.bandEigenvalues`: the five real Gauss–Legendre eigenvalues
  $\lambda_k^{(j)} = v_{j-1/2} + \Delta v\,\xi_k^{\mathrm{GL},5}$ ($k \in \mathrm{Fin}\,5$).
- `Papers.arxiv_2505_16243.bandFluxMatrix_diagonalizable`: constructive proof that
  $V^{-1} \underline{\underline{A}}^{(j)} V = \mathrm{diag}(\lambda^{(j)})$ with an invertible
  real Vandermonde eigenvector matrix $V \in \mathbb{R}^{5 \times 5}$ whenever $\Delta v \ne 0$.

## Source correspondence

- `mom_closure.tex` (`\label{sec:closure}`, lines 31–105):
  `\label{eqn:bandeqn}`, closure matrix $\underline{\underline{A}}^{(j)}$, source vectors
  $\underline{S}^{(j)}, \underline{S}_\pm^{(j)}$, closure coefficients $A_{51}, \dots, A_{55}$,
  and diagonalizability with real eigenvalues.
- Formalized from `arXiv:2505.16243v1` (submitted 2025-05-22).

## Formalization Notes

None in this subsection.
-/

@[expose] public section

namespace Papers.arxiv_2505_16243

open MeasureTheory

/-! ### 5-moment spectral-element closure coefficients and flux matrix -/

/-- First closure coefficient
$A_{51} = \frac{5\Delta v^4 v_j}{336} - \frac{5\Delta v^2 v_j^3}{18} + v_j^5$. -/
noncomputable def closureCoeff51 (dv vj : ℝ) : ℝ :=
  5 * dv ^ 4 * vj / 336 - 5 * dv ^ 2 * vj ^ 3 / 18 + vj ^ 5

theorem closureCoeff51_def (dv vj : ℝ) :
    closureCoeff51 dv vj = 5 * dv ^ 4 * vj / 336 - 5 * dv ^ 2 * vj ^ 3 / 18 + vj ^ 5 := rfl

/-- Second closure coefficient
$A_{52} = -\frac{5\Delta v^4}{336} + \frac{5\Delta v^2 v_j^2}{6} - 5 v_j^4$. -/
noncomputable def closureCoeff52 (dv vj : ℝ) : ℝ :=
  -5 * dv ^ 4 / 336 + 5 * dv ^ 2 * vj ^ 2 / 6 - 5 * vj ^ 4

theorem closureCoeff52_def (dv vj : ℝ) :
    closureCoeff52 dv vj = -5 * dv ^ 4 / 336 + 5 * dv ^ 2 * vj ^ 2 / 6 - 5 * vj ^ 4 := rfl

/-- Third closure coefficient
$A_{53} = -\frac{5\Delta v^2 v_j}{6} + 10 v_j^3$. -/
noncomputable def closureCoeff53 (dv vj : ℝ) : ℝ :=
  -5 * dv ^ 2 * vj / 6 + 10 * vj ^ 3

theorem closureCoeff53_def (dv vj : ℝ) :
    closureCoeff53 dv vj = -5 * dv ^ 2 * vj / 6 + 10 * vj ^ 3 := rfl

/-- Fourth closure coefficient
$A_{54} = \frac{5}{18}\left(\Delta v^2 - 36 v_j^2\right)$. -/
noncomputable def closureCoeff54 (dv vj : ℝ) : ℝ :=
  (5 / 18 : ℝ) * (dv ^ 2 - 36 * vj ^ 2)

theorem closureCoeff54_def (dv vj : ℝ) :
    closureCoeff54 dv vj = (5 / 18 : ℝ) * (dv ^ 2 - 36 * vj ^ 2) := rfl

/-- Fifth closure coefficient $A_{55} = 5 v_j$. -/
noncomputable def closureCoeff55 (vj : ℝ) : ℝ :=
  5 * vj

theorem closureCoeff55_def (vj : ℝ) :
    closureCoeff55 vj = 5 * vj := rfl

/-- Indexed vector $(A_{51}, A_{52}, A_{53}, A_{54}, A_{55}) \in \mathbb{R}^5$ of the five
spectral-element closure coefficients. -/
noncomputable def closureCoeff (dv vj : ℝ) : Fin 5 → ℝ
  | 0 => closureCoeff51 dv vj
  | 1 => closureCoeff52 dv vj
  | 2 => closureCoeff53 dv vj
  | 3 => closureCoeff54 dv vj
  | 4 => closureCoeff55 vj

@[simp]
theorem closureCoeff_zero (dv vj : ℝ) : closureCoeff dv vj 0 = closureCoeff51 dv vj := rfl

@[simp]
theorem closureCoeff_one (dv vj : ℝ) : closureCoeff dv vj 1 = closureCoeff52 dv vj := rfl

@[simp]
theorem closureCoeff_two (dv vj : ℝ) : closureCoeff dv vj 2 = closureCoeff53 dv vj := rfl

@[simp]
theorem closureCoeff_three (dv vj : ℝ) : closureCoeff dv vj 3 = closureCoeff54 dv vj := rfl

@[simp]
theorem closureCoeff_four (dv vj : ℝ) : closureCoeff dv vj 4 = closureCoeff55 vj := rfl

/-- Five-by-five companion flux matrix $\underline{\underline{A}}^{(j)} \in \mathbb{R}^{5 \times 5}$
for a velocity band of width $\Delta v$ and center $v_j$. -/
noncomputable def bandFluxMatrix (dv vj : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r c ↦
    if r = 0 then if c = 1 then 1 else 0
    else if r = 1 then if c = 2 then 1 else 0
    else if r = 2 then if c = 3 then 1 else 0
    else if r = 3 then if c = 4 then 1 else 0
    else closureCoeff dv vj c

@[simp]
theorem bandFluxMatrix_apply (dv vj : ℝ) (r c : Fin 5) :
    bandFluxMatrix dv vj r c =
      if r = 0 then if c = 1 then 1 else 0
      else if r = 1 then if c = 2 then 1 else 0
      else if r = 2 then if c = 3 then 1 else 0
      else if r = 3 then if c = 4 then 1 else 0
      else closureCoeff dv vj c := rfl

/-- Flux matrix $\underline{\underline{A}}^{(j)}$ evaluated on velocity band `j : Fin Nv` of
$[V_{\min}, V_{\max}]$. -/
noncomputable def bandFluxMatrixOn (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    Matrix (Fin 5) (Fin 5) ℝ :=
  bandFluxMatrix (velocityStep Vmin Vmax Nv) (bandCenter Vmin Vmax Nv j)

theorem bandFluxMatrixOn_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandFluxMatrixOn Vmin Vmax Nv j =
      bandFluxMatrix (velocityStep Vmin Vmax Nv) (bandCenter Vmin Vmax Nv j) := rfl

/-! ### Source vector and velocity-interface trace vectors -/

/-- Moment source vector $\underline{S}^{(j)} = (0, \mathbb{M}_0^{(j)}, 2\mathbb{M}_1^{(j)},
3\mathbb{M}_2^{(j)}, 4\mathbb{M}_3^{(j)})^\top \in \mathbb{R}^5$ in velocity band $j$. -/
def bandSourceVec (m : Fin 5 → ℝ) : Fin 5 → ℝ
  | 0 => 0
  | 1 => m 0
  | 2 => 2 * m 1
  | 3 => 3 * m 2
  | 4 => 4 * m 3

@[simp]
theorem bandSourceVec_zero (m : Fin 5 → ℝ) : bandSourceVec m 0 = 0 := rfl

@[simp]
theorem bandSourceVec_one (m : Fin 5 → ℝ) : bandSourceVec m 1 = m 0 := rfl

@[simp]
theorem bandSourceVec_two (m : Fin 5 → ℝ) : bandSourceVec m 2 = 2 * m 1 := rfl

@[simp]
theorem bandSourceVec_three (m : Fin 5 → ℝ) : bandSourceVec m 3 = 3 * m 2 := rfl

@[simp]
theorem bandSourceVec_four (m : Fin 5 → ℝ) : bandSourceVec m 4 = 4 * m 3 := rfl

/-- Monomial trace vector $(1, v_*, v_*^2, v_*^3, v_*^4)^\top \in \mathbb{R}^5$ at velocity
$v_* \in \mathbb{R}$. -/
def interfaceTraceVec (vstar : ℝ) : Fin 5 → ℝ :=
  fun l ↦ vstar ^ l.val

theorem interfaceTraceVec_def (vstar : ℝ) :
    interfaceTraceVec vstar = fun l ↦ vstar ^ l.val := rfl

@[simp]
theorem interfaceTraceVec_apply (vstar : ℝ) (l : Fin 5) :
    interfaceTraceVec vstar l = vstar ^ l.val := rfl

/-- Lower velocity-interface trace vector
$\underline{S}_-^{(j)} = (1, v_{j-1/2}, v_{j-1/2}^2, v_{j-1/2}^3, v_{j-1/2}^4)^\top$. -/
noncomputable def bandLowerTraceVec (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) : Fin 5 → ℝ :=
  interfaceTraceVec (bandLower Vmin Vmax Nv j)

theorem bandLowerTraceVec_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandLowerTraceVec Vmin Vmax Nv j = interfaceTraceVec (bandLower Vmin Vmax Nv j) := rfl

/-- Upper velocity-interface trace vector
$\underline{S}_+^{(j)} = (1, v_{j+1/2}, v_{j+1/2}^2, v_{j+1/2}^3, v_{j+1/2}^4)^\top$. -/
noncomputable def bandUpperTraceVec (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) : Fin 5 → ℝ :=
  interfaceTraceVec (bandUpper Vmin Vmax Nv j)

theorem bandUpperTraceVec_def (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) :
    bandUpperTraceVec Vmin Vmax Nv j = interfaceTraceVec (bandUpper Vmin Vmax Nv j) := rfl

/-- **Interface trace vector equality across adjacent bands**: $\underline{S}_+^{(j)} =
\underline{S}_-^{(j+1)}$ for every adjacent pair of velocity bands. -/
theorem bandUpperTraceVec_eq_bandLowerTraceVec_succ (Vmin Vmax : ℝ) (Nv : ℕ)
    {j : ℕ} (hj : j + 1 < Nv) :
    bandUpperTraceVec Vmin Vmax Nv ⟨j, Nat.lt_of_succ_lt hj⟩ =
      bandLowerTraceVec Vmin Vmax Nv ⟨j + 1, hj⟩ := by
  rw [bandUpperTraceVec_def, bandLowerTraceVec_def,
    bandUpper_eq_bandLower_succ Vmin Vmax Nv hj]

/-! ### Shifted Legendre polynomial identity and polynomial exactness -/

/-- Explicit evaluation of the degree-5 shifted Legendre polynomial on `[0, 1]`:
$P_5^{\mathrm{shifted}}(t) = -252 t^5 + 630 t^4 - 560 t^3 + 210 t^2 - 30 t + 1$. -/
theorem eval_shiftedLegendreReal_five (t : ℝ) :
    (Quadrature.shiftedLegendreReal 5).eval t =
      -252 * t ^ 5 + 630 * t ^ 4 - 560 * t ^ 3 + 210 * t ^ 2 - 30 * t + 1 := by
  rw [Quadrature.shiftedLegendreReal_def, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range,
    Polynomial.natDegree_shiftedLegendre, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Polynomial.coeff_shiftedLegendre]
  norm_num [Nat.choose]
  ring

/-- **Fundamental algebraic link between the 5-moment closure and $P_5^{\mathrm{shifted}}$**:
on a velocity band with lower endpoint $v_- = v_j - \Delta v / 2$ and nonzero width $\Delta v$,
$v^5 - \sum_{\ell=0}^4 A_{5,\ell+1}(\Delta v, v_j) v^\ell =
-\frac{\Delta v^5}{252} P_5^{\mathrm{shifted}}\left(\frac{v - v_-}{\Delta v}\right)$. -/
theorem monomial_five_sub_closure_eq_shiftedLegendre {dv vj : ℝ} (hdv : dv ≠ 0) (v : ℝ) :
    v ^ 5 - ∑ l : Fin 5, closureCoeff dv vj l * v ^ l.val =
      -(dv ^ 5 / 252) *
        (Quadrature.shiftedLegendreReal 5).eval ((v - (vj - dv / 2)) / dv) := by
  rw [Fin.sum_univ_five, eval_shiftedLegendreReal_five]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    closureCoeff_zero, closureCoeff_one, closureCoeff_two, closureCoeff_three, closureCoeff_four,
    closureCoeff51_def, closureCoeff52_def, closureCoeff53_def, closureCoeff54_def,
    closureCoeff55_def]
  change v ^ 5 -
      ((5 * dv ^ 4 * vj / 336 - 5 * dv ^ 2 * vj ^ 3 / 18 + vj ^ 5) * 1 +
        (-5 * dv ^ 4 / 336 + 5 * dv ^ 2 * vj ^ 2 / 6 - 5 * vj ^ 4) * v +
        (-5 * dv ^ 2 * vj / 6 + 10 * vj ^ 3) * v ^ 2 +
        (5 / 18 * (dv ^ 2 - 36 * vj ^ 2)) * v ^ 3 +
        (5 * vj) * v ^ 4) =
    -(dv ^ 5 / 252) *
      (-252 * ((v - (vj - dv / 2)) / dv) ^ 5 + 630 * ((v - (vj - dv / 2)) / dv) ^ 4 -
        560 * ((v - (vj - dv / 2)) / dv) ^ 3 + 210 * ((v - (vj - dv / 2)) / dv) ^ 2 -
        30 * ((v - (vj - dv / 2)) / dv) + 1)
  field_simp [hdv]
  ring

/-- **Closure residual equals the 5th shifted Legendre moment**: on velocity band `j : Fin Nv`
with $\Delta v \ne 0$, for any profile $g$ whose moments of orders $0, \dots, 5$ are integrable,
$\mathbb{M}_5^{(j)}(g) - \sum_{\ell=0}^4 A_{5,\ell+1}\,\mathbb{M}_\ell^{(j)}(g) =
-\frac{\Delta v^5}{252} \int_{v_{j-1/2}}^{v_{j+1/2}}
P_5^{\mathrm{shifted}}\left(\frac{v - v_{j-1/2}}{\Delta v}\right) g(v)\,dv$. -/
theorem localMoment_five_sub_closure_eq
    (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) {g : ℝ → ℝ}
    (hdv : velocityStep Vmin Vmax Nv ≠ 0)
    (hint : ∀ l ≤ 5, IntervalIntegrable (fun v ↦ v ^ l * g v) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j)) :
    localMoment Vmin Vmax Nv 5 j g -
      ∑ l : Fin 5, closureCoeff (velocityStep Vmin Vmax Nv) (bandCenter Vmin Vmax Nv j) l *
        localMoment Vmin Vmax Nv l.val j g =
      -(velocityStep Vmin Vmax Nv ^ 5 / 252) *
        ∫ v in bandLower Vmin Vmax Nv j..bandUpper Vmin Vmax Nv j,
          (Quadrature.shiftedLegendreReal 5).eval
            ((v - bandLower Vmin Vmax Nv j) / velocityStep Vmin Vmax Nv) * g v := by
  let dv := velocityStep Vmin Vmax Nv
  let vj := bandCenter Vmin Vmax Nv j
  let vL := bandLower Vmin Vmax Nv j
  let vU := bandUpper Vmin Vmax Nv j
  have hi : ∀ l : Fin 5,
      IntervalIntegrable (fun v ↦ closureCoeff dv vj l * (v ^ l.val * g v)) volume vL vU :=
    fun l ↦ (hint l.val (by omega)).const_mul (closureCoeff dv vj l)
  have hsum_int :
      (∑ l : Fin 5, closureCoeff dv vj l * localMoment Vmin Vmax Nv l.val j g) =
        ∫ v in vL..vU, (∑ l : Fin 5, closureCoeff dv vj l * (v ^ l.val * g v)) := by
    change (∑ l : Fin 5, closureCoeff dv vj l * ∫ v in vL..vU, v ^ l.val * g v) = _
    simp only [Fin.sum_univ_five, ← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hi 0) (hi 1),
      ← intervalIntegral.integral_add ((hi 0).add (hi 1)) (hi 2),
      ← intervalIntegral.integral_add (((hi 0).add (hi 1)).add (hi 2)) (hi 3),
      ← intervalIntegral.integral_add ((((hi 0).add (hi 1)).add (hi 2)).add (hi 3)) (hi 4)]
  have hsum_ii :
      IntervalIntegrable (fun v ↦ ∑ l : Fin 5, closureCoeff dv vj l * (v ^ l.val * g v))
        volume vL vU := by
    simp only [Fin.sum_univ_five]
    exact (((hi 0).add (hi 1)).add (hi 2)).add (hi 3) |>.add (hi 4)
  rw [localMoment_def]
  change (∫ v in vL..vU, v ^ 5 * g v) -
      ∑ l : Fin 5, closureCoeff dv vj l * localMoment Vmin Vmax Nv l.val j g =
    -(dv ^ 5 / 252) *
      ∫ v in vL..vU,
        (Quadrature.shiftedLegendreReal 5).eval ((v - vL) / dv) * g v
  rw [hsum_int, ← intervalIntegral.integral_sub (hint 5 le_rfl) hsum_ii,
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  have hpoly : v ^ 5 - ∑ l : Fin 5, closureCoeff dv vj l * v ^ l.val =
      -(dv ^ 5 / 252) * (Quadrature.shiftedLegendreReal 5).eval ((v - vL) / dv) :=
    monomial_five_sub_closure_eq_shiftedLegendre hdv v
  calc
    v ^ 5 * g v - ∑ l : Fin 5, closureCoeff dv vj l * (v ^ l.val * g v)
        = (v ^ 5 - ∑ l : Fin 5, closureCoeff dv vj l * v ^ l.val) * g v := by
          rw [sub_mul, Finset.sum_mul]
          congr 1
          refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = -(dv ^ 5 / 252) *
          ((Quadrature.shiftedLegendreReal 5).eval ((v - vL) / dv) * g v) := by
          rw [hpoly]; ring

private lemma continuous_poly_eval (q : Polynomial ℝ) : Continuous fun v : ℝ ↦ q.eval v := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr =>
    simp only [Polynomial.eval_add]
    exact hp.add hr
  | monomial n a =>
    simp only [Polynomial.eval_monomial]
    exact continuous_const.mul (continuous_pow n)

/-- **Polynomial exactness of the 5-moment closure**: for every polynomial $q : \mathbb{R}[X]$
with $\deg q \le 4$ and every velocity band `j : Fin Nv` with $\Delta v \ne 0$, the closure
relation $\mathbb{M}_5^{(j)}(q) = \sum_{\ell=0}^4 A_{5,\ell+1}\,\mathbb{M}_\ell^{(j)}(q)$ holds
with zero truncation error. -/
theorem momentClosure_exact_of_natDegree_le_four
    (Vmin Vmax : ℝ) (Nv : ℕ) (j : Fin Nv) {q : Polynomial ℝ} (hq : q.natDegree ≤ 4)
    (hdv : velocityStep Vmin Vmax Nv ≠ 0) :
    localMoment Vmin Vmax Nv 5 j q.eval =
      ∑ l : Fin 5, closureCoeff (velocityStep Vmin Vmax Nv) (bandCenter Vmin Vmax Nv j) l *
        localMoment Vmin Vmax Nv l.val j q.eval := by
  have hint : ∀ l ≤ 5, IntervalIntegrable (fun v ↦ v ^ l * q.eval v) volume
      (bandLower Vmin Vmax Nv j) (bandUpper Vmin Vmax Nv j) := fun l _ ↦
    ((continuous_pow l).mul (continuous_poly_eval q)).intervalIntegrable _ _
  apply sub_eq_zero.mp
  rw [localMoment_five_sub_closure_eq Vmin Vmax Nv j hdv hint]
  let dv := velocityStep Vmin Vmax Nv
  let vL := bandLower Vmin Vmax Nv j
  let vU := bandUpper Vmin Vmax Nv j
  let q_shift : Polynomial ℝ := q.comp (Polynomial.C vL + Polynomial.C dv * Polynomial.X)
  have hdeg_shift : q_shift.natDegree < 5 := by
    have hle : q_shift.natDegree ≤
        q.natDegree * (Polynomial.C vL + Polynomial.C dv * Polynomial.X).natDegree :=
      Polynomial.natDegree_comp_le
    have hlin : (Polynomial.C vL + Polynomial.C dv * Polynomial.X).natDegree ≤ 1 := by
      compute_degree!
    nlinarith
  have haff : ∀ t : ℝ,
      (Quadrature.shiftedLegendreReal 5).eval
        (((dv * t + vL) - vL) / dv) * q.eval (dv * t + vL) =
      (Quadrature.shiftedLegendreReal 5).eval t * q_shift.eval t := fun t ↦ by
    have ht : ((dv * t + vL) - vL) / dv = t := by
      rw [add_sub_cancel_right, mul_div_cancel_left₀ t hdv]
    rw [ht]
    simp [q_shift, Polynomial.eval_comp, mul_comm dv t, add_comm]
  have hsubst := intervalIntegral.integral_comp_mul_add
    (fun v ↦ (Quadrature.shiftedLegendreReal 5).eval ((v - vL) / dv) * q.eval v)
    hdv vL (a := (0 : ℝ)) (b := 1)
  simp only [mul_zero, zero_add, mul_one] at hsubst
  have hvU : dv + vL = vU := by
    dsimp only [dv, vL, vU]
    rw [bandLower_def, bandUpper_def]
    ring
  rw [hvU] at hsubst
  have hint0 :
      (∫ v in vL..vU,
        (Quadrature.shiftedLegendreReal 5).eval ((v - vL) / dv) * q.eval v) = 0 := by
    have h1 : dv⁻¹ • ∫ v in vL..vU,
        (Quadrature.shiftedLegendreReal 5).eval ((v - vL) / dv) * q.eval v = 0 := by
      rw [← hsubst, intervalIntegral.integral_congr fun t _ ↦ haff t]
      exact Quadrature.integral_shiftedLegendreReal_mul_eq_zero hdeg_shift
    exact (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hdv)
  rw [hint0, mul_zero]

/-! ### Eigenstructure and diagonalizability of the band flux matrix -/

/-- The five real eigenvalues $\lambda_k^{(j)} = v_{j-1/2} + \Delta v\,\xi_k^{\mathrm{GL},5}$
($k \in \mathrm{Fin}\,5$) of $\underline{\underline{A}}^{(j)}$, given by the affine image of the
five Gauss–Legendre nodes in $(0, 1)$. -/
noncomputable def bandEigenvalues (dv vj : ℝ) (k : Fin 5) : ℝ :=
  (vj - dv / 2) + dv * Quadrature.gaussLegendreUnitNodes 4 k

theorem bandEigenvalues_def (dv vj : ℝ) (k : Fin 5) :
    bandEigenvalues dv vj k = (vj - dv / 2) + dv * Quadrature.gaussLegendreUnitNodes 4 k := rfl

/-- When $\Delta v > 0$, all five eigenvalues $\lambda_k^{(j)}$ lie strictly inside the open
velocity band $(v_j - \Delta v / 2, v_j + \Delta v / 2)$. -/
theorem bandEigenvalues_mem_Ioo {dv vj : ℝ} (hdv : 0 < dv) (k : Fin 5) :
    bandEigenvalues dv vj k ∈ Set.Ioo (vj - dv / 2) (vj + dv / 2) := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Ioo 4 k
  rw [bandEigenvalues_def, Set.mem_Ioo]
  constructor
  · nlinarith
  · nlinarith

/-- When $\Delta v > 0$, the five real eigenvalues $\lambda_0^{(j)} < \dots < \lambda_4^{(j)}$
are strictly increasing. -/
theorem strictMono_bandEigenvalues {dv vj : ℝ} (hdv : 0 < dv) :
    StrictMono (bandEigenvalues dv vj) := by
  intro i k hik
  rw [bandEigenvalues_def, bandEigenvalues_def]
  have hlt := Quadrature.strictMono_gaussLegendreUnitNodes 4 hik
  nlinarith

/-- Whenever $\Delta v \ne 0$, the five eigenvalues of $\underline{\underline{A}}^{(j)}$ are
pairwise distinct. -/
theorem injective_bandEigenvalues {dv vj : ℝ} (hdv : dv ≠ 0) :
    Function.Injective (bandEigenvalues dv vj) := by
  intro i k heq
  rw [bandEigenvalues_def, bandEigenvalues_def] at heq
  have hmul : dv * Quadrature.gaussLegendreUnitNodes 4 i =
      dv * Quadrature.gaussLegendreUnitNodes 4 k := by linarith
  exact Quadrature.injective_gaussLegendreUnitNodes 4 (mul_left_cancel₀ hdv hmul)

/-- Each eigenvalue $\lambda_k^{(j)}$ satisfies the characteristic polynomial relation
$(\lambda_k^{(j)})^5 = \sum_{\ell=0}^4 A_{5,\ell+1}(\Delta v, v_j) (\lambda_k^{(j)})^\ell$. -/
theorem bandEigenvalues_pow_five_eq {dv vj : ℝ} (hdv : dv ≠ 0) (k : Fin 5) :
    bandEigenvalues dv vj k ^ 5 =
      ∑ l : Fin 5, closureCoeff dv vj l * bandEigenvalues dv vj k ^ l.val := by
  apply sub_eq_zero.mp
  rw [monomial_five_sub_closure_eq_shiftedLegendre hdv (bandEigenvalues dv vj k)]
  have harg : (bandEigenvalues dv vj k - (vj - dv / 2)) / dv =
      Quadrature.gaussLegendreUnitNodes 4 k := by
    rw [bandEigenvalues_def]
    field_simp [hdv]
    ring
  rw [harg, Quadrature.eval_shiftedLegendreReal_gaussLegendreUnitNodes 4 k, mul_zero]

/-- Vandermonde eigenvector matrix $V_{r,k} = (\lambda_k^{(j)})^r$ for
$\underline{\underline{A}}^{(j)}$. -/
noncomputable def bandEigenvectorMatrix (dv vj : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun r k : Fin 5 ↦ bandEigenvalues dv vj k ^ r.val

@[simp]
theorem bandEigenvectorMatrix_apply (dv vj : ℝ) (r k : Fin 5) :
    bandEigenvectorMatrix dv vj r k = bandEigenvalues dv vj k ^ r.val := rfl

/-- Right eigenvector matrix equation
$\underline{\underline{A}}^{(j)} V = V \, \mathrm{diag}(\lambda^{(j)})$ whenever
$\Delta v \ne 0$. -/
theorem bandFluxMatrix_mul_eigenvectorMatrix {dv vj : ℝ} (hdv : dv ≠ 0) :
    bandFluxMatrix dv vj * bandEigenvectorMatrix dv vj =
      bandEigenvectorMatrix dv vj * Matrix.diagonal (bandEigenvalues dv vj) := by
  ext r k
  rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.mul_diagonal, bandEigenvectorMatrix_apply]
  fin_cases r
  · simp [pow_succ]
  · simp [pow_succ]
  · simp [pow_succ]
  · simp [pow_succ]
  · simp only [Fin.reduceFinMk, bandFluxMatrix_apply, bandEigenvectorMatrix_apply,
      Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue, zero_ne_one, ↓reduceIte]
    have h5 := @bandEigenvalues_pow_five_eq dv vj hdv k
    rw [Fin.sum_univ_five] at h5
    simpa [Fin.val_zero, Fin.val_one, Fin.val_two, pow_succ] using h5.symm

/-- For every non-degenerate band ($\Delta v \ne 0$), the Vandermonde eigenvector matrix $V$ is
invertible over $\mathbb{R}$. -/
theorem isUnit_det_bandEigenvectorMatrix {dv vj : ℝ} (hdv : dv ≠ 0) :
    IsUnit (bandEigenvectorMatrix dv vj).det := by
  have hvan : bandEigenvectorMatrix dv vj =
      Matrix.transpose (Matrix.vandermonde (bandEigenvalues dv vj)) := by
    ext r k
    simp
  rw [hvan, Matrix.det_transpose, Matrix.det_vandermonde]
  rw [isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
  intro i _
  rw [Finset.prod_ne_zero_iff]
  intro k hk
  have hik : i ≠ k := ne_of_lt (Finset.mem_Ioi.mp hk)
  exact sub_ne_zero.mpr fun h ↦ hik (injective_bandEigenvalues hdv h.symm)

/-- **Diagonalizability of $\underline{\underline{A}}^{(j)}$ with real eigenvalues**: whenever
$\Delta v \ne 0$, the $5 \times 5$ flux Jacobian $\underline{\underline{A}}^{(j)}$ is similar
over $\mathbb{R}$ via its invertible Vandermonde matrix $V$ to the real diagonal matrix
$\mathrm{diag}(\lambda_0^{(j)}, \dots, \lambda_4^{(j)})$ of five distinct real eigenvalues. -/
theorem bandFluxMatrix_diagonalizable {dv vj : ℝ} (hdv : dv ≠ 0) :
    (bandEigenvectorMatrix dv vj)⁻¹ * bandFluxMatrix dv vj * bandEigenvectorMatrix dv vj =
      Matrix.diagonal (bandEigenvalues dv vj) := by
  have hu : IsUnit (bandEigenvectorMatrix dv vj).det := isUnit_det_bandEigenvectorMatrix hdv
  calc
    (bandEigenvectorMatrix dv vj)⁻¹ * bandFluxMatrix dv vj * bandEigenvectorMatrix dv vj
        = (bandEigenvectorMatrix dv vj)⁻¹ *
            (bandFluxMatrix dv vj * bandEigenvectorMatrix dv vj) := by
          rw [Matrix.mul_assoc]
    _ = (bandEigenvectorMatrix dv vj)⁻¹ *
          (bandEigenvectorMatrix dv vj * Matrix.diagonal (bandEigenvalues dv vj)) := by
          rw [bandFluxMatrix_mul_eigenvectorMatrix hdv]
    _ = ((bandEigenvectorMatrix dv vj)⁻¹ * bandEigenvectorMatrix dv vj) *
          Matrix.diagonal (bandEigenvalues dv vj) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.diagonal (bandEigenvalues dv vj) := by
          rw [Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]

end Papers.arxiv_2505_16243

end
