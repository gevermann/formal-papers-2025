module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Castorrini and Théophile Dolmaire,
   "Four collapsing one-dimensional particles: a dynamical system approach of the spherical
   billiard reduction", arXiv:2512.24812 (v2), https://arxiv.org/abs/2512.24812. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2512_24812.BilliardMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Order.IntermediateValue

/-!
# Windows of Stability: Trace Polynomials, Reciprocal Windows, and Chebyshev Critical Values

Lower- and upper-bound critical restitution coefficients delimiting the windows of stability of the
periodic collision patterns $(\mathfrak{ab})^n (\mathfrak{cb})^n$ for Roberto Castorrini and
Théophile Dolmaire, *Four collapsing one-dimensional particles: a dynamical system approach of the
spherical billiard reduction*, `arXiv:2512.24812v2` (under standard Lean axioms).

## Main declarations

- **Symmetric block reduction and position angle**: `neg_div_orientVec_eq_tan`,
  `collMatrixB_mul_collMatrixC_eq_conj`, `collMatrixBC_pow_mul_collMatrixBA_pow`,
  `det_revMatrixJ_mul_collMatrixBA_pow`.
- **Trace polynomials $P_n(r)$**: `collMatrixBAPoly`, `map_evalRingHom_collMatrixBAPoly`,
  `stabilityTracePoly`, `eval_stabilityTracePoly`, `stabilityTracePoly_one`,
  `stabilityTracePoly_two`, `stabilityTracePoly_three`, `natDegree_stabilityTracePoly`,
  `leadingCoeff_stabilityTracePoly`, `coeff_zero_stabilityTracePoly`.
- **Lower-bound window polynomials $Q_n(r)$**: `lowerWindowPoly`, `eval_lowerWindowPoly`,
  `pow_mul_eval_inv_lowerWindowPoly`, `natDegree_lowerWindowPoly`, `leadingCoeff_lowerWindowPoly`,
  `eval_lowerWindowPoly_one`, `eval_lowerWindowPoly_two`, `eval_lowerWindowPoly_three`,
  `eval_lowerWindowPoly_one_eq_zero_iff`, `existsUnique_firstWindowFactor_root_Ioo`,
  `firstWindowFactor_root_bounds`, `existsUnique_lowerWindowPoly_two_root_Icc`.
- **Chebyshev formula and upper-bound critical values $r_{\mathrm{crit},2}(n)$**:
  `revMatrixJ_mul_collMatrixBA_pow_one_zero_eq_zero_of_eigenvector`,
  `revMatrixJ_mul_collMatrixBA_pow_one_zero`, `upperWindowCrit`, `upperWindowCrit_two`,
  `upperWindowCrit_three`, `upperWindowCrit_pos`, `threeParticleCrit_lt_upperWindowCrit`,
  `upperWindowCrit_strictAnti`, `upperWindowCrit_le_two`, `chebyshevArg_upperWindowCrit`,
  `revMatrixJ_mul_collMatrixBA_pow_upperWindowCrit`, `tendsto_upperWindowCrit_atTop`.

## Source correspondence

- Introduction (line 222) and Section 4: position-angle tangent
  (line 778), sextic root $r \approx 0.127544$ (line 793), `\label{EQUATPolynLowerBound}`
  (`stabilityTracePoly`, `lowerWindowPoly`), eigenvector and Chebyshev entry formulas for
  $J(BA)^n$ (line 824), and `\label{EQUATCritiRestiCoeffUpperWindo}` (`upperWindowCrit`).
- Appendix B: factorizations of
  $Q_1, Q_2, Q_3$ and exact critical values for $n = 1, 2, 3$.

## Formalization Notes

None in this module.
-/

@[expose] public section

open scoped Matrix Polynomial RealInnerProductSpace

namespace Papers.arxiv_2512_24812
noncomputable section

private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i, P i :=
  fun i ↦ by fin_cases i; exacts [h0, h1, h2]
private lemma mat3_ext {R : Type*} {M N : Matrix (Fin 3) (Fin 3) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption
private lemma mul_fin3 {R : Type*} [NonUnitalNonAssocSemiring R]
    (M N : Matrix (Fin 3) (Fin 3) R) (i j : Fin 3) :
    (M * N) i j = M i 0 * N 0 j + M i 1 * N 1 j + M i 2 * N 2 j := by
  rw [Matrix.mul_apply, Fin.sum_univ_three]
private lemma trace_fin3 {R : Type*} [AddCommMonoid R] (M : Matrix (Fin 3) (Fin 3) R) :
    M.trace = M 0 0 + M 1 1 + M 2 2 := by rw [Matrix.trace, Fin.sum_univ_three]; rfl

/-! ### Position-angle tangent and $(\mathfrak{ab})^n (\mathfrak{cb})^n$ matrix reduction -/

/-- On angular initial data with $\theta \in (0, \pi / 2)$ and $\varphi \in (0, \pi)$, the ratio
$-z / x$ of `orientVec (p_0 ∧ q_0)` equals $p_{0,1} / p_{0,3} = \tan\theta$. -/
theorem neg_div_orientVec_eq_tan {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (hφ : φ ∈ Set.Ioo 0 Real.pi) :
    -(orientVec (euclidCross (initPosAngle θ) (initVelAngle θ φ))) 2 /
        (orientVec (euclidCross (initPosAngle θ) (initVelAngle θ φ))) 0 = Real.tan θ ∧
      initPosAngle θ 0 / initPosAngle θ 2 = Real.tan θ := by
  have hsinφ : 0 < Real.sin φ := Real.sin_pos_of_mem_Ioo hφ
  have hcosθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hθ.2], hθ.2⟩
  have hw := euclidCross_initPosAngle_initVelAngle θ φ
  set w := euclidCross (initPosAngle θ) (initVelAngle θ φ)
  have hw0 : w 0 < 0 := by rw [hw, vec3Mk_apply_zero]; nlinarith
  have horient : orientVec w = -w := by
    rw [orientVec_eq_ite_of_ne_zero hw0.ne, ite_eq_left_iff.mpr (fun h ↦ absurd hw0 h)]
  refine ⟨?_, by rw [initPosAngle_def, vec3Mk_apply_zero, vec3Mk_apply_two,
    Real.tan_eq_sin_div_cos]⟩
  rw [horient, hw, vec3Mk_neg, vec3Mk_apply_zero, vec3Mk_apply_two, Real.tan_eq_sin_div_cos]
  field_simp [hsinφ.ne', hcosθ.ne']

/-- Conjugating $B(r) A(r)$ by the order-reversal involution $J$ yields $B(r) C(r)$. -/
theorem collMatrixB_mul_collMatrixC_eq_conj (r : ℝ) :
    collMatrixB r * collMatrixC r = revMatrixJ * (collMatrixB r * collMatrixA r) * revMatrixJ := by
  conv_lhs => rw [← revMatrixJ_conj_collMatrixB, ← revMatrixJ_conj_collMatrixA]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc revMatrixJ revMatrixJ, revMatrixJ_mul_self, Matrix.one_mul]

/-- The full period matrix $(B C)^n (B A)^n$ of $(\mathfrak{ab})^n (\mathfrak{cb})^n$ equals the
square of the reduced matrix $J (B A)^n$. -/
theorem collMatrixBC_pow_mul_collMatrixBA_pow (r : ℝ) (n : ℕ) :
    (collMatrixB r * collMatrixC r) ^ n * (collMatrixB r * collMatrixA r) ^ n =
      (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n) ^ 2 := by
  have hpow : (collMatrixB r * collMatrixC r) ^ n =
      revMatrixJ * (collMatrixB r * collMatrixA r) ^ n * revMatrixJ := by
    induction n with
    | zero => simp [revMatrixJ_mul_self]
    | succ k ih =>
        rw [pow_succ, ih, collMatrixB_mul_collMatrixC_eq_conj, pow_succ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc revMatrixJ revMatrixJ, revMatrixJ_mul_self, Matrix.one_mul]
  rw [hpow, sq]; simp only [Matrix.mul_assoc]

/-- Determinant of the reduced matrix $J (B(r) A(r))^n$. -/
@[grind =] theorem det_revMatrixJ_mul_collMatrixBA_pow (r : ℝ) (n : ℕ) :
    (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n).det = -r ^ (2 * n) := by
  rw [Matrix.det_mul, det_revMatrixJ, Matrix.det_pow, Matrix.det_mul, det_collMatrixB,
    det_collMatrixA]; ring

/-! ### Trace polynomials $P_n(r) = \mathrm{Tr}(J(BA)^n)$ -/

/-- Polynomial lift of the two-collision matrix product $B(r) A(r)$ to `Polynomial ℝ`. -/
def collMatrixBAPoly : Matrix (Fin 3) (Fin 3) ℝ[X] :=
  let α : ℝ[X] := Polynomial.C (1 / 2) * (Polynomial.X + 1)
  Matrix.of ![![1, α, 0], ![0, -Polynomial.X, 0], ![0, α, 1]] *
    Matrix.of ![![-Polynomial.X, 0, 0], ![α, 1, 0], ![0, 0, 1]]
theorem collMatrixBAPoly_def : collMatrixBAPoly =
    let α : ℝ[X] := Polynomial.C (1 / 2) * (Polynomial.X + 1)
    Matrix.of ![![1, α, 0], ![0, -Polynomial.X, 0], ![0, α, 1]] *
      Matrix.of ![![-Polynomial.X, 0, 0], ![α, 1, 0], ![0, 0, 1]] := rfl

/-- Evaluating `collMatrixBAPoly` at $r \in \mathbb{R}$ recovers `collMatrixB r * collMatrixA r`. -/
@[grind =] theorem map_evalRingHom_collMatrixBAPoly (r : ℝ) :
    collMatrixBAPoly.map (Polynomial.evalRingHom r) = collMatrixB r * collMatrixA r := by
  rw [collMatrixBAPoly_def, Matrix.map_mul]; congr 1
  · apply mat3_ext <;> simp [collMatrixB_def, restitutionAlpha_def, mul_add, div_eq_inv_mul]
  · apply mat3_ext <;> simp [collMatrixA_def, restitutionAlpha_def, mul_add, div_eq_inv_mul]

/-- Trace polynomial $P_n(r) = \mathrm{Tr}(J (B(r) A(r))^n)$ in `Polynomial ℝ`. -/
def stabilityTracePoly (n : ℕ) : ℝ[X] := (revMatrixJ.map Polynomial.C * collMatrixBAPoly ^ n).trace
theorem stabilityTracePoly_def (n : ℕ) :
    stabilityTracePoly n = (revMatrixJ.map Polynomial.C * collMatrixBAPoly ^ n).trace := rfl
private lemma map_evalRingHom_pow (M : Matrix (Fin 3) (Fin 3) ℝ[X]) (r : ℝ) (n : ℕ) :
    (M ^ n).map (Polynomial.evalRingHom r) = (M.map (Polynomial.evalRingHom r)) ^ n := by
  induction n with
  | zero => apply mat3_ext <;> simp
  | succ k ih => rw [pow_succ, Matrix.map_mul, ih, pow_succ]

/-- Evaluating `stabilityTracePoly n` at $r$ yields $\mathrm{Tr}(J (B(r) A(r))^n)$. -/
@[simp, grind =] theorem eval_stabilityTracePoly (n : ℕ) (r : ℝ) :
    (stabilityTracePoly n).eval r = (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n).trace := by
  have hJ : (revMatrixJ.map Polynomial.C).map (Polynomial.evalRingHom r) = revMatrixJ := by
    ext i j; simp
  rw [stabilityTracePoly_def, show ((revMatrixJ.map Polynomial.C * collMatrixBAPoly ^ n).trace).eval
      r = ((revMatrixJ.map Polynomial.C * collMatrixBAPoly ^ n).map
        (Polynomial.evalRingHom r)).trace by simp [trace_fin3],
    Matrix.map_mul, hJ, map_evalRingHom_pow, map_evalRingHom_collMatrixBAPoly]

@[simp, grind =] theorem stabilityTracePoly_zero : stabilityTracePoly 0 = 1 := by
  apply Polynomial.funext; intro r
  rw [eval_stabilityTracePoly, pow_zero, Matrix.mul_one, revMatrixJ_def, trace_fin3]; simp

private lemma collMatrixBA_eq (r : ℝ) : collMatrixB r * collMatrixA r = Matrix.of
    ![![1 / 4 * r ^ 2 - 1 / 2 * r + 1 / 4, 1 / 2 * r + 1 / 2, 0],
      ![-1 / 2 * r ^ 2 - 1 / 2 * r, -r, 0],
      ![1 / 4 * r ^ 2 + 1 / 2 * r + 1 / 4, 1 / 2 * r + 1 / 2, 1]] := by
  apply mat3_ext <;> (simp only [mul_fin3, collMatrixB_def, collMatrixA_def, restitutionAlpha_def,
    Matrix.of_apply, Matrix.cons_val]; ring)

/-- Explicit closed form $P_1(r) = \frac{1}{4} r^2 - \frac{1}{2} r + \frac{1}{4}$. -/
theorem stabilityTracePoly_one : stabilityTracePoly 1 = Polynomial.C (1 / 4) * Polynomial.X ^ 2 -
    Polynomial.C (1 / 2) * Polynomial.X + Polynomial.C (1 / 4) := by
  apply Polynomial.funext; intro r; rw [eval_stabilityTracePoly, pow_one, collMatrixBA_eq]
  simp only [trace_fin3, mul_fin3, revMatrixJ_def, Matrix.of_apply, Matrix.cons_val,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Explicit closed form $P_2(r) = \frac{1}{16} r^4 - \frac{1}{2} r^3 + \frac{1}{8} r^2 +
\frac{5}{16}$. -/
theorem stabilityTracePoly_two : stabilityTracePoly 2 = Polynomial.C (1 / 16) * Polynomial.X ^ 4 -
    Polynomial.C (1 / 2) * Polynomial.X ^ 3 + Polynomial.C (1 / 8) * Polynomial.X ^ 2 +
    Polynomial.C (5 / 16) := by
  apply Polynomial.funext; intro r; rw [eval_stabilityTracePoly, sq, collMatrixBA_eq]
  simp only [trace_fin3, mul_fin3, revMatrixJ_def, Matrix.of_apply, Matrix.cons_val,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

/-- Explicit closed form $P_3(r) = \frac{1}{64} r^6 - \frac{7}{32} r^5 + \frac{35}{64} r^4 +
\frac{3}{16} r^3 + \frac{7}{64} r^2 + \frac{1}{32} r + \frac{21}{64}$. -/
theorem stabilityTracePoly_three : stabilityTracePoly 3 =
    Polynomial.C (1 / 64) * Polynomial.X ^ 6 - Polynomial.C (7 / 32) * Polynomial.X ^ 5 +
      Polynomial.C (35 / 64) * Polynomial.X ^ 4 + Polynomial.C (3 / 16) * Polynomial.X ^ 3 +
      Polynomial.C (7 / 64) * Polynomial.X ^ 2 + Polynomial.C (1 / 32) * Polynomial.X +
      Polynomial.C (21 / 64) := by
  apply Polynomial.funext; intro r
  rw [eval_stabilityTracePoly, pow_succ (collMatrixB r * collMatrixA r) 2,
    sq (collMatrixB r * collMatrixA r), collMatrixBA_eq]
  simp only [trace_fin3, mul_fin3, revMatrixJ_def, Matrix.of_apply, Matrix.cons_val,
    Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X]; ring

private lemma coeff_mul_add_of_natDegree_le {p q : ℝ[X]} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne; rw [Finset.mem_antidiagonal] at hx
    rcases lt_trichotomy x.1 a with hlt | heq | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq (by omega)), mul_zero]
    · exact absurd (Prod.ext heq (by omega)) hne
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp hgt), zero_mul]
  · intro hab; exact absurd (Finset.mem_antidiagonal.mpr (rfl : a + b = a + b)) hab
private lemma eval_collMatrixBAPoly (r : ℝ) (i j : Fin 3) :
    (collMatrixBAPoly i j).eval r = (collMatrixB r * collMatrixA r) i j := by
  simpa using congrArg (fun M ↦ M i j) (map_evalRingHom_collMatrixBAPoly r)
private lemma entry_quad (i j : Fin 3) {a b c : ℝ}
    (h : ∀ r, (collMatrixB r * collMatrixA r) i j = a * r ^ 2 + b * r + c) :
    (collMatrixBAPoly i j).natDegree ≤ 2 ∧ (collMatrixBAPoly i j).coeff 2 = a := by
  have hp : collMatrixBAPoly i j =
      Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c :=
    Polynomial.funext fun r ↦ by simp [eval_collMatrixBAPoly, h r]
  have h1 : (Polynomial.C b * Polynomial.X).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le b 1
  rw [hp]; refine ⟨le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ (by simp)),
    by simp [Polynomial.coeff_X_pow]⟩
  exact le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (Polynomial.natDegree_C_mul_X_pow_le a 2) (by omega))
private lemma entry_lin (i j : Fin 3) {a b : ℝ}
    (h : ∀ r, (collMatrixB r * collMatrixA r) i j = a * r + b) :
    (collMatrixBAPoly i j).natDegree ≤ 1 := by
  have hp : collMatrixBAPoly i j = Polynomial.C a * Polynomial.X + Polynomial.C b :=
    Polynomial.funext fun r ↦ by simp [eval_collMatrixBAPoly, h r]
  have h1 : (Polynomial.C a * Polynomial.X).natDegree ≤ 1 := by
    simpa only [pow_one] using Polynomial.natDegree_C_mul_X_pow_le a 1
  rw [hp]; exact le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 (by simp))
private lemma natDegree_add3_le {p q s : ℝ[X]} {n : ℕ}
    (hp : p.natDegree ≤ n) (hq : q.natDegree ≤ n) (hs : s.natDegree ≤ n) :
    (p + q + s).natDegree ≤ n :=
  le_trans (Polynomial.natDegree_add_le _ _)
    (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le hp hq)) hs)
private lemma collMatrixBAPoly_deg_bounds :
    (collMatrixBAPoly 0 0).natDegree ≤ 2 ∧ (collMatrixBAPoly 0 0).coeff 2 = 1 / 4 ∧
    (collMatrixBAPoly 0 1).natDegree ≤ 1 ∧ collMatrixBAPoly 0 2 = 0 ∧
    (collMatrixBAPoly 1 0).natDegree ≤ 2 ∧ (collMatrixBAPoly 1 1).natDegree ≤ 1 ∧
    collMatrixBAPoly 1 2 = 0 ∧ (collMatrixBAPoly 2 0).natDegree ≤ 2 ∧
    (collMatrixBAPoly 2 0).coeff 2 = 1 / 4 ∧ (collMatrixBAPoly 2 1).natDegree ≤ 1 ∧
    collMatrixBAPoly 2 2 = 1 := by
  have q00 := entry_quad 0 0 (a := 1 / 4) (b := -1 / 2) (c := 1 / 4) fun r ↦ by
    rw [collMatrixBA_eq]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
  have q10 := entry_quad 1 0 (a := -1 / 2) (b := -1 / 2) (c := 0) fun r ↦ by
    rw [collMatrixBA_eq]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
  have q20 := entry_quad 2 0 (a := 1 / 4) (b := 1 / 2) (c := 1 / 4) fun r ↦ by
    rw [collMatrixBA_eq]; simp only [Matrix.of_apply, Matrix.cons_val]
  have l01 := entry_lin 0 1 (a := 1 / 2) (b := 1 / 2) fun r ↦ by
    rw [collMatrixBA_eq]; simp only [Matrix.of_apply, Matrix.cons_val]
  have l11 := entry_lin 1 1 (a := -1) (b := 0) fun r ↦ by
    rw [collMatrixBA_eq]; simp only [Matrix.of_apply, Matrix.cons_val]; ring
  have l21 := entry_lin 2 1 (a := 1 / 2) (b := 1 / 2) fun r ↦ by
    rw [collMatrixBA_eq]; simp only [Matrix.of_apply, Matrix.cons_val]
  exact ⟨q00.1, q00.2, l01, Polynomial.funext fun r ↦ by simp [eval_collMatrixBAPoly,
      collMatrixBA_eq], q10.1, l11, Polynomial.funext fun r ↦ by simp [eval_collMatrixBAPoly,
      collMatrixBA_eq], q20.1, q20.2, l21, Polynomial.funext fun r ↦ by
      simp [eval_collMatrixBAPoly, collMatrixBA_eq]⟩

private lemma collMatrixBAPoly_pow_structure {n : ℕ} (hn : 1 ≤ n) :
    (∀ i : Fin 3, ((collMatrixBAPoly ^ n) i 0).natDegree ≤ 2 * n) ∧
    (∀ i : Fin 3, ((collMatrixBAPoly ^ n) i 1).natDegree ≤ 2 * n - 1) ∧
    (collMatrixBAPoly ^ n) 0 2 = 0 ∧ (collMatrixBAPoly ^ n) 1 2 = 0 ∧
    (collMatrixBAPoly ^ n) 2 2 = 1 ∧
    ((collMatrixBAPoly ^ n) 2 0).coeff (2 * n) = (1 / 4 : ℝ) ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  rcases collMatrixBAPoly_deg_bounds with ⟨d00, c00, d01, e02, d10, d11, e12, d20, c20, d21, e22⟩
  induction m with
  | zero =>
      simp only [zero_add, pow_one, Nat.mul_one]
      exact ⟨forall_fin3 d00 d10 d20, forall_fin3 d01 d11 d21, e02, e12, e22, by simpa using c20⟩
  | succ k ih =>
      rcases ih with ⟨ih0, ih1, ih02, ih12, ih22, ihc⟩
      have hd2 : ∀ i : Fin 3, ((collMatrixBAPoly ^ (k + 1)) i 2).natDegree = 0 :=
        forall_fin3 (by simp [ih02]) (by simp [ih12]) (by simp [ih22])
      have hmul (i j : Fin 3) : (collMatrixBAPoly ^ (k + 2)) i j =
          (collMatrixBAPoly ^ (k + 1)) i 0 * collMatrixBAPoly 0 j +
          (collMatrixBAPoly ^ (k + 1)) i 1 * collMatrixBAPoly 1 j +
          (collMatrixBAPoly ^ (k + 1)) i 2 * collMatrixBAPoly 2 j := by rw [pow_succ, mul_fin3]
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, by rw [hmul 0 2, e02, e12, e22, ih02]; simp,
        by rw [hmul 1 2, e02, e12, e22, ih12]; simp,
        by rw [hmul 2 2, e02, e12, e22, ih22]; simp, ?_⟩
      · rw [hmul i 0]; exact natDegree_add3_le
          (le_trans Polynomial.natDegree_mul_le (by have := ih0 i; omega))
          (le_trans Polynomial.natDegree_mul_le (by have := ih1 i; omega))
          (le_trans Polynomial.natDegree_mul_le (by have := hd2 i; omega))
      · rw [hmul i 1]; exact natDegree_add3_le
          (le_trans Polynomial.natDegree_mul_le (by have := ih0 i; omega))
          (le_trans Polynomial.natDegree_mul_le (by have := ih1 i; omega))
          (le_trans Polynomial.natDegree_mul_le (by have := hd2 i; omega))
      · rw [hmul 2 0, ih22, one_mul, Polynomial.coeff_add, Polynomial.coeff_add]
        have hdeg2 : ((collMatrixBAPoly ^ (k + 1)) 2 1 * collMatrixBAPoly 1 0).natDegree <
            2 * (k + 2) := by
          have := le_trans Polynomial.natDegree_mul_le (add_le_add (ih1 2) d10); omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg2,
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : (collMatrixBAPoly 2 0).natDegree <
            2 * (k + 2)), add_zero, add_zero, show 2 * (k + 2) = 2 * (k + 1) + 2 by ring,
          coeff_mul_add_of_natDegree_le (ih0 2) d00, ihc, c00]; ring
private lemma stabilityTracePoly_eq_entries {n : ℕ} (hn : 1 ≤ n) :
    stabilityTracePoly n = (collMatrixBAPoly ^ n) 2 0 + (collMatrixBAPoly ^ n) 1 1 := by
  rcases collMatrixBAPoly_pow_structure hn with ⟨_, _, h02, _, _, _⟩
  rw [stabilityTracePoly_def, trace_fin3, mul_fin3, mul_fin3, mul_fin3, revMatrixJ_def]; simp [h02]

/-- Degree upper bound $\deg P_n \leq 2 n$ for all $n \in \mathbb{N}$. -/
theorem natDegree_stabilityTracePoly_le (n : ℕ) :
    (stabilityTracePoly n).natDegree ≤ 2 * n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [stabilityTracePoly_zero]
  · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
    rcases collMatrixBAPoly_pow_structure hn with ⟨h0, h1, _, _, _, _⟩
    rw [stabilityTracePoly_eq_entries hn]
    exact le_trans (Polynomial.natDegree_add_le _ _) (max_le (h0 2) (by have := h1 1; omega))

private lemma coeff_top_stabilityTracePoly {n : ℕ} (hn : 1 ≤ n) :
    (stabilityTracePoly n).coeff (2 * n) = (1 / 4 : ℝ) ^ n := by
  rcases collMatrixBAPoly_pow_structure hn with ⟨_, h1, _, _, _, hc⟩
  rw [stabilityTracePoly_eq_entries hn, Polynomial.coeff_add, hc,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by have := h1 1; omega), add_zero]

/-- For every $n \geq 1$, the trace polynomial $P_n(r) = \mathrm{Tr}(J(BA)^n)$ has degree $2n$. -/
theorem natDegree_stabilityTracePoly {n : ℕ} (hn : 1 ≤ n) :
    (stabilityTracePoly n).natDegree = 2 * n := by
  refine le_antisymm (natDegree_stabilityTracePoly_le n) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_top_stabilityTracePoly hn]; positivity

/-- Leading coefficient $(1 / 4)^n$ of the trace polynomial $P_n(r)$ for $n \geq 1$. -/
theorem leadingCoeff_stabilityTracePoly {n : ℕ} (hn : 1 ≤ n) :
    (stabilityTracePoly n).leadingCoeff = (1 / 4 : ℝ) ^ n := by
  rw [Polynomial.leadingCoeff, natDegree_stabilityTracePoly hn, coeff_top_stabilityTracePoly hn]

/-- Constant term $P_n(0) = \frac{4^n - 1}{3 \cdot 4^n}$ of the trace polynomial $P_n(r)$ for
$n \geq 1$. -/
theorem coeff_zero_stabilityTracePoly {n : ℕ} (hn : 1 ≤ n) :
    (stabilityTracePoly n).coeff 0 = (4 ^ n - 1) / (3 * 4 ^ n) := by
  rw [Polynomial.coeff_zero_eq_eval_zero, eval_stabilityTracePoly]
  have hK : collMatrixB 0 * collMatrixA 0 =
      Matrix.of ![![1 / 4, 1 / 2, 0], ![0, 0, 0], ![1 / 4, 1 / 2, 1]] := by
    rw [collMatrixBA_eq]; apply mat3_ext <;> norm_num
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  have hpow : ∀ k : ℕ, (collMatrixB 0 * collMatrixA 0) ^ (k + 1) = Matrix.of
      ![![(1 / 4 : ℝ) ^ (k + 1), 2 * (1 / 4 : ℝ) ^ (k + 1), 0], ![0, 0, 0],
        ![1 / 3 - 1 / 3 * (1 / 4 : ℝ) ^ (k + 1), 2 / 3 - 2 / 3 * (1 / 4 : ℝ) ^ (k + 1), 1]] := by
    intro k; induction k with
    | zero => rw [pow_one, hK]; apply mat3_ext <;> norm_num
    | succ k ih =>
        rw [pow_succ, ih, hK]; apply mat3_ext <;>
          (simp only [mul_fin3, Matrix.of_apply, Matrix.cons_val]; ring)
  rw [hpow m, revMatrixJ_def, trace_fin3]
  simp only [mul_fin3, Matrix.of_apply, Matrix.cons_val, one_div_pow]; field_simp; ring

/-! ### Lower-bound stability window polynomials $Q_n(r) = r^{2n} P_n(r) P_n(1/r) - r^{2n}$ -/

/-- Lower-bound stability window polynomial
$Q_n(r) = r^{2n} P_n(r) P_n(1/r) - r^{2n}$ in `Polynomial ℝ`. -/
def lowerWindowPoly (n : ℕ) : ℝ[X] :=
  stabilityTracePoly n * (stabilityTracePoly n).reflect (2 * n) - Polynomial.X ^ (2 * n)
theorem lowerWindowPoly_def (n : ℕ) : lowerWindowPoly n =
    stabilityTracePoly n * (stabilityTracePoly n).reflect (2 * n) - Polynomial.X ^ (2 * n) := rfl

private lemma eval_reflect_eq_pow_mul_eval_inv {p : ℝ[X]} {N : ℕ} (hp : p.natDegree ≤ N)
    {r : ℝ} (hr : r ≠ 0) : (p.reflect N).eval r = r ^ N * p.eval r⁻¹ := by
  let _ : Invertible r⁻¹ := invertibleOfNonzero (inv_ne_zero hr)
  have hinv : (⅟r⁻¹ : ℝ) = r := invOf_eq_right_inv (inv_mul_cancel₀ hr)
  have key := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℝ) r⁻¹ N p hp
  rw [hinv, Polynomial.eval₂_id, Polynomial.eval₂_id] at key
  have hpow : (r⁻¹) ^ N * r ^ N = 1 := by rw [← mul_pow, inv_mul_cancel₀ hr, one_pow]
  rw [← mul_one ((p.reflect N).eval r), ← hpow, ← mul_assoc, key, mul_comm]

/-- For every $n \in \mathbb{N}$ and $r \neq 0$, evaluating `lowerWindowPoly n` reproduces
$r^{2n} P_n(r) P_n(1/r) - r^{2n}$. -/
theorem eval_lowerWindowPoly (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (lowerWindowPoly n).eval r =
      r ^ (2 * n) * (stabilityTracePoly n).eval r * (stabilityTracePoly n).eval r⁻¹ -
        r ^ (2 * n) := by
  rw [lowerWindowPoly_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, eval_reflect_eq_pow_mul_eval_inv (natDegree_stabilityTracePoly_le n) hr]
  ring

/-- Reciprocal symmetry $r^{4n} Q_n(1/r) = Q_n(r)$ of `lowerWindowPoly n` for $r \neq 0$. -/
theorem pow_mul_eval_inv_lowerWindowPoly (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    r ^ (4 * n) * (lowerWindowPoly n).eval r⁻¹ = (lowerWindowPoly n).eval r := by
  rw [eval_lowerWindowPoly n (inv_ne_zero hr), eval_lowerWindowPoly n hr, inv_inv]
  have hpow : r ^ (4 * n) * (r⁻¹) ^ (2 * n) = r ^ (2 * n) := by
    rw [show 4 * n = 2 * n + 2 * n by ring, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hr,
      one_pow, mul_one]
  linear_combination ((stabilityTracePoly n).eval r⁻¹ * (stabilityTracePoly n).eval r - 1) * hpow

private lemma natDegree_lowerWindowPoly_le (n : ℕ) :
    (lowerWindowPoly n).natDegree ≤ 4 * n := by
  have hp := natDegree_stabilityTracePoly_le n
  have hrefl : ((stabilityTracePoly n).reflect (2 * n)).natDegree ≤ 2 * n :=
    le_trans Polynomial.natDegree_reflect_le (max_le le_rfl hp)
  have hmul : (stabilityTracePoly n * (stabilityTracePoly n).reflect (2 * n)).natDegree ≤ 4 * n :=
    le_trans Polynomial.natDegree_mul_le (by omega)
  rw [lowerWindowPoly_def]; exact le_trans (Polynomial.natDegree_sub_le _ _)
    (max_le hmul (by rw [Polynomial.natDegree_X_pow]; omega))
private lemma coeff_top_lowerWindowPoly {n : ℕ} (hn : 1 ≤ n) :
    (lowerWindowPoly n).coeff (4 * n) = (4 ^ n - 1) / (3 * 16 ^ n) := by
  have hp := natDegree_stabilityTracePoly_le n
  have hrefl : ((stabilityTracePoly n).reflect (2 * n)).natDegree ≤ 2 * n :=
    le_trans Polynomial.natDegree_reflect_le (max_le le_rfl hp)
  rw [lowerWindowPoly_def, Polynomial.coeff_sub,
    Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [Polynomial.natDegree_X_pow]; omega :
      ((Polynomial.X : ℝ[X]) ^ (2 * n)).natDegree < 4 * n),
    sub_zero, show 4 * n = 2 * n + 2 * n by ring,
    coeff_mul_add_of_natDegree_le hp hrefl, coeff_top_stabilityTracePoly hn,
    Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self,
    coeff_zero_stabilityTracePoly hn, one_div_pow,
    show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]; field_simp

/-- For every $n \geq 1$, the lower-bound window polynomial $Q_n(r)$ has degree $4n$. -/
theorem natDegree_lowerWindowPoly {n : ℕ} (hn : 1 ≤ n) :
    (lowerWindowPoly n).natDegree = 4 * n := by
  refine le_antisymm (natDegree_lowerWindowPoly_le n) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_top_lowerWindowPoly hn]
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ n := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hn
  exact div_ne_zero (by linarith) (by positivity)

/-- Leading coefficient $\frac{4^n - 1}{3 \cdot 16^n}$ of `lowerWindowPoly n` for $n \geq 1$. -/
theorem leadingCoeff_lowerWindowPoly {n : ℕ} (hn : 1 ≤ n) :
    (lowerWindowPoly n).leadingCoeff = (4 ^ n - 1) / (3 * 16 ^ n) := by
  rw [Polynomial.leadingCoeff, natDegree_lowerWindowPoly hn, coeff_top_lowerWindowPoly hn]

private lemma eval_zero_lowerWindowPoly {n : ℕ} (hn : 1 ≤ n) :
    (lowerWindowPoly n).eval 0 = (4 ^ n - 1) / (3 * 16 ^ n) := by
  rw [lowerWindowPoly_def, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, zero_pow (by omega), sub_zero, ← Polynomial.coeff_zero_eq_eval_zero,
    ← Polynomial.coeff_zero_eq_eval_zero, coeff_zero_stabilityTracePoly hn,
    Polynomial.coeff_reflect, Polynomial.revAt_zero, coeff_top_stabilityTracePoly hn, one_div_pow,
    show (16 : ℝ) ^ n = 4 ^ n * 4 ^ n by rw [← mul_pow]; norm_num]; field_simp

/-- Explicit factorization $Q_1(r) = \frac{1}{16} (r + 1)^2 (r^2 - 6 r + 1)$. -/
theorem eval_lowerWindowPoly_one (r : ℝ) :
    (lowerWindowPoly 1).eval r = 1 / 16 * (r + 1) ^ 2 * (r ^ 2 - 6 * r + 1) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [eval_zero_lowerWindowPoly le_rfl]; norm_num
  · rw [eval_lowerWindowPoly 1 hr, stabilityTracePoly_one]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; field_simp [hr]; ring

/-- Explicit factorization
$Q_2(r) = \frac{1}{256} (r + 1)^2 (5 r^6 - 50 r^5 + 107 r^4 - 188 r^3 + 107 r^2 - 50 r + 5)$. -/
theorem eval_lowerWindowPoly_two (r : ℝ) :
    (lowerWindowPoly 2).eval r = 1 / 256 * (r + 1) ^ 2 *
      (5 * r ^ 6 - 50 * r ^ 5 + 107 * r ^ 4 - 188 * r ^ 3 + 107 * r ^ 2 - 50 * r + 5) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [eval_zero_lowerWindowPoly (by omega)]; norm_num
  · rw [eval_lowerWindowPoly 2 hr, stabilityTracePoly_two]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; field_simp [hr]; ring

/-- Explicit factorization $Q_3(r) = \frac{1}{4096} (r^2 - 1)^2 (21 r^8 - 292 r^7 + 756 r^6 -
348 r^5 + 1774 r^4 - 348 r^3 + 756 r^2 - 292 r + 21)$. -/
theorem eval_lowerWindowPoly_three (r : ℝ) :
    (lowerWindowPoly 3).eval r = 1 / 4096 * (r ^ 2 - 1) ^ 2 *
      (21 * r ^ 8 - 292 * r ^ 7 + 756 * r ^ 6 - 348 * r ^ 5 + 1774 * r ^ 4 -
        348 * r ^ 3 + 756 * r ^ 2 - 292 * r + 21) := by
  rcases eq_or_ne r 0 with rfl | hr
  · rw [eval_zero_lowerWindowPoly (by omega)]; norm_num
  · rw [eval_lowerWindowPoly 3 hr, stabilityTracePoly_three]
    simp only [Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]; field_simp [hr]; ring

/-- The unique root of $Q_1(r)$ in $[0, 1]$ is $3 - 2\sqrt{2}$. -/
theorem eval_lowerWindowPoly_one_eq_zero_iff {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    (lowerWindowPoly 1).eval r = 0 ↔ r = 3 - 2 * Real.sqrt 2 := by
  rw [eval_lowerWindowPoly_one]
  have hpos : 0 < 1 / 16 * (r + 1) ^ 2 := mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hr.1]))
  have hfac : r ^ 2 - 6 * r + 1 = (r - (3 - 2 * Real.sqrt 2)) * (r - (3 + 2 * Real.sqrt 2)) := by
    linear_combination 4 * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hlt : r - (3 + 2 * Real.sqrt 2) < 0 := by nlinarith [hr.2, Real.sqrt_nonneg 2]
  rw [mul_eq_zero, or_iff_right hpos.ne', hfac, mul_eq_zero]; simp [hlt.ne, sub_eq_zero]

private def sexticFactor (r : ℝ) : ℝ :=
  5 * r ^ 6 - 50 * r ^ 5 + 107 * r ^ 4 - 188 * r ^ 3 + 107 * r ^ 2 - 50 * r + 5
private lemma sexticFactor_eq_cubic {r : ℝ} (hr : r ≠ 0) :
    sexticFactor r = r ^ 3 * (5 * (r + r⁻¹) ^ 3 - 50 * (r + r⁻¹) ^ 2 + 92 * (r + r⁻¹) - 88) := by
  dsimp only [sexticFactor]; field_simp [hr]; ring
private lemma reciprocalCubic_unique {s₁ s₂ : ℝ} (hs₁ : 2 ≤ s₁) (hs₂ : 2 ≤ s₂)
    (h1 : 5 * s₁ ^ 3 - 50 * s₁ ^ 2 + 92 * s₁ - 88 = 0)
    (h2 : 5 * s₂ ^ 3 - 50 * s₂ ^ 2 + 92 * s₂ - 88 = 0) : s₁ = s₂ := by
  have h6 (s : ℝ) (hs : 2 ≤ s) (h0 : 5 * s ^ 3 - 50 * s ^ 2 + 92 * s - 88 = 0) : 6 < s := by
    by_contra hle; push Not at hle
    nlinarith [sq_nonneg (s - 2), show 5 * s ^ 3 - 50 * s ^ 2 + 92 * s - 88 =
      -5 * (6 - s) * (s - 2) ^ 2 + 48 * (6 - s) - 256 by ring]
  have hdiff : (s₁ - s₂) * (5 * ((s₁ - 6) ^ 2 + (s₁ - 6) * (s₂ - 6) + (s₂ - 6) ^ 2) +
      40 * ((s₁ - 6) + (s₂ - 6)) + 32) = 0 := by linear_combination h1 - h2
  refine sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right fun hp ↦ ?_)
  nlinarith [sq_nonneg (s₁ - 6), sq_nonneg (s₂ - 6),
    mul_pos (sub_pos.mpr (h6 s₁ hs₁ h1)) (sub_pos.mpr (h6 s₂ hs₂ h2))]
private lemma exists_sexticFactor_root_narrow :
    ∃ r ∈ Set.Ioo (127544 / 1000000 : ℝ) (127545 / 1000000), sexticFactor r = 0 := by
  have hfa : 0 < sexticFactor (127544 / 1000000) := by norm_num [sexticFactor]
  have hfb : sexticFactor (127545 / 1000000) < 0 := by norm_num [sexticFactor]
  have hf_cont : Continuous sexticFactor := by unfold sexticFactor; fun_prop
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc' (by norm_num) hf_cont.continuousOn ⟨hfb.le, hfa.le⟩
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (fun h ↦ by rw [← h] at hfr; linarith),
    lt_of_le_of_ne hr.2 (fun h ↦ by rw [h] at hfr; linarith)⟩, hfr⟩
private lemma sexticFactor_unique_Icc {r₁ r₂ : ℝ} (hr₁ : r₁ ∈ Set.Icc 0 1) (hr₂ : r₂ ∈ Set.Icc 0 1)
    (h1 : sexticFactor r₁ = 0) (h2 : sexticFactor r₂ = 0) : r₁ = r₂ := by
  have ho (r : ℝ) (hr : r ∈ Set.Icc 0 1) (h0 : sexticFactor r = 0) : r ∈ Set.Ioo 0 1 :=
    ⟨lt_of_le_of_ne hr.1 (fun h ↦ by rw [← h] at h0; norm_num [sexticFactor] at h0),
      lt_of_le_of_ne hr.2 (fun h ↦ by rw [h] at h0; norm_num [sexticFactor] at h0)⟩
  have ho₁ := ho r₁ hr₁ h1; have ho₂ := ho r₂ hr₂ h2
  rw [sexticFactor_eq_cubic ho₁.1.ne', mul_eq_zero, or_iff_right (pow_ne_zero 3 ho₁.1.ne')] at h1
  rw [sexticFactor_eq_cubic ho₂.1.ne', mul_eq_zero, or_iff_right (pow_ne_zero 3 ho₂.1.ne')] at h2
  have hsge (r : ℝ) (hr : 0 < r) : 2 ≤ r + r⁻¹ := le_of_mul_le_mul_right
    (by rw [add_mul, inv_mul_cancel₀ hr.ne']; nlinarith [sq_nonneg (r - 1)]) hr
  have hs_eq := reciprocalCubic_unique (hsge r₁ ho₁.1) (hsge r₂ ho₂.1) h1 h2
  have hclear : (r₁ + r₁⁻¹ - (r₂ + r₂⁻¹)) * (r₁ * r₂) = (r₁ - r₂) * (r₁ * r₂ - 1) := by
    field_simp [ho₁.1.ne', ho₂.1.ne']; ring
  rw [sub_eq_zero.mpr hs_eq, zero_mul] at hclear
  exact sub_eq_zero.mp ((mul_eq_zero.mp hclear.symm).resolve_right
    (by nlinarith [ho₁.1, ho₁.2, ho₂.1, ho₂.2] : r₁ * r₂ - 1 < 0).ne)

/-- Existence and uniqueness of the root in $(0, 1)$ of the irreducible sextic factor
$5 r^6 - 50 r^5 + 107 r^4 - 188 r^3 + 107 r^2 - 50 r + 5$ delimiting the lower edge of the first
stability window $(\mathfrak{ab})^2 (\mathfrak{cb})^2$. -/
theorem existsUnique_firstWindowFactor_root_Ioo :
    ∃! r : ℝ, r ∈ Set.Ioo 0 1 ∧
      5 * r ^ 6 - 50 * r ^ 5 + 107 * r ^ 4 - 188 * r ^ 3 + 107 * r ^ 2 - 50 * r + 5 = 0 := by
  obtain ⟨r₀, hr₀, hf₀⟩ := exists_sexticFactor_root_narrow
  refine ⟨r₀, ⟨⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩, hf₀⟩, fun r ⟨hr, hfr⟩ ↦ ?_⟩
  exact sexticFactor_unique_Icc ⟨hr.1.le, hr.2.le⟩ ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
    hfr hf₀

/-- Sharp enclosure of the unique root in $[0, 1]$ of the first-window sextic inside
$(0.127544, 0.127545)$ and strictly between $7 - 4\sqrt{3}$ and $3 - 2\sqrt{2}$. -/
theorem firstWindowFactor_root_bounds {r : ℝ} (hr : r ∈ Set.Icc 0 1)
    (hroot : 5 * r ^ 6 - 50 * r ^ 5 + 107 * r ^ 4 - 188 * r ^ 3 + 107 * r ^ 2 - 50 * r + 5 = 0) :
    r ∈ Set.Ioo (127544 / 1000000) (127545 / 1000000) ∧
      7 - 4 * Real.sqrt 3 < r ∧ r < 3 - 2 * Real.sqrt 2 := by
  obtain ⟨r₀, hr₀, hf₀⟩ := exists_sexticFactor_root_narrow
  have heq := sexticFactor_unique_Icc hr ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩ hroot hf₀
  subst heq; refine ⟨hr₀, ?_, ?_⟩
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), hr₀.1, Real.sqrt_nonneg 3,
      sq_nonneg (4 * Real.sqrt 3 - 6872456 / 1000000)]
  · nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hr₀.2, Real.sqrt_nonneg 2,
      sq_nonneg (2872455 / 1000000 - 2 * Real.sqrt 2)]

/-- Existence and uniqueness of the root of $Q_2(r)$ in $[0, 1]$. -/
theorem existsUnique_lowerWindowPoly_two_root_Icc :
    ∃! r : ℝ, r ∈ Set.Icc 0 1 ∧ (lowerWindowPoly 2).eval r = 0 := by
  have hiff (r : ℝ) (hr : r ∈ Set.Icc 0 1) : (lowerWindowPoly 2).eval r = 0 ↔ sexticFactor r = 0 :=
    by rw [eval_lowerWindowPoly_two, mul_eq_zero,
      or_iff_right (mul_pos (by norm_num) (sq_pos_of_pos (by linarith [hr.1]))).ne']; rfl
  obtain ⟨r₀, hr₀, hf₀⟩ := exists_sexticFactor_root_narrow
  have hr₀Icc : r₀ ∈ Set.Icc 0 1 := ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  exact ⟨r₀, ⟨hr₀Icc, (hiff r₀ hr₀Icc).mpr hf₀⟩,
    fun r ⟨hr, hqr⟩ ↦ sexticFactor_unique_Icc hr hr₀Icc ((hiff r hr).mp hqr) hf₀⟩

/-! ### Chebyshev polynomial formula and upper-bound critical values $r_{\mathrm{crit},2}(n)$ -/

private lemma collMatrixBA_pow_col_two (r : ℝ) (n : ℕ) :
    ((collMatrixB r * collMatrixA r) ^ n) 1 2 = 0 ∧
      ((collMatrixB r * collMatrixA r) ^ n) 2 2 = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [show (1 : Fin 3) ≠ 2 by decide]
  · rcases collMatrixBAPoly_pow_structure (Nat.one_le_iff_ne_zero.mpr hn) with ⟨_, _, _, h1, h2, _⟩
    rw [← map_evalRingHom_collMatrixBAPoly, ← map_evalRingHom_pow]; simp [h1, h2]

/-- If a nonzero eigenvector $v \in \mathbb{R}^3$ of $J (B(r) A(r))^n$ satisfies $v_1 = 0$, then the
$(2, 1)$ entry (0-indexed `(1, 0)`) of $J (B(r) A(r))^n$ vanishes. -/
theorem revMatrixJ_mul_collMatrixBA_pow_one_zero_eq_zero_of_eigenvector
    {r μ : ℝ} {n : ℕ} {v : Fin 3 → ℝ} (hv : v ≠ 0)
    (heig : (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n) *ᵥ v = μ • v) (hv1 : v 1 = 0) :
    (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n) 1 0 = 0 := by
  rcases collMatrixBA_pow_col_two r n with ⟨hc1, hc2⟩
  set M := revMatrixJ * (collMatrixB r * collMatrixA r) ^ n
  have hM02 : M 0 2 = 1 := by dsimp only [M]; rw [mul_fin3, revMatrixJ_def]; simp [hc2]
  have hM12 : M 1 2 = 0 := by dsimp only [M]; rw [mul_fin3, revMatrixJ_def]; simp [hc1]
  have h0 := congrFun heig 0; have h1 := congrFun heig 1
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.smul_apply, smul_eq_mul, hv1, hM02,
    hM12] at h0 h1
  have hv0 : v 0 ≠ 0 := fun hv0 ↦ hv <| funext <|
    forall_fin3 (P := fun i ↦ v i = 0) hv0 hv1 (by rw [hv0] at h0; linarith)
  exact (mul_eq_zero.mp (by linarith : M 1 0 * v 0 = 0)).resolve_right hv0

private lemma chebyshev_U_two_step (k : ℤ) : Polynomial.Chebyshev.U ℝ (k + 3) =
    (4 * Polynomial.X ^ 2 - 2) * Polynomial.Chebyshev.U ℝ (k + 1) -
      Polynomial.Chebyshev.U ℝ (k - 1) := by
  have h1 := Polynomial.Chebyshev.U_add_two ℝ (k + 1)
  rw [show k + 1 + 2 = k + 3 by ring, show k + 1 + 1 = k + 2 by ring] at h1
  linear_combination h1 + 2 * (Polynomial.X : ℝ[X]) * Polynomial.Chebyshev.U_add_two ℝ k +
    Polynomial.Chebyshev.U_add_one ℝ k
private lemma collMatrixBA_row_one_recurrence (r : ℝ) (n : ℕ) :
    ((collMatrixB r * collMatrixA r) ^ (n + 2)) 1 0 =
      (restitutionAlpha r ^ 2 - 2 * r) * ((collMatrixB r * collMatrixA r) ^ (n + 1)) 1 0 -
        r ^ 2 * ((collMatrixB r * collMatrixA r) ^ n) 1 0 := by
  set K := collMatrixB r * collMatrixA r
  have hK2 (j : Fin 3) : (K ^ 2) 1 j =
      (restitutionAlpha r ^ 2 - 2 * r) * K 1 j - r ^ 2 * (1 : Matrix (Fin 3) (Fin 3) ℝ) 1 j := by
    revert j; refine forall_fin3 ?_ ?_ ?_
    · rw [sq]; simp only [K, collMatrixBA_eq, restitutionAlpha_def, mul_fin3, Matrix.of_apply,
        Matrix.cons_val, Matrix.one_apply, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]; ring
    · rw [sq]; simp only [K, collMatrixBA_eq, restitutionAlpha_def, mul_fin3, Matrix.of_apply,
        Matrix.cons_val, Matrix.one_apply, ↓reduceIte]; ring
    · rw [sq]; simp only [K, collMatrixBA_eq, restitutionAlpha_def, mul_fin3, Matrix.of_apply,
        Matrix.cons_val, Matrix.one_apply, show (1 : Fin 3) ≠ 2 by decide, ↓reduceIte]; ring
  have h1 : (K ^ (n + 2)) 1 0 = (K ^ 2 * K ^ n) 1 0 := by rw [show n + 2 = 2 + n by ring, pow_add]
  have h2 : (K ^ (n + 1)) 1 0 = (K * K ^ n) 1 0 := by
    rw [show n + 1 = 1 + n by ring, pow_add, pow_one]
  have h3 : (K ^ n) 1 0 = ((1 : Matrix (Fin 3) (Fin 3) ℝ) * K ^ n) 1 0 := by rw [Matrix.one_mul]
  rw [h1, h2, h3, mul_fin3, mul_fin3, mul_fin3, hK2 0, hK2 1, hK2 2]; ring

/-- Chebyshev formula $(J (B(r) A(r))^n)_{1,0} = r^n \sqrt{r}\, U_{2n - 1}(-(1 + r) / (4\sqrt{r}))$
for $r > 0$ and $n \in \mathbb{N}$. -/
theorem revMatrixJ_mul_collMatrixBA_pow_one_zero {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n) 1 0 = r ^ n * Real.sqrt r *
      (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) - 1)).eval (-(1 + r) / (4 * Real.sqrt r)) := by
  rw [show (revMatrixJ * (collMatrixB r * collMatrixA r) ^ n) 1 0 =
    ((collMatrixB r * collMatrixA r) ^ n) 1 0 by rw [mul_fin3, revMatrixJ_def]; simp]
  have hsr : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr
  set x := -(1 + r) / (4 * Real.sqrt r)
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
      rw [pow_one, collMatrixBA_eq]
      simp only [Matrix.of_apply, Matrix.cons_val, Nat.cast_one, show (2 * (1 : ℤ) - 1) = 1 by ring,
        Polynomial.Chebyshev.U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
        x]; field_simp [hsr.ne']; ring
  | more m ih0 ih1 =>
      rw [collMatrixBA_row_one_recurrence, ih0, ih1]
      have hU := congrArg (Polynomial.eval x) (chebyshev_U_two_step (2 * (m : ℤ)))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_pow,
        Polynomial.eval_ofNat, Polynomial.eval_X,
        show 2 * (m : ℤ) + 3 = 2 * ((m + 2 : ℕ) : ℤ) - 1 by push_cast; ring,
        show 2 * (m : ℤ) + 1 = 2 * ((m + 1 : ℕ) : ℤ) - 1 by push_cast; ring] at hU
      have htr : r * (4 * x ^ 2 - 2) = restitutionAlpha r ^ 2 - 2 * r := by
        rw [restitutionAlpha_def]; dsimp only [x]; field_simp [hsr.ne']; rw [Real.sq_sqrt hr.le]
        ring
      rw [hU, ← htr]; ring

/-- Conjectured upper-bound critical restitution coefficient $r_{\mathrm{crit},2}(n)$ for the
$n$-th stability window $(\mathfrak{ab})^n (\mathfrak{cb})^n$. -/
def upperWindowCrit (n : ℕ) : ℝ :=
  (2 * Real.cos (Real.pi / (2 * n)) - Real.sqrt (4 * Real.cos (Real.pi / (2 * n)) ^ 2 - 1)) ^ 2
theorem upperWindowCrit_def (n : ℕ) : upperWindowCrit n =
    (2 * Real.cos (Real.pi / (2 * n)) -
      Real.sqrt (4 * Real.cos (Real.pi / (2 * n)) ^ 2 - 1)) ^ 2 := rfl

/-- Exact value $r_{\mathrm{crit},2}(2) = 3 - 2\sqrt{2}$ on $(\mathfrak{ab})^2(\mathfrak{cb})^2$. -/
theorem upperWindowCrit_two : upperWindowCrit 2 = 3 - 2 * Real.sqrt 2 := by
  rw [upperWindowCrit_def, show Real.pi / (2 * (2 : ℕ)) = Real.pi / 4 by push_cast; ring,
    Real.cos_pi_div_four, show 4 * (Real.sqrt 2 / 2) ^ 2 - 1 = 1 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num, Real.sqrt_one]
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

/-- Exact value $r_{\mathrm{crit},2}(3) = 5 - 2\sqrt{6}$ on $(\mathfrak{ab})^3(\mathfrak{cb})^3$. -/
theorem upperWindowCrit_three : upperWindowCrit 3 = 5 - 2 * Real.sqrt 6 := by
  rw [upperWindowCrit_def, show Real.pi / (2 * (3 : ℕ)) = Real.pi / 6 by push_cast; ring,
    Real.cos_pi_div_six, show 4 * (Real.sqrt 3 / 2) ^ 2 - 1 = 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num]
  have hmul : Real.sqrt 3 * Real.sqrt 2 = Real.sqrt 6 := by
    rw [← Real.sqrt_mul (by norm_num)]; norm_num
  linear_combination
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3) + Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2) - 2 * hmul

private def windowPsi (c : ℝ) : ℝ := 2 * c - Real.sqrt (4 * c ^ 2 - 1)
private lemma windowPsi_mul_conj {c : ℝ} (hc : 1 / 2 ≤ c) :
    windowPsi c * (2 * c + Real.sqrt (4 * c ^ 2 - 1)) = 1 := by
  dsimp only [windowPsi]; linear_combination -Real.sq_sqrt (by nlinarith : 0 ≤ 4 * c ^ 2 - 1)
private lemma windowPsi_pos {c : ℝ} (hc : 1 / 2 ≤ c) : 0 < windowPsi c := by
  by_contra hle; push Not at hle
  nlinarith [windowPsi_mul_conj hc, Real.sqrt_nonneg (4 * c ^ 2 - 1)]
private lemma windowPsi_strictAnti {c₁ c₂ : ℝ} (hc₁ : 1 / 2 ≤ c₁) (hlt : c₁ < c₂) :
    windowPsi c₂ < windowPsi c₁ := by
  have hp₂ := windowPsi_pos (hc₁.trans hlt.le)
  have hpos₁ : 0 < 2 * c₁ + Real.sqrt (4 * c₁ ^ 2 - 1) := by
    linarith [Real.sqrt_nonneg (4 * c₁ ^ 2 - 1)]
  have hconj_lt : 2 * c₁ + Real.sqrt (4 * c₁ ^ 2 - 1) < 2 * c₂ + Real.sqrt (4 * c₂ ^ 2 - 1) := by
    linarith [Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith : 4 * c₁ ^ 2 - 1 < 4 * c₂ ^ 2 - 1)]
  have heq := (windowPsi_mul_conj hc₁).trans (windowPsi_mul_conj (hc₁.trans hlt.le)).symm
  by_contra hle; push Not at hle
  linarith [mul_le_mul_of_nonneg_right hle hpos₁.le, mul_lt_mul_of_pos_left hconj_lt hp₂]
private lemma pi_div_two_mul_bounds {n : ℕ} (hn : 2 ≤ n) :
    0 < Real.pi / (2 * n) ∧ Real.pi / (2 * n) ≤ Real.pi / 4 ∧
      1 / 2 ≤ Real.cos (Real.pi / (2 * n)) ∧ Real.cos (Real.pi / (2 * n)) < 1 := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 < Real.pi / (2 * n) := by positivity
  have hθ4 : Real.pi / (2 * n) ≤ Real.pi / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.pi_pos]
  have hIcc : Real.pi / (2 * n) ∈ Set.Icc 0 Real.pi :=
    ⟨hθ0.le, hθ4.trans (by linarith [Real.pi_pos])⟩
  have hle : Real.sqrt 2 / 2 ≤ Real.cos (Real.pi / (2 * n)) := Real.cos_pi_div_four ▸
    Real.strictAntiOn_cos.antitoneOn hIcc ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ4
  have hhalf : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  exact ⟨hθ0, hθ4, hhalf.trans hle,
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hIcc hθ0⟩
private lemma windowPsi_one_sq : windowPsi 1 ^ 2 = 7 - 4 * Real.sqrt 3 := by
  dsimp only [windowPsi]; rw [show (4 * (1 : ℝ) ^ 2 - 1) = 3 by norm_num]
  linear_combination Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)

/-- Strict positivity $0 < r_{\mathrm{crit},2}(n)$ for all $n \geq 2$. -/
theorem upperWindowCrit_pos {n : ℕ} (hn : 2 ≤ n) : 0 < upperWindowCrit n :=
  sq_pos_of_pos (windowPsi_pos (pi_div_two_mul_bounds hn).2.2.1)

/-- Every $r_{\mathrm{crit},2}(n)$ ($n \geq 2$) lies strictly above $7 - 4\sqrt{3}$. -/
theorem threeParticleCrit_lt_upperWindowCrit {n : ℕ} (hn : 2 ≤ n) :
    7 - 4 * Real.sqrt 3 < upperWindowCrit n := by
  rcases pi_div_two_mul_bounds hn with ⟨_, _, hc, hlt1⟩
  have hpsi := windowPsi_strictAnti hc hlt1
  have hp1 := windowPsi_pos (by norm_num : (1 / 2 : ℝ) ≤ 1)
  rw [← windowPsi_one_sq]; change windowPsi 1 ^ 2 < windowPsi (Real.cos (Real.pi / (2 * n))) ^ 2
  nlinarith

/-- Strict monotonicity $r_{\mathrm{crit},2}(n + 1) < r_{\mathrm{crit},2}(n)$ for all $n \geq 2$. -/
theorem upperWindowCrit_strictAnti {n : ℕ} (hn : 2 ≤ n) :
    upperWindowCrit (n + 1) < upperWindowCrit n := by
  rcases pi_div_two_mul_bounds hn with ⟨hθ_pos, hθ_le, hc, _⟩
  rcases pi_div_two_mul_bounds (by omega : 2 ≤ n + 1) with ⟨hθ1_pos, _, hc1, _⟩
  have hθ_lt : Real.pi / (2 * (n + 1 : ℕ)) < Real.pi / (2 * n) :=
    div_lt_div_of_pos_left Real.pi_pos (by positivity) (by push_cast; linarith)
  have hle_pi : Real.pi / (2 * n) ≤ Real.pi := hθ_le.trans (by linarith [Real.pi_pos])
  have hpsi := windowPsi_strictAnti hc
    (Real.strictAntiOn_cos ⟨hθ1_pos.le, hθ_lt.le.trans hle_pi⟩ ⟨hθ_pos.le, hle_pi⟩ hθ_lt)
  have hp1 := windowPsi_pos hc1
  change windowPsi (Real.cos (Real.pi / (2 * (n + 1 : ℕ)))) ^ 2 <
    windowPsi (Real.cos (Real.pi / (2 * n))) ^ 2; nlinarith

/-- Bound $r_{\mathrm{crit},2}(n) \leq r_{\mathrm{crit},2}(2) = 3 - 2\sqrt{2}$ for $n \geq 2$. -/
theorem upperWindowCrit_le_two {n : ℕ} (hn : 2 ≤ n) :
    upperWindowCrit n ≤ 3 - 2 * Real.sqrt 2 := by
  rw [← upperWindowCrit_two]; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn; clear hn
  induction k with
  | zero => exact le_rfl
  | succ m ih => exact (upperWindowCrit_strictAnti (by omega)).le.trans ih

/-- At $r = r_{\mathrm{crit},2}(n)$ ($n \geq 2$), $-(1 + r) / (4 \sqrt{r}) = -\cos(\pi / (2n))$. -/
theorem chebyshevArg_upperWindowCrit {n : ℕ} (hn : 2 ≤ n) :
    -(1 + upperWindowCrit n) / (4 * Real.sqrt (upperWindowCrit n)) =
      -Real.cos (Real.pi / (2 * n)) := by
  set c := Real.cos (Real.pi / (2 * n))
  have hc : 1 / 2 ≤ c := (pi_div_two_mul_bounds hn).2.2.1
  have hp : 0 < windowPsi c := windowPsi_pos hc
  have hur : upperWindowCrit n = windowPsi c ^ 2 := rfl
  have hsum : windowPsi c + (2 * c + Real.sqrt (4 * c ^ 2 - 1)) = 4 * c := by
    dsimp only [windowPsi]; ring
  have h1 : 1 + windowPsi c ^ 2 = 4 * c * windowPsi c := by
    linear_combination -(windowPsi_mul_conj hc) + windowPsi c * hsum
  rw [hur, Real.sqrt_sq hp.le, h1]; field_simp [hp.ne']

/-- At $r = r_{\mathrm{crit},2}(n)$ ($n \geq 2$), $(J (B(r) A(r))^n)_{1, 0} = 0$. -/
theorem revMatrixJ_mul_collMatrixBA_pow_upperWindowCrit {n : ℕ} (hn : 2 ≤ n) :
    (revMatrixJ *
      (collMatrixB (upperWindowCrit n) * collMatrixA (upperWindowCrit n)) ^ n) 1 0 = 0 := by
  rw [revMatrixJ_mul_collMatrixBA_pow_one_zero (upperWindowCrit_pos hn),
    chebyshevArg_upperWindowCrit hn]
  rcases pi_div_two_mul_bounds hn with ⟨hθ_pos, hθ_le, _, _⟩
  set θ := Real.pi / (2 * n)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsin : Real.sin θ ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_le.trans_lt (by linarith [Real.pi_pos]))).ne'
  have hU_cos : (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ) - 1)).eval (Real.cos θ) = 0 := by
    have hprod := Polynomial.Chebyshev.U_real_cos θ (2 * (n : ℤ) - 1)
    rw [show (((2 * (n : ℤ) - 1 : ℤ) : ℝ) + 1) * θ = Real.pi by
      dsimp only [θ]; push_cast; field_simp [hn_pos.ne']; ring, Real.sin_pi] at hprod
    exact (mul_eq_zero.mp hprod).resolve_right hsin
  have hm : (2 * (n : ℤ) - 1) = ((2 * n - 1 : ℕ) : ℤ) := by omega
  rw [hm, Polynomial.Chebyshev.U_eval_neg, ← hm, hU_cos, mul_zero, mul_zero]

/-- Accumulation $r_{\mathrm{crit},2}(n) \to 7 - 4\sqrt{3}$ as $n \to +\infty$. -/
theorem tendsto_upperWindowCrit_atTop :
    Filter.Tendsto upperWindowCrit Filter.atTop (nhds (7 - 4 * Real.sqrt 3)) := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ Real.pi / (2 * (n : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop zero_lt_two tendsto_natCast_atTop_atTop)
  have hcont : Continuous (fun θ : ℝ ↦
      (2 * Real.cos θ - Real.sqrt (4 * Real.cos θ ^ 2 - 1)) ^ 2) := by fun_prop
  have h0 : (2 * Real.cos 0 - Real.sqrt (4 * Real.cos 0 ^ 2 - 1)) ^ 2 = 7 - 4 * Real.sqrt 3 := by
    rw [Real.cos_zero]; exact windowPsi_one_sq
  rw [← h0]; exact (hcont.tendsto 0).comp hdiv

end

end Papers.arxiv_2512_24812
