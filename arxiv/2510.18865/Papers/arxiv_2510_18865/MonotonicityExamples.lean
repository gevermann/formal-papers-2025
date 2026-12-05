module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malena Sabaté Landman, Silvia Gazzola, "New
   flexible and inexact Golub-Kahan algorithms for inverse problems", arXiv:2510.18865 (v1),
   https://arxiv.org/abs/2510.18865. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18865.Monotonicity

/-!
# Counterexamples and Joint Non-Vacuity for Proposition 1 (`\label{lemma1}`)

Provides genuine-carrier counterexamples refuting the literal claims of Proposition 1
(`\label{lemma1}`) in `arXiv:2510.18865v1`, together with an intended-domain joint non-vacuity
witness satisfying all hypotheses of the flexible MM monotonicity theorem with nontrivial weight
drift $\Delta \ne 0$.

## Main declarations

- `Papers.«arxiv-2510.18865».prop1Cex1_valid_fgk_and_apd`:
  $k = 1$ first-step MGS FGK + APD counterexample on `Fin 3 × Fin 2` ($p = 1, \tau = 1, x_0 = 0$)
  where $f(x_1) > g^{(1)}(x_1)$ and $f(x_1) > f(0)$, refuting $f(x_k) < g^{(k)}(x_k)$ and literal
  $f$-monotonicity in Proposition 1.
- `Papers.«arxiv-2510.18865».prop1Cex2_valid_fgk_and_apd`:
  $k = 2$ multi-step FGK + APD counterexample on `Fin 3 × Fin 3` ($p = 1, \tau = 1, x_0 = 0$) with
  SPD projected Hessians at $k = 1, 2$ and $\bar{g}^{(2)}(x_1) - \bar{g}^{(2)}(x_2) >
  |\nu^\top \Delta \nu|$, where $g^{(2)}(x_2) > g^{(2)}(x_1)$, $\Phi_{1,1}(x_2) >
  \Phi_{1,1}(x_1)$, and $f(x_2) > f(x_1)$, refuting the unpolarized $|\nu^\top \Delta \nu|$
  hypothesis in Proposition 1.
- `Papers.«arxiv-2510.18865».prop1Joint_nonvacuity`:
  $k = 2$ intended-domain witness on `Fin 3 × Fin 3` ($p = 1, \tau = 1, x_0 = 0$) with nontrivial
  preconditioner drift ($\Delta \ne 0$), `fgk_realization`, SPD projected Hessians, APD optimality
  at steps $k = 1, 2$, and the sharp repaired condition yielding
  $\Phi_{1,1}(x_2) < \Phi_{1,1}(x_1) < \Phi_{1,1}(0)$.

## Source correspondence

- `main_arXive.tex` (`arXiv:2510.18865v1`):
  Section 3.2.2 Remark 7 (`\label{eq:MM_f}`) and Proposition 1 (`\label{lemma1}`, lines 600–646).

## Formalization notes

See `README.md#formalization-notes` for full discussion of how `prop1Cex1_valid_fgk_and_apd`
and `prop1Cex2_valid_fgk_and_apd` witness the discrepancies repaired in `Monotonicity.lean`.
-/

public section

namespace Papers.arxiv_2510_18865

open Matrix
open scoped Matrix InnerProductSpace RealInnerProductSpace

private lemma rpow_neg_half_of_sq_eq {u r : ℝ} (hr : 0 < r) (hsq : u ^ 2 + 1 = r ^ 2) :
    (u ^ 2 + (1 : ℝ) ^ 2) ^ (((1 : ℝ) - 2) / 2) = r⁻¹ := by
  have h1 : u ^ 2 + (1 : ℝ) ^ 2 = r ^ 2 := by simpa using hsq
  have hpow : (r ^ 2) ^ (((1 : ℝ) - 2) / 2) = r ^ (-1 : ℝ) := by
    rw [show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le]
    congr 1; norm_num
  rw [h1, hpow, Real.rpow_neg_one]

private lemma rpow_neg_half_sq_eq {u a : ℝ} (r : ℝ) (hr : 0 < r) (har : r⁻¹ = a)
    (hsq : u ^ 2 + 1 = r ^ 2) :
    (u ^ 2 + (1 : ℝ) ^ 2) ^ (((1 : ℝ) - 2) / 2) = a := by
  simpa [← har] using rpow_neg_half_of_sq_eq hr hsq

private lemma rpow_half_of_sq_eq {u r : ℝ} (hr : 0 < r) (hsq : u ^ 2 + 1 = r ^ 2) :
    (u ^ 2 + (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) = r := by
  have h1 : u ^ 2 + (1 : ℝ) ^ 2 = r ^ 2 := by simpa using hsq
  rw [h1, show (r ^ 2 : ℝ) = r ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hr.le]
  norm_num

private lemma fin_castSucc_mk {n a : ℕ} (h : a < n) :
    (⟨a, h⟩ : Fin n).castSucc = ⟨a, Nat.lt_succ_of_lt h⟩ := rfl

private lemma fin2_castSucc_one : (1 : Fin 2).castSucc = (1 : Fin 3) := rfl

private lemma fin3_last : Fin.last 2 = (2 : Fin 3) := rfl

private lemma one_apply_eq_nat {n : ℕ} (i j : Fin n) :
    (1 : Matrix (Fin n) (Fin n) ℝ) i j = if (i : ℕ) = (j : ℕ) then 1 else 0 := by
  simp only [Matrix.one_apply, Fin.ext_iff]

private lemma vec3_eq_ite {α : Type*} (a b c : α) (i : Fin 3) :
    (![a, b, c] : Fin 3 → α) i =
      if (i : ℕ) = 0 then a else if (i : ℕ) = 1 then b else c := by
  fin_cases i <;> rfl

private lemma vec2_eq_ite {α : Type*} (a b : α) (i : Fin 2) :
    (![a, b] : Fin 2 → α) i = if (i : ℕ) = 0 then a else b := by
  fin_cases i <;> rfl

private lemma diagonal_mul_vecMulVec_apply {m : Type*} [Fintype m] [DecidableEq m]
    (d u v : m → ℝ) (r c : m) :
    (Matrix.diagonal d * Matrix.vecMulVec u v) r c = d r * (u r * v c) := by
  simp [Matrix.diagonal_mul, Matrix.vecMulVec_apply]

private lemma inner_diagonal_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℝ) (u v : EuclideanSpace ℝ m) :
    ⟪u, (Matrix.diagonal d).toEuclideanLin v⟫_ℝ = ∑ i : m, d i * u.ofLp i * v.ofLp i := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec_diagonal, dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma inner_matrix_toEuclideanLin {m : Type*} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℝ) (u v : EuclideanSpace ℝ m) :
    ⟪u, M.toEuclideanLin v⟫_ℝ = ∑ i : m, u.ofLp i * ∑ j : m, M i j * v.ofLp j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, star_trivial]
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma lt_rpow_half_of_sq_lt {u a : ℝ} (ha : 0 ≤ a) (hlt : a ^ 2 < u ^ 2 + 1) :
    a < (u ^ 2 + (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
  have h1 : a ^ 2 < u ^ 2 + (1 : ℝ) ^ 2 := by simpa using hlt
  have ha_eq : a = (a ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [show (a ^ 2 : ℝ) = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ha]; norm_num
  rw [ha_eq]
  exact Real.rpow_lt_rpow (sq_nonneg a) h1 (by norm_num)

private lemma rpow_half_lt_of_lt_sq {u a : ℝ} (ha : 0 < a) (hlt : u ^ 2 + 1 < a ^ 2) :
    (u ^ 2 + (1 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) < a := by
  have h1 : u ^ 2 + (1 : ℝ) ^ 2 < a ^ 2 := by simpa using hlt
  have ha_eq : a = (a ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [show (a ^ 2 : ℝ) = a ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul ha.le]; norm_num
  rw [ha_eq]
  exact Real.rpow_lt_rpow (by positivity) h1 (by norm_num)

private lemma inv_lt_rpow_neg_half_of_lt_sq {u a : ℝ} (ha : 0 < a) (hlt : u ^ 2 + 1 < a ^ 2) :
    a⁻¹ < (u ^ 2 + (1 : ℝ) ^ 2) ^ (((1 : ℝ) - 2) / 2) := by
  have h1 : u ^ 2 + (1 : ℝ) ^ 2 < a ^ 2 := by simpa using hlt
  have hpos : 0 < u ^ 2 + (1 : ℝ) ^ 2 := by positivity
  rw [← Real.rpow_neg_one a,
    show (((1 : ℝ) - 2) / 2) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hpos.le,
    Real.rpow_neg ha.le, inv_lt_inv₀ (Real.rpow_pos_of_pos ha 1) (Real.rpow_pos_of_pos hpos _)]
  simpa using rpow_half_lt_of_lt_sq ha hlt

private lemma norm_eq_of_dot_eq {m : Type*} [Fintype m] (v : EuclideanSpace ℝ m) {r : ℝ}
    (hr : 0 ≤ r) (hdot : (∑ i : m, v.ofLp i * v.ofLp i) = r ^ 2) : ‖v‖ = r := by
  have hsq : ‖v‖ ^ 2 = r ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [dotProduct, star_trivial] using hdot
  nlinarith [norm_nonneg v]

private lemma posDef_fin2_of_pos {H : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : H.IsSymm)
    (h00 : 0 < H 0 0) (hdet : 0 < H 0 0 * H 1 1 - H 0 1 * H 1 0) : H.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun x hx ↦ ?_
  have h10 : H 1 0 = H 0 1 := by simpa using congrFun (congrFun hSymm 0) 1
  have hxne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦
      Fin.cases h0.1 (fun j ↦ Fin.cases h0.2 (fun z ↦ absurd z.isLt (by omega)) j) i)
  have hdot : star x ⬝ᵥ (H *ᵥ x) =
      H 0 0 * x 0 ^ 2 + 2 * H 0 1 * x 0 * x 1 + H 1 1 * x 1 ^ 2 := by
    simp [dotProduct, mulVec, Fin.sum_univ_two, h10]; ring
  rw [hdot]
  have hsq : 0 < H 0 0 * (H 0 0 * x 0 ^ 2 + 2 * H 0 1 * x 0 * x 1 + H 1 1 * x 1 ^ 2) := by
    have hid : H 0 0 * (H 0 0 * x 0 ^ 2 + 2 * H 0 1 * x 0 * x 1 + H 1 1 * x 1 ^ 2) =
        (H 0 0 * x 0 + H 0 1 * x 1) ^ 2 + (H 0 0 * H 1 1 - H 0 1 * H 1 0) * x 1 ^ 2 := by
      rw [h10]; ring
    rw [hid]
    rcases hxne with h0 | h1
    · by_cases hx1 : x 1 = 0
      · simp only [hx1, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow]
        exact sq_pos_of_ne_zero (mul_ne_zero h00.ne' h0)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero hx1))
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hdet (sq_pos_of_ne_zero h1))
  exact (mul_pos_iff_of_pos_left h00).mp hsq

/-! ### 1. Counterexample 1 ($k = 1$): $f(x_1) > g^{(1)}(x_1)$ and $f(x_1) > f(0)$ -/

section Counterexample1

/-- Forward operator $A_1 \in \mathbb{R}^{3 \times 2}$ for Counterexample 1. -/
def prop1Cex1A : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![39, -1], ![-35, 0], ![-12, 1]]

/-- Data vector $b_1 = (112/15, 28/45, 112/15)^\top$ for Counterexample 1. -/
noncomputable def prop1Cex1b : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![112 / 15, 28 / 45, 112 / 15]

/-- Orthonormal residual basis $U_2 \in \mathbb{R}^{3 \times 2}$ produced by MGS FGK on
`prop1Cex1A`, `prop1Cex1b`. -/
noncomputable def prop1Cex1U : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![12 / 17, 9 / 17], ![1 / 17, -12 / 17], ![12 / 17, -8 / 17]]

/-- Orthonormal solution basis $V_2 \in \mathbb{R}^{2 \times 2}$ produced by MGS FGK on
`prop1Cex1A`, `prop1Cex1b`. -/
def prop1Cex1V : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- Upper Hessenberg matrix $M_1 \in \mathbb{R}^{2 \times 1}$ for Counterexample 1. -/
def prop1Cex1M : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![17], ![51]]

/-- Upper triangular matrix $T_2 \in \mathbb{R}^{2 \times 2}$ for Counterexample 1. -/
noncomputable def prop1Cex1T : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![79605 / 101813, 2491065 / 101813], ![0, 15 / 113]]

/-- Constant step-$1$ IRLS preconditioner sequence $R_1^{-1} = R_2^{-1} = R^{-1}(0)$ for
Counterexample 1. -/
noncomputable def prop1Cex1Rinv (_ : Fin 2) : Matrix (Fin 3) (Fin 3) ℝ :=
  irlsPrecMatrix prop1Cex1A prop1Cex1b 1 1 0

/-- Exact APD iterate coefficient $s_1 = 12383 / 1888200$ at $k = 1$ for Counterexample 1. -/
noncomputable def prop1Cex1s1 : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![12383 / 1888200]

private lemma prop1Cex1_Rinv_eq (i : Fin 2) :
    prop1Cex1Rinv i = Matrix.diagonal ![15 / 113, 45 / 53, 15 / 113] := by
  dsimp only [prop1Cex1Rinv]; rw [irlsPrecMatrix_def]
  have hr : (prop1Cex1A.toEuclideanLin 0 - prop1Cex1b).ofLp =
      ![-(112 / 15), -(28 / 45), -(112 / 15)] := by
    ext r; fin_cases r <;> simp [prop1Cex1b]
  congr 1; ext r; rw [irlsWeightEntry_def, hr]
  fin_cases r <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact rpow_neg_half_sq_eq (113 / 15) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_neg_half_sq_eq (53 / 45) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_neg_half_sq_eq (113 / 15) (by norm_num) (by norm_num) (by norm_num)

/-- First-step MGS FGK + APD counterexample (`k = 1`, `p = 1`, `τ = 1`, `x₀ = 0`):
all hypotheses of Proposition 1 (`\label{lemma1}`) hold, with $\bar{g}^{(1)}(0) - \bar{g}^{(1)}(x_1)
> 0 = |\nu^\top \Delta \nu|$ and $g^{(1)}(x_1) < g^{(1)}(0)$, yet $f(x_1) > g^{(1)}(x_1)$ AND
$f(x_1) > f(0)$ (`nonlinearWeightedObjective`), refuting both $f(x_k) < g^{(k)}(x_k)$ and
monotonicity of $f$ in `\eqref{eq:MM_f}` (while smoothed $\Phi_{1,1}(x_1) < \Phi_{1,1}(0)$). -/
theorem prop1Cex1_valid_fgk_and_apd :
    let x1 := prop1Cex1V.firstCols.toEuclideanLin prop1Cex1s1
    let gbar := weightedQuadFunctional prop1Cex1A (aggPrecMatrix prop1Cex1Rinv prop1Cex1U)
      prop1Cex1b
    let g1 := weightedQuadFunctional prop1Cex1A (prop1Cex1Rinv (Fin.last 1)) prop1Cex1b
    let f := nonlinearWeightedObjective prop1Cex1A prop1Cex1b 1 1
    IsFlexibleGK2 prop1Cex1A prop1Cex1b prop1Cex1Rinv prop1Cex1U prop1Cex1V prop1Cex1M prop1Cex1T ∧
      (firstRows prop1Cex1T * prop1Cex1M + (firstRows prop1Cex1T * prop1Cex1M)ᵀ).PosDef ∧
      IsFlexibleProjectedSol prop1Cex1b prop1Cex1Rinv prop1Cex1U prop1Cex1M prop1Cex1T
        prop1Cex1s1 ∧
      0 < gbar 0 - gbar x1 ∧
      precDriftMatrix prop1Cex1Rinv prop1Cex1U = 0 ∧
      g1 x1 < g1 0 ∧
      g1 x1 < f x1 ∧
      f 0 < f x1 := by
  intro x1 gbar g1 f
  have hU : prop1Cex1U.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prop1Cex1U, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Fin.sum_univ_three] <;> norm_num
  have hV : prop1Cex1V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [prop1Cex1V, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
        Fin.sum_univ_two]
  have hb : ‖prop1Cex1b‖ = 476 / 45 :=
    norm_eq_of_dot_eq prop1Cex1b (by norm_num)
      (by simp [prop1Cex1b, Fin.sum_univ_three]; norm_num)
  have hInit : ‖prop1Cex1b‖ • colVec prop1Cex1U 0 = prop1Cex1b := by
    rw [hb]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [prop1Cex1b, prop1Cex1U, colVec_ofLp_apply] <;> norm_num
  have hM : prop1Cex1M.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;> omega
  have hT : prop1Cex1T.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [prop1Cex1T]
  have hAV : prop1Cex1A * prop1Cex1V.firstCols = prop1Cex1U * prop1Cex1M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [prop1Cex1A, prop1Cex1V, prop1Cex1U, prop1Cex1M, Matrix.firstCols_apply,
        Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have haggU : aggPrecMatrix prop1Cex1Rinv prop1Cex1U * prop1Cex1U =
      precondCols prop1Cex1Rinv prop1Cex1U := aggPrecMatrix_mul_eq_precondCols _ hU
  have hATY : prop1Cex1Aᵀ * (aggPrecMatrix prop1Cex1Rinv prop1Cex1U * prop1Cex1U) =
      prop1Cex1V * prop1Cex1T := by
    rw [haggU]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [prop1Cex1A, prop1Cex1V, prop1Cex1U, prop1Cex1T, precondCols_apply, prop1Cex1_Rinv_eq,
        Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num
  have hFGK1 : IsFlexibleGK1 prop1Cex1A prop1Cex1b prop1Cex1Rinv prop1Cex1U prop1Cex1V prop1Cex1M
      prop1Cex1T :=
    (isFlexibleGK1_def _ _ _ _ _ _ _).mpr ⟨hInit, hU, hV, hM, hT, hAV, by simpa [haggU] using hATY⟩
  have hFGK2 : IsFlexibleGK2 prop1Cex1A prop1Cex1b prop1Cex1Rinv prop1Cex1U prop1Cex1V prop1Cex1M
      prop1Cex1T := isFlexibleGK1_iff_isFlexibleGK2.mp hFGK1
  have hPD : (firstRows prop1Cex1T * prop1Cex1M + (firstRows prop1Cex1T * prop1Cex1M)ᵀ).PosDef := by
    have hHerm : (firstRows prop1Cex1T * prop1Cex1M +
        (firstRows prop1Cex1T * prop1Cex1M)ᵀ).IsSymm := by
      ext i j; fin_cases i; fin_cases j; rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    have hval : star x ⬝ᵥ
          ((firstRows prop1Cex1T * prop1Cex1M + (firstRows prop1Cex1T * prop1Cex1M)ᵀ) *ᵥ x) =
        (15105600 / 5989 : ℝ) * x 0 ^ 2 := by
      simp [dotProduct, mulVec, prop1Cex1T, prop1Cex1M, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hval]; positivity
  have hSol : IsFlexibleProjectedSol prop1Cex1b prop1Cex1Rinv prop1Cex1U prop1Cex1M prop1Cex1T
      prop1Cex1s1 := by
    rw [isFlexibleProjectedSol_def, hb]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1Cex1T, prop1Cex1M, prop1Cex1s1,
      prop1Cex1b, prop1Cex1U, prop1Cex1_Rinv_eq, Matrix.mul_apply, Fin.sum_univ_two,
      Fin.sum_univ_three]
    norm_num
  have hDelta0 : precDriftMatrix prop1Cex1Rinv prop1Cex1U = 0 :=
    precDriftMatrix_eq_zero_of_const prop1Cex1U fun i ↦ by fin_cases i; rfl
  have hx1_val : x1 = WithLp.toLp 2 ![12383 / 1888200, 0] := by
    dsimp only [x1]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1Cex1V, prop1Cex1s1,
        Matrix.firstCols_apply]
  have hr1_val : (prop1Cex1A.toEuclideanLin x1 - prop1Cex1b).ofLp =
      ![-(1512847 / 209800), -(107219 / 125880), -(1187263 / 157350)] := by
    ext i; fin_cases i <;>
      simp [hx1_val, toEuclideanLin, toLpLin_apply, prop1Cex1A, prop1Cex1b] <;> norm_num
  have hg1_0 : g1 0 = 2038792 / 269505 := by
    dsimp only [g1]; rw [weightedQuadFunctional_apply, prop1Cex1_Rinv_eq]
    simp only [map_zero, zero_sub, map_neg, inner_neg_left, inner_neg_right, neg_neg,
      EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin, toLpLin_apply,
      Matrix.mulVec_diagonal, dotProduct, star_trivial, Fin.sum_univ_three, prop1Cex1b]
    norm_num
  have hg1_x1 : g1 x1 = 268053569 / 35561100 := by
    dsimp only [g1]; rw [weightedQuadFunctional_apply, prop1Cex1_Rinv_eq,
      EuclideanSpace.inner_eq_star_dotProduct]
    have hr1' : (prop1Cex1A.toEuclideanLin x1 - prop1Cex1b).ofLp =
        ![-(1512847 / 209800), -(107219 / 125880), -(1187263 / 157350)] := hr1_val
    dsimp only [toEuclideanLin, toLpLin_apply] at hr1' ⊢
    rw [hr1']
    simp only [Matrix.mulVec_diagonal, dotProduct, star_trivial, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have hgbar_eq : gbar 0 - gbar x1 = g1 0 - g1 x1 := by
    have hr0mem : prop1Cex1b - prop1Cex1A.toEuclideanLin 0 ∈ colRange prop1Cex1U := by
      simpa using (hFGK2.residual_eq_toEuclideanLin 0).2
    have hrx1mem : prop1Cex1b - prop1Cex1A.toEuclideanLin x1 ∈ colRange prop1Cex1U := by
      simpa [x1] using (hFGK2.residual_eq_toEuclideanLin prop1Cex1s1).2
    have hEq := weightedQuadFunctional_last_sub_eq prop1Cex1A prop1Cex1b prop1Cex1Rinv hU hr0mem
      hrx1mem
    simpa [g1, gbar, hDelta0] using hEq.symm
  have hf_0 : f 0 = 2038792 / 269505 := by
    dsimp only [f]; rw [nonlinearWeightedObjective_def]; exact hg1_0
  have hfx1_lb : (268053569 / 35561100 : ℝ) < f x1 ∧ (2038792 / 269505 : ℝ) < f x1 := by
    dsimp only [f]; rw [nonlinearWeightedObjective_eq_sum, hr1_val, Fin.sum_univ_three]
    have h0 : (182 / 25 : ℝ)⁻¹ <
        ((-(1512847 / 209800) : ℝ) ^ 2 + 1 ^ 2) ^ (((1 : ℝ) - 2) / 2) :=
      inv_lt_rpow_neg_half_of_lt_sq (by norm_num) (by norm_num)
    have h1 : (657 / 500 : ℝ)⁻¹ <
        ((-(107219 / 125880) : ℝ) ^ 2 + 1 ^ 2) ^ (((1 : ℝ) - 2) / 2) :=
      inv_lt_rpow_neg_half_of_lt_sq (by norm_num) (by norm_num)
    have h2 : (1903 / 250 : ℝ)⁻¹ <
        ((-(1187263 / 157350) : ℝ) ^ 2 + 1 ^ 2) ^ (((1 : ℝ) - 2) / 2) :=
      inv_lt_rpow_neg_half_of_lt_sq (by norm_num) (by norm_num)
    constructor <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      nlinarith
  refine ⟨hFGK2, hPD, hSol, ?_, hDelta0, ?_, ?_, ?_⟩
  · rw [hgbar_eq, hg1_0, hg1_x1]; norm_num
  · rw [hg1_0, hg1_x1]; norm_num
  · rw [hg1_x1]; exact hfx1_lb.1
  · rw [hf_0]; exact hfx1_lb.2

end Counterexample1

/-! ### 2. Counterexample 2 ($k = 2$): unpolarized $|\nu^\top \Delta \nu|$ failure -/

section Counterexample2

/-- Orthonormal normalization factor $s = \sqrt{759586}$ appearing in $u_2, u_3$ of
Counterexample 2 (`u_i u_i^\top` is rational since $s^2 = 759586$). -/
noncomputable def prop1Cex2Scale : ℝ := Real.sqrt 759586

/-- Forward operator $A_2 \in \mathbb{R}^{3 \times 3}$ for Counterexample 2. -/
def prop1Cex2A : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![25, -825, -825], ![0, 808, 808], ![7, 826, 825]]

/-- Data vector $b_2 = (24/7, 99/20, 0)^\top$ for Counterexample 2. -/
noncomputable def prop1Cex2b : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![24 / 7, 99 / 20, 0]

/-- Orthonormal residual basis $U_3 \in \mathbb{R}^{3 \times 3}$ produced by MGS FGK at step $k = 2$
on `prop1Cex2A`, `prop1Cex2b`. -/
noncomputable def prop1Cex2U : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := prop1Cex2Scale
  Matrix.of
    ![![160 / 281, 190575 / (281 * s), -(231 / s)],
      ![231 / 281, -(132000 / (281 * s)), 160 / s],
      ![0, 78961 / (281 * s), 825 / s]]

/-- Orthonormal solution basis $V_3 = I_3 \in \mathbb{R}^{3 \times 3}$ at step $k = 2$ for
Counterexample 2. -/
def prop1Cex2V : Matrix (Fin 3) (Fin 3) ℝ := 1

/-- Rectangular upper Hessenberg matrix $M_2 \in \mathbb{R}^{3 \times 2}$ at step $k = 2$ for
Counterexample 2. -/
noncomputable def prop1Cex2M : Matrix (Fin 3) (Fin 2) ℝ :=
  let s := prop1Cex2Scale
  Matrix.of
    ![![4000 / 281, 54648 / 281],
      ![7 * s / 281, -(198658589 * s / 213443666)],
      ![0, 1001305 * s / 759586]]

/-- Upper triangular matrix $T_3 \in \mathbb{R}^{3 \times 3}$ at step $k = 2$ for
Counterexample 2. -/
noncomputable def prop1Cex2T : Matrix (Fin 3) (Fin 3) ℝ :=
  let s := prop1Cex2Scale
  Matrix.of
    ![![1120 / 281, 1886752 / (281 * s), 0],
      ![0, 281 / s, 723220 / s],
      ![0, 0, 722560 / s]]

/-- Step-$1$ APD iterate $x_1 = s_1 e_1 = (3/28, 0, 0)^\top$ for Counterexample 2. -/
noncomputable def prop1Cex2s1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 28]

/-- Step-$1$ iterate embedded in $\mathbb{R}^3$. -/
noncomputable def prop1Cex2x1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 28, 0, 0]

/-- Step-$2$ APD coefficient vector $s_2 \in \mathbb{R}^2$ for Counterexample 2. -/
noncomputable def prop1Cex2s2 : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![21283002427228496972 / 198115446800029246425,
      659615312677808 / 28302206685718463775]

/-- Step-$2$ IRLS preconditioner family $R_1^{-1} = R_2^{-1} = R^{-1}(0)$,
$R_3^{-1} = R^{-1}(x_1)$ for Counterexample 2. -/
noncomputable def prop1Cex2Rinv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => irlsPrecMatrix prop1Cex2A prop1Cex2b 1 1 0
  | 1 => irlsPrecMatrix prop1Cex2A prop1Cex2b 1 1 0
  | 2 => irlsPrecMatrix prop1Cex2A prop1Cex2b 1 1 prop1Cex2x1

private lemma prop1Cex2Scale_pos : 0 < prop1Cex2Scale := by
  dsimp only [prop1Cex2Scale]; positivity

private lemma prop1Cex2Scale_sq : prop1Cex2Scale ^ 2 = 759586 := by
  dsimp only [prop1Cex2Scale]; norm_num

private lemma prop1Cex2_Rinv_zero :
    prop1Cex2Rinv 0 = Matrix.diagonal ![7 / 25, 20 / 101, 1] := by
  dsimp only [prop1Cex2Rinv]; rw [irlsPrecMatrix_def]
  have hr : (prop1Cex2A.toEuclideanLin 0 - prop1Cex2b).ofLp = ![-(24 / 7), -(99 / 20), 0] := by
    ext r; fin_cases r <;> simp [prop1Cex2b]
  congr 1; ext r; rw [irlsWeightEntry_def, hr]
  fin_cases r <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact rpow_neg_half_sq_eq (25 / 7) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_neg_half_sq_eq (101 / 20) (by norm_num) (by norm_num) (by norm_num)
  · norm_num

private lemma prop1Cex2_Rinv_one :
    prop1Cex2Rinv 1 = Matrix.diagonal ![7 / 25, 20 / 101, 1] := prop1Cex2_Rinv_zero

private lemma prop1Cex2_Rinv_two :
    prop1Cex2Rinv 2 = Matrix.diagonal ![4 / 5, 20 / 101, 4 / 5] := by
  dsimp only [prop1Cex2Rinv]
  have hr : (prop1Cex2A.toEuclideanLin prop1Cex2x1 - prop1Cex2b).ofLp =
      ![-(3 / 4), -(99 / 20), 3 / 4] := by
    ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, prop1Cex2A, prop1Cex2x1, prop1Cex2b] <;> norm_num
  rw [irlsPrecMatrix_def]; congr 1; ext r; rw [irlsWeightEntry_def, hr]
  fin_cases r <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact rpow_neg_half_sq_eq (5 / 4) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_neg_half_sq_eq (101 / 20) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_neg_half_sq_eq (5 / 4) (by norm_num) (by norm_num) (by norm_num)

private lemma prop1Cex2_Rinv_eq (j : Fin 3) :
    prop1Cex2Rinv j = Matrix.diagonal fun r : Fin 3 ↦
      if (j : ℕ) = 2 then (if (r : ℕ) = 1 then (20 / 101 : ℝ) else 4 / 5)
      else if (r : ℕ) = 0 then 7 / 25 else if (r : ℕ) = 1 then 20 / 101 else 1 := by
  rcases j with ⟨_ | _ | _ | j, hj⟩
  · rw [show (⟨0, hj⟩ : Fin 3) = 0 from rfl, prop1Cex2_Rinv_zero]
    ext a b; simp only [Matrix.diagonal_apply, vec3_eq_ite]; rfl
  · rw [show (⟨1, hj⟩ : Fin 3) = 1 from rfl, prop1Cex2_Rinv_one]
    ext a b; simp only [Matrix.diagonal_apply, vec3_eq_ite]; rfl
  · rw [show (⟨2, hj⟩ : Fin 3) = 2 from rfl, prop1Cex2_Rinv_two]
    ext a b; simp only [Matrix.diagonal_apply, vec3_eq_ite]
    by_cases h0 : (a : ℕ) = 0 <;> simp [h0]
  · omega

private lemma prop1Cex2_U3_unitary : prop1Cex2U.IsUnitaryCols := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  rw [Matrix.isUnitaryCols_iff]; ext i j
  simp only [prop1Cex2U, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.of_apply, one_apply_eq_nat, Fin.sum_univ_three, vec3_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first
    | (norm_num; done)
    | (field_simp [hs0]; ring_nf; done)
    | (field_simp [hs0]; ring_nf; rw [prop1Cex2Scale_sq]; done)
    | (field_simp [hs0]; ring_nf; rw [prop1Cex2Scale_sq]; norm_num)

private lemma prop1Cex2_U2_unitary : prop1Cex2U.firstCols.IsUnitaryCols := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  rw [Matrix.isUnitaryCols_iff]; ext i j
  simp only [Matrix.firstCols_apply, prop1Cex2U, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three,
    one_apply_eq_nat, vec3_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first
    | (norm_num; done)
    | (field_simp [hs0]; ring_nf; done)
    | (field_simp [hs0]; ring_nf; rw [prop1Cex2Scale_sq]; done)
    | (field_simp [hs0]; ring_nf; rw [prop1Cex2Scale_sq]; norm_num)

private lemma prop1Cex2_b_norm : ‖prop1Cex2b‖ = 843 / 140 :=
  norm_eq_of_dot_eq prop1Cex2b (by norm_num) (by simp [prop1Cex2b, Fin.sum_univ_three]; norm_num)

private lemma prop1Cex2_V2_unitary : prop1Cex2V.firstCols.IsUnitaryCols := by
  rw [Matrix.isUnitaryCols_iff]; ext i j
  simp only [Matrix.firstCols_apply, prop1Cex2V, conjTranspose_eq_transpose_of_trivial,
    Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, one_apply_eq_nat,
    Fin.val_castSucc]
  fin_cases i <;> fin_cases j <;> dsimp <;> norm_num

private lemma prop1Cex2_AV3 : prop1Cex2A * prop1Cex2V.firstCols = prop1Cex2U * prop1Cex2M := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext i j
  simp only [prop1Cex2A, prop1Cex2V, prop1Cex2U, prop1Cex2M, Matrix.firstCols_apply,
    Matrix.mul_apply, Matrix.of_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_three,
    vec3_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first | (norm_num; done) | (field_simp [hs0]; ring_nf)

private lemma prop1Cex2_AV2 :
    prop1Cex2A * prop1Cex2V.firstCols.firstCols =
      prop1Cex2U.firstCols * firstRows prop1Cex2M.firstCols := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext i j
  simp only [prop1Cex2A, prop1Cex2V, prop1Cex2U, prop1Cex2M, Matrix.firstCols_apply,
    firstRows_apply, Matrix.mul_apply, Matrix.of_apply, one_apply_eq_nat, Fin.val_castSucc,
    Fin.sum_univ_three, Fin.sum_univ_two, vec3_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first | (norm_num; done) | (field_simp [hs0]; ring_nf)

private lemma prop1Cex2_ATY3 :
    prop1Cex2Aᵀ * precondCols prop1Cex2Rinv prop1Cex2U = prop1Cex2V * prop1Cex2T := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext i j
  simp only [prop1Cex2A, prop1Cex2V, prop1Cex2U, prop1Cex2T, precondCols_apply, prop1Cex2_Rinv_eq,
    Matrix.mulVec_diagonal, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    one_apply_eq_nat, Fin.sum_univ_three, vec3_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first | (norm_num; done) | (field_simp [hs0]; norm_num)

private lemma prop1Cex2_ATY2 :
    prop1Cex2Aᵀ * precondCols (fun i : Fin 2 ↦ prop1Cex2Rinv i.castSucc) prop1Cex2U.firstCols =
      prop1Cex2V.firstCols * firstRows prop1Cex2T.firstCols := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext i j
  simp only [prop1Cex2A, prop1Cex2V, prop1Cex2U, prop1Cex2T, Matrix.firstCols_apply,
    firstRows_apply, precondCols_apply, prop1Cex2_Rinv_eq, Matrix.mulVec_diagonal,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, one_apply_eq_nat, Fin.val_castSucc,
    Fin.sum_univ_three, Fin.sum_univ_two, vec3_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;>
    first | (norm_num; done) | (field_simp [hs0]; norm_num)

private lemma prop1Cex2_H_eq :
    firstRows prop1Cex2T * prop1Cex2M + (firstRows prop1Cex2T * prop1Cex2M)ᵀ =
      Matrix.of ![![448, -(2076395993 / 379793)],
        ![-(2076395993 / 379793), 723965143511 / 379793]] := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext i j
  simp only [firstRows_apply, prop1Cex2T, prop1Cex2M, Matrix.add_apply, Matrix.transpose_apply,
    Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.val_castSucc, vec3_eq_ite,
    vec2_eq_ite]
  fin_cases i <;> fin_cases j <;> dsimp <;> field_simp [hs0] <;> ring_nf

private lemma prop1Cex2_sol1 :
    IsFlexibleProjectedSol prop1Cex2b (fun i : Fin 2 ↦ prop1Cex2Rinv i.castSucc)
      prop1Cex2U.firstCols (firstRows prop1Cex2M.firstCols) (firstRows prop1Cex2T.firstCols)
      prop1Cex2s1 := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  rw [isFlexibleProjectedSol_def, prop1Cex2_b_norm]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1Cex2T, prop1Cex2M, prop1Cex2s1,
    prop1Cex2b, prop1Cex2U, prop1Cex2_Rinv_zero, prop1Cex2_Rinv_one, Matrix.mul_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]
  field_simp [hs0]; ring_nf

private lemma prop1Cex2_sol2 :
    IsFlexibleProjectedSol prop1Cex2b prop1Cex2Rinv prop1Cex2U prop1Cex2M prop1Cex2T
      prop1Cex2s2 := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  rw [isFlexibleProjectedSol_def, prop1Cex2_H_eq, prop1Cex2_b_norm]
  apply WithLp.ofLp_injective 2; ext i; fin_cases i
  · simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1Cex2T, prop1Cex2M, prop1Cex2s2,
      prop1Cex2b, prop1Cex2U, prop1Cex2_Rinv_zero, prop1Cex2_Rinv_one, prop1Cex2_Rinv_two,
      Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [hs0]; ring_nf
  · simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1Cex2T, prop1Cex2M, prop1Cex2s2,
      prop1Cex2b, prop1Cex2U, prop1Cex2_Rinv_zero, prop1Cex2_Rinv_one, prop1Cex2_Rinv_two,
      Matrix.mul_apply, Fin.sum_univ_three]
    field_simp [hs0]; ring_nf

private lemma prop1Cex2_agg_eq :
    aggPrecMatrix prop1Cex2Rinv prop1Cex2U =
      Matrix.of
        ![![1202159 / 3797930, -(48048 / 1898965), -(99099 / 759586)],
          ![0, 20 / 101, 0],
          ![38115 / 759586, -(13200 / 379793), 623461 / 759586]] := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext r c; rw [aggPrecMatrix_def, Matrix.sum_apply, Fin.sum_univ_three]
  rw [prop1Cex2_Rinv_zero, prop1Cex2_Rinv_one, prop1Cex2_Rinv_two,
    diagonal_mul_vecMulVec_apply, diagonal_mul_vecMulVec_apply, diagonal_mul_vecMulVec_apply]
  simp only [prop1Cex2U, Matrix.of_apply, vec3_eq_ite]
  fin_cases r <;> fin_cases c <;> dsimp <;> field_simp [hs0] <;> ring_nf <;>
    rw [prop1Cex2Scale_sq] <;> norm_num

private lemma prop1Cex2_Delta_eq :
    precDriftMatrix prop1Cex2Rinv prop1Cex2U =
      Matrix.of
        ![![-(367237 / 759586), -(48048 / 1898965), -(99099 / 759586)],
          ![0, 0, 0],
          ![38115 / 759586, -(13200 / 379793), 78961 / 3797930]] := by
  have hs0 : prop1Cex2Scale ≠ 0 := prop1Cex2Scale_pos.ne'
  ext r c; rw [precDriftMatrix_eq_sum_init, Matrix.sum_apply, Fin.sum_univ_two]
  simp only [precErrorMatrix_def, Matrix.sub_mul, Fin.castSucc_zero, fin2_castSucc_one, fin3_last]
  rw [prop1Cex2_Rinv_zero, prop1Cex2_Rinv_one, prop1Cex2_Rinv_two]
  simp only [Matrix.sub_apply, diagonal_mul_vecMulVec_apply, prop1Cex2U, Matrix.of_apply,
    vec3_eq_ite]
  fin_cases r <;> fin_cases c <;> dsimp <;> field_simp [hs0] <;> ring_nf <;>
    rw [prop1Cex2Scale_sq] <;> norm_num

/-- Multi-step FGK + APD counterexample (`k = 2`, `p = 1`, `τ = 1`, `x₀ = 0`):
all hypotheses of Proposition 1 (`\label{lemma1}`) hold, including step-1 FGK/APD optimality for
`x1` and step-2 FGK/SPD/APD optimality for `x2`, and $\bar{g}^{(2)}(x_1) - \bar{g}^{(2)}(x_2) >
|\nu^\top \Delta \nu|$, yet $g^{(2)}(x_2) > g^{(2)}(x_1)$, $\Phi_{1,1}(x_2) > \Phi_{1,1}(x_1)$,
and $f(x_2) > f(x_1)$, refuting the unpolarized $|\nu^\top \Delta \nu|$ sufficiency condition. -/
theorem prop1Cex2_valid_fgk_and_apd :
    let x2 := prop1Cex2V.firstCols.toEuclideanLin prop1Cex2s2
    let r1 := prop1Cex2b - prop1Cex2A.toEuclideanLin prop1Cex2x1
    let r2 := prop1Cex2b - prop1Cex2A.toEuclideanLin x2
    let nu := r2 - r1
    let Delta := precDriftMatrix prop1Cex2Rinv prop1Cex2U
    let gbar2 := weightedQuadFunctional prop1Cex2A (aggPrecMatrix prop1Cex2Rinv prop1Cex2U)
      prop1Cex2b
    let g2 := weightedQuadFunctional prop1Cex2A (prop1Cex2Rinv (Fin.last 2)) prop1Cex2b
    let phi := smoothedLpObjective prop1Cex2A prop1Cex2b 1 1
    let f := nonlinearWeightedObjective prop1Cex2A prop1Cex2b 1 1
    IsFlexibleGK2 prop1Cex2A prop1Cex2b (fun i : Fin 2 ↦ prop1Cex2Rinv i.castSucc)
        prop1Cex2U.firstCols prop1Cex2V.firstCols (firstRows prop1Cex2M.firstCols)
        (firstRows prop1Cex2T.firstCols) ∧
      IsFlexibleProjectedSol prop1Cex2b (fun i : Fin 2 ↦ prop1Cex2Rinv i.castSucc)
        prop1Cex2U.firstCols (firstRows prop1Cex2M.firstCols) (firstRows prop1Cex2T.firstCols)
        prop1Cex2s1 ∧
      IsFlexibleGK2 prop1Cex2A prop1Cex2b prop1Cex2Rinv prop1Cex2U prop1Cex2V prop1Cex2M
        prop1Cex2T ∧
      (firstRows prop1Cex2T * prop1Cex2M + (firstRows prop1Cex2T * prop1Cex2M)ᵀ).PosDef ∧
      IsFlexibleProjectedSol prop1Cex2b prop1Cex2Rinv prop1Cex2U prop1Cex2M prop1Cex2T
        prop1Cex2s2 ∧
      |⟪nu, Delta.toEuclideanLin nu⟫_ℝ| < gbar2 prop1Cex2x1 - gbar2 x2 ∧
      g2 prop1Cex2x1 < g2 x2 ∧
      phi prop1Cex2x1 < phi x2 ∧
      f prop1Cex2x1 < f x2 := by
  intro x2 r1 r2 nu Delta gbar2 g2 phi f
  have hInit3 : ‖prop1Cex2b‖ • colVec prop1Cex2U 0 = prop1Cex2b := by
    rw [prop1Cex2_b_norm]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [prop1Cex2b, prop1Cex2U, colVec_ofLp_apply] <;> norm_num
  have hInit2 : ‖prop1Cex2b‖ • colVec prop1Cex2U.firstCols 0 = prop1Cex2b := by
    convert hInit3 using 2; apply WithLp.ofLp_injective 2; ext i
    simp [colVec_ofLp_apply, Matrix.firstCols_apply]
  have hV3 : prop1Cex2V.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; simp [prop1Cex2V]
  have hM3 : prop1Cex2M.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;>
      dsimp at hij <;> first | omega | simp [prop1Cex2M]
  have hM2 : (firstRows prop1Cex2M.firstCols).IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;>
      dsimp at hij <;> omega
  have hT3 : prop1Cex2T.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [prop1Cex2T]
  have hT2 : (firstRows prop1Cex2T.firstCols).BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) |
        simp [firstRows_apply, Matrix.firstCols_apply, prop1Cex2T]
  have hFGK2 : IsFlexibleGK2 prop1Cex2A prop1Cex2b (fun i : Fin 2 ↦ prop1Cex2Rinv i.castSucc)
      prop1Cex2U.firstCols prop1Cex2V.firstCols (firstRows prop1Cex2M.firstCols)
      (firstRows prop1Cex2T.firstCols) :=
    isFlexibleGK1_iff_isFlexibleGK2.mp ((isFlexibleGK1_def _ _ _ _ _ _ _).mpr
      ⟨hInit2, prop1Cex2_U2_unitary, prop1Cex2_V2_unitary, hM2, hT2, prop1Cex2_AV2,
        prop1Cex2_ATY2⟩)
  have hFGK3 : IsFlexibleGK2 prop1Cex2A prop1Cex2b prop1Cex2Rinv prop1Cex2U prop1Cex2V prop1Cex2M
      prop1Cex2T :=
    isFlexibleGK1_iff_isFlexibleGK2.mp ((isFlexibleGK1_def _ _ _ _ _ _ _).mpr
      ⟨hInit3, prop1Cex2_U3_unitary, hV3, hM3, hT3, prop1Cex2_AV3, prop1Cex2_ATY3⟩)
  have hPD3 :
      (firstRows prop1Cex2T * prop1Cex2M + (firstRows prop1Cex2T * prop1Cex2M)ᵀ).PosDef := by
    rw [prop1Cex2_H_eq]
    refine posDef_fin2_of_pos ?_ (by norm_num) (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hx2_val : x2 = WithLp.toLp 2
      ![21283002427228496972 / 198115446800029246425,
        659615312677808 / 28302206685718463775, 0] := by
    dsimp only [x2]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1Cex2V, prop1Cex2s2,
        Matrix.firstCols_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_two]
  have hr1_val : r1.ofLp = ![3 / 4, 99 / 20, -(3 / 4)] := by
    ext i; fin_cases i <;>
      simp [r1, toEuclideanLin, toLpLin_apply, prop1Cex2A, prop1Cex2x1, prop1Cex2b] <;> norm_num
  have hr2_val : r2.ofLp =
      ![862783875469971700 / 1132088267428738551,
        558251815686650907289 / 113208826742873855100,
        -(4365568935100073276 / 5660441337143692755)] := by
    ext i; fin_cases i <;>
      simp [r2, hx2_val, toEuclideanLin, toLpLin_apply, prop1Cex2A, prop1Cex2b] <;> norm_num
  have hnu_val : nu.ofLp = r2.ofLp - r1.ofLp := rfl
  have hErr : |⟪nu, Delta.toEuclideanLin nu⟫_ℝ| < 1 / 10000 := by
    have hQuad : ⟪nu, Delta.toEuclideanLin nu⟫_ℝ < 1 / 10000 ∧
        -(1 / 10000 : ℝ) < ⟪nu, Delta.toEuclideanLin nu⟫_ℝ := by
      dsimp only [Delta]
      rw [prop1Cex2_Delta_eq, inner_matrix_toEuclideanLin, Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, Matrix.of_apply, hnu_val, Pi.sub_apply]
      rw [hr1_val, hr2_val]; constructor <;> norm_num
    exact abs_lt.mpr ⟨hQuad.2, hQuad.1⟩
  have hgbar : (2 / 10000 : ℝ) < gbar2 prop1Cex2x1 - gbar2 x2 := by
    dsimp only [gbar2]; rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply,
      prop1Cex2_agg_eq, show prop1Cex2A.toEuclideanLin prop1Cex2x1 - prop1Cex2b = -r1 by simp [r1],
      show prop1Cex2A.toEuclideanLin x2 - prop1Cex2b = -r2 by simp [r2],
      map_neg, inner_neg_left, inner_neg_right, neg_neg,
      map_neg, inner_neg_left, inner_neg_right, neg_neg,
      inner_matrix_toEuclideanLin, inner_matrix_toEuclideanLin]
    simp only [Fin.sum_univ_three, Matrix.of_apply]
    rw [hr1_val, hr2_val]; norm_num
  have hg2_inc : g2 prop1Cex2x1 < g2 x2 := by
    dsimp only [g2]; rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply,
      show prop1Cex2Rinv (Fin.last 2) = prop1Cex2Rinv 2 from rfl, prop1Cex2_Rinv_two,
      show prop1Cex2A.toEuclideanLin prop1Cex2x1 - prop1Cex2b = -r1 by simp [r1],
      show prop1Cex2A.toEuclideanLin x2 - prop1Cex2b = -r2 by simp [r2],
      map_neg, inner_neg_left, inner_neg_right, neg_neg,
      map_neg, inner_neg_left, inner_neg_right, neg_neg,
      inner_diagonal_toEuclideanLin, inner_diagonal_toEuclideanLin]
    simp_rw [Fin.sum_univ_three]
    rw [hr1_val, hr2_val]; norm_num
  have hphi_x1 : phi prop1Cex2x1 = 151 / 20 := by
    dsimp only [phi]; rw [smoothedLpObjective_def, show prop1Cex2A.toEuclideanLin prop1Cex2x1 -
      prop1Cex2b = -r1 by simp [r1], Fin.sum_univ_three]
    simp only [PiLp.neg_apply, neg_sq]; rw [hr1_val]
    have h0 := rpow_half_of_sq_eq (u := 3 / 4) (r := 5 / 4) (by norm_num) (by norm_num)
    have h1 := rpow_half_of_sq_eq (u := 99 / 20) (r := 101 / 20) (by norm_num) (by norm_num)
    have h2 := rpow_half_of_sq_eq (u := -(3 / 4)) (r := 5 / 4) (by norm_num) (by norm_num)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h0, h1, h2]; norm_num
  have hphi_x2 : (151 / 20 : ℝ) < phi x2 := by
    dsimp only [phi]; rw [smoothedLpObjective_def, show prop1Cex2A.toEuclideanLin x2 -
      prop1Cex2b = -r2 by simp [r2], Fin.sum_univ_three]
    simp only [PiLp.neg_apply, neg_sq]; rw [hr2_val]
    have h0 := lt_rpow_half_of_sq_lt
      (u := 862783875469971700 / 1132088267428738551) (a := 12573 / 10000)
      (by norm_num) (by norm_num)
    have h1 := lt_rpow_half_of_sq_lt
      (u := 558251815686650907289 / 113208826742873855100) (a := 251577 / 50000)
      (by norm_num) (by norm_num)
    have h2 := lt_rpow_half_of_sq_lt
      (u := -(4365568935100073276 / 5660441337143692755)) (a := 25257 / 20000)
      (by norm_num) (by norm_num)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith
  have hg2_x1_eq : g2 prop1Cex2x1 = 11619 / 4040 := by
    dsimp only [g2]; rw [weightedQuadFunctional_apply,
      show prop1Cex2Rinv (Fin.last 2) = prop1Cex2Rinv 2 from rfl, prop1Cex2_Rinv_two,
      show prop1Cex2A.toEuclideanLin prop1Cex2x1 - prop1Cex2b = -r1 by simp [r1],
      map_neg, inner_neg_left, inner_neg_right, neg_neg,
      inner_diagonal_toEuclideanLin, Fin.sum_univ_three]
    rw [hr1_val]; norm_num
  have hf_x1 : f prop1Cex2x1 = 11619 / 4040 := by
    dsimp only [f]; rw [nonlinearWeightedObjective_def]
    exact hg2_x1_eq
  have hf_x2 : (11619 / 4040 : ℝ) < f x2 := by
    dsimp only [f]; rw [nonlinearWeightedObjective_eq_sum,
      show prop1Cex2A.toEuclideanLin x2 - prop1Cex2b = -r2 by simp [r2], Fin.sum_univ_three]
    simp only [PiLp.neg_apply, neg_sq]; rw [hr2_val]
    have h0 := inv_lt_rpow_neg_half_of_lt_sq
      (u := 862783875469971700 / 1132088267428738551) (a := 125731 / 100000)
      (by norm_num) (by norm_num)
    have h1 := inv_lt_rpow_neg_half_of_lt_sq
      (u := 558251815686650907289 / 113208826742873855100) (a := 100631 / 20000)
      (by norm_num) (by norm_num)
    have h2 := inv_lt_rpow_neg_half_of_lt_sq
      (u := -(4365568935100073276 / 5660441337143692755)) (a := 63143 / 50000)
      (by norm_num) (by norm_num)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; nlinarith
  refine ⟨hFGK2, prop1Cex2_sol1, hFGK3, hPD3, prop1Cex2_sol2, ?_, hg2_inc, ?_, ?_⟩
  · linarith
  · rw [hphi_x1]; exact hphi_x2
  · rw [hf_x1]; exact hf_x2

end Counterexample2

/-! ### 3. Intended-domain joint non-vacuity witness with nontrivial drift ($\Delta \ne 0$) -/

section JointNonVacuity

/-- Forward operator $A_{\mathrm{nv}} \in \mathbb{R}^{3 \times 3}$ for the intended-domain joint
non-vacuity witness. -/
def prop1JointA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![25, 0, 0], ![7, 1, 0], ![0, 1, 1]]

/-- Data vector $b_{\mathrm{nv}} = (24/7, 0, 0)^\top$. -/
noncomputable def prop1Jointb : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![24 / 7, 0, 0]

/-- Lower bidiagonal matrix $M_2 \in \mathbb{R}^{3 \times 2}$ for the joint non-vacuity witness. -/
def prop1JointM : Matrix (Fin 3) (Fin 2) ℝ :=
  Matrix.of ![![25, 0], ![7, 1], ![0, 1]]

/-- Upper triangular matrix $T_3 \in \mathbb{R}^{3 \times 3}$ for the joint non-vacuity witness. -/
def prop1JointT : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![7, 7, 0], ![0, 1, 1], ![0, 0, 1]]

/-- Step-$1$ APD iterate $x_1 = s_1 e_1 = (3/28, 0, 0)^\top$. -/
noncomputable def prop1Joints1 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![3 / 28]

/-- Step-$1$ iterate embedded in $\mathbb{R}^3$. -/
noncomputable def prop1Jointx1 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 / 28, 0, 0]

/-- Step-$2$ APD coefficient vector $s_2 = (16/133, -(8/19))^\top$. -/
noncomputable def prop1Joints2 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![16 / 133, -(8 / 19)]

/-- IRLS preconditioner sequence $R_1^{-1} = R_2^{-1} = R^{-1}(0)$, $R_3^{-1} = R^{-1}(x_1)$. -/
noncomputable def prop1JointRinv : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => irlsPrecMatrix prop1JointA prop1Jointb 1 1 0
  | 1 => irlsPrecMatrix prop1JointA prop1Jointb 1 1 0
  | 2 => irlsPrecMatrix prop1JointA prop1Jointb 1 1 prop1Jointx1

private lemma prop1Joint_Rinv_zero :
    prop1JointRinv 0 = Matrix.diagonal ![7 / 25, 1, 1] := by
  dsimp only [prop1JointRinv]; rw [irlsPrecMatrix_def]
  have hr : (prop1JointA.toEuclideanLin 0 - prop1Jointb).ofLp = ![-(24 / 7), 0, 0] := by
    ext r; fin_cases r <;> simp [prop1Jointb]
  congr 1; ext r; rw [irlsWeightEntry_def, hr]
  fin_cases r <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact rpow_neg_half_sq_eq (25 / 7) (by norm_num) (by norm_num) (by norm_num)
  · norm_num
  · norm_num

private lemma prop1Joint_Rinv_one :
    prop1JointRinv 1 = Matrix.diagonal ![7 / 25, 1, 1] := prop1Joint_Rinv_zero

private lemma prop1Joint_Rinv_two :
    prop1JointRinv 2 = Matrix.diagonal ![4 / 5, 4 / 5, 1] := by
  dsimp only [prop1JointRinv]
  have hr : (prop1JointA.toEuclideanLin prop1Jointx1 - prop1Jointb).ofLp =
      ![-(3 / 4), 3 / 4, 0] := by
    ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, prop1JointA, prop1Jointx1, prop1Jointb] <;> norm_num
  rw [irlsPrecMatrix_def]; congr 1; ext r; rw [irlsWeightEntry_def, hr]
  fin_cases r <;> dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  · exact rpow_neg_half_sq_eq (5 / 4) (by norm_num) (by norm_num) (by norm_num)
  · exact rpow_neg_half_sq_eq (5 / 4) (by norm_num) (by norm_num) (by norm_num)
  · norm_num

/-- Intended-domain joint non-vacuity witness (`k = 2`, `p = 1`, `τ = 1`, `x₀ = 0`):
all hypotheses of the repaired Proposition 1 (`smoothedLpObjective_lt_of_aggPrecMatrix_drop`) and
flexible solver theory hold jointly with **nontrivial preconditioner drift** ($\Delta \ne 0$),
step-1 and step-2 FGK/APD optimality, SPD projected Hessians, strict repaired drop condition
$\frac{1}{2}|r_1^\top \Delta r_1 - r_2^\top \Delta r_2| < \bar{g}^{(2)}(x_1) - \bar{g}^{(2)}(x_2)$,
and strict monotonicity $\Phi_{1,1}(x_2) < \Phi_{1,1}(x_1) < \Phi_{1,1}(0)$. -/
theorem prop1Joint_nonvacuity :
    let U3 : Matrix (Fin 3) (Fin 3) ℝ := 1
    let V3 : Matrix (Fin 3) (Fin 3) ℝ := 1
    let x2 := V3.firstCols.toEuclideanLin prop1Joints2
    let gbar2 := weightedQuadFunctional prop1JointA (aggPrecMatrix prop1JointRinv U3) prop1Jointb
    let phi := smoothedLpObjective prop1JointA prop1Jointb 1 1
    precDriftMatrix prop1JointRinv U3 ≠ 0 ∧
      IsFlexibleGK2 prop1JointA prop1Jointb (fun i : Fin 2 ↦ prop1JointRinv i.castSucc)
        U3.firstCols V3.firstCols (firstRows prop1JointM.firstCols)
        (firstRows prop1JointT.firstCols) ∧
      IsFlexibleProjectedSol prop1Jointb (fun i : Fin 2 ↦ prop1JointRinv i.castSucc)
        U3.firstCols (firstRows prop1JointM.firstCols) (firstRows prop1JointT.firstCols)
        prop1Joints1 ∧
      IsFlexibleGK2 prop1JointA prop1Jointb prop1JointRinv U3 V3 prop1JointM prop1JointT ∧
      (firstRows prop1JointT * prop1JointM + (firstRows prop1JointT * prop1JointM)ᵀ).PosDef ∧
      IsFlexibleProjectedSol prop1Jointb prop1JointRinv U3 prop1JointM prop1JointT prop1Joints2 ∧
      (1 / 2 : ℝ) *
          |⟪prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1,
              (precDriftMatrix prop1JointRinv U3).toEuclideanLin
                (prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1)⟫_ℝ -
            ⟪prop1Jointb - prop1JointA.toEuclideanLin x2,
              (precDriftMatrix prop1JointRinv U3).toEuclideanLin
                (prop1Jointb - prop1JointA.toEuclideanLin x2)⟫_ℝ| <
          gbar2 prop1Jointx1 - gbar2 x2 ∧
      phi x2 < phi prop1Jointx1 ∧
      phi prop1Jointx1 < phi 0 := by
  intro U3 V3 x2 gbar2 phi
  have hU3 : U3.IsUnitaryCols := by rw [Matrix.isUnitaryCols_iff]; simp [U3]
  have hU2 : U3.firstCols.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]; ext i j
    simp only [U3, Matrix.firstCols_apply, conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
      Matrix.transpose_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
  have hb : ‖prop1Jointb‖ = 24 / 7 :=
    norm_eq_of_dot_eq prop1Jointb (by norm_num)
      (by simp [prop1Jointb, Fin.sum_univ_three]; norm_num)
  have hInit3 : ‖prop1Jointb‖ • colVec U3 0 = prop1Jointb := by
    rw [hb]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [prop1Jointb, U3, colVec_ofLp_apply]
  have hInit2 : ‖prop1Jointb‖ • colVec U3.firstCols 0 = prop1Jointb := by
    convert hInit3 using 2; apply WithLp.ofLp_injective 2; ext i
    simp [colVec_ofLp_apply, Matrix.firstCols_apply]
  have hM3 : prop1JointM.IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;>
      dsimp at hij <;> first | omega | simp [prop1JointM]
  have hM2 : (firstRows prop1JointM.firstCols).IsRectUpperHessenberg := by
    rw [Matrix.isRectUpperHessenberg_iff]; intro i j hij; fin_cases i <;> fin_cases j <;>
      dsimp at hij <;> omega
  have hT3 : prop1JointT.BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) | simp [prop1JointT]
  have hT2 : (firstRows prop1JointT.firstCols).BlockTriangular id := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) |
        simp [firstRows_apply, Matrix.firstCols_apply, prop1JointT]
  have hAV3 : prop1JointA * V3.firstCols = U3 * prop1JointM := by
    ext i j
    simp only [prop1JointA, V3, U3, prop1JointM, Matrix.firstCols_apply, Matrix.mul_apply,
      Matrix.of_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_three, vec3_eq_ite]
    fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
  have hAV2 : prop1JointA * V3.firstCols.firstCols =
      U3.firstCols * firstRows prop1JointM.firstCols := by
    ext i j
    simp only [prop1JointA, V3, U3, prop1JointM, Matrix.firstCols_apply, firstRows_apply,
      Matrix.mul_apply, Matrix.of_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_three,
      Fin.sum_univ_two, vec3_eq_ite]
    fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
  have hagg3U : aggPrecMatrix prop1JointRinv U3 * U3 = precondCols prop1JointRinv U3 :=
    aggPrecMatrix_mul_eq_precondCols _ hU3
  have hagg2U : aggPrecMatrix (fun i : Fin 2 ↦ prop1JointRinv i.castSucc) U3.firstCols *
      U3.firstCols = precondCols (fun i : Fin 2 ↦ prop1JointRinv i.castSucc) U3.firstCols :=
    aggPrecMatrix_mul_eq_precondCols _ hU2
  have hATY3 : prop1JointAᵀ * (aggPrecMatrix prop1JointRinv U3 * U3) = V3 * prop1JointT := by
    have hR3 : ∀ c : Fin 3, prop1JointRinv c = Matrix.diagonal fun r : Fin 3 ↦
        if (c : ℕ) = 2 then (if (r : ℕ) = 2 then (1 : ℝ) else 4 / 5)
        else if (r : ℕ) = 0 then 7 / 25 else 1 := by
      intro c; rcases c with ⟨_ | _ | _ | c, hc⟩
      · rw [show (⟨0, hc⟩ : Fin 3) = 0 from rfl, prop1Joint_Rinv_zero]
        ext a b; simp only [Matrix.diagonal_apply, vec3_eq_ite]; fin_cases a <;> simp
      · rw [show (⟨1, hc⟩ : Fin 3) = 1 from rfl, prop1Joint_Rinv_one]
        ext a b; simp only [Matrix.diagonal_apply, vec3_eq_ite]; fin_cases a <;> simp
      · rw [show (⟨2, hc⟩ : Fin 3) = 2 from rfl, prop1Joint_Rinv_two]
        ext a b; simp only [Matrix.diagonal_apply, vec3_eq_ite]; fin_cases a <;> simp
      · omega
    rw [hagg3U]; ext i j
    simp only [prop1JointA, V3, U3, prop1JointT, precondCols_apply, hR3, Matrix.mulVec_diagonal,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, one_apply_eq_nat,
      Fin.sum_univ_three, vec3_eq_ite]
    fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
  have hATY2 : prop1JointAᵀ * (aggPrecMatrix (fun i : Fin 2 ↦ prop1JointRinv i.castSucc)
        U3.firstCols * U3.firstCols) = V3.firstCols * firstRows prop1JointT.firstCols := by
    rw [hagg2U]; ext i j
    have hR : ∀ c : Fin 2, prop1JointRinv c.castSucc = Matrix.diagonal ![7 / 25, 1, 1] := by
      intro c; fin_cases c
      · exact prop1Joint_Rinv_zero
      · exact prop1Joint_Rinv_one
    simp only [prop1JointA, V3, U3, prop1JointT, Matrix.firstCols_apply, firstRows_apply,
      precondCols_apply, hR, Matrix.mulVec_diagonal, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_three, Fin.sum_univ_two,
      vec3_eq_ite]
    fin_cases i <;> fin_cases j <;> dsimp <;> norm_num
  have hFGK2 : IsFlexibleGK2 prop1JointA prop1Jointb (fun i : Fin 2 ↦ prop1JointRinv i.castSucc)
      U3.firstCols V3.firstCols (firstRows prop1JointM.firstCols)
      (firstRows prop1JointT.firstCols) :=
    isFlexibleGK1_iff_isFlexibleGK2.mp ((isFlexibleGK1_def _ _ _ _ _ _ _).mpr
      ⟨hInit2, hU2, hU2, hM2, hT2, hAV2, by simpa [hagg2U] using hATY2⟩)
  have hFGK3 : IsFlexibleGK2 prop1JointA prop1Jointb prop1JointRinv U3 V3 prop1JointM
      prop1JointT :=
    isFlexibleGK1_iff_isFlexibleGK2.mp ((isFlexibleGK1_def _ _ _ _ _ _ _).mpr
      ⟨hInit3, hU3, hU3, hM3, hT3, hAV3, by simpa [hagg3U] using hATY3⟩)
  have hSol1 : IsFlexibleProjectedSol prop1Jointb (fun i : Fin 2 ↦ prop1JointRinv i.castSucc)
      U3.firstCols (firstRows prop1JointM.firstCols) (firstRows prop1JointT.firstCols)
      prop1Joints1 := by
    rw [isFlexibleProjectedSol_def, hb]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i
    simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1JointT, prop1JointM,
      prop1Joints1, prop1Jointb, U3, prop1Joint_Rinv_zero, prop1Joint_Rinv_one, Matrix.mul_apply,
      one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_two, Fin.sum_univ_three]
    norm_num
  have hPD3 :
      (firstRows prop1JointT * prop1JointM + (firstRows prop1JointT * prop1JointM)ᵀ).PosDef := by
    have hHeq : firstRows prop1JointT * prop1JointM + (firstRows prop1JointT * prop1JointM)ᵀ =
        Matrix.of ![![448, 14], ![14, 4]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [firstRows_apply, prop1JointT, prop1JointM, Matrix.mul_apply, Fin.sum_univ_three] <;>
        norm_num
    rw [hHeq]; refine posDef_fin2_of_pos ?_ (by norm_num) (by norm_num)
    ext i j; fin_cases i <;> fin_cases j <;> norm_num
  have hSol2 : IsFlexibleProjectedSol prop1Jointb prop1JointRinv U3 prop1JointM prop1JointT
      prop1Joints2 := by
    rw [isFlexibleProjectedSol_def, hb]
    apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, prop1JointT, prop1JointM,
        prop1Joints2, prop1Jointb, U3, prop1Joint_Rinv_zero, prop1Joint_Rinv_one,
        prop1Joint_Rinv_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three] <;>
      norm_num
  have hDelta_eq : precDriftMatrix prop1JointRinv U3 = Matrix.diagonal ![-(13 / 25), 1 / 5, 0] := by
    ext r c; rw [precDriftMatrix_eq_sum_init, Matrix.sum_apply, Fin.sum_univ_two]
    simp only [precErrorMatrix_def, Matrix.sub_mul, Fin.castSucc_zero, fin2_castSucc_one, fin3_last]
    rw [prop1Joint_Rinv_zero, prop1Joint_Rinv_one, prop1Joint_Rinv_two]
    simp only [Matrix.sub_apply, diagonal_mul_vecMulVec_apply]
    fin_cases r <;> fin_cases c <;>
      simp [U3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
      norm_num
  have hDelta_ne : precDriftMatrix prop1JointRinv U3 ≠ 0 := by
    intro h0; have h00 := congrFun (congrFun h0 0) 0
    rw [hDelta_eq] at h00; simp at h00
  have hagg_eq : aggPrecMatrix prop1JointRinv U3 = Matrix.diagonal ![7 / 25, 1, 1] := by
    ext r c; rw [aggPrecMatrix_def, Matrix.sum_apply, Fin.sum_univ_three]
    rw [prop1Joint_Rinv_zero, prop1Joint_Rinv_one, prop1Joint_Rinv_two,
      diagonal_mul_vecMulVec_apply, diagonal_mul_vecMulVec_apply, diagonal_mul_vecMulVec_apply]
    fin_cases r <;> fin_cases c <;>
      simp [U3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hx2_val : x2 = WithLp.toLp 2 ![16 / 133, -(8 / 19), 0] := by
    dsimp only [x2]; apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, V3, prop1Joints2,
        Matrix.firstCols_apply, one_apply_eq_nat, Fin.val_castSucc, Fin.sum_univ_two]
  have hr1_val : (prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1).ofLp =
      ![3 / 4, -(3 / 4), 0] := by
    ext i; fin_cases i <;>
      simp [toEuclideanLin, toLpLin_apply, prop1JointA, prop1Jointx1, prop1Jointb] <;> norm_num
  have hr2_val : (prop1Jointb - prop1JointA.toEuclideanLin x2).ofLp =
      ![8 / 19, -(8 / 19), 8 / 19] := by
    ext i; fin_cases i <;>
      simp [hx2_val, toEuclideanLin, toLpLin_apply, prop1JointA, prop1Jointb] <;> norm_num
  have hDrop : (1 / 2 : ℝ) *
      |⟪prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1,
          (precDriftMatrix prop1JointRinv U3).toEuclideanLin
            (prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1)⟫_ℝ -
        ⟪prop1Jointb - prop1JointA.toEuclideanLin x2,
          (precDriftMatrix prop1JointRinv U3).toEuclideanLin
            (prop1Jointb - prop1JointA.toEuclideanLin x2)⟫_ℝ| <
      gbar2 prop1Jointx1 - gbar2 x2 := by
    have hL : ⟪prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1,
          (precDriftMatrix prop1JointRinv U3).toEuclideanLin
            (prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1)⟫_ℝ -
        ⟪prop1Jointb - prop1JointA.toEuclideanLin x2,
          (precDriftMatrix prop1JointRinv U3).toEuclideanLin
            (prop1Jointb - prop1JointA.toEuclideanLin x2)⟫_ℝ = -(89 / 722) := by
      rw [hDelta_eq, inner_diagonal_toEuclideanLin, inner_diagonal_toEuclideanLin]
      simp_rw [Fin.sum_univ_three]
      rw [hr1_val, hr2_val]; norm_num
    have hR : gbar2 prop1Jointx1 - gbar2 x2 = 3 / 19 := by
      dsimp only [gbar2]; rw [weightedQuadFunctional_apply, weightedQuadFunctional_apply, hagg_eq,
        show prop1JointA.toEuclideanLin prop1Jointx1 - prop1Jointb =
          -(prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1) by abel,
        show prop1JointA.toEuclideanLin x2 - prop1Jointb =
          -(prop1Jointb - prop1JointA.toEuclideanLin x2) by abel,
        map_neg, inner_neg_left, inner_neg_right, neg_neg,
        map_neg, inner_neg_left, inner_neg_right, neg_neg,
        inner_diagonal_toEuclideanLin, inner_diagonal_toEuclideanLin]
      simp_rw [Fin.sum_univ_three]
      rw [hr1_val, hr2_val]; norm_num
    rw [hL, hR]; norm_num
  have hphi_0 : phi 0 = 39 / 7 := by
    dsimp only [phi]; rw [smoothedLpObjective_def, Fin.sum_univ_three]
    have hr0 : (prop1JointA.toEuclideanLin 0 - prop1Jointb).ofLp = ![-(24 / 7), 0, 0] := by
      ext r; fin_cases r <;> simp [prop1Jointb]
    rw [hr0]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have h0 := rpow_half_of_sq_eq (u := -(24 / 7)) (r := 25 / 7) (by norm_num) (by norm_num)
    rw [h0]; norm_num
  have hphi_1 : phi prop1Jointx1 = 7 / 2 := by
    dsimp only [phi]; rw [smoothedLpObjective_def, Fin.sum_univ_three,
      show prop1JointA.toEuclideanLin prop1Jointx1 - prop1Jointb =
        -(prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1) by abel]
    simp only [PiLp.neg_apply, neg_sq]; rw [hr1_val]
    have h0 := rpow_half_of_sq_eq (u := 3 / 4) (r := 5 / 4) (by norm_num) (by norm_num)
    have h1 := rpow_half_of_sq_eq (u := -(3 / 4)) (r := 5 / 4) (by norm_num) (by norm_num)
    dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [h0, h1]; norm_num
  have hphi_2 : phi x2 < 7 / 2 := by
    have hDrop' : (1 / 2 : ℝ) *
        |⟪(prop1Jointb - prop1JointA.toEuclideanLin 0) - prop1JointA.toEuclideanLin prop1Jointx1,
            (precDriftMatrix prop1JointRinv U3).toEuclideanLin
              ((prop1Jointb - prop1JointA.toEuclideanLin 0) -
                prop1JointA.toEuclideanLin prop1Jointx1)⟫_ℝ -
          ⟪(prop1Jointb - prop1JointA.toEuclideanLin 0) - prop1JointA.toEuclideanLin x2,
            (precDriftMatrix prop1JointRinv U3).toEuclideanLin
              ((prop1Jointb - prop1JointA.toEuclideanLin 0) - prop1JointA.toEuclideanLin x2)⟫_ℝ| <
        weightedQuadFunctional prop1JointA (aggPrecMatrix prop1JointRinv U3)
            (prop1Jointb - prop1JointA.toEuclideanLin 0) prop1Jointx1 -
          weightedQuadFunctional prop1JointA (aggPrecMatrix prop1JointRinv U3)
            (prop1Jointb - prop1JointA.toEuclideanLin 0) x2 := by
      simpa only [map_zero, sub_zero] using hDrop
    have hmono := (smoothedLpObjective_lt_of_aggPrecMatrix_drop (p := (1 : ℝ)) (τ := (1 : ℝ))
      prop1JointA prop1Jointb 0 (by norm_num) (by norm_num) (by norm_num) prop1JointRinv hU3
      (by simp [prop1JointRinv])
      (mem_colRange_iff.mpr ⟨prop1Jointb - prop1JointA.toEuclideanLin prop1Jointx1, by simp [U3]⟩)
      (mem_colRange_iff.mpr ⟨prop1Jointb - prop1JointA.toEuclideanLin x2, by simp [U3]⟩)
      hDrop').2
    rw [zero_add, zero_add] at hmono
    exact hphi_1 ▸ hmono
  refine ⟨hDelta_ne, hFGK2, hSol1, hFGK3, hPD3, hSol2, hDrop, ?_, ?_⟩
  · rw [hphi_1]; exact hphi_2
  · rw [hphi_1, hphi_0]; norm_num

end JointNonVacuity

end Papers.arxiv_2510_18865
