module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Petit, Geertrui Van de Voorde,
   "On certain blocking sets and the minimum weight of the code of generalised polygons",
   arXiv:2511.07697 (v1), https://arxiv.org/abs/2511.07697v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_07697.WeakPolygonOrder
public import PaperLib.Geometry.GeneralizedPolygon.FeitHigman
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.NumberTheory.Niven
import Mathlib.LinearAlgebra.Trace

/-!
# Odd-Gonality Feit–Higman Theorem and Spectral Helpers

Foundational spectral machinery supporting Theorem 1 (`feitHigman_weak`) and Theorem 2
(`higman_haemersRoos_thick`) in `ParameterBounds.lean` under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

- Chebyshev polynomials of the second kind (`chebU`), Cassini and algebraic derivative identities,
  Christoffel–Darboux spectral idempotent integrality (`exists_nat_trace_of_idempotent_poly`,
  `trace_eq_card_of_poly_sum`), and positive-semidefinite Hadamard trace inequalities
  (`posSemidef_of_symm_sq_eq_smul`, `eval_nonneg_of_hadamard_posSemidef`).
- Odd-gonality Feit–Higman theorem (`feitHigman_odd`): any finite weak generalised `n`-gon of
  order `(s, t)` with `Odd n` and `1 < s` satisfies `n = 3`, `s = t`, and admits a
  `ProjectivePlane` structure (building on `order_eq_of_odd_gonality` from
  `WeakPolygonOrder.lean`).

## Main declarations

- `Papers.arxiv_2511_07697.chebU`, `Papers.arxiv_2511_07697.feitHigman_odd`

## Source correspondence

- `main.tex` (`arXiv:2511.07697v1`, Theorem 1, lines 139–149):
  case `(ii)`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_07697

open Configuration
open scoped Matrix

/-! ### Section 2: Chebyshev Polynomials and Christoffel–Darboux Spectral Integrality -/

section ChebyshevAndSpectral

/-- Shifted Chebyshev polynomials of the second kind `U_j(X - a)` with recurrence parameter `D`. -/
@[expose] noncomputable def chebU (a D : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X - Polynomial.C a
  | j + 2 => (Polynomial.X - Polynomial.C a) * chebU a D (j + 1) - Polynomial.C D * chebU a D j

/-- Base case `chebU a D 0 = 1`. -/
@[simp]
lemma chebU_zero (a D : ℝ) : chebU a D 0 = 1 := rfl

/-- Linear case `chebU a D 1 = X - C a`. -/
@[simp]
lemma chebU_one (a D : ℝ) : chebU a D 1 = Polynomial.X - Polynomial.C a := rfl

/-- Three-term recurrence for `chebU`. -/
lemma chebU_succ_succ (a D : ℝ) (j : ℕ) :
    chebU a D (j + 2) =
      (Polynomial.X - Polynomial.C a) * chebU a D (j + 1) - Polynomial.C D * chebU a D j := rfl

/-- Cassini identity `U_{j+1}^2 - U_{j+2} U_j = D^{j+1}`. -/
lemma chebU_cassini (a D : ℝ) : ∀ j : ℕ,
    chebU a D (j + 1) ^ 2 - chebU a D (j + 2) * chebU a D j = Polynomial.C (D ^ (j + 1))
  | 0 => by rw [chebU_succ_succ, chebU_zero, chebU_one]; simp only [map_pow]; ring
  | j + 1 => by
    have ih := chebU_cassini a D j
    have h1 : chebU a D (j + 2) ^ 2 - chebU a D (j + 3) * chebU a D (j + 1) =
        Polynomial.C D * (chebU a D (j + 1) ^ 2 - chebU a D (j + 2) * chebU a D j) := by
      have h2 := chebU_succ_succ a D j
      have h3 := chebU_succ_succ a D (j + 1)
      have hsub : chebU a D (j + 2) - (Polynomial.X - Polynomial.C a) * chebU a D (j + 1) =
          -Polynomial.C D * chebU a D j := by rw [h2]; ring
      calc chebU a D (j + 2) ^ 2 - chebU a D (j + 3) * chebU a D (j + 1)
          = chebU a D (j + 2) ^ 2 -
              ((Polynomial.X - Polynomial.C a) * chebU a D (j + 2) -
                Polynomial.C D * chebU a D (j + 1)) * chebU a D (j + 1) := by rw [h3]
        _ = chebU a D (j + 2) * (chebU a D (j + 2) -
              (Polynomial.X - Polynomial.C a) * chebU a D (j + 1)) +
              Polynomial.C D * chebU a D (j + 1) ^ 2 := by ring
        _ = chebU a D (j + 2) * (-Polynomial.C D * chebU a D j) +
              Polynomial.C D * chebU a D (j + 1) ^ 2 := by rw [hsub]
        _ = Polynomial.C D * (chebU a D (j + 1) ^ 2 - chebU a D (j + 2) * chebU a D j) := by ring
    rw [show chebU a D (j + 1 + 1) ^ 2 - chebU a D (j + 1 + 2) * chebU a D (j + 1) =
        chebU a D (j + 2) ^ 2 - chebU a D (j + 3) * chebU a D (j + 1) from rfl,
      h1, ih, ← map_mul, show D * D ^ (j + 1) = D ^ (j + 1 + 1) by ring]

/-- Algebraic derivative identity `((X - a)^2 - 4 D) U_j' = 2(j+1) U_{j+1} - (j+2)(X - a) U_j`.
-/
lemma chebU_deriv_id (a D : ℝ) : ∀ j : ℕ,
    ((Polynomial.X - Polynomial.C a) ^ 2 - Polynomial.C (4 * D)) *
        (Polynomial.derivative (chebU a D j)) =
      Polynomial.C (2 * (j + 1 : ℝ)) * chebU a D (j + 1) -
        Polynomial.C ((j + 2 : ℝ)) * (Polynomial.X - Polynomial.C a) * chebU a D j
  | 0 => by
    rw [chebU_zero, chebU_one, Polynomial.derivative_one, mul_zero]
    simp only [Nat.cast_zero, zero_add, mul_one, map_ofNat]; ring
  | 1 => by
    rw [chebU_one, chebU_succ_succ, chebU_one, chebU_zero, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one]
    simp only [Nat.cast_one, show (1 + 1 : ℝ) = 2 by norm_num,
      show (1 + 2 : ℝ) = 3 by norm_num, map_ofNat, map_mul]; ring
  | j + 2 => by
    have ih0 := chebU_deriv_id a D j; have ih1 := chebU_deriv_id a D (j + 1)
    let Y := Polynomial.X - Polynomial.C a
    have hY' : Polynomial.derivative Y = 1 := by
      dsimp [Y]; simp [Polynomial.derivative_sub, Polynomial.derivative_X, Polynomial.derivative_C]
    have hderiv : Polynomial.derivative (chebU a D (j + 2)) =
        chebU a D (j + 1) + Y * Polynomial.derivative (chebU a D (j + 1)) -
          Polynomial.C D * Polynomial.derivative (chebU a D j) := by
      change Polynomial.derivative (Y * chebU a D (j + 1) - Polynomial.C D * chebU a D j) = _
      rw [Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_mul,
        hY', one_mul, Polynomial.derivative_C, zero_mul, zero_add]
    have hrec1 : Polynomial.C D * chebU a D j = Y * chebU a D (j + 1) - chebU a D (j + 2) := by
      change Polynomial.C D * chebU a D j =
        (Polynomial.X - Polynomial.C a) * chebU a D (j + 1) - chebU a D (j + 2)
      rw [chebU_succ_succ a D j]; ring
    have hrec2 : chebU a D (j + 3) = Y * chebU a D (j + 2) - Polynomial.C D * chebU a D (j + 1) :=
      rfl
    change (Y ^ 2 - Polynomial.C (4 * D)) * Polynomial.derivative (chebU a D (j + 2)) =
      Polynomial.C (2 * ((j + 2 : ℕ) + 1 : ℝ)) * chebU a D (j + 3) -
        Polynomial.C (((j + 2 : ℕ) + 2 : ℝ)) * Y * chebU a D (j + 2)
    rw [hderiv, mul_sub, mul_add]
    have hA : (Y ^ 2 - Polynomial.C (4 * D)) * (Y * Polynomial.derivative (chebU a D (j + 1))) =
        Y * (Polynomial.C (2 * ((j + 1 : ℕ) + 1 : ℝ)) * chebU a D (j + 2) -
          Polynomial.C (((j + 1 : ℕ) + 2 : ℝ)) * Y * chebU a D (j + 1)) := by
      rw [mul_left_comm]; exact congrArg (Y * ·) ih1
    have hB :
        (Y ^ 2 - Polynomial.C (4 * D)) * (Polynomial.C D * Polynomial.derivative (chebU a D j)) =
        Polynomial.C D * (Polynomial.C (2 * (j + 1 : ℝ)) * chebU a D (j + 1) -
          Polynomial.C ((j + 2 : ℝ)) * Y * chebU a D j) := by
      rw [mul_left_comm]; exact congrArg (Polynomial.C D * ·) ih0
    rw [hA, hB, hrec2]
    have hLHS : (Y ^ 2 - Polynomial.C (4 * D)) * chebU a D (j + 1) +
          Y * (Polynomial.C (2 * ((j + 1 : ℕ) + 1 : ℝ)) * chebU a D (j + 2) -
            Polynomial.C (((j + 1 : ℕ) + 2 : ℝ)) * Y * chebU a D (j + 1)) -
          Polynomial.C D * (Polynomial.C (2 * (j + 1 : ℝ)) * chebU a D (j + 1) -
            Polynomial.C ((j + 2 : ℝ)) * Y * chebU a D j) =
        (Y ^ 2 - Polynomial.C (4 * D)) * chebU a D (j + 1) +
          Y * (Polynomial.C (2 * ((j + 1 : ℕ) + 1 : ℝ)) * chebU a D (j + 2) -
            Polynomial.C (((j + 1 : ℕ) + 2 : ℝ)) * Y * chebU a D (j + 1)) -
          (Polynomial.C D * (Polynomial.C (2 * (j + 1 : ℝ)) * chebU a D (j + 1)) -
            Polynomial.C ((j + 2 : ℝ)) * Y * (Polynomial.C D * chebU a D j)) := by ring
    rw [hLHS, hrec1]; push_cast; simp only [map_add, map_mul, map_ofNat, map_one]; ring

/-- Trigonometric evaluation `chebU a D j (a + 2 √D cos θ) * sin θ = √D^j sin ((j + 1) θ)`. -/
lemma chebU_eval_cos (a D : ℝ) (hD : 0 ≤ D) (θ : ℝ) :
    ∀ j : ℕ, (chebU a D j).eval (a + 2 * Real.sqrt D * Real.cos θ) * Real.sin θ =
      Real.sqrt D ^ j * Real.sin ((j + 1 : ℕ) * θ)
  | 0 => by simp
  | 1 => by
    rw [chebU_one, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    simp only [pow_one, add_sub_cancel_left]
    rw [show (2 : ℝ) * Real.sqrt D * Real.cos θ * Real.sin θ =
        Real.sqrt D * (2 * Real.sin θ * Real.cos θ) by ring,
      ← Real.sin_two_mul]
    ring_nf
  | j + 2 => by
    have ih0 := chebU_eval_cos a D hD θ j
    have ih1 := chebU_eval_cos a D hD θ (j + 1)
    rw [chebU_succ_succ, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C]
    rw [add_sub_cancel_left, sub_mul, mul_assoc _ _ (Real.sin θ), ih1,
      mul_assoc D _ (Real.sin θ), ih0]
    have hsin : 2 * Real.cos θ * Real.sin ((j + 2 : ℕ) * θ) - Real.sin ((j + 1 : ℕ) * θ) =
        Real.sin ((j + 3 : ℕ) * θ) := by
      have ha : Real.sin (((j + 2 : ℕ) * θ) + θ) =
          Real.sin ((j + 2 : ℕ) * θ) * Real.cos θ +
            Real.cos ((j + 2 : ℕ) * θ) * Real.sin θ := Real.sin_add _ _
      have hb : Real.sin (((j + 2 : ℕ) * θ) - θ) =
          Real.sin ((j + 2 : ℕ) * θ) * Real.cos θ -
            Real.cos ((j + 2 : ℕ) * θ) * Real.sin θ := Real.sin_sub _ _
      have h1 : ((j + 2 : ℕ) : ℝ) * θ + θ = ((j + 3 : ℕ) : ℝ) * θ := by push_cast; ring
      have h2 : ((j + 2 : ℕ) : ℝ) * θ - θ = ((j + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [h1] at ha; rw [h2] at hb; linarith
    calc 2 * Real.sqrt D * Real.cos θ * (Real.sqrt D ^ (j + 1) * Real.sin ((j + 2 : ℕ) * θ)) -
          D * (Real.sqrt D ^ j * Real.sin ((j + 1 : ℕ) * θ))
        = Real.sqrt D ^ 2 * Real.sqrt D ^ j *
            (2 * Real.cos θ * Real.sin ((j + 2 : ℕ) * θ)) -
          D * Real.sqrt D ^ j * Real.sin ((j + 1 : ℕ) * θ) := by ring
      _ = D * Real.sqrt D ^ j *
            (2 * Real.cos θ * Real.sin ((j + 2 : ℕ) * θ) - Real.sin ((j + 1 : ℕ) * θ)) := by
          rw [Real.sq_sqrt hD]; ring
      _ = Real.sqrt D ^ (j + 2) * Real.sin ((j + 3 : ℕ) * θ) := by
          rw [hsin, show Real.sqrt D ^ (j + 2) = Real.sqrt D ^ 2 * Real.sqrt D ^ j by ring,
            Real.sq_sqrt hD]

/-- For `1 ≤ k < m`, `a + 2 √D cos (k π / m)` is a root of `chebU a D (m - 1)`. -/
lemma chebU_eval_cos_root (a D : ℝ) (hD : 0 ≤ D) {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (chebU a D (m - 1)).eval (a + 2 * Real.sqrt D * Real.cos ((k : ℝ) * Real.pi / m)) = 0 := by
  have hm0 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hθ_pos : 0 < (k : ℝ) * Real.pi / m := div_pos (mul_pos hk0 Real.pi_pos) hm0
  have hθ_lt : (k : ℝ) * Real.pi / m < Real.pi := by
    rw [div_lt_iff₀ hm0, mul_comm Real.pi (m : ℝ)]
    exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hkm) Real.pi_pos
  have hsin_ne : Real.sin ((k : ℝ) * Real.pi / m) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt).ne'
  have hev := chebU_eval_cos a D hD ((k : ℝ) * Real.pi / m) (m - 1)
  have hang : ((m - 1 + 1 : ℕ) : ℝ) * ((k : ℝ) * Real.pi / m) = (k : ℝ) * Real.pi := by
    rw [Nat.sub_add_cancel (by omega)]; field_simp
  rw [hang, Real.sin_nat_mul_pi, mul_zero] at hev
  exact (mul_eq_zero.mp hev).resolve_right hsin_ne

/-- Matrix `aeval` of a constant polynomial `C c` equals `c • 1`. -/
lemma aeval_C_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) (c : ℝ) :
    Polynomial.aeval (R := ℝ) A (Polynomial.C c) = c • 1 :=
  (Polynomial.aeval_C A c).trans (Algebra.algebraMap_eq_smul_one c)

/-- Polynomial evaluation preserves matrix symmetry. -/
lemma transpose_aeval {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hAsym : Aᵀ = A) (P : Polynomial ℝ) :
    (Polynomial.aeval (R := ℝ) A P)ᵀ = Polynomial.aeval (R := ℝ) A P := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Matrix.transpose_add, hp, hq]
  | monomial n c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      aeval_C_smul, smul_mul_assoc, one_mul, Matrix.transpose_smul, Matrix.transpose_pow, hAsym]

/-- If `(X - C r) * F = C α * ann` and `ann(A) = 0`, then `Q(A) * F(A) = Q(r) • F(A)`. -/
lemma aeval_mul_of_ann {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {ann F : Polynomial ℝ} {r α : ℝ}
    (hvanish : Polynomial.aeval (R := ℝ) A ann = 0)
    (hCD : (Polynomial.X - Polynomial.C r) * F = Polynomial.C α * ann) (Q : Polynomial ℝ) :
    Polynomial.aeval (R := ℝ) A Q * Polynomial.aeval (R := ℝ) A F =
      (Q.eval r) • Polynomial.aeval (R := ℝ) A F := by
  have hAF : A * Polynomial.aeval (R := ℝ) A F = r • Polynomial.aeval (R := ℝ) A F := by
    have h0 := congrArg (Polynomial.aeval (R := ℝ) A) hCD
    simp only [map_mul, map_sub, Polynomial.aeval_X, aeval_C_smul, smul_mul_assoc, one_mul,
      hvanish, smul_zero, sub_mul] at h0
    exact sub_eq_zero.mp h0
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, add_mul, Polynomial.eval_add, add_smul, hp, hq]
  | monomial n c =>
    have hpow : ∀ k : ℕ, A ^ k * Polynomial.aeval (R := ℝ) A F =
        (r ^ k) • Polynomial.aeval (R := ℝ) A F := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, mul_assoc, hAF, mul_smul_comm, ih, smul_smul, pow_succ']
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_X,
      aeval_C_smul, smul_mul_assoc, one_mul, hpow, smul_smul, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- When `(X - C r) * F = C α * ann`, `ann(A) = 0`, and `F.eval r ≠ 0`, the trace of `F(A)` is a
natural-number multiple `m * F.eval r`. -/
lemma exists_nat_trace_of_idempotent_poly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {ann F : Polynomial ℝ} {r α : ℝ}
    (hvanish : Polynomial.aeval (R := ℝ) A ann = 0)
    (hCD : (Polynomial.X - Polynomial.C r) * F = Polynomial.C α * ann)
    (hFr : F.eval r ≠ 0) :
    ∃ m : ℕ, (Polynomial.aeval (R := ℝ) A F).trace = (m : ℝ) * F.eval r := by
  classical
  let M := Polynomial.aeval (R := ℝ) A F
  have hM2 : M * M = F.eval r • M := aeval_mul_of_ann hvanish hCD F
  let E : Matrix ι ι ℝ := (F.eval r)⁻¹ • M
  have hE : IsIdempotentElem E := by
    rw [isIdempotentElem_iff]
    simp only [E, smul_mul_assoc, mul_smul_comm, hM2, smul_smul]
    rw [show (F.eval r)⁻¹ * ((F.eval r)⁻¹ * F.eval r) = (F.eval r)⁻¹ by
      rw [inv_mul_cancel₀ hFr, mul_one]]
  have he : IsIdempotentElem E.toLin' := by
    rw [isIdempotentElem_iff, Module.End.mul_eq_comp, ← Matrix.toLin'_mul, hE.eq]
  refine ⟨Module.finrank ℝ (LinearMap.range E.toLin'), ?_⟩
  have hE_tr : E.trace = (Module.finrank ℝ (LinearMap.range E.toLin') : ℝ) :=
    (Matrix.trace_toLin'_eq E).symm.trans
      ((LinearMap.isProj_range_iff_isIdempotentElem E.toLin').mpr he).trace
  have hM_eq : M = F.eval r • E := by
    simp only [E, smul_smul, mul_inv_cancel₀ hFr, one_smul]
  change M.trace = _
  rw [hM_eq, Matrix.trace_smul, hE_tr, smul_eq_mul, mul_comm]

/-- Trace of a polynomial combination `∑ c_j v_j(A)` when `c 0 = 1`, `v 0 = 1`, and `v_j(A)` is
traceless for `1 ≤ j ≤ m`. -/
lemma trace_eq_card_of_poly_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {m : ℕ} {v : ℕ → Polynomial ℝ} {c : ℕ → ℝ}
    (hc0 : c 0 = 1) (hv0 : v 0 = 1)
    (htr : ∀ j, 1 ≤ j → j ≤ m → (Polynomial.aeval (R := ℝ) A (v j)).trace = 0) :
    (Polynomial.aeval (R := ℝ) A (∑ j ∈ Finset.range (m + 1), Polynomial.C (c j) * v j)).trace =
      (Fintype.card ι : ℝ) := by
  rw [map_sum, Matrix.trace_sum, Finset.sum_range_succ']
  simp only [map_mul, aeval_C_smul, smul_mul_assoc, one_mul, Matrix.trace_smul, smul_eq_mul,
    hv0, map_one, Matrix.trace_one, hc0, one_mul]
  have h0 : ∑ k ∈ Finset.range m, c (k + 1) * (Polynomial.aeval (R := ℝ) A (v (k + 1))).trace =
      0 := Finset.sum_eq_zero fun k hk ↦ by
    rw [htr (k + 1) (by omega) (by have := Finset.mem_range.mp hk; omega), mul_zero]
  rw [h0, zero_add]

/-- A real symmetric matrix satisfying `M * M = c • M` with `0 < c` is positive semidefinite. -/
lemma posSemidef_of_symm_sq_eq_smul {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hMsym : Mᵀ = M) {c : ℝ} (hc : 0 < c) (hM2 : M * M = c • M) :
    M.PosSemidef := by
  have hpos : (Mᴴ * M).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self M
  have hM_eq : M = c⁻¹ • (Mᴴ * M) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hMsym, hM2, smul_smul,
      inv_mul_cancel₀ hc.ne', one_smul]
  rw [hM_eq]
  exact hpos.smul (inv_nonneg.mpr hc.le)

/-- Any positive semidefinite polynomial `H = pH(A)` evaluates nonnegatively on every eigenvalue `r`
whose eigenprojector `F(A)` has `0 < F.eval r` and `0 < (F(A)).trace`. -/
lemma eval_nonneg_of_hadamard_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A H : Matrix ι ι ℝ} {pH ann F : Polynomial ℝ} {r α : ℝ}
    (hH_psd : H.PosSemidef) (hH_eq : H = Polynomial.aeval (R := ℝ) A pH)
    (hAsym : Aᵀ = A) (hvanish : Polynomial.aeval (R := ℝ) A ann = 0)
    (hCD : (Polynomial.X - Polynomial.C r) * F = Polynomial.C α * ann)
    (hFr : 0 < F.eval r) (hFtr : 0 < (Polynomial.aeval (R := ℝ) A F).trace) :
    0 ≤ pH.eval r := by
  let M := Polynomial.aeval (R := ℝ) A F
  have hMsym : Mᵀ = M := transpose_aeval hAsym F
  have hM2 : M * M = F.eval r • M := aeval_mul_of_ann hvanish hCD F
  have hHM : H * M = pH.eval r • M := hH_eq ▸ aeval_mul_of_ann hvanish hCD pH
  have hpsd_quad : (M * H * Mᴴ).PosSemidef := hH_psd.mul_mul_conjTranspose_same M
  have htr_nonneg : 0 ≤ (M * H * Mᴴ).trace := hpsd_quad.trace_nonneg
  have hquad_eq : M * H * Mᴴ = (pH.eval r * F.eval r) • M := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hMsym, mul_assoc, hHM, mul_smul_comm, hM2,
      smul_smul]
  rw [hquad_eq, Matrix.trace_smul, smul_eq_mul, mul_assoc] at htr_nonneg
  exact nonneg_of_mul_nonneg_left htr_nonneg (mul_pos hFr hFtr)

end ChebyshevAndSpectral

/-! ### Section 3: Odd-`n` Feit–Higman Theorem (`n = 3`, Projective Plane) -/

section OddFeitHigman

private noncomputable def leviDistMatrix (P L : Type*) [Membership P L] (j : ℕ) :
    Matrix (P ⊕ L) (P ⊕ L) ℝ :=
  Matrix.of fun u v ↦
    @ite ℝ ((leviGraph P L).edist u v = (j : ℕ)) (Classical.propDecidable _) 1 0

private lemma leviDistMatrix_apply {P L : Type*} [Membership P L] (j : ℕ) (u v : P ⊕ L)
    [Decidable ((leviGraph P L).edist u v = (j : ℕ))] :
    leviDistMatrix P L j u v = if (leviGraph P L).edist u v = (j : ℕ) then 1 else 0 := by
  dsimp [leviDistMatrix]; congr

private lemma leviDistMatrix_apply_of_eq {P L : Type*} [Membership P L] {j : ℕ} {u v : P ⊕ L}
    (h : (leviGraph P L).edist u v = (j : ℕ)) : leviDistMatrix P L j u v = 1 := by
  classical rw [leviDistMatrix_apply]; split_ifs; rfl

private lemma leviDistMatrix_apply_of_ne {P L : Type*} [Membership P L] {j : ℕ} {u v : P ⊕ L}
    (h : (leviGraph P L).edist u v ≠ (j : ℕ)) : leviDistMatrix P L j u v = 0 := by
  classical rw [leviDistMatrix_apply]; split_ifs with h' <;> [exact absurd h' h; rfl]

private lemma leviDistMatrix_zero {P L : Type*} [Membership P L] [DecidableEq (P ⊕ L)] :
    leviDistMatrix P L 0 = 1 := by
  classical
  ext u v
  rw [leviDistMatrix_apply, Matrix.one_apply]
  simp [SimpleGraph.edist_eq_zero_iff]

private lemma trace_leviDistMatrix_of_pos {P L : Type*} [Membership P L] [Fintype (P ⊕ L)]
    {j : ℕ} (hj : 1 ≤ j) : Matrix.trace (leviDistMatrix P L j) = 0 := by
  rw [Matrix.trace, Finset.sum_eq_zero]
  intro u _
  rw [Matrix.diag_apply]
  exact leviDistMatrix_apply_of_ne fun h ↦ by
    rw [SimpleGraph.edist_self] at h
    have := Nat.cast_injective h
    omega

private lemma mul_leviDistMatrix_apply {P L : Type*} [Membership P L] [Fintype (P ⊕ L)]
    (j : ℕ) (u v : P ⊕ L) :
    (leviDistMatrix P L 1 * leviDistMatrix P L j) u v =
      ({z : P ⊕ L | (leviGraph P L).Adj u z ∧ (leviGraph P L).edist v z = (j : ℕ)}.ncard : ℝ) := by
  classical
  rw [Matrix.mul_apply]
  have hterm : ∀ z : P ⊕ L, leviDistMatrix P L 1 u z * leviDistMatrix P L j z v =
      if (leviGraph P L).Adj u z ∧ (leviGraph P L).edist v z = (j : ℕ) then 1 else 0 := by
    intro z; split_ifs with h
    · rw [leviDistMatrix_apply_of_eq (by simpa using SimpleGraph.edist_eq_one_iff_adj.mpr h.1),
        leviDistMatrix_apply_of_eq ((leviGraph P L).edist_comm.trans h.2), mul_one]
    · rcases not_and_or.mp h with h1 | h2
      · rw [leviDistMatrix_apply_of_ne (by simpa [SimpleGraph.edist_eq_one_iff_adj] using h1),
          zero_mul]
      · rw [leviDistMatrix_apply_of_ne (fun hed ↦ h2 ((leviGraph P L).edist_comm.trans hed)),
          mul_zero]
  simp_rw [hterm, Finset.sum_boole]; congr 1
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_ofFinset]; rfl

private lemma weak_not_adj_of_edist_eq {P L : Type*} [Membership P L] {u₀ x y : P ⊕ L} {r : ℕ}
    (hx : (leviGraph P L).edist u₀ x = r) (hy : (leviGraph P L).edist u₀ y = r) :
    ¬ (leviGraph P L).Adj x y := by
  intro hadj
  obtain ⟨wx, hwx⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hx
  obtain ⟨wy, hwy⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hy
  have hlen : ((wx.concat hadj).append wy.reverse).length = 2 * r + 1 := by
    simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_concat,
      SimpleGraph.Walk.length_reverse, hwx, hwy]
    ring
  obtain ⟨k, hk⟩ := even_length_walk_leviGraph_self ((wx.concat hadj).append wy.reverse)
  omega

private lemma weak_edist_sub_one_or_add_one_of_adj {P L : Type*} [Membership P L]
    {u₀ x z : P ⊕ L} {r : ℕ} (hr : 1 ≤ r) (hx : (leviGraph P L).edist u₀ x = r)
    (hadj : (leviGraph P L).Adj x z) :
    (leviGraph P L).edist u₀ z = (r - 1 : ℕ) ∨ (leviGraph P L).edist u₀ z = (r + 1 : ℕ) := by
  have hxz : (leviGraph P L).edist x z = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj
  have hzx : (leviGraph P L).edist z x = 1 := SimpleGraph.edist_eq_one_iff_adj.mpr hadj.symm
  have hle_top : (leviGraph P L).edist u₀ z ≤ (r + 1 : ℕ) :=
    (leviGraph P L).edist_triangle.trans_eq (by rw [hx, hxz]; push_cast; rfl)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp
    (lt_of_le_of_lt hle_top (ENat.natCast_lt_top (r + 1))).ne
  have hd_eq : (leviGraph P L).edist u₀ z = (d : ℕ) := hd.symm
  have hd_le : d ≤ r + 1 := Nat.cast_le.mp (hd_eq ▸ hle_top)
  have hr_le : r ≤ d + 1 := Nat.cast_le.mp <|
    hx.symm.trans_le ((leviGraph P L).edist_triangle.trans_eq (by rw [hd_eq, hzx]; push_cast; rfl))
  have hd_ne : d ≠ r := fun hdr ↦ weak_not_adj_of_edist_eq hx (hdr ▸ hd_eq) hadj
  rcases (by omega : d = r - 1 ∨ d = r + 1) with rfl | rfl
  · exact Or.inl hd_eq
  · exact Or.inr hd_eq

private lemma ncard_adj_edist_eq_of_weak {P L : Type*} [Membership P L] {n s : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s s]
    {u v : P ⊕ L} {r j : ℕ} (huv : (leviGraph P L).edist v u = r) :
    {z : P ⊕ L | (leviGraph P L).Adj u z ∧ (leviGraph P L).edist v z = (j : ℕ)}.ncard =
      if r = 0 then (if j = 1 then s + 1 else 0)
      else if r < n then (if j = r - 1 then 1 else if j = r + 1 then s else 0)
      else (if j = n - 1 then s + 1 else 0) := by
  have h3 := hW.three_le_gonality
  have hdeg_u : {z : P ⊕ L | (leviGraph P L).Adj u z}.ncard = s + 1 := by
    rcases u with p | l
    · exact HasPolygonOrder.ncard_adj_leviGraph_inl (P := P) (L := L) (s := s) (t := s) p
    · exact HasPolygonOrder.ncard_adj_leviGraph_inr (P := P) (L := L) (s := s) (t := s) l
  have hr_le : r ≤ n := Nat.cast_le.mp <|
    huv.symm.trans_le (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
  by_cases hr0 : r = 0
  · subst hr0
    rw [Nat.cast_zero, SimpleGraph.edist_eq_zero_iff] at huv; subst huv
    by_cases hj1 : j = 1
    · subst hj1
      have heq : {z : P ⊕ L | (leviGraph P L).Adj v z ∧ (leviGraph P L).edist v z = (1 : ℕ)} =
          {z : P ⊕ L | (leviGraph P L).Adj v z} := by
        ext z; simp [SimpleGraph.edist_eq_one_iff_adj]
      simpa [heq] using hdeg_u
    · have hempty : {z : P ⊕ L | (leviGraph P L).Adj v z ∧ (leviGraph P L).edist v z = (j : ℕ)} =
          ∅ := by
        ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hadj, hed⟩
        rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj] at hed
        exact hj1 (Nat.cast_injective hed).symm
      rw [hempty, Set.ncard_empty]; simp [hj1]
  · have hr1 : 1 ≤ r := by omega
    by_cases hrn : r < n
    · have hdist : (leviGraph P L).dist v u = r := by
        rw [← (hW.connected_leviGraph v u).coe_dist_eq_edist] at huv
        exact Nat.cast_injective huv
      obtain ⟨z₀, ⟨hz₀_adj, hz₀_dist⟩, hz₀_uniq⟩ :=
        weak_existsUnique_adj_dist_sub_one (n := n) hr1 hrn hdist
      have hz₀_ed : (leviGraph P L).edist v z₀ = (r - 1 : ℕ) := by
        rw [← (hW.connected_leviGraph v z₀).coe_dist_eq_edist, hz₀_dist]
      have hSsub : {z : P ⊕ L | (leviGraph P L).Adj u z ∧ (leviGraph P L).edist v z = (r - 1 : ℕ)} =
          {z₀} := Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hz₀_adj, hz₀_ed⟩, fun z ⟨hadj, hed⟩ ↦ by
        have hdz : (leviGraph P L).dist v z = r - 1 := by
          rw [← (hW.connected_leviGraph v z).coe_dist_eq_edist] at hed
          exact Nat.cast_injective hed
        exact hz₀_uniq z ⟨hadj, hdz⟩⟩
      by_cases hjm1 : j = r - 1
      · subst hjm1; rw [hSsub, Set.ncard_singleton]; simp [hr0, hrn]
      · by_cases hjp1 : j = r + 1
        · subst hjp1
          have hpart : {z : P ⊕ L | (leviGraph P L).Adj u z ∧
              (leviGraph P L).edist v z = (r + 1 : ℕ)} =
              {z : P ⊕ L | (leviGraph P L).Adj u z} \ {z₀} := by
            ext z; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
            constructor
            · rintro ⟨hadj, hed⟩
              refine ⟨hadj, fun hzz ↦ ?_⟩
              subst hzz; have := Nat.cast_injective (hed.symm.trans hz₀_ed); omega
            · rintro ⟨hadj, hne⟩
              refine ⟨hadj, ?_⟩
              rcases weak_edist_sub_one_or_add_one_of_adj hr1 huv hadj with h | h
              · exfalso
                have hmem : z ∈ ({z₀} : Set (P ⊕ L)) := hSsub ▸ ⟨hadj, h⟩
                exact hne (Set.mem_singleton_iff.mp hmem)
              · exact h
          rw [hpart, Set.ncard_sdiff_singleton_of_mem hz₀_adj, hdeg_u]
          simp [hr0, hrn, hjm1]
        · have hempty : {z : P ⊕ L | (leviGraph P L).Adj u z ∧
              (leviGraph P L).edist v z = (j : ℕ)} = ∅ := by
            ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
            rintro ⟨hadj, hed⟩
            rcases weak_edist_sub_one_or_add_one_of_adj hr1 huv hadj with h | h <;>
              · have := Nat.cast_injective (hed.symm.trans h); omega
          rw [hempty, Set.ncard_empty]; simp [hr0, hrn, hjm1, hjp1]
    · have hr_eq : r = n := by omega
      by_cases hjm1 : j = n - 1
      · subst hjm1
        have heq : {z : P ⊕ L | (leviGraph P L).Adj u z ∧
            (leviGraph P L).edist v z = (n - 1 : ℕ)} =
            {z : P ⊕ L | (leviGraph P L).Adj u z} := by
          ext z; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
          intro hadj
          rcases weak_edist_sub_one_or_add_one_of_adj hr1 huv hadj with h | h
          · exact hr_eq ▸ h
          · exfalso
            have hle_diam : ((r + 1 : ℕ) : ℕ∞) ≤ (n : ℕ) :=
              h.symm.trans_le (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
            have := Nat.cast_le.mp hle_diam; omega
        rw [heq, hdeg_u]; simp [hr_eq, show n ≠ 0 by omega]
      · have hempty : {z : P ⊕ L | (leviGraph P L).Adj u z ∧
            (leviGraph P L).edist v z = (j : ℕ)} = ∅ := by
          ext z; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨hadj, hed⟩
          rcases weak_edist_sub_one_or_add_one_of_adj hr1 huv hadj with h | h
          · have := Nat.cast_injective (hed.symm.trans h); omega
          · have hle_diam : ((r + 1 : ℕ) : ℕ∞) ≤ (n : ℕ) :=
              h.symm.trans_le (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
            have := Nat.cast_le.mp hle_diam; omega
        rw [hempty, Set.ncard_empty]; simp [hr_eq, hjm1, show n ≠ 0 by omega]

private lemma leviDistMatrix_mul_eq {P L : Type*} [Membership P L] {n s : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s s]
    [Fintype (P ⊕ L)] {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    leviDistMatrix P L 1 * leviDistMatrix P L j =
      (if j = 1 then (s + 1 : ℝ) else (s : ℝ)) • leviDistMatrix P L (j - 1) +
        (if j = n then (0 : ℝ) else if j + 1 = n then (s + 1 : ℝ) else 1) •
          leviDistMatrix P L (j + 1) := by
  have h3 := hW.three_le_gonality
  ext u v
  rw [mul_leviDistMatrix_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul]
  have hfin : (leviGraph P L).edist v u < ⊤ := weak_edist_lt_top (n := n) v u
  obtain ⟨r, hr_eq⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have huv : (leviGraph P L).edist v u = r := hr_eq.symm
  have hr_le : r ≤ n := Nat.cast_le.mp <|
    huv.symm.trans_le (SimpleGraph.edist_le_ediam.trans hW.ediam_leviGraph.le)
  have hcomm_ed : (leviGraph P L).edist u v = r := (leviGraph P L).edist_comm.trans huv
  have hne : ∀ k : ℕ, k ≠ r → leviDistMatrix P L k u v = 0 := fun k hkr ↦
    leviDistMatrix_apply_of_ne fun h ↦ hkr (by
      have := Nat.cast_injective (hcomm_ed.symm.trans h); omega)
  rw [ncard_adj_edist_eq_of_weak (n := n) (s := s) huv]
  by_cases hr_prev : r = j - 1
  · subst hr_prev
    rw [leviDistMatrix_apply_of_eq hcomm_ed, hne (j + 1) (by omega), mul_one, mul_zero, add_zero]
    by_cases hj_eq1 : j = 1
    · subst hj_eq1; simp
    · have hr0 : j - 1 ≠ 0 := by omega
      have hrn : j - 1 < n := by omega
      have hjeq : j = (j - 1) + 1 := by omega
      have hnot_sub : j ≠ j - 1 - 1 := by omega
      simp [hj_eq1, hr0, hrn, hnot_sub, hjeq.symm]
  · by_cases hr_next : r = j + 1
    · subst hr_next
      rw [hne (j - 1) (by omega), leviDistMatrix_apply_of_eq hcomm_ed, mul_zero, zero_add, mul_one]
      have hjn_ne : j ≠ n := by omega
      by_cases hjn1 : j + 1 = n
      · have hne_n : ¬ n = 0 := by omega
        have hj_eq_nm1 : j = n - 1 := by omega
        have hne_rhs : n - 1 ≠ n := by omega
        have heq_rhs : n - 1 + 1 = n := by omega
        simp [hj_eq_nm1, hne_n, hne_rhs, heq_rhs]
      · have hrn : j + 1 < n := by omega
        have hj_eq : j = j + 1 - 1 := by omega
        simp [hjn_ne, hjn1, hrn, hj_eq.symm]
    · rw [hne (j - 1) (Ne.symm hr_prev), hne (j + 1) (Ne.symm hr_next), mul_zero, mul_zero,
        add_zero, Nat.cast_eq_zero]
      split_ifs <;> try rfl
      all_goals omega

private noncomputable def oddPolyQ (s : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | 1 => Polynomial.X
  | j + 2 => if j = 0 then Polynomial.X ^ 2 - Polynomial.C (s + 1)
             else Polynomial.X * oddPolyQ s (j + 1) - Polynomial.C s * oddPolyQ s j

private lemma oddPolyQ_two (s : ℝ) :
    oddPolyQ s 2 = Polynomial.X ^ 2 - Polynomial.C (s + 1) := by
  simp [oddPolyQ]

private lemma oddPolyQ_succ_succ (s : ℝ) {j : ℕ} (hj : 1 ≤ j) :
    oddPolyQ s (j + 2) =
      Polynomial.X * oddPolyQ s (j + 1) - Polynomial.C s * oddPolyQ s j := by
  have hj0 : j ≠ 0 := by omega
  simp [oddPolyQ, hj0]

private lemma oddPolyQ_eq_chebU (s : ℝ) : ∀ j : ℕ, 2 ≤ j →
    oddPolyQ s j = chebU 0 s j - chebU 0 s (j - 2)
  | 0, h => by omega
  | 1, h => by omega
  | 2, _ => by
    rw [oddPolyQ_two, Nat.sub_self, chebU_zero, chebU_succ_succ, chebU_one, chebU_zero]
    simp only [map_zero, sub_zero, mul_one, map_add, map_one]
    ring
  | 3, _ => by
    rw [oddPolyQ_succ_succ s (by omega), oddPolyQ_two, show oddPolyQ s 1 = Polynomial.X from rfl,
      show (3 - 2 : ℕ) = 1 by rfl, chebU_succ_succ 0 s 1, chebU_succ_succ 0 s 0,
      chebU_one, chebU_zero]
    simp only [map_zero, sub_zero, mul_one, map_add, map_one]
    ring
  | j + 4, _ => by
    have ih1 := oddPolyQ_eq_chebU s (j + 2) (by omega)
    have ih2 := oddPolyQ_eq_chebU s (j + 3) (by omega)
    rw [oddPolyQ_succ_succ s (by omega), ih1, ih2]
    simp only [show j + 4 - 2 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
      show j + 2 - 2 = j by omega]
    rw [chebU_succ_succ 0 s (j + 2), chebU_succ_succ 0 s j]
    simp only [map_zero, sub_zero]
    ring

private lemma oddPolyQ_ann_identity (s : ℝ) {n : ℕ} (hn3 : 3 ≤ n) :
    Polynomial.X * oddPolyQ s n - Polynomial.C (s * (s + 1)) * oddPolyQ s (n - 1) =
      (Polynomial.X ^ 2 - Polynomial.C ((s + 1) ^ 2)) * chebU 0 s (n - 1) := by
  by_cases hn3' : n = 3
  · subst hn3'
    rw [oddPolyQ_eq_chebU s 3 (by omega), oddPolyQ_two, chebU_succ_succ 0 s 1,
      chebU_succ_succ 0 s 0, chebU_one, chebU_zero]
    simp only [map_zero, sub_zero, mul_one, map_mul, map_add, map_one, map_pow]; ring
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [oddPolyQ_eq_chebU s (m + 4) (by omega), oddPolyQ_eq_chebU s (m + 4 - 1) (by omega)]
    simp only [show m + 4 - 2 = m + 2 by omega, show m + 4 - 1 = m + 3 by omega,
      show m + 3 - 2 = m + 1 by omega]
    have hXU : ∀ k, Polynomial.X * chebU 0 s (k + 1) =
        chebU 0 s (k + 2) + Polynomial.C s * chebU 0 s k := fun k ↦ by
      have h := chebU_succ_succ 0 s k; simp only [map_zero, sub_zero] at h; rw [h]; ring
    have hX2U3 : Polynomial.X ^ 2 * chebU 0 s (m + 3) =
        chebU 0 s (m + 5) + Polynomial.C (2 * s) * chebU 0 s (m + 3) +
          Polynomial.C (s ^ 2) * chebU 0 s (m + 1) := by
      rw [sq, mul_assoc, hXU (m + 2), mul_add, mul_left_comm Polynomial.X (Polynomial.C s),
        hXU (m + 3), hXU (m + 1)]
      simp only [map_mul, map_ofNat, map_pow]; ring
    rw [show Polynomial.X * (chebU 0 s (m + 4) - chebU 0 s (m + 2)) =
        (Polynomial.X * chebU 0 s (m + 4)) - (Polynomial.X * chebU 0 s (m + 2)) by ring,
      hXU (m + 3), hXU (m + 1)]
    have hgoal : (chebU 0 s (m + 5) + Polynomial.C s * chebU 0 s (m + 3)) -
          (chebU 0 s (m + 3) + Polynomial.C s * chebU 0 s (m + 1)) -
          Polynomial.C (s * (s + 1)) * (chebU 0 s (m + 3) - chebU 0 s (m + 1)) =
        (chebU 0 s (m + 5) + Polynomial.C (2 * s) * chebU 0 s (m + 3) +
            Polynomial.C (s ^ 2) * chebU 0 s (m + 1)) -
          Polynomial.C ((s + 1) ^ 2) * chebU 0 s (m + 3) := by
      simp only [map_mul, map_add, map_one, map_ofNat, map_pow]; ring
    rw [hgoal, ← hX2U3]; ring

private lemma aeval_oddPolyQ {P L : Type*} [Membership P L] {n s : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s s]
    [Fintype (P ⊕ L)] [DecidableEq (P ⊕ L)] :
    (∀ j, j < n →
      Polynomial.aeval (R := ℝ) (leviDistMatrix P L 1) (oddPolyQ s j) = leviDistMatrix P L j) ∧
    Polynomial.aeval (R := ℝ) (leviDistMatrix P L 1) (oddPolyQ s n) =
      ((s + 1 : ℝ) • leviDistMatrix P L n) ∧
    Polynomial.aeval (R := ℝ) (leviDistMatrix P L 1)
      ((Polynomial.X ^ 2 - Polynomial.C (((s : ℝ) + 1) ^ 2)) * chebU 0 s (n - 1)) = 0 := by
  have h3 := hW.three_le_gonality
  have hlt : ∀ j, j < n →
      Polynomial.aeval (R := ℝ) (leviDistMatrix P L 1) (oddPolyQ s j) = leviDistMatrix P L j := by
    intro j
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hjn
      match j with
      | 0 => simp [oddPolyQ, leviDistMatrix_zero]
      | 1 => simp [oddPolyQ]
      | 2 =>
        rw [oddPolyQ_two, map_sub, map_pow, Polynomial.aeval_X, aeval_C_smul]
        have hmul := leviDistMatrix_mul_eq (P := P) (L := L) (n := n) (s := s) (j := 1) le_rfl
          (by omega)
        simp only [Nat.sub_self, leviDistMatrix_zero, show (1 : ℕ) ≠ n by omega,
          show 1 + 1 ≠ n by omega, ↓reduceIte, one_smul] at hmul
        rw [sq, hmul]; abel
      | k + 3 =>
        rw [oddPolyQ_succ_succ s (by omega), map_sub, map_mul, map_mul, Polynomial.aeval_X,
          aeval_C_smul, smul_mul_assoc, one_mul, ih (k + 2) (by omega) (by omega),
          ih (k + 1) (by omega) (by omega)]
        have hmul := leviDistMatrix_mul_eq (P := P) (L := L) (n := n) (s := s) (j := k + 2)
          (by omega) (by omega)
        simp only [show k + 2 ≠ 1 by omega, show k + 2 ≠ n by omega,
          show k + 2 + 1 ≠ n by omega, ↓reduceIte, one_smul] at hmul
        rw [hmul, show k + 2 - 1 = k + 1 by omega]; abel
  have hQn : Polynomial.aeval (R := ℝ) (leviDistMatrix P L 1) (oddPolyQ s n) =
      ((s + 1 : ℝ) • leviDistMatrix P L n) := by
    obtain ⟨k, hk⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    rw [hk, oddPolyQ_succ_succ s (by omega), map_sub, map_mul, map_mul, Polynomial.aeval_X,
      aeval_C_smul, smul_mul_assoc, one_mul, hlt (k + 2) (by omega), hlt (k + 1) (by omega)]
    have hmul := leviDistMatrix_mul_eq (P := P) (L := L) (n := n) (s := s) (j := n - 1)
      (by omega) (by omega)
    rw [hk] at hmul
    simp only [show k + 3 - 1 = k + 2 by omega, show k + 2 - 1 = k + 1 by omega,
      show k + 2 ≠ 1 by omega, show k + 2 ≠ k + 3 by omega,
      show k + 2 + 1 = k + 3 by omega, ↓reduceIte] at hmul
    rw [hmul]; abel
  have hann : Polynomial.aeval (R := ℝ) (leviDistMatrix P L 1)
      ((Polynomial.X ^ 2 - Polynomial.C (((s : ℝ) + 1) ^ 2)) * chebU 0 s (n - 1)) = 0 := by
    rw [← oddPolyQ_ann_identity s h3, map_sub, map_mul, map_mul, Polynomial.aeval_X, aeval_C_smul,
      smul_mul_assoc, one_mul, hQn, hlt (n - 1) (by omega)]
    have hmul := leviDistMatrix_mul_eq (P := P) (L := L) (n := n) (s := s) (j := n)
      (by omega) le_rfl
    simp only [show n ≠ 1 by omega, ↓reduceIte, zero_smul, add_zero] at hmul
    rw [mul_smul_comm, hmul, smul_smul, mul_comm (s + 1 : ℝ) (s : ℝ), sub_self]
  exact ⟨hlt, hQn, hann⟩

private noncomputable def oddKDeg (s : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 1 else (s + 1) * s ^ (j - 1)

private noncomputable def oddCDPoly (s : ℝ) (n : ℕ) (r : ℝ) : Polynomial ℝ :=
  (∑ j ∈ Finset.range n,
      Polynomial.C ((oddPolyQ s j).eval r / oddKDeg s j) * oddPolyQ s j) +
    Polynomial.C ((oddPolyQ s n).eval r / (s ^ (n - 1) * (s + 1) ^ 2)) * oddPolyQ s n

private lemma oddCDPoly_partial_identity (s r : ℝ) (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0) :
    ∀ M : ℕ, 1 ≤ M →
      (Polynomial.X - Polynomial.C r) *
          (∑ j ∈ Finset.range (M + 1),
            Polynomial.C ((oddPolyQ s j).eval r / oddKDeg s j) * oddPolyQ s j) =
        Polynomial.C (1 / ((s + 1) * s ^ (M - 1))) *
          (Polynomial.C ((oddPolyQ s M).eval r) * oddPolyQ s (M + 1) -
            Polynomial.C ((oddPolyQ s (M + 1)).eval r) * oddPolyQ s M)
  | 0, h => by omega
  | 1, _ => by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [oddKDeg, ↓reduceIte, show (1 : ℕ) ≠ 0 by omega, Nat.sub_self, pow_zero, mul_one,
      oddPolyQ, Polynomial.eval_one, Polynomial.eval_X, map_one, div_one,
      Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_C]
    rw [show Polynomial.C (r / (s + 1)) = Polynomial.C (s + 1)⁻¹ * Polynomial.C r from by
      rw [← map_mul, inv_mul_eq_div]]
    have hinv : Polynomial.C ((s + 1)⁻¹) * Polynomial.C (s + 1) = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hs1, map_one]
    have h1 : (Polynomial.X - Polynomial.C r) * 1 +
          (Polynomial.X - Polynomial.C r) *
            (Polynomial.C (s + 1)⁻¹ * Polynomial.C r * Polynomial.X) =
        Polynomial.C (s + 1)⁻¹ *
          ((Polynomial.X - Polynomial.C r) * Polynomial.C (s + 1) +
            (Polynomial.X - Polynomial.C r) * (Polynomial.C r * Polynomial.X)) := by
      calc (Polynomial.X - Polynomial.C r) * 1 +
              (Polynomial.X - Polynomial.C r) *
                (Polynomial.C (s + 1)⁻¹ * Polynomial.C r * Polynomial.X)
          = (Polynomial.X - Polynomial.C r) * (Polynomial.C (s + 1)⁻¹ * Polynomial.C (s + 1)) +
              Polynomial.C (s + 1)⁻¹ *
                ((Polynomial.X - Polynomial.C r) * (Polynomial.C r * Polynomial.X)) := by
            rw [hinv]; ring
        _ = _ := by ring
    rw [mul_add, h1, ← one_div (s + 1)]
    congr 1; simp only [map_sub, map_pow, map_add, map_one]; ring
  | M + 2, _ => by
    have ih := oddCDPoly_partial_identity s r hs0 hs1 (M + 1) (by omega)
    rw [Finset.sum_range_succ, mul_add, ih]
    have hX : Polynomial.X * oddPolyQ s (M + 2) =
        oddPolyQ s (M + 3) + Polynomial.C s * oddPolyQ s (M + 1) := by
      rw [oddPolyQ_succ_succ s (j := M + 1) (by omega)]; ring
    have hr : r * (oddPolyQ s (M + 2)).eval r =
        (oddPolyQ s (M + 3)).eval r + s * (oddPolyQ s (M + 1)).eval r := by
      have h := congrArg (Polynomial.eval r) (oddPolyQ_succ_succ s (j := M + 1) (by omega))
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C] at h
      linarith
    have hC_hr : Polynomial.C r * Polynomial.C ((oddPolyQ s (M + 2)).eval r) =
        Polynomial.C ((oddPolyQ s (M + 3)).eval r) +
          Polynomial.C s * Polynomial.C ((oddPolyQ s (M + 1)).eval r) := by
      rw [← map_mul, hr, map_add, map_mul]
    set c₀ := 1 / ((s + 1) * s ^ M)
    set c₁ := 1 / ((s + 1) * s ^ (M + 1))
    have hc_rel : c₁ * s = c₀ := by dsimp [c₀, c₁]; rw [pow_succ]; field_simp [hs0, hs1]
    have hCc_rel : Polynomial.C c₁ * Polynomial.C s = Polynomial.C c₀ := by
      rw [← map_mul, hc_rel]
    have hterm : (Polynomial.X - Polynomial.C r) *
          (Polynomial.C ((oddPolyQ s (M + 2)).eval r / oddKDeg s (M + 2)) *
            oddPolyQ s (M + 2)) =
        Polynomial.C c₁ *
          (Polynomial.C ((oddPolyQ s (M + 2)).eval r) * oddPolyQ s (M + 3) -
            Polynomial.C ((oddPolyQ s (M + 3)).eval r) * oddPolyQ s (M + 2)) -
        Polynomial.C c₀ *
          (Polynomial.C ((oddPolyQ s (M + 1)).eval r) * oddPolyQ s (M + 2) -
            Polynomial.C ((oddPolyQ s (M + 2)).eval r) * oddPolyQ s (M + 1)) := by
      simp only [oddKDeg, show M + 2 ≠ 0 by omega, ↓reduceIte, show M + 2 - 1 = M + 1 by omega]
      rw [show (oddPolyQ s (M + 2)).eval r / ((s + 1) * s ^ (M + 1)) =
          c₁ * (oddPolyQ s (M + 2)).eval r by dsimp [c₁]; ring, map_mul]
      calc (Polynomial.X - Polynomial.C r) *
              (Polynomial.C c₁ * Polynomial.C ((oddPolyQ s (M + 2)).eval r) * oddPolyQ s (M + 2))
          = Polynomial.C c₁ * (Polynomial.C ((oddPolyQ s (M + 2)).eval r) *
              (Polynomial.X * oddPolyQ s (M + 2)) -
              (Polynomial.C r * Polynomial.C ((oddPolyQ s (M + 2)).eval r)) *
                oddPolyQ s (M + 2)) := by ring
        _ = Polynomial.C c₁ * (Polynomial.C ((oddPolyQ s (M + 2)).eval r) *
              (oddPolyQ s (M + 3) + Polynomial.C s * oddPolyQ s (M + 1)) -
              (Polynomial.C ((oddPolyQ s (M + 3)).eval r) +
                Polynomial.C s * Polynomial.C ((oddPolyQ s (M + 1)).eval r)) *
                oddPolyQ s (M + 2)) := by rw [hX, hC_hr]
        _ = Polynomial.C c₁ * (Polynomial.C ((oddPolyQ s (M + 2)).eval r) * oddPolyQ s (M + 3) -
              Polynomial.C ((oddPolyQ s (M + 3)).eval r) * oddPolyQ s (M + 2)) -
              (Polynomial.C c₁ * Polynomial.C s) *
                (Polynomial.C ((oddPolyQ s (M + 1)).eval r) * oddPolyQ s (M + 2) -
                  Polynomial.C ((oddPolyQ s (M + 2)).eval r) * oddPolyQ s (M + 1)) := by ring
        _ = _ := by rw [hCc_rel]
    rw [hterm, show M + 1 - 1 = M by omega, show M + 2 - 1 = M + 1 by omega]
    dsimp only [c₀, c₁]; ring

private lemma oddCDPoly_christoffelDarboux {s : ℝ} (hs0 : s ≠ 0) (hs1 : s + 1 ≠ 0)
    {n : ℕ} (hn3 : 3 ≤ n) {r : ℝ} (hroot : (chebU 0 s (n - 1)).eval r = 0) :
    (Polynomial.X - Polynomial.C r) * oddCDPoly s n r =
      Polynomial.C ((oddPolyQ s n).eval r / (s ^ (n - 1) * (s + 1) ^ 2)) *
        ((Polynomial.X ^ 2 - Polynomial.C ((s + 1) ^ 2)) * chebU 0 s (n - 1)) := by
  have hpart := oddCDPoly_partial_identity s r hs0 hs1 (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega, show n - 1 - 1 = n - 2 by omega] at hpart
  have hCD : (Polynomial.X - Polynomial.C r) * oddCDPoly s n r =
      Polynomial.C ((oddPolyQ s n).eval r / (s ^ (n - 1) * (s + 1) ^ 2)) *
        (Polynomial.X * oddPolyQ s n - Polynomial.C (s * (s + 1)) * oddPolyQ s (n - 1)) := by
    rw [oddCDPoly, mul_add, hpart]
    have hann_r : r * (oddPolyQ s n).eval r =
        s * (s + 1) * (oddPolyQ s (n - 1)).eval r := by
      have h := congrArg (Polynomial.eval r) (oddPolyQ_ann_identity s hn3)
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_pow, hroot, mul_zero] at h
      linarith
    have hCr : Polynomial.C r * Polynomial.C ((oddPolyQ s n).eval r) =
        Polynomial.C (s * (s + 1)) * Polynomial.C ((oddPolyQ s (n - 1)).eval r) := by
      rw [← map_mul, hann_r, map_mul]
    set a := 1 / (s ^ (n - 1) * (s + 1) ^ 2)
    have ha_rel : a * (s * (s + 1)) = 1 / ((s + 1) * s ^ (n - 2)) := by
      dsimp [a]
      rw [show s ^ (n - 1) = s ^ (n - 2) * s by rw [← pow_succ, show n - 2 + 1 = n - 1 by omega]]
      field_simp [hs0, hs1]
    have hCa_rel : Polynomial.C a * Polynomial.C (s * (s + 1)) =
        Polynomial.C (1 / ((s + 1) * s ^ (n - 2))) := by rw [← map_mul, ha_rel]
    rw [show (oddPolyQ s n).eval r / (s ^ (n - 1) * (s + 1) ^ 2) = a * (oddPolyQ s n).eval r by
      dsimp [a]; ring, map_mul, ← hCa_rel]
    calc (Polynomial.C a * Polynomial.C (s * (s + 1))) *
            (Polynomial.C ((oddPolyQ s (n - 1)).eval r) * oddPolyQ s n -
              Polynomial.C ((oddPolyQ s n).eval r) * oddPolyQ s (n - 1)) +
          (Polynomial.X - Polynomial.C r) *
            (Polynomial.C a * Polynomial.C ((oddPolyQ s n).eval r) * oddPolyQ s n)
        = (Polynomial.C a * Polynomial.C (s * (s + 1))) *
            (Polynomial.C ((oddPolyQ s (n - 1)).eval r) * oddPolyQ s n -
              Polynomial.C ((oddPolyQ s n).eval r) * oddPolyQ s (n - 1)) +
          Polynomial.C a * (Polynomial.C ((oddPolyQ s n).eval r) * (Polynomial.X * oddPolyQ s n) -
            (Polynomial.C r * Polynomial.C ((oddPolyQ s n).eval r)) * oddPolyQ s n) := by ring
      _ = (Polynomial.C a * Polynomial.C (s * (s + 1))) *
            (Polynomial.C ((oddPolyQ s (n - 1)).eval r) * oddPolyQ s n -
              Polynomial.C ((oddPolyQ s n).eval r) * oddPolyQ s (n - 1)) +
          Polynomial.C a * (Polynomial.C ((oddPolyQ s n).eval r) * (Polynomial.X * oddPolyQ s n) -
            (Polynomial.C (s * (s + 1)) * Polynomial.C ((oddPolyQ s (n - 1)).eval r)) *
              oddPolyQ s n) := by rw [hCr]
      _ = _ := by ring
  rwa [oddPolyQ_ann_identity s hn3] at hCD

private lemma oddCDPoly_eval_root {s : ℝ} (hs0 : 0 < s) {n : ℕ} (hn3 : 3 ≤ n) {r : ℝ}
    (hroot : (chebU 0 s (n - 1)).eval r = 0) (hr_ne : r ^ 2 - 4 * s ≠ 0) :
    (oddCDPoly s n r).eval r =
      2 * (n : ℝ) * ((s + 1) ^ 2 - r ^ 2) / ((s + 1) * (4 * s - r ^ 2)) := by
  have hCD := oddCDPoly_christoffelDarboux hs0.ne' (by linarith) hn3 hroot
  have hderiv := congrArg Polynomial.derivative hCD
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
    Polynomial.derivative_C, sub_zero, one_mul,
    Polynomial.derivative_mul, Polynomial.derivative_C, zero_mul, zero_add] at hderiv
  have heval := congrArg (Polynomial.eval r) hderiv
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_self, zero_mul, add_zero] at heval
  rw [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, mul_one] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hroot, mul_zero, zero_add] at heval
  have hUd := congrArg (Polynomial.eval r) (chebU_deriv_id 0 s (n - 1))
  simp only [map_zero, sub_zero, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_C, hroot, mul_zero, sub_zero] at hUd
  have hUn : (chebU 0 s n).eval r = -s * (chebU 0 s (n - 2)).eval r := by
    have h := congrArg (Polynomial.eval r) (chebU_succ_succ 0 s (n - 2))
    rw [show n - 2 + 2 = n by omega, show n - 2 + 1 = n - 1 by omega] at h
    simp only [map_zero, sub_zero, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, hroot, mul_zero, zero_sub] at h
    linarith
  have hQn : (oddPolyQ s n).eval r = -(s + 1) * (chebU 0 s (n - 2)).eval r := by
    have h := congrArg (Polynomial.eval r) (oddPolyQ_eq_chebU s n (by omega))
    rw [h, Polynomial.eval_sub, hUn]; ring
  have hcas : s * (chebU 0 s (n - 2)).eval r ^ 2 = s ^ (n - 1) := by
    have h := congrArg (Polynomial.eval r) (chebU_cassini 0 s (n - 2))
    rw [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at h
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      hroot, sq, mul_zero, zero_sub, hUn] at h
    linarith
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega)]
  have hidx : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  have hF_mul : (oddCDPoly s n r).eval r * (r ^ 2 - 4 * s) =
      ((oddPolyQ s n).eval r / (s ^ (n - 1) * (s + 1) ^ 2)) *
        ((r ^ 2 - (s + 1) ^ 2) * ((r ^ 2 - 4 * s) *
          (Polynomial.derivative (chebU 0 s (n - 1))).eval r)) := by rw [heval]; ring
  rw [hUd, hidx, hn_cast, hUn, hQn] at hF_mul
  have hs1_ne : s + 1 ≠ 0 := by linarith
  have hpow_ne : s ^ (n - 1) ≠ 0 := pow_ne_zero _ hs0.ne'
  have hnum : (-(s + 1) * (chebU 0 s (n - 2)).eval r / (s ^ (n - 1) * (s + 1) ^ 2)) *
      ((r ^ 2 - (s + 1) ^ 2) * (2 * (n : ℝ) * (-s * (chebU 0 s (n - 2)).eval r))) =
      2 * (n : ℝ) * (r ^ 2 - (s + 1) ^ 2) / (s + 1) := by
    calc _ = (2 * (n : ℝ) * (s + 1) * (r ^ 2 - (s + 1) ^ 2) *
            (s * (chebU 0 s (n - 2)).eval r ^ 2)) / (s ^ (n - 1) * (s + 1) ^ 2) := by ring
      _ = (2 * (n : ℝ) * (s + 1) * (r ^ 2 - (s + 1) ^ 2) * s ^ (n - 1)) /
            (s ^ (n - 1) * (s + 1) ^ 2) := by rw [hcas]
      _ = 2 * (n : ℝ) * (r ^ 2 - (s + 1) ^ 2) / (s + 1) := by field_simp [hs1_ne, hpow_ne]
  rw [hnum] at hF_mul
  have h4s : 4 * s - r ^ 2 ≠ 0 := fun h ↦ hr_ne (by linarith)
  rw [eq_div_iff (mul_ne_zero hs1_ne h4s)]
  have hF_neg : (oddCDPoly s n r).eval r * (4 * s - r ^ 2) =
      2 * (n : ℝ) * ((s + 1) ^ 2 - r ^ 2) / (s + 1) := by
    have hmul : (oddCDPoly s n r).eval r * (4 * s - r ^ 2) =
        -((oddCDPoly s n r).eval r * (r ^ 2 - 4 * s)) := by ring
    rw [hmul, hF_mul]; ring
  calc (oddCDPoly s n r).eval r * ((s + 1) * (4 * s - r ^ 2))
      = ((oddCDPoly s n r).eval r * (4 * s - r ^ 2)) * (s + 1) := by ring
    _ = (2 * (n : ℝ) * ((s + 1) ^ 2 - r ^ 2) / (s + 1)) * (s + 1) := by rw [hF_neg]
    _ = 2 * (n : ℝ) * ((s + 1) ^ 2 - r ^ 2) := div_mul_cancel₀ _ hs1_ne

/-- Odd-gonality Feit–Higman theorem: any finite weak generalised `n`-gon of order `(s, t)` with
`Odd n` and `1 < s` satisfies `n = 3`, `s = t`, and admits a `Configuration.ProjectivePlane`
structure. -/
theorem feitHigman_odd {P L : Type*} [Membership P L] {n s t : ℕ}
    [hW : IsWeakGeneralizedPolygon P L n] [HasPolygonOrder P L s t]
    (hodd : Odd n) (hs1 : 1 < s) :
    n = 3 ∧ s = t ∧ 1 < s ∧ Nonempty (Configuration.ProjectivePlane P L) := by
  classical
  have hst : s = t := @order_eq_of_odd_gonality P L _ n s t hW _ hodd
  subst hst
  have : Finite P := weak_finite_points (P := P) (L := L) (n := n) (s := s) (t := s)
  have : Finite L := weak_finite_lines (P := P) (L := L) (n := n) (s := s) (t := s)
  cases nonempty_fintype P; cases nonempty_fintype L
  have hn3 : 3 ≤ n := hW.three_le_gonality
  have hs_pos : (0 : ℝ) < s := by positivity
  let B := leviDistMatrix P L 1
  let θ : ℝ := Real.pi / n
  let r : ℝ := 2 * Real.sqrt s * Real.cos θ
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < n))
  have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
  have hroot : (chebU 0 (s : ℝ) (n - 1)).eval r = 0 := by
    simpa [θ, r] using chebU_eval_cos_root 0 (s : ℝ) hs_pos.le le_rfl (by omega : 1 < n)
  have hr_sq_lt : r ^ 2 < 4 * (s : ℝ) := by
    have hcos_lt : Real.cos θ ^ 2 < 1 := by
      have h1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith [sq_pos_of_pos hsin_pos]
    calc r ^ 2 = 4 * Real.sqrt s ^ 2 * Real.cos θ ^ 2 := by dsimp [r]; ring
      _ = 4 * (s : ℝ) * Real.cos θ ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
      _ < 4 * (s : ℝ) * 1 := mul_lt_mul_of_pos_left hcos_lt (by positivity)
      _ = 4 * (s : ℝ) := mul_one _
  have h4s_pos : 0 < 4 * (s : ℝ) - r ^ 2 := by linarith
  have hs1_sq_gt : 4 * (s : ℝ) < ((s : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) < s := by exact_mod_cast hs1
    nlinarith
  have hr_ne : r ^ 2 - 4 * (s : ℝ) ≠ 0 := by linarith
  have hFr_eq : (oddCDPoly (s : ℝ) n r).eval r =
      2 * (n : ℝ) * (((s : ℝ) + 1) ^ 2 - r ^ 2) / (((s : ℝ) + 1) * (4 * (s : ℝ) - r ^ 2)) :=
    oddCDPoly_eval_root hs_pos hn3 hroot hr_ne
  have hFr_pos : 0 < (oddCDPoly (s : ℝ) n r).eval r := by
    rw [hFr_eq]
    exact div_pos (mul_pos (mul_pos (by positivity) (by positivity)) (by linarith))
      (mul_pos (by linarith) h4s_pos)
  obtain ⟨hlt, hQn, hann⟩ := aeval_oddPolyQ (P := P) (L := L) (n := n) (s := s)
  have hCD := oddCDPoly_christoffelDarboux hs_pos.ne' (by linarith) hn3 hroot
  obtain ⟨m, hm⟩ := exists_nat_trace_of_idempotent_poly hann hCD hFr_pos.ne'
  have htr_card : (Polynomial.aeval (R := ℝ) B (oddCDPoly (s : ℝ) n r)).trace =
      (Fintype.card (P ⊕ L) : ℝ) := by
    let v : ℕ → Polynomial ℝ := fun j ↦ oddPolyQ (s : ℝ) j
    let c : ℕ → ℝ := fun j ↦
      if j < n then (oddPolyQ (s : ℝ) j).eval r / oddKDeg (s : ℝ) j
      else (oddPolyQ (s : ℝ) n).eval r / ((s : ℝ) ^ (n - 1) * ((s : ℝ) + 1) ^ 2)
    have hpoly : oddCDPoly (s : ℝ) n r =
        ∑ j ∈ Finset.range (n + 1), Polynomial.C (c j) * v j := by
      rw [oddCDPoly, Finset.sum_range_succ]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp [c, v, Finset.mem_range.mp hj]
      · simp [c, v]
    rw [hpoly]
    refine trace_eq_card_of_poly_sum ?_ rfl fun j hj1 hjn ↦ ?_
    · have hn0 : 0 < n := by omega
      simp [c, hn0, oddKDeg, oddPolyQ]
    · by_cases hlt_n : j < n
      · rw [show v j = oddPolyQ (s : ℝ) j from rfl, hlt j hlt_n]
        exact trace_leviDistMatrix_of_pos hj1
      · have hjn_eq : j = n := by omega
        subst hjn_eq
        rw [show v j = oddPolyQ (s : ℝ) j from rfl, hQn, Matrix.trace_smul,
          trace_leviDistMatrix_of_pos hj1, smul_zero]
  rw [htr_card] at hm
  have hm_pos : 0 < m := by
    have hcard_pos : (0 : ℝ) < (Fintype.card (P ⊕ L) : ℝ) := by
      have : Nonempty (P ⊕ L) := hW.nonempty_elements
      exact_mod_cast Fintype.card_pos
    by_contra hm0
    have hm_zero : (m : ℝ) = 0 := by exact_mod_cast (by omega : m = 0)
    rw [hm_zero, zero_mul] at hm
    linarith
  let q : ℚ := ((Fintype.card (P ⊕ L) : ℚ) * ((s : ℚ) + 1)) / (2 * (n : ℚ) * (m : ℚ))
  have hq_eq : (q : ℝ) = (((s : ℝ) + 1) ^ 2 - r ^ 2) / (4 * (s : ℝ) - r ^ 2) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hs1_ne : (s : ℝ) + 1 ≠ 0 := by linarith
    rw [hFr_eq] at hm
    have hhm : (Fintype.card (P ⊕ L) : ℝ) * (((s : ℝ) + 1) * (4 * (s : ℝ) - r ^ 2)) =
        (m : ℝ) * (2 * (n : ℝ) * (((s : ℝ) + 1) ^ 2 - r ^ 2)) := by
      have hmul := congrArg (· * (((s : ℝ) + 1) * (4 * (s : ℝ) - r ^ 2))) hm
      rwa [mul_assoc (m : ℝ), div_mul_cancel₀ _ (mul_ne_zero hs1_ne h4s_pos.ne')] at hmul
    push_cast [q]
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hn_ne) hm_ne) h4s_pos.ne']
    linarith
  have hq_ne : (q : ℝ) ≠ 1 := by
    intro h1
    have h1' : (((s : ℝ) + 1) ^ 2 - r ^ 2) / (4 * (s : ℝ) - r ^ 2) = 1 := hq_eq ▸ h1
    rw [div_eq_one_iff_eq h4s_pos.ne'] at h1'
    linarith
  have hr_sq_rat : ∃ qr : ℚ, r ^ 2 = qr := by
    refine ⟨(4 * (s : ℚ) * q - ((s : ℚ) + 1) ^ 2) / (q - 1), ?_⟩
    have hq1_ne : (q : ℝ) - 1 ≠ 0 := sub_ne_zero.mpr hq_ne
    have hlin : ((q : ℝ) - 1) * r ^ 2 = 4 * (s : ℝ) * (q : ℝ) - ((s : ℝ) + 1) ^ 2 := by
      have hmul := congrArg (· * (4 * (s : ℝ) - r ^ 2)) hq_eq
      rw [div_mul_cancel₀ _ h4s_pos.ne'] at hmul
      linarith
    push_cast
    rw [eq_div_iff hq1_ne]
    linarith
  obtain ⟨qr, hqr⟩ := hr_sq_rat
  have hcos2_rat : ∃ qc : ℚ, Real.cos ((2 / n : ℚ) * Real.pi) = qc := by
    refine ⟨qr / (2 * (s : ℚ)) - 1, ?_⟩
    have hcos_sq : r ^ 2 = 2 * (s : ℝ) * (1 + Real.cos (2 * θ)) := by
      have h2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
      calc r ^ 2 = 4 * Real.sqrt s ^ 2 * Real.cos θ ^ 2 := by dsimp [r]; ring
        _ = 4 * (s : ℝ) * Real.cos θ ^ 2 := by rw [Real.sq_sqrt hs_pos.le]
        _ = 2 * (s : ℝ) * (1 + Real.cos (2 * θ)) := by rw [h2]; ring
    have hang : ((2 / n : ℚ) : ℝ) * Real.pi = 2 * θ := by dsimp [θ]; push_cast; ring
    rw [hang]
    push_cast
    rw [← hqr, hcos_sq]
    field_simp [hs_pos.ne']
    ring
  have hbnd : (2 / n : ℚ) ∈ Set.Icc (0 : ℚ) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [div_le_one (by positivity)]
    exact_mod_cast (by omega : 2 ≤ n)
  have hniv := niven_angle_div_pi_eq hcos2_rat hbnd
  have hn3_eq : n = 3 := by
    rcases hniv with h | h | h | h | h
    · have : (2 : ℚ) / n = 0 := h; have : (0 : ℚ) < 2 / n := by positivity
      linarith
    · have h6q : (2 : ℚ) / n = 1 / 3 := h
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have h6 : (n : ℚ) = 6 := by field_simp [hn_ne] at h6q; linarith
      have hn6 : n = 6 := by exact_mod_cast h6
      subst hn6; exact False.elim (by cases hodd; omega)
    · have h4q : (2 : ℚ) / n = 1 / 2 := h
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have h4 : (n : ℚ) = 4 := by field_simp [hn_ne] at h4q; linarith
      have hn4 : n = 4 := by exact_mod_cast h4
      subst hn4; exact False.elim (by cases hodd; omega)
    · have h3q : (2 : ℚ) / n = 2 / 3 := h
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have h3' : (n : ℚ) = 3 := by field_simp [hn_ne] at h3q; linarith
      exact_mod_cast h3'
    · have h2q : (2 : ℚ) / n = 1 := h
      have hn_ne : (n : ℚ) ≠ 0 := by positivity
      have h2' : (n : ℚ) = 2 := by field_simp [hn_ne] at h2q; linarith
      have hn2 : n = 2 := by exact_mod_cast h2'
      omega
  subst hn3_eq
  have hln3 : ∀ l : L, ∃ p₁ p₂ p₃ : P,
      p₁ ∈ l ∧ p₂ ∈ l ∧ p₃ ∈ l ∧ p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := fun l ↦ by
    have hcard : 3 ≤ {p : P | p ∈ l}.ncard := by
      rw [HasPolygonOrder.ncard_pointsOn (s := s) (t := s) l]; omega
    obtain ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card_iff.mp (by rwa [Set.ncard_eq_toFinset_card'] at hcard)
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hp₁ hp₂ hp₃
    exact ⟨p₁, p₂, p₃, hp₁, hp₂, hp₃, h₁₂, h₁₃, h₂₃⟩
  have hpt3 : ∀ p : P, ∃ l₁ l₂ l₃ : L,
      p ∈ l₁ ∧ p ∈ l₂ ∧ p ∈ l₃ ∧ l₁ ≠ l₂ ∧ l₁ ≠ l₃ ∧ l₂ ≠ l₃ := fun p ↦ by
    have hcard : 3 ≤ {l : L | p ∈ l}.ncard := by
      rw [HasPolygonOrder.ncard_linesThrough (s := s) (t := s) p]; omega
    obtain ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, h₁₂, h₁₃, h₂₃⟩ :=
      Finset.two_lt_card_iff.mp (by rwa [Set.ncard_eq_toFinset_card'] at hcard)
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq] at hl₁ hl₂ hl₃
    exact ⟨l₁, l₂, l₃, hl₁, hl₂, hl₃, h₁₂, h₁₃, h₂₃⟩
  have hT : IsThickGeneralizedPolygon P L 3 :=
    isThickGeneralizedPolygon_iff.mpr ⟨hW, hasOrdinaryPolygon_succ_iff_three_le.mpr ⟨hpt3, hln3⟩⟩
  have hG : Configuration.IsGeneralizedPolygon P L 3 := hT.toIsGeneralizedPolygon
  exact ⟨rfl, rfl, hs1, ⟨IsGeneralizedPolygon.toProjectivePlane⟩⟩

end OddFeitHigman

end Papers.arxiv_2511_07697
