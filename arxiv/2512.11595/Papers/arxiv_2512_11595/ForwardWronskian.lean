module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Langeveld, David Ralston, "On a tree
   of rational functions related to continued fractions", arXiv:2512.11595 (v1),
   https://arxiv.org/abs/2512.11595. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2512_11595.ForwardTree

import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Derivative Bounds and Polynomial Wronskians on the Forward Farey Tree (`arXiv:2512.11595`)

Formalizes Proposition 2.6 (`\label{prop: increasing functions}`) of Niels Langeveld and David
Ralston, *On a tree of rational functions related to continued fractions* (`arXiv:2512.11595v1`),
proved under standard Lean axioms.

## Main declarations

* `fareyWronskian`, `IsFareyWronskianPair`, `forwardVertex_wronskian`: Polynomial Wronskian
  invariants preserved by `forwardPhi0` and `forwardPhi1`.
* `hasDerivAt_evalForwardTree`, `deriv_evalForwardTree_pos`, `mul_deriv_evalForwardTree_le`,
  `mul_deriv_evalForwardTree_eq_iff`, `mul_deriv_evalForwardTree_eq_iff_eval`:
  Proposition 2.6 (`v'(x) > 0` and `x v'(x) ≤ v(x)` with equality iff `x = 0` and `v(0) = 0`).
-/

public section

namespace Papers.arxiv_2512_11595

open Polynomial

/-! ### Proposition 2.6: Polynomial Wronskian invariants and derivative bounds -/

/-- Polynomial Wronskian `p'(x) q(x) - p(x) q'(x)` evaluated at `x : ℝ`. -/
noncomputable def fareyWronskian (pq : ℤ[X] × ℤ[X]) (x : ℝ) : ℝ :=
  (pq.1.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly pq.2 x -
    evalIntPoly pq.1 x * (pq.2.map (Int.castRingHom ℝ)).derivative.eval x

theorem fareyWronskian_def :
    fareyWronskian = fun pq x ↦
      (pq.1.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly pq.2 x -
        evalIntPoly pq.1 x * (pq.2.map (Int.castRingHom ℝ)).derivative.eval x := by rfl

@[simp] theorem fareyWronskian_apply (pq : ℤ[X] × ℤ[X]) (x : ℝ) :
    fareyWronskian pq x =
      (pq.1.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly pq.2 x -
        evalIntPoly pq.1 x * (pq.2.map (Int.castRingHom ℝ)).derivative.eval x := by rfl

private noncomputable def wronskianZ (p q : ℤ[X]) : ℤ[X] :=
  p.derivative * q - p * q.derivative

private noncomputable def subXMulWronskianZ (p q : ℤ[X]) : ℤ[X] :=
  p * q - X * wronskianZ p q

private noncomputable def divXWronskianZ (p q : ℤ[X]) : ℤ[X] :=
  q.derivative * p.divX - q * p.divX.derivative

private theorem fareyWronskian_eq_evalIntPoly (p q : ℤ[X]) (x : ℝ) :
    fareyWronskian (p, q) x = evalIntPoly (wronskianZ p q) x := by
  rw [fareyWronskian_apply, wronskianZ, evalIntPoly_sub, evalIntPoly_mul, evalIntPoly_mul]
  simp only [evalIntPoly_apply, Polynomial.derivative_map]

private theorem sub_x_mul_fareyWronskian_eq (p q : ℤ[X]) (x : ℝ) :
    evalIntPoly p x * evalIntPoly q x - x * fareyWronskian (p, q) x =
      evalIntPoly (subXMulWronskianZ p q) x := by
  rw [fareyWronskian_eq_evalIntPoly, subXMulWronskianZ, evalIntPoly_sub, evalIntPoly_mul,
    evalIntPoly_mul, evalIntPoly_X]

private theorem eval_divXWronskianZ (p q : ℤ[X]) (x : ℝ) :
    evalIntPoly (divXWronskianZ p q) x =
      (q.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly p.divX x -
        evalIntPoly q x * (p.divX.map (Int.castRingHom ℝ)).derivative.eval x := by
  rw [divXWronskianZ, evalIntPoly_sub, evalIntPoly_mul, evalIntPoly_mul]
  simp only [evalIntPoly_apply, Polynomial.derivative_map]

/-- Pure polynomial Wronskian invariants corresponding to Proposition 2.6. -/
def IsFareyWronskianPair (pq : ℤ[X] × ℤ[X]) : Prop :=
  (∀ x : ℝ, 0 < fareyWronskian pq x) ∧
  (∀ x : ℝ, x * fareyWronskian pq x ≤ evalIntPoly pq.1 x * evalIntPoly pq.2 x) ∧
  (∀ x : ℝ, evalIntPoly pq.1 x * evalIntPoly pq.2 x - x * fareyWronskian pq x = 0 ↔
    x = 0 ∧ pq.1.eval 0 = 0) ∧
  (pq.1.eval 0 = 0 → ∀ x : ℝ,
    0 < (pq.2.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly pq.1.divX x -
      evalIntPoly pq.2 x * (pq.1.divX.map (Int.castRingHom ℝ)).derivative.eval x)

theorem IsFareyWronskianPair_def :
    IsFareyWronskianPair = fun pq ↦
      (∀ x : ℝ, 0 < fareyWronskian pq x) ∧
      (∀ x : ℝ, x * fareyWronskian pq x ≤ evalIntPoly pq.1 x * evalIntPoly pq.2 x) ∧
      (∀ x : ℝ, evalIntPoly pq.1 x * evalIntPoly pq.2 x - x * fareyWronskian pq x = 0 ↔
        x = 0 ∧ pq.1.eval 0 = 0) ∧
      (pq.1.eval 0 = 0 → ∀ x : ℝ,
        0 < (pq.2.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly pq.1.divX x -
          evalIntPoly pq.2 x * (pq.1.divX.map (Int.castRingHom ℝ)).derivative.eval x) := by rfl

theorem IsFareyWronskianPair_iff (pq : ℤ[X] × ℤ[X]) :
    IsFareyWronskianPair pq ↔
      (∀ x : ℝ, 0 < fareyWronskian pq x) ∧
      (∀ x : ℝ, x * fareyWronskian pq x ≤ evalIntPoly pq.1 x * evalIntPoly pq.2 x) ∧
      (∀ x : ℝ, evalIntPoly pq.1 x * evalIntPoly pq.2 x - x * fareyWronskian pq x = 0 ↔
        x = 0 ∧ pq.1.eval 0 = 0) ∧
      (pq.1.eval 0 = 0 → ∀ x : ℝ,
        0 < (pq.2.map (Int.castRingHom ℝ)).derivative.eval x * evalIntPoly pq.1.divX x -
          evalIntPoly pq.2 x * (pq.1.divX.map (Int.castRingHom ℝ)).derivative.eval x) := by
  rw [IsFareyWronskianPair_def]

theorem divX_X_mul_int (r : ℤ[X]) : (X * r).divX = r := by
  ext k; simp [Polynomial.coeff_divX, Polynomial.coeff_X_mul]

private theorem wronskianZ_of_eval_zero {p q : ℤ[X]} (hp0 : p.eval 0 = 0) :
    wronskianZ p q = q * p.divX - X * divXWronskianZ p q := by
  let r := p.divX
  have hp : p = X * r := (X_mul_divX_eq_of_eval_zero hp0).symm
  have hdp : p.derivative = r + X * r.derivative := by
    rw [hp]; simp [Polynomial.derivative_mul]
  change p.derivative * q - p * q.derivative = q * r - X * (q.derivative * r - q * r.derivative)
  rw [hdp, hp]; ring

private theorem subXMulWronskianZ_phi0_zero {p q : ℤ[X]} (hp0 : p.eval 0 = 0) :
    subXMulWronskianZ q (q + p.divX) = q ^ 2 + wronskianZ p q := by
  have hw : wronskianZ q (q + p.divX) = divXWronskianZ p q := by
    rw [wronskianZ, divXWronskianZ, Polynomial.derivative_add]; ring
  rw [subXMulWronskianZ, hw, wronskianZ_of_eval_zero hp0]; ring

private theorem wronskianZ_phi1_zero {p q : ℤ[X]} (hp0 : p.eval 0 = 0) :
    wronskianZ p (q + p.divX) = wronskianZ p q + p.divX ^ 2 := by
  let r := p.divX
  have hp : p = X * r := (X_mul_divX_eq_of_eval_zero hp0).symm
  have hdp : p.derivative = r + X * r.derivative := by
    rw [hp]; simp [Polynomial.derivative_mul]
  change p.derivative * (q + r) - p * (q + r).derivative =
    (p.derivative * q - p * q.derivative) + r ^ 2
  rw [Polynomial.derivative_add, hdp, hp]; ring

private theorem subXMulWronskianZ_phi1_zero {p q : ℤ[X]} (hp0 : p.eval 0 = 0) :
    subXMulWronskianZ p (q + p.divX) = subXMulWronskianZ p q := by
  let r := p.divX
  have hp : p = X * r := (X_mul_divX_eq_of_eval_zero hp0).symm
  have hw := wronskianZ_phi1_zero (q := q) hp0
  rw [subXMulWronskianZ, hw, subXMulWronskianZ]
  change p * (q + r) - X * (wronskianZ p q + r ^ 2) = p * q - X * wronskianZ p q
  rw [hp]; ring

private theorem wronskianZ_phi0_nonzero (p q : ℤ[X]) :
    wronskianZ (X * q) (X * q + p) = subXMulWronskianZ p q := by
  rw [wronskianZ, subXMulWronskianZ, wronskianZ, Polynomial.derivative_add,
    Polynomial.derivative_mul, Polynomial.derivative_X]; ring

private theorem subXMulWronskianZ_phi0_nonzero (p q : ℤ[X]) :
    subXMulWronskianZ (X * q) (X * q + p) = X ^ 2 * (q ^ 2 + wronskianZ p q) := by
  rw [subXMulWronskianZ, wronskianZ_phi0_nonzero, subXMulWronskianZ]; ring

private theorem wronskianZ_phi1_nonzero (p q : ℤ[X]) :
    wronskianZ (X * p) (X * q + p) = p ^ 2 + X ^ 2 * wronskianZ p q := by
  rw [wronskianZ, wronskianZ, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_mul, Polynomial.derivative_X]; ring

private theorem subXMulWronskianZ_phi1_nonzero (p q : ℤ[X]) :
    subXMulWronskianZ (X * p) (X * q + p) = X ^ 2 * subXMulWronskianZ p q := by
  rw [subXMulWronskianZ, wronskianZ_phi1_nonzero, subXMulWronskianZ]; ring

theorem isFareyWronskianPair_forwardRoot : IsFareyWronskianPair forwardRoot := by
  refine (IsFareyWronskianPair_iff _).mpr ⟨?_, ?_, ?_, ?_⟩
  · intro x; simp [fareyWronskian_apply, forwardRoot_fst, forwardRoot_snd]
  · intro x
    have h1 : fareyWronskian forwardRoot x = 1 := by
      simp [fareyWronskian_apply, forwardRoot_fst, forwardRoot_snd]
    have hdiff : evalIntPoly forwardRoot.1 x * evalIntPoly forwardRoot.2 x -
        x * fareyWronskian forwardRoot x = x ^ 2 := by
      rw [h1, forwardRoot_fst, forwardRoot_snd]
      simp only [evalIntPoly_X, evalIntPoly_add, evalIntPoly_one]
      ring
    linarith [sq_nonneg x]
  · intro x
    have h1 : fareyWronskian forwardRoot x = 1 := by
      simp [fareyWronskian_apply, forwardRoot_fst, forwardRoot_snd]
    have hdiff : evalIntPoly forwardRoot.1 x * evalIntPoly forwardRoot.2 x -
        x * fareyWronskian forwardRoot x = x ^ 2 := by
      rw [h1, forwardRoot_fst, forwardRoot_snd]
      simp only [evalIntPoly_X, evalIntPoly_add, evalIntPoly_one]
      ring
    have hx0 : forwardRoot.1.eval 0 = 0 := by simp [forwardRoot_fst]
    rw [hdiff, hx0, eq_self, and_true, sq_eq_zero_iff]
  · intro _ x
    have hd : (X : ℤ[X]).divX = 1 := by simpa using divX_X_mul_int (1 : ℤ[X])
    simp [forwardRoot_fst, forwardRoot_snd, hd]

theorem IsFareyWronskianPair.forwardPhi0 {pq : ℤ[X] × ℤ[X]} (h : IsFareyWronskianPair pq) :
    IsFareyWronskianPair (forwardPhi0 pq) := by
  obtain ⟨hw, hle, heq0, hdiv⟩ := (IsFareyWronskianPair_iff pq).mp h
  rcases pq with ⟨p, q⟩; dsimp only at hw hle heq0 hdiv
  by_cases hp0 : p.eval 0 = 0
  · rw [forwardPhi0_of_eval_zero (pq := (p, q)) hp0]
    have hq0 : q.eval 0 ≠ 0 := fun hqz ↦ by
      have hw0 := hw 0
      simp [fareyWronskian_apply, hp0, hqz] at hw0
    refine (IsFareyWronskianPair_iff _).mpr ⟨?_, ?_, ?_, fun hq0' ↦ absurd hq0' hq0⟩
    · intro x; dsimp only
      have hw' : wronskianZ q (q + p.divX) = divXWronskianZ p q := by
        rw [wronskianZ, divXWronskianZ, Polynomial.derivative_add]; ring
      rw [fareyWronskian_eq_evalIntPoly, hw', eval_divXWronskianZ]
      exact hdiv hp0 x
    · intro x; dsimp only
      rw [← sub_nonneg, sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi0_zero hp0,
        evalIntPoly_add, evalIntPoly_pow, ← fareyWronskian_eq_evalIntPoly]
      linarith [sq_nonneg (evalIntPoly q x), hw x]
    · intro x; dsimp only
      rw [sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi0_zero hp0, evalIntPoly_add,
        evalIntPoly_pow, ← fareyWronskian_eq_evalIntPoly]
      have hpos : 0 < evalIntPoly q x ^ 2 + fareyWronskian (p, q) x := by
        linarith [sq_nonneg (evalIntPoly q x), hw x]
      exact ⟨fun h0 ↦ absurd h0 hpos.ne', fun ⟨_, hq0'⟩ ↦ absurd hq0' hq0⟩
  · rw [forwardPhi0_of_eval_ne_zero (pq := (p, q)) hp0]
    have hB_pos : ∀ x : ℝ, 0 < evalIntPoly p x * evalIntPoly q x - x * fareyWronskian (p, q) x :=
      fun x ↦ lt_of_le_of_ne (sub_nonneg.mpr (hle x)) (fun h0 ↦ hp0 ((heq0 x).mp h0.symm).2)
    refine (IsFareyWronskianPair_iff _).mpr ⟨?_, ?_, ?_, fun _ x ↦ ?_⟩
    · intro x; dsimp only
      rw [fareyWronskian_eq_evalIntPoly, wronskianZ_phi0_nonzero, ← sub_x_mul_fareyWronskian_eq]
      exact hB_pos x
    · intro x; dsimp only
      rw [← sub_nonneg, sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi0_nonzero,
        evalIntPoly_mul, evalIntPoly_pow, evalIntPoly_X, evalIntPoly_add, evalIntPoly_pow,
        ← fareyWronskian_eq_evalIntPoly]
      exact mul_nonneg (sq_nonneg x) (by linarith [sq_nonneg (evalIntPoly q x), hw x])
    · intro x; dsimp only
      rw [sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi0_nonzero, evalIntPoly_mul,
        evalIntPoly_pow, evalIntPoly_X, evalIntPoly_add, evalIntPoly_pow,
        ← fareyWronskian_eq_evalIntPoly]
      have hpos : 0 < evalIntPoly q x ^ 2 + fareyWronskian (p, q) x := by
        linarith [sq_nonneg (evalIntPoly q x), hw x]
      have hx0' : (X * q).eval 0 = 0 := by simp
      rw [hx0', eq_self, and_true, mul_eq_zero, sq_eq_zero_iff, or_iff_left hpos.ne']
    · dsimp only; rw [← eval_divXWronskianZ, divXWronskianZ, divX_X_mul_int]
      have hid : (X * q + p).derivative * q - (X * q + p) * q.derivative =
          q ^ 2 + wronskianZ p q := by
        rw [wronskianZ, Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_X]; ring
      rw [hid, evalIntPoly_add, evalIntPoly_pow, ← fareyWronskian_eq_evalIntPoly]
      linarith [sq_nonneg (evalIntPoly q x), hw x]

theorem IsFareyWronskianPair.forwardPhi1 {pq : ℤ[X] × ℤ[X]} (h : IsFareyWronskianPair pq) :
    IsFareyWronskianPair (forwardPhi1 pq) := by
  obtain ⟨hw, hle, heq0, hdiv⟩ := (IsFareyWronskianPair_iff pq).mp h
  rcases pq with ⟨p, q⟩; dsimp only at hw hle heq0 hdiv
  by_cases hp0 : p.eval 0 = 0
  · rw [forwardPhi1_of_eval_zero (pq := (p, q)) hp0]
    refine (IsFareyWronskianPair_iff _).mpr ⟨?_, ?_, ?_, fun _ x ↦ ?_⟩
    · intro x; dsimp only
      rw [fareyWronskian_eq_evalIntPoly, wronskianZ_phi1_zero hp0, evalIntPoly_add,
        evalIntPoly_pow, ← fareyWronskian_eq_evalIntPoly]
      linarith [sq_nonneg (evalIntPoly p.divX x), hw x]
    · intro x; dsimp only
      rw [← sub_nonneg, sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi1_zero hp0,
        ← sub_x_mul_fareyWronskian_eq]
      exact sub_nonneg.mpr (hle x)
    · intro x; dsimp only
      rw [sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi1_zero hp0,
        ← sub_x_mul_fareyWronskian_eq]
      exact heq0 x
    · dsimp only; rw [← eval_divXWronskianZ]
      have hid : divXWronskianZ p (q + p.divX) = divXWronskianZ p q := by
        rw [divXWronskianZ, divXWronskianZ, Polynomial.derivative_add]; ring
      rw [hid, eval_divXWronskianZ]; exact hdiv hp0 x
  · rw [forwardPhi1_of_eval_ne_zero (pq := (p, q)) hp0]
    have hB_pos : ∀ x : ℝ, 0 < evalIntPoly p x * evalIntPoly q x - x * fareyWronskian (p, q) x :=
      fun x ↦ lt_of_le_of_ne (sub_nonneg.mpr (hle x)) (fun h0 ↦ hp0 ((heq0 x).mp h0.symm).2)
    refine (IsFareyWronskianPair_iff _).mpr ⟨?_, ?_, ?_, fun _ x ↦ ?_⟩
    · intro x; dsimp only
      rw [fareyWronskian_eq_evalIntPoly, wronskianZ_phi1_nonzero, evalIntPoly_add,
        evalIntPoly_pow, evalIntPoly_mul, evalIntPoly_pow, evalIntPoly_X,
        ← fareyWronskian_eq_evalIntPoly]
      by_cases hx : x = 0
      · subst hx; linarith [sq_pos_of_ne_zero (by simpa using hp0 : evalIntPoly p 0 ≠ 0)]
      · linarith [mul_pos (sq_pos_of_ne_zero hx) (hw x), sq_nonneg (evalIntPoly p x)]
    · intro x; dsimp only
      rw [← sub_nonneg, sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi1_nonzero,
        evalIntPoly_mul, evalIntPoly_pow, evalIntPoly_X, ← sub_x_mul_fareyWronskian_eq]
      exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (hle x))
    · intro x; dsimp only
      rw [sub_x_mul_fareyWronskian_eq, subXMulWronskianZ_phi1_nonzero, evalIntPoly_mul,
        evalIntPoly_pow, evalIntPoly_X, ← sub_x_mul_fareyWronskian_eq]
      have hx0' : (X * p).eval 0 = 0 := by simp
      rw [hx0', eq_self, and_true, mul_eq_zero, sq_eq_zero_iff, or_iff_left (hB_pos x).ne']
    · dsimp only; rw [← eval_divXWronskianZ, divXWronskianZ, divX_X_mul_int]
      have hid : (X * q + p).derivative * p - (X * q + p) * p.derivative =
          subXMulWronskianZ p q := by
        rw [subXMulWronskianZ, wronskianZ, Polynomial.derivative_add, Polynomial.derivative_mul,
          Polynomial.derivative_X]; ring
      rw [hid, ← sub_x_mul_fareyWronskian_eq]; exact hB_pos x

/-- Every vertex of the forward Farey polynomial tree satisfies `IsFareyWronskianPair`. -/
theorem forwardVertex_wronskian (w : List Bool) : IsFareyWronskianPair (forwardVertex w) := by
  induction w with
  | nil => rw [forwardVertex_nil]; exact isFareyWronskianPair_forwardRoot
  | cons b w ih =>
    cases b
    · rw [forwardVertex_cons_false]; exact ih.forwardPhi0
    · rw [forwardVertex_cons_true]; exact ih.forwardPhi1

/-- Exact derivative formula for `t ↦ evalForwardTree t w` away from poles. -/
theorem hasDerivAt_evalForwardTree (w : List Bool) {x : ℝ}
    (hq : evalIntPoly (forwardVertex w).2 x ≠ 0) :
    HasDerivAt (fun t ↦ evalForwardTree t w)
      (fareyWronskian (forwardVertex w) x / (evalIntPoly (forwardVertex w).2 x) ^ 2) x := by
  let P := (forwardVertex w).1.map (Int.castRingHom ℝ)
  let Q := (forwardVertex w).2.map (Int.castRingHom ℝ)
  have heq : (fun t ↦ evalForwardTree t w) = fun t ↦ P.eval t / Q.eval t := by
    funext t; rw [evalForwardTree_apply, evalIntRat_apply, evalIntPoly_apply, evalIntPoly_apply]
  have hQ : Q.eval x ≠ 0 := by simpa [Q, evalIntPoly_apply] using hq
  rw [heq]
  have hd := HasDerivAt.div (Polynomial.hasDerivAt P x) (Polynomial.hasDerivAt Q x) hQ
  convert hd using 1
  simp [fareyWronskian_apply, evalIntPoly_apply, P, Q]

/-- Proposition 2.6(1) (`\label{prop: increasing functions}`): `v'(x) > 0` wherever defined. -/
theorem deriv_evalForwardTree_pos (w : List Bool) {x : ℝ}
    (hq : evalIntPoly (forwardVertex w).2 x ≠ 0) :
    0 < deriv (fun t ↦ evalForwardTree t w) x := by
  rw [(hasDerivAt_evalForwardTree w hq).deriv]
  exact div_pos ((IsFareyWronskianPair_iff _).mp (forwardVertex_wronskian w) |>.1 x)
    (sq_pos_of_ne_zero hq)

/-- Proposition 2.6(2): `x * v'(x) ≤ v(x)` wherever `v(x)` is defined. -/
theorem mul_deriv_evalForwardTree_le (w : List Bool) {x : ℝ}
    (hq : evalIntPoly (forwardVertex w).2 x ≠ 0) :
    x * deriv (fun t ↦ evalForwardTree t w) x ≤ evalForwardTree x w := by
  rw [(hasDerivAt_evalForwardTree w hq).deriv, evalForwardTree_apply, evalIntRat_apply]
  have hle := (IsFareyWronskianPair_iff _).mp (forwardVertex_wronskian w) |>.2.1 x
  have hq2 : 0 < evalIntPoly (forwardVertex w).2 x ^ 2 := sq_pos_of_ne_zero hq
  have hdiff : evalIntPoly (forwardVertex w).1 x / evalIntPoly (forwardVertex w).2 x -
      x * (fareyWronskian (forwardVertex w) x / evalIntPoly (forwardVertex w).2 x ^ 2) =
      (evalIntPoly (forwardVertex w).1 x * evalIntPoly (forwardVertex w).2 x -
        x * fareyWronskian (forwardVertex w) x) / evalIntPoly (forwardVertex w).2 x ^ 2 := by
    field_simp [hq]
  rw [← sub_nonneg, hdiff]
  exact div_nonneg (sub_nonneg.mpr hle) hq2.le

/-- Proposition 2.6(3): `x * v'(x) = v(x)` iff `x = 0` and `p(0) = 0`. -/
theorem mul_deriv_evalForwardTree_eq_iff (w : List Bool) {x : ℝ}
    (hq : evalIntPoly (forwardVertex w).2 x ≠ 0) :
    x * deriv (fun t ↦ evalForwardTree t w) x = evalForwardTree x w ↔
      x = 0 ∧ (forwardVertex w).1.eval 0 = 0 := by
  rw [(hasDerivAt_evalForwardTree w hq).deriv, evalForwardTree_apply, evalIntRat_apply]
  have heq0 := (IsFareyWronskianPair_iff _).mp (forwardVertex_wronskian w) |>.2.2.1 x
  have hq2 : evalIntPoly (forwardVertex w).2 x ^ 2 ≠ 0 := pow_ne_zero 2 hq
  have hdiff : evalIntPoly (forwardVertex w).1 x / evalIntPoly (forwardVertex w).2 x -
      x * (fareyWronskian (forwardVertex w) x / evalIntPoly (forwardVertex w).2 x ^ 2) =
      (evalIntPoly (forwardVertex w).1 x * evalIntPoly (forwardVertex w).2 x -
        x * fareyWronskian (forwardVertex w) x) / evalIntPoly (forwardVertex w).2 x ^ 2 := by
    field_simp [hq]
  rw [eq_comm, ← sub_eq_zero, hdiff, div_eq_zero_iff, or_iff_left hq2, heq0]

/-- Proposition 2.6(3) in terms of `evalForwardTree 0 w = 0`. -/
theorem mul_deriv_evalForwardTree_eq_iff_eval (w : List Bool) {x : ℝ}
    (hq : evalIntPoly (forwardVertex w).2 x ≠ 0) :
    x * deriv (fun t ↦ evalForwardTree t w) x = evalForwardTree x w ↔
      x = 0 ∧ evalForwardTree 0 w = 0 := by
  rw [mul_deriv_evalForwardTree_eq_iff w hq, evalForwardTree_apply, evalIntRat_apply,
    evalIntPoly_at_zero, evalIntPoly_at_zero]
  have hq0 : ((Polynomial.eval (0 : ℤ) (forwardVertex w).2 : ℤ) : ℝ) ≠ 0 := by
    exact_mod_cast (forwardVertex_props w).eval_snd_zero_pos.ne'
  rw [div_eq_zero_iff, or_iff_left hq0, Int.cast_eq_zero]

end Papers.arxiv_2512_11595
