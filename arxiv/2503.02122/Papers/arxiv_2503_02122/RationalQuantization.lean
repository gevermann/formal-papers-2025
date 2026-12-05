module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Perrine Jouteur, "Symmetries of the q-deformed real projective line", arXiv:2503.02122 (v2),
https://arxiv.org/abs/2503.02122. Original paper copyright (c) 2026 Perrine Jouteur, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2503_02122/README.md. -/

public import Papers.arxiv_2503_02122.QMatrices

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Right and Left $q$-Rational Quantizations, Equivariance, and Uniqueness of Orbits

Develops the quantized permutation actions of $\mathrm{PGL}_2(\mathbb{Z})$ and
$\mathrm{PSL}_2(\mathbb{Z})$ on $\mathbb{P}^1(\mathbb{Q}(q))$, universal equivariance of
specialization at $q = 1$, the classification of $\mathrm{PSL}_{2,q}(\mathbb{Z})$-orbits liftable
from $\mathbb{P}^1(\mathbb{Q})$, the right and left $q$-rational quantizations $[x]^\sharp$ and
$[x]^\flat$, their $\mathrm{PGL}_2(\mathbb{Z})$ symmetry, and worked examples under standard Lean
axioms.

## Main declarations

* `matRqRatFunc`, `matSqRatFunc`, `matNqRatFunc`, `matJqRatFunc`, `matLqRatFunc`, `pgl2qPerm`,
  `psl2qPerm`, `evalOneP1_map_toRatFunc_smul`, `evalOneP1_pgl2qPerm`, `evalOneP1_psl2qPerm`.
* `inftyFlat`, `psl2qPerm_T_eq_self_iff`, `psl2qPerm_stabilizer_eq_infty_stabilizer_iff`,
  `two_deformations_iff`, `two_deformations_rat_iff`, `two_deformations_orbits`.
* `rightQRat`, `leftQRat`, `rightQRatVal`, `leftQRatVal`, `qUnitRatFunc`, `rightQRatVal_intCast`,
  `leftQRatVal_intCast`, `rightQRatVal_intCast_div`, `leftQRatVal_intCast_div`.
* `psl2qPerm_rightQRat`, `psl2qPerm_leftQRat`, `pgl2qPerm_rightQRat_of_det_eq_neg_one`,
  `pgl2qPerm_leftQRat_of_det_eq_neg_one`, `sharp_and_flat_rational_gl`, `matExThreeHalves`.

## Source correspondence

* Section 1.1 (`\label{two_deformations}`, lines 254–274), Section 1.2
  (`\label{sharp_and_flat}`, lines 356–366), Section 2.1 (lines 587–659), and Appendix B
  (`\label{stab_condition}`, lines 1769–1790) of `arXiv:2503.02122v2`
  (`quantized_symmetriesv4.tex`).
-/

public section

namespace Papers.arxiv_2503_02122

open ModularGroup OnePoint Polynomial
open scoped MatrixGroups OnePoint Polynomial

/-! ### 1. Quantized Permutation Action on `OnePoint (RatFunc ℚ)` and $q = 1$ Equivariance -/

private lemma ratFunc_poly_ne_zero {p : ℚ[X]} {f : RatFunc ℚ}
    (hf : algebraMap ℚ[X] (RatFunc ℚ) p = f) {c : ℚ} (hc : p.eval c ≠ 0) : f ≠ 0 := by
  rw [← hf]; exact RatFunc.algebraMap_ne_zero fun hp ↦ hc (by simp [hp])

private lemma X_sub_one_ne_zero : (RatFunc.X : RatFunc ℚ) - 1 ≠ 0 :=
  ratFunc_poly_ne_zero (p := X - 1) (by simp [RatFunc.algebraMap_X]) (c := 0) (by norm_num)

private lemma one_sub_X_ne_zero : (1 : RatFunc ℚ) - RatFunc.X ≠ 0 :=
  fun h ↦ X_sub_one_ne_zero (by linear_combination -h)

private lemma tRatFunc_ne_zero : (RatFunc.X : RatFunc ℚ) ^ 2 - RatFunc.X + 1 ≠ 0 :=
  ratFunc_poly_ne_zero (p := X ^ 2 - X + 1) (by simp [RatFunc.algebraMap_X]) (c := 1) (by norm_num)

/-- Base-changed generator $R_q$ in `GL (Fin 2) (RatFunc ℚ)`. -/
noncomputable def matRqRatFunc : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.map toRatFunc matRq

/-- Base-changed generator $S_q$ in `GL (Fin 2) (RatFunc ℚ)`. -/
noncomputable def matSqRatFunc : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.map toRatFunc matSq

/-- Base-changed generator $N_q$ in `GL (Fin 2) (RatFunc ℚ)`. -/
noncomputable def matNqRatFunc : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.map toRatFunc matNq

/-- Base-changed generator $J_q$ in `GL (Fin 2) (RatFunc ℚ)`. -/
noncomputable def matJqRatFunc : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.map toRatFunc matJq

/-- Base-changed generator $L_q$ in `GL (Fin 2) (RatFunc ℚ)`. -/
noncomputable def matLqRatFunc : GL (Fin 2) (RatFunc ℚ) :=
  Matrix.GeneralLinearGroup.map toRatFunc matLq

theorem matRqRatFunc_def : matRqRatFunc = Matrix.GeneralLinearGroup.map toRatFunc matRq := by rfl
theorem matSqRatFunc_def : matSqRatFunc = Matrix.GeneralLinearGroup.map toRatFunc matSq := by rfl
theorem matNqRatFunc_def : matNqRatFunc = Matrix.GeneralLinearGroup.map toRatFunc matNq := by rfl
theorem matJqRatFunc_def : matJqRatFunc = Matrix.GeneralLinearGroup.map toRatFunc matJq := by rfl
theorem matLqRatFunc_def : matLqRatFunc = Matrix.GeneralLinearGroup.map toRatFunc matLq := by rfl

@[simp, grind =] theorem coe_matRqRatFunc :
    (matRqRatFunc : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![RatFunc.X, 1; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matRqRatFunc]
@[simp, grind =] theorem coe_matSqRatFunc :
    (matSqRatFunc : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![0, -RatFunc.X⁻¹; 1, 0] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matSqRatFunc]
@[simp, grind =] theorem coe_matNqRatFunc :
    (matNqRatFunc : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![-1, 1 - RatFunc.X⁻¹; RatFunc.X - 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matNqRatFunc]
@[simp, grind =] theorem coe_matJqRatFunc :
    (matJqRatFunc : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) =
      !![RatFunc.X - 1, 1; RatFunc.X, 1 - RatFunc.X] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matJqRatFunc]
@[simp, grind =] theorem coe_matLqRatFunc :
    (matLqRatFunc : Matrix (Fin 2) (Fin 2) (RatFunc ℚ)) = !![RatFunc.X, 0; RatFunc.X, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [matLqRatFunc]

/-- Quantized permutation action of $\mathrm{PGL}_2(\mathbb{Z})$ on
$\mathbb{P}^1(\mathbb{Q}(q))$. -/
noncomputable def pgl2qPerm : PGL(2, ℤ) →* Equiv.Perm (OnePoint (RatFunc ℚ)) :=
  (MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))).comp
    (pglLambdaToRatFunc.comp pgl2qHom)

theorem pgl2qPerm_def :
    pgl2qPerm = (MulAction.toPermHom (PGL(2, RatFunc ℚ)) (OnePoint (RatFunc ℚ))).comp
      (pglLambdaToRatFunc.comp pgl2qHom) := by rfl

theorem pgl2qPerm_smul (M : PGL(2, ℤ)) (f : OnePoint (RatFunc ℚ)) :
    pgl2qPerm M f = pglLambdaToRatFunc (pgl2qHom M) • f := by simp [pgl2qPerm]

/-- Quantized permutation action of $\mathrm{PSL}_2(\mathbb{Z})$ on
$\mathbb{P}^1(\mathbb{Q}(q))$. -/
noncomputable def psl2qPerm : PSL(2, ℤ) →* Equiv.Perm (OnePoint (RatFunc ℚ)) :=
  pgl2qPerm.comp Matrix.ProjectiveSpecialLinearGroup.toPGL

theorem psl2qPerm_def :
    psl2qPerm = pgl2qPerm.comp Matrix.ProjectiveSpecialLinearGroup.toPGL := by rfl

@[grind =] theorem psl2qPerm_apply (γ : PSL(2, ℤ)) :
    psl2qPerm γ = pgl2qPerm (Matrix.ProjectiveSpecialLinearGroup.toPGL γ) := by rfl

@[simp] theorem pgl2qPerm_pglT_apply (f : OnePoint (RatFunc ℚ)) :
    pgl2qPerm pglT f = matRqRatFunc • f := by
  rw [pgl2qPerm_smul, pgl2qHom_pglT, pglRq_def, pglLambdaToRatFunc_mk, pglMk_smul, matRqRatFunc_def]
@[simp] theorem pgl2qPerm_pglS_apply (f : OnePoint (RatFunc ℚ)) :
    pgl2qPerm pglS f = matSqRatFunc • f := by
  rw [pgl2qPerm_smul, pgl2qHom_pglS, pglSq_def, pglLambdaToRatFunc_mk, pglMk_smul, matSqRatFunc_def]
@[simp] theorem pgl2qPerm_pglN_apply (f : OnePoint (RatFunc ℚ)) :
    pgl2qPerm pglN f = matNqRatFunc • f := by
  rw [pgl2qPerm_smul, pgl2qHom_pglN, pglNq_def, pglLambdaToRatFunc_mk, pglMk_smul, matNqRatFunc_def]
@[simp] theorem pgl2qPerm_pglJ_apply (f : OnePoint (RatFunc ℚ)) :
    pgl2qPerm pglJ f = matJqRatFunc • f := by
  rw [pgl2qPerm_smul, pgl2qHom_pglJ, pglJq_def, pglLambdaToRatFunc_mk, pglMk_smul, matJqRatFunc_def]

theorem pgl2qPerm_injective : Function.Injective pgl2qPerm :=
  (MulAction.toPerm_injective (α := PGL(2, RatFunc ℚ)) (β := OnePoint (RatFunc ℚ))).comp
    (pglLambdaToRatFunc_injective.comp pgl2qHom_injective)

theorem psl2qPerm_injective : Function.Injective psl2qPerm :=
  pgl2qPerm_injective.comp Matrix.ProjectiveSpecialLinearGroup.toPGL_injective

private noncomputable def projRatio {K : Type*} [Field K] [DecidableEq K] (x y : K) : OnePoint K :=
  if y = 0 then ∞ else ((x / y : K) : OnePoint K)

private lemma projRatio_mul_left {K : Type*} [Field K] [DecidableEq K] {s : K} (hs : s ≠ 0)
    (x y : K) : projRatio (s * x) (s * y) = projRatio x y := by
  simp only [projRatio, mul_eq_zero, hs, false_or]
  split_ifs <;> [rfl; rw [mul_div_mul_left _ _ hs]]

private lemma gl2_smul_projRatio {K : Type*} [Field K] [DecidableEq K] (H : GL (Fin 2) K)
    {p q : K} (hpq : p ≠ 0 ∨ q ≠ 0) :
    H • projRatio p q = projRatio (H 0 0 * p + H 0 1 * q) (H 1 0 * p + H 1 1 * q) := by
  by_cases hq : q = 0
  · have hp := hpq.resolve_right (not_not.mpr hq)
    simp only [projRatio, hq, ↓reduceIte, mul_zero, add_zero, smul_infty_eq_ite, mul_eq_zero, hp,
      or_false]
    split_ifs <;> [rfl; rw [mul_div_mul_right _ _ hp]]
  · simp only [projRatio, hq, ↓reduceIte, smul_some_eq_ite]
    have hden : H 1 0 * (p / q) + H 1 1 = (H 1 0 * p + H 1 1 * q) / q := by field_simp
    have hiff : H 1 0 * (p / q) + H 1 1 = 0 ↔ H 1 0 * p + H 1 1 * q = 0 := by
      rw [hden, div_eq_zero_iff, or_iff_left hq]
    by_cases hbot : H 1 0 * p + H 1 1 * q = 0
    · simp [hbot, hiff.mpr hbot]
    · simp only [hbot, mt hiff.mp hbot, ↓reduceIte, coe_eq_coe]
      rw [div_eq_div_iff (mt hiff.mp hbot) hbot, hden]; field_simp

private lemma evalOneP1_projRatio_poly {P Q : ℚ[X]} (hPQ : P.eval 1 ≠ 0 ∨ Q.eval 1 ≠ 0) :
    evalOneP1 (projRatio (algebraMap ℚ[X] (RatFunc ℚ) P) (algebraMap ℚ[X] (RatFunc ℚ) Q)) =
      projRatio (P.eval 1) (Q.eval 1) := by
  by_cases hQ : Q = 0
  · simp [projRatio, hQ]
  · have hQ_alg := RatFunc.algebraMap_ne_zero (K := ℚ) hQ
    simp only [projRatio, hQ_alg, ↓reduceIte, evalOneP1_coe]
    by_cases hq1 : Q.eval 1 = 0
    · set r : RatFunc ℚ := algebraMap ℚ[X] (RatFunc ℚ) P / algebraMap ℚ[X] (RatFunc ℚ) Q
      have hrD : r * algebraMap ℚ[X] (RatFunc ℚ) r.denom = algebraMap ℚ[X] (RatFunc ℚ) r.num := by
        nth_rw 1 [← RatFunc.num_div_denom r]
        exact div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero r.denom_ne_zero)
      have hpoly : r.num * Q = P * r.denom := FaithfulSMul.algebraMap_injective ℚ[X] (RatFunc ℚ)
        (by rw [map_mul, map_mul, ← hrD, mul_assoc, mul_comm (algebraMap _ _ r.denom), ← mul_assoc,
          div_mul_cancel₀ _ hQ_alg])
      have hev := congrArg (eval (1 : ℚ)) hpoly
      rw [eval_mul, eval_mul, hq1, mul_zero] at hev
      simp [evalOneRatFunc_def, hq1,
        (mul_eq_zero.mp hev.symm).resolve_left (hPQ.resolve_right (not_not.mpr hq1))]
    · rw [evalOneRatFunc_div P Q hq1]; simp [hq1]

private lemma exists_num_of_denom_dvd (x : LambdaRing) {D : ℚ[X]}
    (hdvd : (toRatFunc x).denom ∣ D) :
    ∃ a : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) D * toRatFunc x = algebraMap ℚ[X] (RatFunc ℚ) a ∧
      a.eval 1 = D.eval 1 * (evalOneLambda x : ℚ) := by
  obtain ⟨R, rfl⟩ := hdvd
  have hd1 := ratFunc_denom_eval_one_ne_zero x
  have h1 : ((evalOneLambda x : ℚ) : OnePoint ℚ) =
      (((toRatFunc x).num.eval 1 / (toRatFunc x).denom.eval 1 : ℚ) : OnePoint ℚ) := by
    rw [← evalOneRatFunc_toRatFunc x, ← evalOneRatFunc_div _ _ hd1, RatFunc.num_div_denom]
  refine ⟨(toRatFunc x).num * R, ?_,
    by simp [eval_mul, ((eq_div_iff hd1).mp (coe_eq_coe.mp h1)).symm]; ring⟩
  rw [map_mul, map_mul, mul_right_comm, mul_comm _ (toRatFunc x)]
  nth_rw 1 [← RatFunc.num_div_denom (toRatFunc x)]
  rw [div_mul_cancel₀ _ (RatFunc.algebraMap_ne_zero (toRatFunc x).denom_ne_zero)]

private lemma gl2_rat_apply_ne_zero_zero (H : GL (Fin 2) ℚ) {p q : ℚ} (hpq : p ≠ 0 ∨ q ≠ 0) :
    H 0 0 * p + H 0 1 * q ≠ 0 ∨ H 1 0 * p + H 1 1 * q ≠ 0 := by
  by_contra! h
  have hdet : H 0 0 * H 1 1 - H 0 1 * H 1 0 ≠ 0 := by
    rw [← Matrix.det_fin_two, ← Matrix.GeneralLinearGroup.val_det_apply]; exact Units.ne_zero H.det
  exact hpq.elim
    (fun hp ↦ hp ((mul_eq_zero.mp (by linear_combination H 1 1 * h.1 - H 0 1 * h.2)).resolve_left
      hdet))
    (fun hq ↦ hq ((mul_eq_zero.mp (by linear_combination -H 1 0 * h.1 + H 0 0 * h.2)).resolve_left
      hdet))

/-- Universal $q = 1$ specialization equivariance for $G \in \mathrm{GL}_2(\Lambda)$ acting on
$f \in \mathbb{P}^1(\mathbb{Q}(q))$. -/
theorem evalOneP1_map_toRatFunc_smul (G : GL (Fin 2) LambdaRing) (f : OnePoint (RatFunc ℚ)) :
    evalOneP1 (Matrix.GeneralLinearGroup.map toRatFunc G • f) =
      pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map evalOneLambda G)) •
        evalOneP1 f := by
  classical
  let D : ℚ[X] := ∏ p : Fin 2 × Fin 2, (toRatFunc (G p.1 p.2)).denom
  have hD1 : D.eval 1 ≠ 0 := by
    rw [eval_prod]; exact Finset.prod_ne_zero_iff.mpr fun _ _ ↦ ratFunc_denom_eval_one_ne_zero _
  have hD_alg : algebraMap ℚ[X] (RatFunc ℚ) D ≠ 0 :=
    RatFunc.algebraMap_ne_zero fun h ↦ hD1 (by rw [h, eval_zero])
  choose a ha he using fun i j : Fin 2 ↦
    exists_num_of_denom_dvd (G i j) (D := D) (Finset.dvd_prod_of_mem _ (Finset.mem_univ (i, j)))
  let H := Matrix.GeneralLinearGroup.map (Int.castRingHom ℚ)
    (Matrix.GeneralLinearGroup.map evalOneLambda G)
  obtain ⟨P, Q, hPQ1, rfl⟩ : ∃ P Q : ℚ[X], (P.eval 1 ≠ 0 ∨ Q.eval 1 ≠ 0) ∧
      f = projRatio (algebraMap ℚ[X] (RatFunc ℚ) P) (algebraMap ℚ[X] (RatFunc ℚ) Q) := by
    cases f using OnePoint.rec with
    | infty => exact ⟨1, 0, Or.inl (by norm_num), by simp [projRatio]⟩
    | coe r =>
      refine ⟨r.num, r.denom, ?_,
        by simp [projRatio, RatFunc.algebraMap_ne_zero r.denom_ne_zero, RatFunc.num_div_denom]⟩
      obtain ⟨u, v, huv⟩ := RatFunc.isCoprime_num_denom r
      by_contra! h0; have := congrArg (eval (1 : ℚ)) huv; simp [h0.1, h0.2] at this
  have hPQ_alg : algebraMap ℚ[X] (RatFunc ℚ) P ≠ 0 ∨ algebraMap ℚ[X] (RatFunc ℚ) Q ≠ 0 :=
    hPQ1.imp (fun h ↦ RatFunc.algebraMap_ne_zero fun h0 ↦ h (by simp [h0]))
      (fun h ↦ RatFunc.algebraMap_ne_zero fun h0 ↦ h (by simp [h0]))
  let Np : Fin 2 → ℚ[X] := fun i ↦ a i 0 * P + a i 1 * Q
  have hDmul (i : Fin 2) : algebraMap ℚ[X] (RatFunc ℚ) D *
      (toRatFunc (G i 0) * algebraMap ℚ[X] (RatFunc ℚ) P +
        toRatFunc (G i 1) * algebraMap ℚ[X] (RatFunc ℚ) Q) =
      algebraMap ℚ[X] (RatFunc ℚ) (Np i) := by
    simp only [Np, map_add, map_mul]
    linear_combination ha i 0 * algebraMap ℚ[X] (RatFunc ℚ) P +
      ha i 1 * algebraMap ℚ[X] (RatFunc ℚ) Q
  have hNpeval (i : Fin 2) : (Np i).eval 1 = D.eval 1 * (H i 0 * P.eval 1 + H i 1 * Q.eval 1) := by
    simp only [Np, eval_add, eval_mul, he, H, Matrix.GeneralLinearGroup.map_apply,
      eq_intCast]; ring
  have hNM1 : (Np 0).eval 1 ≠ 0 ∨ (Np 1).eval 1 ≠ 0 := by
    rw [hNpeval 0, hNpeval 1]
    exact (gl2_rat_apply_ne_zero_zero H hPQ1).imp (mul_ne_zero hD1) (mul_ne_zero hD1)
  rw [pgl2zToPGL2_mk, pglMk_smul, evalOneP1_projRatio_poly hPQ1, gl2_smul_projRatio _ hPQ_alg]
  simp only [Matrix.GeneralLinearGroup.map_apply]
  rw [← projRatio_mul_left hD_alg, hDmul 0, hDmul 1, evalOneP1_projRatio_poly hNM1, hNpeval 0,
    hNpeval 1, projRatio_mul_left hD1]
  exact (gl2_smul_projRatio H hPQ1).symm

/-- Universal $q = 1$ specialization equivariance for `PGL(2, LambdaRing)`. -/
theorem evalOneP1_pglLambdaToRatFunc_smul (P : PGL(2, LambdaRing)) (f : OnePoint (RatFunc ℚ)) :
    evalOneP1 (pglLambdaToRatFunc P • f) =
      pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.map evalOneLambda P) • evalOneP1 f := by
  induction P using Matrix.ProjGenLinGroup.induction_on with | mk G =>
  rw [pglLambdaToRatFunc_mk, pglMk_smul, Matrix.ProjGenLinGroup.map_mk,
    evalOneP1_map_toRatFunc_smul]

@[simp] theorem evalOneP1_pgl2qPerm (M : PGL(2, ℤ)) (f : OnePoint (RatFunc ℚ)) :
    evalOneP1 (pgl2qPerm M f) = pgl2zToPGL2 ℚ M • evalOneP1 f := by
  rw [pgl2qPerm_smul, evalOneP1_pglLambdaToRatFunc_smul, map_evalOneLambda_pgl2qHom]

@[simp] theorem evalOneP1_psl2qPerm (M : PSL(2, ℤ)) (f : OnePoint (RatFunc ℚ)) :
    evalOneP1 (psl2qPerm M f) = psl2zToPSL2 ℚ M • evalOneP1 f := by
  rw [psl2qPerm_apply, evalOneP1_pgl2qPerm, pgl2zToPGL2_toPGL_smul]

/-! ### 2. Classification of $\mathrm{PSL}_{2,q}(\mathbb{Z})$-Orbits Deforming
$\mathbb{P}^1(\mathbb{Q})$ -/

/-- The left $q$-deformation $[\infty]_q^\flat = \frac{1}{1 - q}$ of $\infty$ in
`OnePoint (RatFunc ℚ)`. -/
noncomputable def inftyFlat : OnePoint (RatFunc ℚ) :=
  (((1 - RatFunc.X)⁻¹ : RatFunc ℚ) : OnePoint (RatFunc ℚ))

theorem inftyFlat_def :
    inftyFlat = (((1 - RatFunc.X)⁻¹ : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by rfl

@[simp] theorem evalOneP1_inftyFlat : evalOneP1 inftyFlat = ∞ := by
  have hrep : inftyFlat = projRatio (algebraMap ℚ[X] (RatFunc ℚ) 1)
      (algebraMap ℚ[X] (RatFunc ℚ) (1 - Polynomial.X)) := by
    simp [inftyFlat_def, projRatio, RatFunc.algebraMap_X, one_sub_X_ne_zero]
  rw [hrep, evalOneP1_projRatio_poly (Or.inl (by norm_num))]; simp [projRatio]

private lemma psl2qPerm_T_apply (f : OnePoint (RatFunc ℚ)) :
    psl2qPerm (ModularGroup.T : PSL(2, ℤ)) f = pglLambdaToRatFunc pglRq • f := by
  rw [psl2qPerm_apply, ← ModularGroup.pglT_def, pgl2qPerm_smul, pgl2qHom_pglT]

/-- Fixed points of $R_q$ on $\mathbb{P}^1(\mathbb{Q}(q))$ are $\infty$ and $[\infty]^\flat$. -/
theorem psl2qPerm_T_eq_self_iff (f : OnePoint (RatFunc ℚ)) :
    psl2qPerm (ModularGroup.T : PSL(2, ℤ)) f = f ↔ f = ∞ ∨ f = inftyFlat := by
  rw [psl2qPerm_T_apply]
  cases f using OnePoint.rec with
  | infty => simp
  | coe r =>
    rw [pglRq_smul_coe, inftyFlat_def, OnePoint.coe_eq_coe, OnePoint.coe_eq_coe]
    simp only [OnePoint.coe_ne_infty, false_or]
    refine ⟨fun h ↦ eq_inv_of_mul_eq_one_right (by linear_combination -h), ?_⟩
    rintro rfl; linear_combination -(mul_inv_cancel₀ one_sub_X_ne_zero)

private lemma perm_zpow_fix {α : Type*} (σ : Equiv.Perm α) {a : α} (ha : σ a = a) (k : ℤ) :
    (σ ^ k) a = a := by
  induction k using Int.induction_on with
  | zero => rfl
  | succ m ih => rw [zpow_add_one, Equiv.Perm.mul_apply, ha, ih]
  | pred m ih =>
    have ha' : σ⁻¹ a = a := σ.symm_apply_eq.mpr ha.symm
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ha', ih]

/-- Stabilizer characterization: $\mathrm{Stab}_{\mathrm{PSL}_{2,q}(\mathbb{Z})}(f) =
\mathrm{Stab}_{\mathrm{PSL}_2(\mathbb{Z})}(\infty)$ iff $f \in \{\infty, [\infty]^\flat\}$. -/
theorem psl2qPerm_stabilizer_eq_infty_stabilizer_iff (f : OnePoint (RatFunc ℚ)) :
    (∀ M : PSL(2, ℤ),
      psl2qPerm M f = f ↔ ModularGroup.psl2zToPSL2 ℚ M • (∞ : OnePoint ℚ) = ∞) ↔
      f = ∞ ∨ f = inftyFlat := by
  refine ⟨fun h ↦ (psl2qPerm_T_eq_self_iff f).mp ((h ModularGroup.T).mpr
    ((ModularGroup.mem_stabilizer_psl2z_infty_iff _).mpr ⟨1, (zpow_one _).symm⟩)), fun hf ↦ ?_⟩
  have hev : evalOneP1 f = ∞ := by rcases hf with rfl | rfl <;> simp
  have hT := (psl2qPerm_T_eq_self_iff f).mpr hf
  refine fun M ↦ ⟨fun hM ↦ ?_, fun hM ↦ ?_⟩
  · have := congrArg evalOneP1 hM; rwa [evalOneP1_psl2qPerm, hev] at this
  · obtain ⟨k, rfl⟩ := (ModularGroup.mem_stabilizer_psl2z_infty_iff M).mp hM
    rw [map_zpow]; exact perm_zpow_fix (psl2qPerm ModularGroup.T) hT k

theorem psl2qPerm_stabilizer_eq_zpowers_T_iff (f : OnePoint (RatFunc ℚ)) :
    (∀ M : PSL(2, ℤ), psl2qPerm M f = f ↔ M ∈ Subgroup.zpowers (ModularGroup.T : PSL(2, ℤ))) ↔
      f = ∞ ∨ f = inftyFlat := by
  rw [← psl2qPerm_stabilizer_eq_infty_stabilizer_iff]
  refine forall_congr' fun M ↦ iff_congr Iff.rfl ?_
  rw [ModularGroup.mem_stabilizer_psl2z_infty_iff, Subgroup.mem_zpowers_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩

private lemma psl2zToPSL2_S_smul_infty :
    ModularGroup.psl2zToPSL2 ℚ (ModularGroup.S : PSL(2, ℤ)) • (∞ : OnePoint ℚ) =
      ((0 : ℚ) : OnePoint ℚ) := by
  rw [← ModularGroup.pgl2zToPGL2_toPGL_smul, ← ModularGroup.pglS_def,
    show ModularGroup.pglS = ModularGroup.pglN * ModularGroup.pglJ by
      rw [ModularGroup.pglJ_def, ← mul_assoc, ← sq, ModularGroup.pglN_sq, one_mul],
    map_mul, mul_smul, ModularGroup.pgl2zToPGL2_pglJ_smul_infty,
    ModularGroup.pgl2zToPGL2_pglN_smul_coe, neg_zero]

private lemma existsUnique_orbit_lift_of_eq_infty_or_flat {f : OnePoint (RatFunc ℚ)}
    (hf : f = ∞ ∨ f = inftyFlat) :
    evalOneP1 f = ∞ ∧ ∀ x : OnePoint ℚ, ∃! g : OnePoint (RatFunc ℚ),
      (∃ M : PSL(2, ℤ), psl2qPerm M f = g) ∧ evalOneP1 g = x := by
  have hf1 : evalOneP1 f = ∞ := by rcases hf with rfl | rfl <;> simp
  have hstab := (psl2qPerm_stabilizer_eq_infty_stabilizer_iff f).mpr hf
  refine ⟨hf1, fun x ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := ModularGroup.exists_psl2z_smul_infty_eq x
  refine ⟨psl2qPerm M₀ f, ⟨⟨M₀, rfl⟩, by rw [evalOneP1_psl2qPerm, hf1, hM₀]⟩, ?_⟩
  rintro _ ⟨⟨M₁, rfl⟩, hM₁⟩
  rw [evalOneP1_psl2qPerm, hf1] at hM₁
  have hperm := (hstab (M₀⁻¹ * M₁)).mpr
    (by rw [map_mul, map_inv, mul_smul, hM₁, ← hM₀, inv_smul_smul])
  rwa [map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq] at hperm

/-- Classification of $q$-deformations of $\infty$ via unique lifting over $x \in \mathbb{Q}$. -/
theorem two_deformations_rat_iff (f : OnePoint (RatFunc ℚ)) :
    (evalOneP1 f = ∞ ∧ ∀ x : ℚ, ∃! g : OnePoint (RatFunc ℚ),
      (∃ M : PSL(2, ℤ), psl2qPerm M f = g) ∧ evalOneP1 g = (x : OnePoint ℚ)) ↔
      f = ∞ ∨ f = inftyFlat := by
  refine ⟨?_, fun hf ↦
    let ⟨h1, h2⟩ := existsUnique_orbit_lift_of_eq_infty_or_flat hf
    ⟨h1, fun x ↦ h2 (x : OnePoint ℚ)⟩⟩
  rintro ⟨hf1, huniq⟩
  have hT_inf : ModularGroup.psl2zToPSL2 ℚ (ModularGroup.T : PSL(2, ℤ)) • (∞ : OnePoint ℚ) =
      ∞ := (ModularGroup.mem_stabilizer_psl2z_infty_iff _).mpr ⟨1, (zpow_one _).symm⟩
  have hS : evalOneP1 (psl2qPerm (ModularGroup.S : PSL(2, ℤ)) f) = ((0 : ℚ) : OnePoint ℚ) := by
    rw [evalOneP1_psl2qPerm, hf1, psl2zToPSL2_S_smul_infty]
  have hST : evalOneP1 (psl2qPerm ((ModularGroup.S : PSL(2, ℤ)) * ModularGroup.T) f) =
      ((0 : ℚ) : OnePoint ℚ) := by
    rw [evalOneP1_psl2qPerm, map_mul, mul_smul, hf1, hT_inf, psl2zToPSL2_S_smul_infty]
  have heq := (huniq 0).unique ⟨⟨_, rfl⟩, hST⟩ ⟨⟨_, rfl⟩, hS⟩
  rw [map_mul, Equiv.Perm.mul_apply] at heq
  exact (psl2qPerm_T_eq_self_iff f).mp ((psl2qPerm ModularGroup.S).injective heq)

/-- Classification of $q$-deformations of $\infty$ whose $\mathrm{PSL}_{2,q}(\mathbb{Z})$-orbit
contains a unique $q$-deformation of every $x \in \mathbb{P}^1(\mathbb{Q})$. -/
theorem two_deformations_iff (f : OnePoint (RatFunc ℚ)) :
    (evalOneP1 f = ∞ ∧ ∀ x : OnePoint ℚ, ∃! g : OnePoint (RatFunc ℚ),
      (∃ M : PSL(2, ℤ), psl2qPerm M f = g) ∧ evalOneP1 g = x) ↔
      f = ∞ ∨ f = inftyFlat :=
  ⟨fun ⟨hf1, huniq⟩ ↦ (two_deformations_rat_iff f).mp ⟨hf1, fun x ↦ huniq (x : OnePoint ℚ)⟩,
   existsUnique_orbit_lift_of_eq_infty_or_flat⟩

/-- Orbit-level classification of $\mathrm{PSL}_{2,q}(\mathbb{Z})$-orbits lifting
$\mathbb{P}^1(\mathbb{Q})$ bijectively at $q = 1$. -/
theorem two_deformations_orbits (f : OnePoint (RatFunc ℚ)) :
    (∀ x : OnePoint ℚ, ∃! g : OnePoint (RatFunc ℚ),
      (∃ M : PSL(2, ℤ), psl2qPerm M f = g) ∧ evalOneP1 g = x) ↔
      (∃ M : PSL(2, ℤ), psl2qPerm M ∞ = f) ∨
        (∃ M : PSL(2, ℤ), psl2qPerm M inftyFlat = f) := by
  have horb_equiv : ∀ (A : PSL(2, ℤ)) (h g : OnePoint (RatFunc ℚ)),
      (∃ M : PSL(2, ℤ), psl2qPerm M (psl2qPerm A h) = g) ↔
        (∃ M : PSL(2, ℤ), psl2qPerm M h = g) := fun A h g ↦
    ⟨fun ⟨M, hM⟩ ↦ ⟨M * A, by rwa [map_mul, Equiv.Perm.mul_apply]⟩,
     fun ⟨M, hM⟩ ↦ ⟨M * A⁻¹, by rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel_right, hM]⟩⟩
  constructor
  · intro huniq
    obtain ⟨_, ⟨⟨A, rfl⟩, hg₀_ev⟩, _⟩ := huniq ∞
    have hg₀_uniq : ∀ x : OnePoint ℚ, ∃! g : OnePoint (RatFunc ℚ),
        (∃ M : PSL(2, ℤ), psl2qPerm M (psl2qPerm A f) = g) ∧ evalOneP1 g = x :=
      fun x ↦ by simpa only [horb_equiv A f] using huniq x
    have hinv : psl2qPerm A⁻¹ (psl2qPerm A f) = f := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    exact ((two_deformations_iff (psl2qPerm A f)).mp ⟨hg₀_ev, hg₀_uniq⟩).imp
      (fun h1 ↦ ⟨A⁻¹, by rwa [← h1]⟩) (fun h2 ↦ ⟨A⁻¹, by rwa [← h2]⟩)
  · rintro (⟨A, rfl⟩ | ⟨A, rfl⟩) x
    · simpa only [horb_equiv A ∞] using ((two_deformations_iff ∞).mpr (Or.inl rfl)).2 x
    · simpa only [horb_equiv A inftyFlat] using
        ((two_deformations_iff inftyFlat).mpr (Or.inr rfl)).2 x

/-! ### 3. Right and Left Rational Quantizations $[x]^\sharp$ and $[x]^\flat$ -/

/-- Right $q$-rational quantization $[x]^\sharp = M_q \cdot \infty \in
\mathbb{P}^1(\mathbb{Q}(q))$. -/
noncomputable def rightQRat (x : OnePoint ℚ) : OnePoint (RatFunc ℚ) :=
  psl2qPerm (Classical.choose (ModularGroup.exists_psl2z_smul_infty_eq x)) ∞

/-- Left $q$-rational quantization $[x]^\flat = M_q \cdot \frac{1}{1 - q} \in
\mathbb{P}^1(\mathbb{Q}(q))$. -/
noncomputable def leftQRat (x : OnePoint ℚ) : OnePoint (RatFunc ℚ) :=
  psl2qPerm (Classical.choose (ModularGroup.exists_psl2z_smul_infty_eq x)) inftyFlat

private lemma psl2qPerm_eq_of_smul_infty {f₀ : OnePoint (RatFunc ℚ)}
    (hf₀ : psl2qPerm (ModularGroup.T : PSL(2, ℤ)) f₀ = f₀) {M : PSL(2, ℤ)} {x : OnePoint ℚ}
    (hM : ModularGroup.psl2zToPSL2 ℚ M • (∞ : OnePoint ℚ) = x) :
    psl2qPerm (Classical.choose (ModularGroup.exists_psl2z_smul_infty_eq x)) f₀ =
      psl2qPerm M f₀ := by
  let M₀ := Classical.choose (ModularGroup.exists_psl2z_smul_infty_eq x)
  have hM₀ := Classical.choose_spec (ModularGroup.exists_psl2z_smul_infty_eq x)
  obtain ⟨k, hk⟩ := (ModularGroup.mem_stabilizer_psl2z_infty_iff (M₀⁻¹ * M)).mp
    (by rw [map_mul, map_inv, mul_smul, hM, ← hM₀, inv_smul_smul])
  rw [show M = M₀ * (ModularGroup.T : PSL(2, ℤ)) ^ k by rw [← hk, ← mul_assoc, mul_inv_cancel,
    one_mul], map_mul, Equiv.Perm.mul_apply, map_zpow, perm_zpow_fix _ hf₀]

theorem rightQRat_eq_of_smul_infty {M : PSL(2, ℤ)} {x : OnePoint ℚ}
    (hM : ModularGroup.psl2zToPSL2 ℚ M • (∞ : OnePoint ℚ) = x) :
    rightQRat x = psl2qPerm M ∞ :=
  psl2qPerm_eq_of_smul_infty ((psl2qPerm_T_eq_self_iff ∞).mpr (Or.inl rfl)) hM

theorem leftQRat_eq_of_smul_infty {M : PSL(2, ℤ)} {x : OnePoint ℚ}
    (hM : ModularGroup.psl2zToPSL2 ℚ M • (∞ : OnePoint ℚ) = x) :
    leftQRat x = psl2qPerm M inftyFlat :=
  psl2qPerm_eq_of_smul_infty ((psl2qPerm_T_eq_self_iff inftyFlat).mpr (Or.inr rfl)) hM

@[simp, grind =] theorem rightQRat_infty : rightQRat ∞ = ∞ := by
  rw [rightQRat_eq_of_smul_infty (M := 1) (by simp), map_one, Equiv.Perm.one_apply]

@[simp, grind =] theorem leftQRat_infty : leftQRat ∞ = inftyFlat := by
  rw [leftQRat_eq_of_smul_infty (M := 1) (by simp), map_one, Equiv.Perm.one_apply]

@[simp] theorem evalOneP1_rightQRat (x : OnePoint ℚ) : evalOneP1 (rightQRat x) = x := by
  rw [rightQRat, evalOneP1_psl2qPerm, evalOneP1_infty,
    Classical.choose_spec (ModularGroup.exists_psl2z_smul_infty_eq x)]

@[simp] theorem evalOneP1_leftQRat (x : OnePoint ℚ) : evalOneP1 (leftQRat x) = x := by
  rw [leftQRat, evalOneP1_psl2qPerm, evalOneP1_inftyFlat,
    Classical.choose_spec (ModularGroup.exists_psl2z_smul_infty_eq x)]

theorem rightQRat_injective : Function.Injective rightQRat :=
  Function.LeftInverse.injective evalOneP1_rightQRat

theorem leftQRat_injective : Function.Injective leftQRat :=
  Function.LeftInverse.injective evalOneP1_leftQRat

theorem rightQRat_eq_infty_iff (x : OnePoint ℚ) : rightQRat x = ∞ ↔ x = ∞ :=
  ⟨fun hx ↦ by rw [← evalOneP1_rightQRat x, hx, evalOneP1_infty],
   fun hx ↦ by rw [hx, rightQRat_infty]⟩

theorem leftQRat_ne_infty (x : OnePoint ℚ) : leftQRat x ≠ ∞ := fun hx ↦ by
  have hx_inf : x = ∞ := by rw [← evalOneP1_leftQRat x, hx, evalOneP1_infty]
  rw [hx_inf, leftQRat_infty, inftyFlat_def] at hx
  exact OnePoint.coe_ne_infty _ hx

private lemma exists_coe_of_ne_infty {f : OnePoint (RatFunc ℚ)} (hf : f ≠ ∞) :
    ∃ r : RatFunc ℚ, (r : OnePoint (RatFunc ℚ)) = f := by
  cases f using OnePoint.rec with
  | infty => exact (hf rfl).elim
  | coe r => exact ⟨r, rfl⟩

/-- Finite rational-function value $[r]^\sharp \in \mathbb{Q}(q)$ for $r \in \mathbb{Q}$. -/
noncomputable def rightQRatVal (r : ℚ) : RatFunc ℚ :=
  Classical.choose <| exists_coe_of_ne_infty <|
    (rightQRat_eq_infty_iff (r : OnePoint ℚ)).not.mpr (OnePoint.coe_ne_infty r)

@[simp, grind =] theorem coe_rightQRatVal (r : ℚ) :
    (rightQRatVal r : OnePoint (RatFunc ℚ)) = rightQRat (r : OnePoint ℚ) :=
  Classical.choose_spec <| exists_coe_of_ne_infty <|
    (rightQRat_eq_infty_iff (r : OnePoint ℚ)).not.mpr (OnePoint.coe_ne_infty r)

/-- Finite rational-function value $[x]^\flat \in \mathbb{Q}(q)$ for
$x \in \mathbb{P}^1(\mathbb{Q})$. -/
noncomputable def leftQRatVal (x : OnePoint ℚ) : RatFunc ℚ :=
  Classical.choose <| exists_coe_of_ne_infty (leftQRat_ne_infty x)

@[simp, grind =] theorem coe_leftQRatVal (x : OnePoint ℚ) :
    (leftQRatVal x : OnePoint (RatFunc ℚ)) = leftQRat x :=
  Classical.choose_spec <| exists_coe_of_ne_infty (leftQRat_ne_infty x)

@[simp] theorem evalOneRatFunc_rightQRatVal (r : ℚ) :
    evalOneRatFunc (rightQRatVal r) = (r : OnePoint ℚ) := by
  rw [← evalOneP1_coe, coe_rightQRatVal, evalOneP1_rightQRat]

@[simp] theorem evalOneRatFunc_leftQRatVal (x : OnePoint ℚ) :
    evalOneRatFunc (leftQRatVal x) = x := by
  rw [← evalOneP1_coe, coe_leftQRatVal, evalOneP1_leftQRat]

theorem rightQRatVal_injective : Function.Injective rightQRatVal := fun _ _ h ↦
  OnePoint.coe_eq_coe.mp <| rightQRat_injective <| by rw [← coe_rightQRatVal, ← coe_rightQRatVal, h]

theorem leftQRatVal_injective : Function.Injective leftQRatVal := fun _ _ h ↦
  leftQRat_injective <| by rw [← coe_leftQRatVal, ← coe_leftQRatVal, h]

/-- The indeterminate $q = X$ as a unit in `(RatFunc ℚ)ˣ`. -/
noncomputable def qUnitRatFunc : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

theorem qUnitRatFunc_def : qUnitRatFunc = Units.mk0 RatFunc.X RatFunc.X_ne_zero := by rfl

@[simp, grind =] theorem val_qUnitRatFunc : (qUnitRatFunc : RatFunc ℚ) = RatFunc.X := by rfl

private lemma val_qUnitRatFunc_zpow (n : ℤ) :
    ((qUnitRatFunc ^ n : (RatFunc ℚ)ˣ) : RatFunc ℚ) = RatFunc.X ^ n :=
  Units.val_zpow_eq_zpow_val qUnitRatFunc n

private lemma units_map_toRatFunc_qUnit :
    Units.map toRatFunc.toMonoidHom qUnit = qUnitRatFunc :=
  Units.ext (by simp)

/-! ### 4. $\mathrm{PGL}_2(\mathbb{Z})$ Equivariance, Chirality Swap, and Examples -/

@[simp] theorem psl2qPerm_rightQRat (M : PSL(2, ℤ)) (x : OnePoint ℚ) :
    psl2qPerm M (rightQRat x) = rightQRat (ModularGroup.psl2zToPSL2 ℚ M • x) := by
  have hA := Classical.choose_spec (ModularGroup.exists_psl2z_smul_infty_eq x)
  symm
  rw [rightQRat_eq_of_smul_infty (M := M * _) (by rw [map_mul, mul_smul, hA]), map_mul,
    Equiv.Perm.mul_apply, rightQRat]

@[simp] theorem psl2qPerm_leftQRat (M : PSL(2, ℤ)) (x : OnePoint ℚ) :
    psl2qPerm M (leftQRat x) = leftQRat (ModularGroup.psl2zToPSL2 ℚ M • x) := by
  have hA := Classical.choose_spec (ModularGroup.exists_psl2z_smul_infty_eq x)
  symm
  rw [leftQRat_eq_of_smul_infty (M := M * _) (by rw [map_mul, mul_smul, hA]), map_mul,
    Equiv.Perm.mul_apply, leftQRat]

@[simp] theorem rightQRatVal_add_one (r : ℚ) :
    rightQRatVal (r + 1) = RatFunc.X * rightQRatVal r + 1 := by
  have hT : ModularGroup.psl2zToPSL2 ℚ (ModularGroup.T : PSL(2, ℤ)) • (r : OnePoint ℚ) =
      ((r + 1 : ℚ) : OnePoint ℚ) := by simpa using ModularGroup.psl2zToPSL2_T_zpow_smul_coe 1 r
  have hsmul := psl2qPerm_rightQRat (ModularGroup.T : PSL(2, ℤ)) (r : OnePoint ℚ)
  rw [hT, ← coe_rightQRatVal, ← coe_rightQRatVal, psl2qPerm_T_apply, pglRq_smul_coe] at hsmul
  exact OnePoint.coe_eq_coe.mp hsmul.symm

@[simp] theorem leftQRatVal_add_one (r : ℚ) :
    leftQRatVal ((r + 1 : ℚ) : OnePoint ℚ) =
      RatFunc.X * leftQRatVal (r : OnePoint ℚ) + 1 := by
  have hT : ModularGroup.psl2zToPSL2 ℚ (ModularGroup.T : PSL(2, ℤ)) • (r : OnePoint ℚ) =
      ((r + 1 : ℚ) : OnePoint ℚ) := by simpa using ModularGroup.psl2zToPSL2_T_zpow_smul_coe 1 r
  have hsmul := psl2qPerm_leftQRat (ModularGroup.T : PSL(2, ℤ)) (r : OnePoint ℚ)
  rw [hT, ← coe_leftQRatVal, ← coe_leftQRatVal, psl2qPerm_T_apply, pglRq_smul_coe] at hsmul
  exact OnePoint.coe_eq_coe.mp hsmul.symm

private lemma psl2zToPSL2_S_smul_coe {r : ℚ} (hr : r ≠ 0) :
    ModularGroup.psl2zToPSL2 ℚ (ModularGroup.S : PSL(2, ℤ)) • (r : OnePoint ℚ) =
      ((-r⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [← ModularGroup.pgl2zToPGL2_toPGL_smul, ← ModularGroup.pglS_def,
    show ModularGroup.pglS = ModularGroup.pglN * ModularGroup.pglJ by
      rw [ModularGroup.pglJ_def, ← mul_assoc, ← sq, ModularGroup.pglN_sq, one_mul],
    map_mul, mul_smul, ModularGroup.pgl2zToPGL2_pglJ_smul_coe hr,
    ModularGroup.pgl2zToPGL2_pglN_smul_coe]

private lemma psl2z_T_zpow_mul_S_smul_infty (n : ℤ) :
    ModularGroup.psl2zToPSL2 ℚ ((ModularGroup.T : PSL(2, ℤ)) ^ n * ModularGroup.S) •
      (∞ : OnePoint ℚ) = ((n : ℚ) : OnePoint ℚ) := by
  rw [map_mul, mul_smul, psl2zToPSL2_S_smul_infty, ModularGroup.psl2zToPSL2_T_zpow_smul_coe,
    zero_add]

private lemma psl2qPerm_T_zpow_coe (n : ℤ) (f : RatFunc ℚ) :
    psl2qPerm ((ModularGroup.T : PSL(2, ℤ)) ^ n) (f : OnePoint (RatFunc ℚ)) =
      (((RatFunc.X : RatFunc ℚ) ^ n * f + toRatFunc (qIntZ qUnit n) : RatFunc ℚ) :
        OnePoint (RatFunc ℚ)) := by
  rw [psl2qPerm_apply, map_zpow, ← ModularGroup.pglT_def, pgl2qPerm_smul, map_zpow,
    pgl2qHom_pglT, pglRq_zpow_smul_coe]

theorem rightQRatVal_intCast (n : ℤ) :
    rightQRatVal (n : ℚ) = qIntZ qUnitRatFunc n := by
  have hS : psl2qPerm (ModularGroup.S : PSL(2, ℤ)) ∞ =
      ((0 : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
    rw [psl2qPerm_apply, ← ModularGroup.pglS_def, pgl2qPerm_smul, pgl2qHom_pglS, pglSq_smul_infty]
  have hcoe : (rightQRatVal (n : ℚ) : OnePoint (RatFunc ℚ)) =
      (toRatFunc (qIntZ qUnit n) : OnePoint (RatFunc ℚ)) := by
    rw [coe_rightQRatVal, rightQRat_eq_of_smul_infty (psl2z_T_zpow_mul_S_smul_infty n), map_mul,
      Equiv.Perm.mul_apply, hS, psl2qPerm_T_zpow_coe, mul_zero, zero_add]
  rw [OnePoint.coe_eq_coe.mp hcoe, map_qIntZ, units_map_toRatFunc_qUnit]

theorem rightQRatVal_intCast_eq_toRatFunc (n : ℤ) :
    rightQRatVal (n : ℚ) = toRatFunc (qIntZ qUnit n) := by
  rw [rightQRatVal_intCast, map_qIntZ, units_map_toRatFunc_qUnit]

theorem rightQRatVal_intCast_div (n : ℤ) :
    rightQRatVal (n : ℚ) = (RatFunc.X ^ n - 1) / (RatFunc.X - 1) := by
  rw [rightQRatVal_intCast, eq_div_iff X_sub_one_ne_zero]
  have h := sub_one_mul_qIntZ qUnitRatFunc n
  rw [val_qUnitRatFunc, val_qUnitRatFunc_zpow] at h; linear_combination h

theorem leftQRatVal_intCast (n : ℤ) :
    leftQRatVal ((n : ℚ) : OnePoint ℚ) = qFlatInt qUnitRatFunc n := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hS : psl2qPerm (ModularGroup.S : PSL(2, ℤ)) inftyFlat =
      ((1 - RatFunc.X⁻¹ : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
    have h1X := one_sub_X_ne_zero
    rw [psl2qPerm_apply, ← ModularGroup.pglS_def, pgl2qPerm_smul, pgl2qHom_pglS, inftyFlat_def,
      pglSq_smul_coe (inv_ne_zero h1X), OnePoint.coe_eq_coe]
    field_simp; ring
  have hcoe : (leftQRatVal ((n : ℚ) : OnePoint ℚ) : OnePoint (RatFunc ℚ)) =
      (((RatFunc.X : RatFunc ℚ) ^ n * (1 - RatFunc.X⁻¹) +
        toRatFunc (qIntZ qUnit n) : RatFunc ℚ) : OnePoint (RatFunc ℚ)) := by
    rw [coe_leftQRatVal, leftQRat_eq_of_smul_infty (psl2z_T_zpow_mul_S_smul_infty n), map_mul,
      Equiv.Perm.mul_apply, hS, psl2qPerm_T_zpow_coe]
  rw [OnePoint.coe_eq_coe.mp hcoe, map_qIntZ, units_map_toRatFunc_qUnit, qFlatInt_def,
    qIntZ_sub_one, val_qUnitRatFunc_zpow, val_qUnitRatFunc_zpow]
  linear_combination -(zpow_sub_one₀ hX n).symm

theorem leftQRatVal_intCast_eq_toRatFunc (n : ℤ) :
    leftQRatVal ((n : ℚ) : OnePoint ℚ) = toRatFunc (qFlatInt qUnit n) := by
  rw [leftQRatVal_intCast, map_qFlatInt, units_map_toRatFunc_qUnit]

theorem leftQRatVal_intCast_div (n : ℤ) :
    leftQRatVal ((n : ℚ) : OnePoint ℚ) =
      (RatFunc.X ^ (n + 1) - RatFunc.X ^ n + RatFunc.X ^ (n - 1) - 1) / (RatFunc.X - 1) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  rw [leftQRatVal_intCast, eq_div_iff X_sub_one_ne_zero]
  have h := sub_one_mul_qFlatInt_add_one qUnitRatFunc n
  rw [val_qUnitRatFunc, val_qUnitRatFunc_zpow] at h
  have hp1 : (RatFunc.X : RatFunc ℚ) ^ (n - 1) * RatFunc.X ^ 2 = RatFunc.X ^ (n + 1) := by
    rw [← zpow_natCast RatFunc.X 2, ← zpow_add₀ hX]; exact congrArg (RatFunc.X ^ ·) (by omega)
  have hp0 : (RatFunc.X : RatFunc ℚ) ^ (n - 1) * RatFunc.X = RatFunc.X ^ n := by
    rw [← zpow_add_one₀ hX, sub_add_cancel]
  linear_combination h + hp1 - hp0

private lemma exists_eq_toPGL_of_pglDet_eq_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = 1) :
    ∃ γ : PSL(2, ℤ), M = Matrix.ProjectiveSpecialLinearGroup.toPGL γ := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_eq_toPGL_mul_pglN M
  rw [ite_eq_right_iff.mpr fun h ↦ absurd (hM.symm.trans h) (by decide), mul_one] at hγ
  exact ⟨γ, hγ⟩

private lemma exists_eq_toPGL_mul_pglN_of_pglDet_eq_neg_one {M : PGL(2, ℤ)}
    (hM : ModularGroup.pglDet M = -1) :
    ∃ γ : PSL(2, ℤ), M = Matrix.ProjectiveSpecialLinearGroup.toPGL γ * ModularGroup.pglN := by
  obtain ⟨γ, hγ⟩ := ModularGroup.exists_eq_toPGL_mul_pglN M
  rw [ite_eq_left_iff.mpr fun h ↦ (h hM).elim] at hγ
  exact ⟨γ, hγ⟩

theorem pgl2qPerm_rightQRat_of_det_eq_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = 1)
    (x : OnePoint ℚ) :
    pgl2qPerm M (rightQRat x) = rightQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  obtain ⟨γ, rfl⟩ := exists_eq_toPGL_of_pglDet_eq_one hM
  rw [← psl2qPerm_apply, psl2qPerm_rightQRat, ModularGroup.pgl2zToPGL2_toPGL_smul]

theorem pgl2qPerm_leftQRat_of_det_eq_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = 1)
    (x : OnePoint ℚ) :
    pgl2qPerm M (leftQRat x) = leftQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  obtain ⟨γ, rfl⟩ := exists_eq_toPGL_of_pglDet_eq_one hM
  rw [← psl2qPerm_apply, psl2qPerm_leftQRat, ModularGroup.pgl2zToPGL2_toPGL_smul]

private lemma pgl2qPerm_pglN_rightQRat (x : OnePoint ℚ) :
    pgl2qPerm ModularGroup.pglN (rightQRat x) =
      leftQRat (ModularGroup.pgl2zToPGL2 ℚ ModularGroup.pglN • x) := by
  have hNinf : pgl2qPerm ModularGroup.pglN ∞ = inftyFlat := by
    rw [pgl2qPerm_smul, pgl2qHom_pglN, pglNq_smul_infty, inftyFlat_def]
  let A := Classical.choose (ModularGroup.exists_psl2z_smul_infty_eq x)
  have hA := Classical.choose_spec (ModularGroup.exists_psl2z_smul_infty_eq x)
  have hconj : ModularGroup.psl2zToPSL2 ℚ (ModularGroup.conjDiagPSL A) • (∞ : OnePoint ℚ) =
      ModularGroup.pgl2zToPGL2 ℚ ModularGroup.pglN • x := by
    rw [← ModularGroup.pgl2zToPGL2_toPGL_smul, ← ModularGroup.pglN_mul_toPGL_mul_pglN,
      map_mul, map_mul, mul_smul, mul_smul, ModularGroup.pgl2zToPGL2_pglN_smul_infty,
      ModularGroup.pgl2zToPGL2_toPGL_smul, hA]
  change pgl2qPerm ModularGroup.pglN
    (pgl2qPerm (Matrix.ProjectiveSpecialLinearGroup.toPGL A) ∞) = _
  rw [← Equiv.Perm.mul_apply, ← map_mul, ModularGroup.pglN_mul_toPGL, map_mul,
    Equiv.Perm.mul_apply, hNinf, ← psl2qPerm_apply, leftQRat_eq_of_smul_infty hconj]

private lemma pgl2qPerm_pglN_leftQRat (x : OnePoint ℚ) :
    pgl2qPerm ModularGroup.pglN (leftQRat x) =
      rightQRat (ModularGroup.pgl2zToPGL2 ℚ ModularGroup.pglN • x) := by
  have hswap := pgl2qPerm_pglN_rightQRat (ModularGroup.pgl2zToPGL2 ℚ ModularGroup.pglN • x)
  rw [← mul_smul, ← map_mul, ← sq, ModularGroup.pglN_sq, map_one, one_smul] at hswap
  rw [← hswap, ← Equiv.Perm.mul_apply, ← map_mul, ← sq, ModularGroup.pglN_sq, map_one,
    Equiv.Perm.one_apply]

/-- Determinant $-1$ elements of $\mathrm{PGL}_2(\mathbb{Z})$ swap $[x]^\sharp$ to
$[M \cdot x]^\flat$. -/
theorem pgl2qPerm_rightQRat_of_det_eq_neg_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    (x : OnePoint ℚ) :
    pgl2qPerm M (rightQRat x) = leftQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  obtain ⟨γ, rfl⟩ := exists_eq_toPGL_mul_pglN_of_pglDet_eq_neg_one hM
  rw [map_mul, Equiv.Perm.mul_apply, pgl2qPerm_pglN_rightQRat, ← psl2qPerm_apply,
    psl2qPerm_leftQRat, map_mul, mul_smul, ModularGroup.pgl2zToPGL2_toPGL_smul]

/-- Determinant $-1$ elements of $\mathrm{PGL}_2(\mathbb{Z})$ swap $[x]^\flat$ to
$[M \cdot x]^\sharp$. -/
theorem pgl2qPerm_leftQRat_of_det_eq_neg_one {M : PGL(2, ℤ)} (hM : ModularGroup.pglDet M = -1)
    (x : OnePoint ℚ) :
    pgl2qPerm M (leftQRat x) = rightQRat (ModularGroup.pgl2zToPGL2 ℚ M • x) := by
  obtain ⟨γ, rfl⟩ := exists_eq_toPGL_mul_pglN_of_pglDet_eq_neg_one hM
  rw [map_mul, Equiv.Perm.mul_apply, pgl2qPerm_pglN_leftQRat, ← psl2qPerm_apply,
    psl2qPerm_rightQRat, map_mul, mul_smul, ModularGroup.pgl2zToPGL2_toPGL_smul]

/-- Rational part of the sharp-and-flat symmetry theorem in $\mathrm{GL}_2(\mathbb{Z})$ form. -/
theorem sharp_and_flat_rational_gl (M : GL (Fin 2) ℤ) (hM : M.det = -1) (x : OnePoint ℚ) :
    let pM : PGL(2, ℤ) := Matrix.ProjGenLinGroup.mk M
    pgl2qPerm pM (rightQRat x) = leftQRat (ModularGroup.pgl2zToPGL2 ℚ pM • x) ∧
      pgl2qPerm pM (leftQRat x) = rightQRat (ModularGroup.pgl2zToPGL2 ℚ pM • x) := by
  have hpdet : ModularGroup.pglDet (Matrix.ProjGenLinGroup.mk M) = -1 := by
    rw [ModularGroup.pglDet_mk, hM]
  exact ⟨pgl2qPerm_rightQRat_of_det_eq_neg_one hpdet x,
    pgl2qPerm_leftQRat_of_det_eq_neg_one hpdet x⟩

/-! #### Worked Example 1: Explicit Action of $N_q$ on $[n]^\sharp$ and $[n]^\flat$ -/

theorem pglNq_rightQRat_int (n : ℤ) :
    pgl2qPerm ModularGroup.pglN (rightQRat (n : ℚ)) = leftQRat ((-n : ℚ) : OnePoint ℚ) := by
  rw [pgl2qPerm_rightQRat_of_det_eq_neg_one ModularGroup.pglDet_pglN,
    ModularGroup.pgl2zToPGL2_pglN_smul_coe]

/-- Explicit fractional-linear intermediate identities for $N_q \cdot [n]^\sharp = [-n]^\flat$. -/
theorem pglNq_rightQRatVal_int_chain (n : ℤ) :
    (-rightQRatVal (n : ℚ) + 1 - RatFunc.X⁻¹) / ((RatFunc.X - 1) * rightQRatVal (n : ℚ) + 1) =
      RatFunc.X ^ (-n) * (-rightQRatVal (n : ℚ) + 1 - RatFunc.X⁻¹) ∧
    RatFunc.X ^ (-n) * (-rightQRatVal (n : ℚ) + 1 - RatFunc.X⁻¹) =
      leftQRatVal ((-n : ℚ) : OnePoint ℚ) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden : (RatFunc.X - 1) * rightQRatVal (n : ℚ) + 1 = RatFunc.X ^ n := by
    rw [rightQRatVal_intCast]
    simpa [val_qUnitRatFunc, val_qUnitRatFunc_zpow] using sub_one_mul_qIntZ_add_one qUnitRatFunc n
  refine ⟨by rw [hden, zpow_neg, div_eq_mul_inv, mul_comm], ?_⟩
  have hcast : ((-n : ℚ) : OnePoint ℚ) = (((-n : ℤ) : ℚ) : OnePoint ℚ) := by push_cast; rfl
  rw [hcast, rightQRatVal_intCast_div, leftQRatVal_intCast_div, zpow_add_one₀ hX,
    zpow_sub_one₀ hX, zpow_neg]
  have hX1 := X_sub_one_ne_zero; field_simp; ring

theorem pglNq_leftQRat_int (n : ℤ) :
    pgl2qPerm ModularGroup.pglN (leftQRat ((n : ℚ) : OnePoint ℚ)) =
      rightQRat ((-n : ℚ) : OnePoint ℚ) := by
  rw [pgl2qPerm_leftQRat_of_det_eq_neg_one ModularGroup.pglDet_pglN,
    ModularGroup.pgl2zToPGL2_pglN_smul_coe]

/-- Explicit fractional-linear intermediate identities for $N_q \cdot [n]^\flat = [-n]^\sharp$. -/
theorem pglNq_leftQRatVal_int_chain (n : ℤ) :
    (-leftQRatVal ((n : ℚ) : OnePoint ℚ) + 1 - RatFunc.X⁻¹) /
        ((RatFunc.X - 1) * leftQRatVal ((n : ℚ) : OnePoint ℚ) + 1) =
      -RatFunc.X⁻¹ * (1 - RatFunc.X ^ n + RatFunc.X ^ 2 * rightQRatVal (n : ℚ)) /
        (RatFunc.X ^ (n - 1) * (RatFunc.X ^ 2 - RatFunc.X + 1)) ∧
    -RatFunc.X⁻¹ * (1 - RatFunc.X ^ n + RatFunc.X ^ 2 * rightQRatVal (n : ℚ)) /
        (RatFunc.X ^ (n - 1) * (RatFunc.X ^ 2 - RatFunc.X + 1)) =
      -RatFunc.X⁻¹ * rightQRatVal (n : ℚ) / RatFunc.X ^ (n - 1) ∧
    -RatFunc.X⁻¹ * rightQRatVal (n : ℚ) / RatFunc.X ^ (n - 1) =
      -RatFunc.X⁻¹ * qIntZ qUnitRatFunc⁻¹ n ∧
    -RatFunc.X⁻¹ * qIntZ qUnitRatFunc⁻¹ n = rightQRatVal (-(n : ℚ)) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hX1 := X_sub_one_ne_zero
  have hden : (RatFunc.X - 1) * leftQRatVal ((n : ℚ) : OnePoint ℚ) + 1 =
      RatFunc.X ^ (n - 1) * (RatFunc.X ^ 2 - RatFunc.X + 1) := by
    rw [leftQRatVal_intCast]
    simpa [val_qUnitRatFunc, val_qUnitRatFunc_zpow] using
      sub_one_mul_qFlatInt_add_one qUnitRatFunc n
  have h1n : 1 - RatFunc.X ^ n + RatFunc.X ^ 2 * rightQRatVal (n : ℚ) =
      (RatFunc.X ^ 2 - RatFunc.X + 1) * rightQRatVal (n : ℚ) := by
    have hsub := sub_one_mul_qIntZ qUnitRatFunc n
    rw [val_qUnitRatFunc, val_qUnitRatFunc_zpow, ← rightQRatVal_intCast] at hsub
    linear_combination hsub
  have hnum : -leftQRatVal ((n : ℚ) : OnePoint ℚ) + 1 - RatFunc.X⁻¹ =
      -RatFunc.X⁻¹ * (1 - RatFunc.X ^ n + RatFunc.X ^ 2 * rightQRatVal (n : ℚ)) := by
    rw [leftQRatVal_intCast_div, rightQRatVal_intCast_div, zpow_add_one₀ hX, zpow_sub_one₀ hX]
    field_simp; ring
  refine ⟨by rw [hden, hnum], ?_, ?_, ?_⟩
  · rw [h1n, mul_comm (RatFunc.X ^ (n - 1)), ← mul_assoc (-RatFunc.X⁻¹)]
    have hcomm : -RatFunc.X⁻¹ * (RatFunc.X ^ 2 - RatFunc.X + 1) * rightQRatVal (n : ℚ) =
        (RatFunc.X ^ 2 - RatFunc.X + 1) * (-RatFunc.X⁻¹ * rightQRatVal (n : ℚ)) := by ring
    rw [hcomm, mul_div_mul_left _ _ tRatFunc_ne_zero]
  · rw [qIntZ_inv, rightQRatVal_intCast, val_qUnitRatFunc_zpow,
      show (1 - n : ℤ) = -(n - 1) by omega, zpow_neg, div_eq_mul_inv]; ring
  · have hcast : (-(n : ℚ)) = ((-n : ℤ) : ℚ) := by push_cast; rfl
    rw [hcast, rightQRatVal_intCast, qIntZ_neg, qIntZ_inv, val_qUnitRatFunc_zpow,
      val_qUnitRatFunc_zpow]
    have hp : (RatFunc.X : RatFunc ℚ)⁻¹ * RatFunc.X ^ (1 - n) = RatFunc.X ^ (-n) := by
      rw [← zpow_neg_one RatFunc.X, ← zpow_add₀ hX]; exact congrArg (RatFunc.X ^ ·) (by omega)
    linear_combination -hp * qIntZ qUnitRatFunc n

/-! #### Worked Example 2: Action of $M = R^3 J$ on $x = \frac{3}{2}$ -/

/-- The determinant $-1$ integer matrix $M = \begin{pmatrix} 3 & 1 \\ 1 & 0 \end{pmatrix}$ in
`GL (Fin 2) ℤ`. -/
def matExThreeHalves : GL (Fin 2) ℤ where
  val := !![3, 1; 1, 0]
  inv := !![0, 1; 1, -3]
  val_inv := by ext i j; fin_cases i <;> fin_cases j <;> decide
  inv_val := by ext i j; fin_cases i <;> fin_cases j <;> decide

@[simp, grind =] theorem coe_matExThreeHalves :
    (matExThreeHalves : Matrix (Fin 2) (Fin 2) ℤ) = !![3, 1; 1, 0] := by rfl

@[simp, grind =] theorem det_matExThreeHalves : matExThreeHalves.det = -1 := by
  ext; simp [Matrix.GeneralLinearGroup.val_det_apply, Matrix.det_fin_two]

theorem mk_matExThreeHalves_eq :
    Matrix.ProjGenLinGroup.mk matExThreeHalves =
      ModularGroup.pglT ^ 3 * ModularGroup.pglJ := by
  rw [ModularGroup.pglT_def, ModularGroup.pglJ_def, ← ModularGroup.mk_reflNegGL,
    ModularGroup.pglS_def, Matrix.ProjectiveSpecialLinearGroup.toPGL_mk,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, ← map_pow, ← map_mul, ← map_mul]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_three, Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T, ModularGroup.coe_S]

theorem matRq_cube_mul_matJq_apply (i j : Fin 2) :
    ((matRq ^ 3 * matJq : GL (Fin 2) LambdaRing) : Matrix (Fin 2) (Fin 2) LambdaRing) i j =
      match i, j with
      | 0, 0 => qElem ^ 4 + qElem ^ 2 + qElem
      | 0, 1 => 1
      | 1, 0 => qElem
      | 1, 1 => 1 - qElem := by
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Units.val_mul, pow_three, Matrix.mul_apply,
      Fin.sum_univ_two, matRq_apply, matJq_apply] <;> ring

private lemma rightQRatVal_neg_inv {r : ℚ} (hr : r ≠ 0) (hrq : rightQRatVal r ≠ 0) :
    rightQRatVal (-r⁻¹) = -RatFunc.X⁻¹ / rightQRatVal r := by
  have hsmul := psl2qPerm_rightQRat (ModularGroup.S : PSL(2, ℤ)) (r : OnePoint ℚ)
  rw [psl2zToPSL2_S_smul_coe hr, ← coe_rightQRatVal, ← coe_rightQRatVal, psl2qPerm_apply,
    ← ModularGroup.pglS_def, pgl2qPerm_smul, pgl2qHom_pglS, pglSq_smul_coe hrq,
    OnePoint.coe_eq_coe] at hsmul
  simpa [div_eq_mul_inv] using hsmul.symm

private lemma leftQRatVal_neg_inv {r : ℚ} (hr : r ≠ 0) (hrq : leftQRatVal (r : OnePoint ℚ) ≠ 0) :
    leftQRatVal ((-r⁻¹ : ℚ) : OnePoint ℚ) = -RatFunc.X⁻¹ / leftQRatVal (r : OnePoint ℚ) := by
  have hsmul := psl2qPerm_leftQRat (ModularGroup.S : PSL(2, ℤ)) (r : OnePoint ℚ)
  rw [psl2zToPSL2_S_smul_coe hr, ← coe_leftQRatVal, ← coe_leftQRatVal, psl2qPerm_apply,
    ← ModularGroup.pglS_def, pgl2qPerm_smul, pgl2qHom_pglS, pglSq_smul_coe hrq,
    OnePoint.coe_eq_coe] at hsmul
  simpa [div_eq_mul_inv] using hsmul.symm

theorem rightQRatVal_eleven_thirds :
    rightQRatVal (11 / 3 : ℚ) =
      (RatFunc.X ^ 5 + 2 * RatFunc.X ^ 4 + 2 * RatFunc.X ^ 3 +
        3 * RatFunc.X ^ 2 + 2 * RatFunc.X + 1) / (RatFunc.X ^ 2 + RatFunc.X + 1) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden_ne : (RatFunc.X : RatFunc ℚ) ^ 2 + RatFunc.X + 1 ≠ 0 :=
    ratFunc_poly_ne_zero (p := Polynomial.X ^ 2 + Polynomial.X + 1)
      (by simp [RatFunc.algebraMap_X]) (c := 0) (by norm_num)
  have h3 : rightQRatVal (3 : ℚ) = RatFunc.X ^ 2 + RatFunc.X + 1 := by
    rw [show (3 : ℚ) = ((1 : ℤ) : ℚ) + 1 + 1 by norm_num, rightQRatVal_add_one,
      rightQRatVal_add_one, rightQRatVal_intCast, qIntZ_one]; ring
  have hneg : rightQRatVal (-1 / 3 : ℚ) = -RatFunc.X⁻¹ / (RatFunc.X ^ 2 + RatFunc.X + 1) := by
    rw [show (-1 / 3 : ℚ) = -(3 : ℚ)⁻¹ by norm_num, rightQRatVal_neg_inv (by norm_num)
      (by rwa [h3]), h3]
  have hmulX : RatFunc.X * (-RatFunc.X⁻¹ / (RatFunc.X ^ 2 + RatFunc.X + 1)) =
      (-1 : RatFunc ℚ) / (RatFunc.X ^ 2 + RatFunc.X + 1) := by
    rw [mul_div_assoc', mul_neg, mul_inv_cancel₀ hX]
  rw [show (11 / 3 : ℚ) = (-1 / 3 : ℚ) + 1 + 1 + 1 + 1 by norm_num,
    rightQRatVal_add_one, rightQRatVal_add_one, rightQRatVal_add_one, rightQRatVal_add_one, hneg,
    hmulX, eq_div_iff hden_ne]
  linear_combination (RatFunc.X ^ 3 : RatFunc ℚ) *
    div_mul_cancel₀ (-1 : RatFunc ℚ) hden_ne

theorem leftQRatVal_three_halves :
    leftQRatVal ((3 / 2 : ℚ) : OnePoint ℚ) =
      (1 + RatFunc.X ^ 2 + RatFunc.X ^ 3) / (1 + RatFunc.X ^ 2) := by
  have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
  have hden_ne : (1 : RatFunc ℚ) + RatFunc.X ^ 2 ≠ 0 :=
    ratFunc_poly_ne_zero (p := 1 + Polynomial.X ^ 2)
      (by simp [RatFunc.algebraMap_X]) (c := 0) (by norm_num)
  have h2 : leftQRatVal ((2 : ℚ) : OnePoint ℚ) = 1 + RatFunc.X ^ 2 := by
    rw [show (2 : ℚ) = ((1 : ℤ) : ℚ) + 1 by norm_num, leftQRatVal_add_one, leftQRatVal_intCast,
      qFlatInt_one, val_qUnitRatFunc]; ring
  have hneg : leftQRatVal ((-1 / 2 : ℚ) : OnePoint ℚ) = -RatFunc.X⁻¹ / (1 + RatFunc.X ^ 2) := by
    rw [show (-1 / 2 : ℚ) = -(2 : ℚ)⁻¹ by norm_num, leftQRatVal_neg_inv (by norm_num)
      (by rwa [h2]), h2]
  rw [show (3 / 2 : ℚ) = (-1 / 2 : ℚ) + 1 + 1 by norm_num,
    leftQRatVal_add_one, leftQRatVal_add_one, hneg, eq_div_iff hden_ne]
  field_simp; ring

/-- Action of $M_q = R_q^3 J_q$ on $\left[\frac{3}{2}\right]^\flat$ produces
$\left[\frac{11}{3}\right]^\sharp$, cancelling $t = q^2 - q + 1$ in `RatFunc ℚ`. -/
theorem pgl2qPerm_matExThreeHalves_three_halves :
    pgl2qPerm (Matrix.ProjGenLinGroup.mk matExThreeHalves)
        (leftQRat ((3 / 2 : ℚ) : OnePoint ℚ)) = rightQRat ((11 / 3 : ℚ) : OnePoint ℚ) ∧
    ((RatFunc.X ^ 4 + RatFunc.X ^ 2 + RatFunc.X) * (1 + RatFunc.X ^ 2 + RatFunc.X ^ 3) +
        (1 + RatFunc.X ^ 2) : RatFunc ℚ) =
      (RatFunc.X ^ 2 - RatFunc.X + 1) * (RatFunc.X ^ 5 + 2 * RatFunc.X ^ 4 +
        2 * RatFunc.X ^ 3 + 3 * RatFunc.X ^ 2 + 2 * RatFunc.X + 1) ∧
    (RatFunc.X * (1 + RatFunc.X ^ 2 + RatFunc.X ^ 3) +
        (1 - RatFunc.X) * (1 + RatFunc.X ^ 2) : RatFunc ℚ) =
      (RatFunc.X ^ 2 - RatFunc.X + 1) * (RatFunc.X ^ 2 + RatFunc.X + 1) ∧
    (((RatFunc.X ^ 4 + RatFunc.X ^ 2 + RatFunc.X) *
          leftQRatVal ((3 / 2 : ℚ) : OnePoint ℚ) + 1) /
        (RatFunc.X * leftQRatVal ((3 / 2 : ℚ) : OnePoint ℚ) + (1 - RatFunc.X)) : RatFunc ℚ) =
      rightQRatVal (11 / 3 : ℚ) := by
  have hact : ModularGroup.pgl2zToPGL2 ℚ (Matrix.ProjGenLinGroup.mk matExThreeHalves) •
      ((3 / 2 : ℚ) : OnePoint ℚ) = ((11 / 3 : ℚ) : OnePoint ℚ) := by
    rw [ModularGroup.pgl2zToPGL2_mk, OnePoint.pglMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.GeneralLinearGroup.map_apply, coe_matExThreeHalves, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    norm_num
  have hpgl := (sharp_and_flat_rational_gl matExThreeHalves det_matExThreeHalves
    ((3 / 2 : ℚ) : OnePoint ℚ)).2
  rw [hact] at hpgl
  have hden1 : (1 : RatFunc ℚ) + RatFunc.X ^ 2 ≠ 0 :=
    ratFunc_poly_ne_zero (p := 1 + Polynomial.X ^ 2)
      (by simp [RatFunc.algebraMap_X]) (c := 0) (by norm_num)
  refine ⟨hpgl, by ring, by ring, ?_⟩
  rw [leftQRatVal_three_halves, rightQRatVal_eleven_thirds]
  have htop : ((RatFunc.X ^ 4 + RatFunc.X ^ 2 + RatFunc.X) *
      ((1 + RatFunc.X ^ 2 + RatFunc.X ^ 3) / (1 + RatFunc.X ^ 2)) + 1 : RatFunc ℚ) =
      ((RatFunc.X ^ 2 - RatFunc.X + 1) * (RatFunc.X ^ 5 + 2 * RatFunc.X ^ 4 +
        2 * RatFunc.X ^ 3 + 3 * RatFunc.X ^ 2 + 2 * RatFunc.X + 1)) / (1 + RatFunc.X ^ 2) := by
    rw [eq_div_iff hden1]; field_simp; ring
  have hbot : (RatFunc.X * ((1 + RatFunc.X ^ 2 + RatFunc.X ^ 3) / (1 + RatFunc.X ^ 2)) +
      (1 - RatFunc.X) : RatFunc ℚ) =
      ((RatFunc.X ^ 2 - RatFunc.X + 1) * (RatFunc.X ^ 2 + RatFunc.X + 1)) /
        (1 + RatFunc.X ^ 2) := by
    rw [eq_div_iff hden1]; field_simp; ring
  rw [htop, hbot, div_div_div_cancel_right₀ hden1, mul_div_mul_left _ _ tRatFunc_ne_zero]

end Papers.arxiv_2503_02122
