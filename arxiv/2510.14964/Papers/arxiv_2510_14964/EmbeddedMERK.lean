module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Reynolds, Sylvia Amihere, Dashon
   Mitchell, Vu Thai Luan, "Efficient and Flexible Multirate Temporal Adaptivity",
   arXiv:2510.14964v2, https://arxiv.org/abs/2510.14964v2. Original paper copyright (c) 2025-2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_14964.Controllers
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Embedded MERK Methods (`MERK21`, `MERK32`, `MERK43`, `MERK54`)

Formalization of Appendix A (*Embedded MERK Methods*) coefficients, stage-forcing evaluations,
node-interpolation identities, and exact polynomial reproduction for `MERK21`, `MERK32`, `MERK43`,
and `MERK54` from *Efficient and Flexible Multirate Temporal Adaptivity* (`arXiv:2510.14964v2`,
Daniel R. Reynolds, Sylvia Amihere, Dashon Mitchell, and Vu Thai Luan) under standard Lean axioms.
Quadrature orders and `ExplicitMRIMethod.IsExactMRIStep` realizations live in
`Papers.arxiv_2510_14964.EmbeddedMERKQuadrature`.

## Main declarations

- `Papers.arxiv_2510_14964.merk43Method`,
  `Papers.arxiv_2510_14964.merk54Method`,
  `Papers.arxiv_2510_14964.merk43Method_isExplicit`,
  `Papers.arxiv_2510_14964.merk43Method_isNormalized`,
  `Papers.arxiv_2510_14964.merk54Method_isExplicit`,
  `Papers.arxiv_2510_14964.merk54Method_isNormalized`:
  explicit embedded multirate exponential Runge--Kutta methods `MERK43` (`7` abscissae, polynomial
  degree bound `< 3`) and `MERK54` (`11` abscissae, polynomial degree bound `< 4`) constructed from
  the exact rational formulas of Appendix A (`merk54Alpha3`..`merk54Gamma10`, `merk54_coeffs_eq`).
- `Papers.arxiv_2510_14964.merk32Method_stageForcing_one`,
  `Papers.arxiv_2510_14964.merk32Method_stageForcing_two`,
  `Papers.arxiv_2510_14964.merk43Method_stageForcing_one`..`merk43Method_stageForcing_six`,
  `Papers.arxiv_2510_14964.merk54Method_stageForcing_one`..`merk54Method_stageForcing_ten`:
  explicit stage-forcing and embedded-forcing evaluation identities for `MERK32`, `MERK43`, and
  `MERK54`.
- Node-interpolation identities (`merk21Method_nodes_eval`..`merk54Method_nodes_eval`) and exact
  polynomial reproduction identities (`*_poly_exact`) for `MERK21`, `MERK32`, `MERK43`, and
  `MERK54`.

## Source correspondence

- Appendix A (`main.tex`, lines 812-864):
  - lines 817-829 (`MERK21`, `MERK32`): reuses `merk21Method` and `merk32Method` from
    `Papers.arxiv_2510_14964.Controllers`, adding `merk32Method_stageForcing_one`,
    `merk32Method_stageForcing_two`, node interpolation, and polynomial exactness.
  - lines 830-839 (`MERK43`): `merk43Method`, `merk43_coeffs_eq`, forcing identities, node
    interpolation, and polynomial exactness up to degree `2`.
  - lines 840-863 (`MERK54`): `merk54Alpha3`..`merk54Gamma10`, `merk54_coeffs_eq`, `merk54Method`,
    forcing identities, node interpolation, and polynomial exactness up to degree `3`.
-/

@[expose] public section

namespace Papers.arxiv_2510_14964

/-! ### Section 1: Explicit Embedded MERK Method Coefficients and Stage Forcing -/

section MERKCoefficients

private lemma sum_fin11 {E : Type*} [AddCommMonoid E] (f : Fin 11 → E) :
    (∑ i : Fin 11, f i) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, Fin.isValue]
  abel

private lemma merk21Method_stageEnd_eval (j : Fin 3) :
    merk21Method.stageEnd j = match j.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1 := rfl

private lemma merk21Method_gamma_eval (i j : Fin 3) (k : Fin 2) :
    merk21Method.gamma i j k =
      match i.1, j.1, k.1 with
      | 1, 0, 0 => 1 | 2, 0, 0 => 1 | 2, 0, 1 => -2 | 2, 1, 1 => 2 | _, _, _ => 0 := rfl

private lemma merk21Method_embedGamma_eval (j : Fin 3) (k : Fin 2) :
    merk21Method.embedGamma j k = match j.1, k.1 with | 0, 0 => 1 | _, _ => 0 := rfl

private lemma merk21Method_initWeights_eval (i j : Fin 3) :
    merk21Method.initWeights i j = if 0 < i.1 ∧ j.1 = 0 then 1 else 0 := rfl

private lemma merk32Method_stageEnd_eval (j : Fin 4) :
    merk32Method.stageEnd j = match j.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | _ => 1 := rfl

private lemma merk32Method_gamma_eval (i j : Fin 4) (k : Fin 2) :
    merk32Method.gamma i j k =
      match i.1, j.1, k.1 with
      | 1, 0, 0 => 1 | 2, 0, 0 => 1 | 2, 0, 1 => -2 | 2, 1, 1 => 2
      | 3, 0, 0 => 1 | 3, 0, 1 => -3 / 2 | 3, 2, 1 => 3 / 2 | _, _, _ => 0 := rfl

private lemma merk32Method_embedGamma_eval (j : Fin 4) (k : Fin 2) :
    merk32Method.embedGamma j k =
      match j.1, k.1 with | 0, 0 => 1 | 0, 1 => -2 | 1, 1 => 2 | _, _ => 0 := rfl

private lemma merk32Method_initWeights_eval (i j : Fin 4) :
    merk32Method.initWeights i j = if 0 < i.1 ∧ j.1 = 0 then 1 else 0 := rfl

/-- Stage-1 forcing evaluation for `merk32Method`: `r_{n,2}(θ) = fSlow(t_n, Y_0)`. -/
theorem merk32Method_stageForcing_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 4 → E) (θ : ℝ) :
    merk32Method.stageForcing fSlow t_n H Y 1 θ = fSlow t_n (Y 0) := by
  simp [ExplicitMRIMethod.stageForcing_apply, Fin.sum_univ_four, Fin.sum_univ_two,
    merk32Method_stageEnd_eval, merk32Method_gamma_eval]

/-- Stage-2 forcing evaluation for `merk32Method` with `H ≠ 0`:
`r_{n,3}(t_n + τ) = fSlow(t_n, Y_0) + (2 * (τ / H)) • (fSlow(t_n + H / 2, Y_1) - fSlow(t_n, Y_0))`.
-/
theorem merk32Method_stageForcing_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 4 → E) (τ : ℝ) :
    merk32Method.stageForcing fSlow t_n H Y 2 (t_n + τ) =
      fSlow t_n (Y 0) +
        (2 * (τ / H)) • (fSlow (t_n + 1 / 2 * H) (Y 1) - fSlow t_n (Y 0)) := by
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left,
    Fin.sum_univ_four, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Fin.val_two,
    ExplicitMRIMethod.stageThetaEnd_apply, merk32Method_stageEnd_eval, merk32Method_gamma_eval,
    zero_mul, add_zero, pow_zero, pow_one, mul_one, zero_smul, zero_add, add_zero, one_smul]
  rw [smul_sub, neg_mul, neg_smul]
  abel

/-- Fourth-order 7-abscissa explicit embedded MRI method `MERK43`
(`c = [0, 1/2, 1/2, 1/3, 5/6, 1/3, 1]`). -/
noncomputable def merk43Method : ExplicitMRIMethod 7 3 where
  nodes := fun i ↦
    match i.1 with
    | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 3 | 4 => 5 / 6 | 5 => 1 / 3 | _ => 1
  stageStart := fun _ ↦ 0
  stageEnd := fun i ↦
    match i.1 with
    | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 3 | 4 => 5 / 6 | 5 => 1 / 3 | _ => 1
  initWeights := Matrix.of fun i j ↦ if 0 < i.1 ∧ j.1 = 0 then 1 else 0
  gamma := fun i j k ↦
    match i.1 with
    | 1 => if j.1 = 0 ∧ k.1 = 0 then 1 else 0
    | 2 | 3 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -2 | 1, 1 => 2 | _, _ => 0
    | 4 | 5 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -5 | 2, 1 => -4 | 3, 1 => 9
      | 0, 2 => 6 | 2, 2 => 12 | 3, 2 => -18 | _, _ => 0
    | 6 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -(21 / 5) | 4, 1 => -(4 / 5) | 5, 1 => 5
      | 0, 2 => 18 / 5 | 4, 2 => 12 / 5 | 5, 2 => -6 | _, _ => 0
    | _ => 0
  embedGamma := fun j k ↦
    match j.1, k.1 with
    | 0, 0 => 1 | 0, 1 => -5 | 2, 1 => -4 | 3, 1 => 9
    | 0, 2 => 6 | 2, 2 => 12 | 3, 2 => -18 | _, _ => 0

/-- Exact correspondence between the rational formulas for `MERK43` in terms of
`(c₃, c₄) = (1 / 2, 1 / 3)` and `(c₅, c₆) = (5 / 6, 1 / 3)` and their simplified values. -/
theorem merk43_coeffs_eq :
    let c3 : ℝ := merk43Method.nodes 2
    let c4 : ℝ := merk43Method.nodes 3
    let c5 : ℝ := merk43Method.nodes 4
    let c6 : ℝ := merk43Method.nodes 5
    (-c4 / (c3 * (c3 - c4)) = -4) ∧ (c3 / (c4 * (c3 - c4)) = 9) ∧
      (1 / (c3 * (c3 - c4)) = 12) ∧ (-(1 / (c4 * (c3 - c4))) = -18) ∧
      (-c6 / (c5 * (c5 - c6)) = -(4 / 5)) ∧ (c5 / (c6 * (c5 - c6)) = 5) ∧
      (1 / (c5 * (c5 - c6)) = 12 / 5) ∧ (-(1 / (c6 * (c5 - c6))) = -6) := by
  norm_num [merk43Method]

/-- `merk43Method` is explicit. -/
theorem merk43Method_isExplicit : merk43Method.IsExplicit := by
  intro i j hij
  refine ⟨?_, fun k ↦ ?_⟩
  · simp only [merk43Method, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun ⟨hi, hj⟩ ↦ by
      have : i.1 ≤ j.1 := hij; omega
  · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hle : i ≤ j := hij
    interval_cases i
    · rfl
    · cases j with | zero => omega | succ _ => simp [merk43Method]
    · match j with | 0 | 1 => omega | _ + 2 => interval_cases k <;> rfl
    · match j with | 0 | 1 => omega | _ + 2 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 => omega | _ + 4 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 => omega | _ + 4 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 | 4 | 5 => omega | _ + 6 => interval_cases k <;> rfl

/-- `merk43Method` is normalized. -/
theorem merk43Method_isNormalized : merk43Method.IsNormalized := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · fin_cases i <;> norm_num [merk43Method]
  · have heq : (fun j : Fin 7 ↦ merk43Method.initWeights i j) =
        fun j ↦ if j = 0 then (1 : ℝ) else 0 := funext fun j ↦ by
      simp only [merk43Method, Matrix.of_apply, hi, true_and, Fin.ext_iff, Fin.val_zero]
    rw [heq]; simp

/-- Stage-1 forcing evaluation for `merk43Method`: `r_{n,2}(θ) = fSlow(t_n, Y_0)`. -/
theorem merk43Method_stageForcing_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 7 → E) (θ : ℝ) :
    merk43Method.stageForcing fSlow t_n H Y 1 θ = fSlow t_n (Y 0) := by
  simp [merk43Method, Fin.sum_univ_three]

/-- Stage-3 and stage-2 forcing functions coincide in `merk43Method`: `r_{n,4}(θ) = r_{n,3}(θ)`. -/
theorem merk43Method_stageForcing_three_eq_two {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 7 → E) (θ : ℝ) :
    merk43Method.stageForcing fSlow t_n H Y 3 θ =
      merk43Method.stageForcing fSlow t_n H Y 2 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Stage-2 forcing evaluation (`r_{n,3}`) for `merk43Method` with `H ≠ 0`. -/
theorem merk43Method_stageForcing_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 7 → E) (τ : ℝ) :
    merk43Method.stageForcing fSlow t_n H Y 2 (t_n + τ) =
      fSlow t_n (Y 0) +
        (2 * (τ / H)) • (fSlow (t_n + 1 / 2 * H) (Y 1) - fSlow t_n (Y 0)) := by
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left,
    Fin.sum_univ_seven, Fin.sum_univ_three, ExplicitMRIMethod.stageThetaEnd_apply, merk43Method]
  norm_num; rw [smul_sub]; abel

/-- Stage-3 forcing evaluation (`r_{n,4}`) for `merk43Method` with `H ≠ 0`. -/
theorem merk43Method_stageForcing_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 7 → E) (τ : ℝ) :
    merk43Method.stageForcing fSlow t_n H Y 3 (t_n + τ) =
      fSlow t_n (Y 0) +
        (2 * (τ / H)) • (fSlow (t_n + 1 / 2 * H) (Y 1) - fSlow t_n (Y 0)) := by
  rw [merk43Method_stageForcing_three_eq_two]
  exact merk43Method_stageForcing_two fSlow t_n hH Y τ

/-- Stage-5 and stage-4 forcing functions coincide in `merk43Method`: `r_{n,6}(θ) = r_{n,5}(θ)`. -/
theorem merk43Method_stageForcing_five_eq_four {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 7 → E) (θ : ℝ) :
    merk43Method.stageForcing fSlow t_n H Y 5 θ =
      merk43Method.stageForcing fSlow t_n H Y 4 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Embedded and stage-4 forcing functions coincide in `merk43Method`: `r̃_n(θ) = r_{n,5}(θ)`. -/
theorem merk43Method_embedForcing_eq_stageForcing_four {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 7 → E) (θ : ℝ) :
    merk43Method.embedForcing fSlow t_n H Y θ =
      merk43Method.stageForcing fSlow t_n H Y 4 θ := by
  simp only [ExplicitMRIMethod.embedForcing_apply, ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> fin_cases k <;> rfl

/-- Stage-4 forcing evaluation (`r_{n,5}`) for `merk43Method` with `H ≠ 0`. -/
theorem merk43Method_stageForcing_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 7 → E) (τ : ℝ) :
    let f0 := fSlow t_n (Y 0)
    let D3 := fSlow (t_n + 1 / 2 * H) (Y 2) - f0
    let D4 := fSlow (t_n + 1 / 3 * H) (Y 3) - f0
    merk43Method.stageForcing fSlow t_n H Y 4 (t_n + τ) =
      f0 + (τ / H) • ((-4 : ℝ) • D3 + (9 : ℝ) • D4) +
        (τ ^ 2 / H ^ 2) • ((12 : ℝ) • D3 - (18 : ℝ) • D4) := by
  intro f0 D3 D4
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left,
    Fin.sum_univ_seven, Fin.sum_univ_three, ExplicitMRIMethod.stageThetaEnd_apply, merk43Method]
  dsimp only [f0, D3, D4]; norm_num
  rw [show τ ^ 2 / H ^ 2 = (τ / H) ^ 2 from (div_pow τ H 2).symm]; module

/-- Stage-5 forcing evaluation (`r_{n,6}`) for `merk43Method` with `H ≠ 0`. -/
theorem merk43Method_stageForcing_five {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 7 → E) (τ : ℝ) :
    let f0 := fSlow t_n (Y 0)
    let D3 := fSlow (t_n + 1 / 2 * H) (Y 2) - f0
    let D4 := fSlow (t_n + 1 / 3 * H) (Y 3) - f0
    merk43Method.stageForcing fSlow t_n H Y 5 (t_n + τ) =
      f0 + (τ / H) • ((-4 : ℝ) • D3 + (9 : ℝ) • D4) +
        (τ ^ 2 / H ^ 2) • ((12 : ℝ) • D3 - (18 : ℝ) • D4) := by
  rw [merk43Method_stageForcing_five_eq_four]
  exact merk43Method_stageForcing_four fSlow t_n hH Y τ

/-- Stage-6 forcing evaluation (`r_n`) for `merk43Method` with `H ≠ 0`. -/
theorem merk43Method_stageForcing_six {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 7 → E) (τ : ℝ) :
    let f0 := fSlow t_n (Y 0)
    let D5 := fSlow (t_n + 5 / 6 * H) (Y 4) - f0
    let D6 := fSlow (t_n + 1 / 3 * H) (Y 5) - f0
    merk43Method.stageForcing fSlow t_n H Y 6 (t_n + τ) =
      f0 + (τ / H) • ((-(4 / 5) : ℝ) • D5 + (5 : ℝ) • D6) +
        (τ ^ 2 / H ^ 2) • ((12 / 5 : ℝ) • D5 - (6 : ℝ) • D6) := by
  intro f0 D5 D6
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left,
    Fin.sum_univ_seven, Fin.sum_univ_three, ExplicitMRIMethod.stageThetaEnd_apply, merk43Method]
  dsimp only [f0, D5, D6]; norm_num
  rw [show τ ^ 2 / H ^ 2 = (τ / H) ^ 2 from (div_pow τ H 2).symm]; module

section MERK54Defs

/-- Abscissae `c = [0, 1/2, 1/2, 1/3, 1/2, 1/3, 1/4, 7/10, 1/2, 2/3, 1]` for `MERK54`. -/
noncomputable def merk54Node (i : Fin 11) : ℝ :=
  match i.1 with
  | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 3 | 4 => 1 / 2 | 5 => 1 / 3
  | 6 => 1 / 4 | 7 => 7 / 10 | 8 => 1 / 2 | 9 => 2 / 3 | _ => 1

/-- Definitional unfolding of `merk54Node`. -/
lemma merk54Node_def :
    merk54Node = fun i : Fin 11 ↦
      match i.1 with
      | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 3 | 4 => 1 / 2 | 5 => 1 / 3
      | 6 => 1 / 4 | 7 => 7 / 10 | 8 => 1 / 2 | 9 => 2 / 3 | _ => 1 := rfl

/-- Evaluation formula for `merk54Node`. -/
@[simp, grind =] lemma merk54Node_apply (i : Fin 11) :
    merk54Node i =
      match i.1 with
      | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 3 | 4 => 1 / 2 | 5 => 1 / 3
      | 6 => 1 / 4 | 7 => 7 / 10 | 8 => 1 / 2 | 9 => 2 / 3 | _ => 1 := rfl

/-- Rational coefficient `α₃ = c₄ / (c₃ (c₄ - c₃))` for `MERK54`. -/
noncomputable def merk54Alpha3 : ℝ :=
  merk54Node 3 / (merk54Node 2 * (merk54Node 3 - merk54Node 2))
/-- Rational coefficient `α₄ = c₃ / (c₄ (c₃ - c₄))` for `MERK54`. -/
noncomputable def merk54Alpha4 : ℝ :=
  merk54Node 2 / (merk54Node 3 * (merk54Node 2 - merk54Node 3))
/-- Rational coefficient `α₅ = (c₆ c₇) / (c₅ (c₅ - c₆) (c₅ - c₇))` for `MERK54`. -/
noncomputable def merk54Alpha5 : ℝ := (merk54Node 5 * merk54Node 6) /
  (merk54Node 4 * (merk54Node 4 - merk54Node 5) * (merk54Node 4 - merk54Node 6))
/-- Rational coefficient `α₆ = (c₅ c₇) / (c₆ (c₆ - c₅) (c₆ - c₇))` for `MERK54`. -/
noncomputable def merk54Alpha6 : ℝ := (merk54Node 4 * merk54Node 6) /
  (merk54Node 5 * (merk54Node 5 - merk54Node 4) * (merk54Node 5 - merk54Node 6))
/-- Rational coefficient `α₇ = (c₅ c₆) / (c₇ (c₇ - c₅) (c₇ - c₆))` for `MERK54`. -/
noncomputable def merk54Alpha7 : ℝ := (merk54Node 4 * merk54Node 5) /
  (merk54Node 6 * (merk54Node 6 - merk54Node 4) * (merk54Node 6 - merk54Node 5))
/-- Rational coefficient `α₈ = (c₉ c₁₀) / (c₈ (c₈ - c₉) (c₈ - c₁₀))` for `MERK54`. -/
noncomputable def merk54Alpha8 : ℝ := (merk54Node 8 * merk54Node 9) /
  (merk54Node 7 * (merk54Node 7 - merk54Node 8) * (merk54Node 7 - merk54Node 9))
/-- Rational coefficient `α₉ = (c₈ c₁₀) / (c₉ (c₉ - c₈) (c₉ - c₁₀))` for `MERK54`. -/
noncomputable def merk54Alpha9 : ℝ := (merk54Node 7 * merk54Node 9) /
  (merk54Node 8 * (merk54Node 8 - merk54Node 7) * (merk54Node 8 - merk54Node 9))
/-- Rational coefficient `α₁₀ = (c₈ c₉) / (c₁₀ (c₁₀ - c₈) (c₁₀ - c₉))` for `MERK54`. -/
noncomputable def merk54Alpha10 : ℝ := (merk54Node 7 * merk54Node 8) /
  (merk54Node 9 * (merk54Node 9 - merk54Node 7) * (merk54Node 9 - merk54Node 8))
/-- Rational coefficient `β₃ = 1 / (c₃ (c₃ - c₄))` for `MERK54`. -/
noncomputable def merk54Beta3 : ℝ := 1 / (merk54Node 2 * (merk54Node 2 - merk54Node 3))
/-- Rational coefficient `β₄ = 1 / (c₄ (c₃ - c₄))` for `MERK54`. -/
noncomputable def merk54Beta4 : ℝ := 1 / (merk54Node 3 * (merk54Node 2 - merk54Node 3))
/-- Rational coefficient `β₅ = (c₆ + c₇) / (c₅ (c₅ - c₆) (c₅ - c₇))` for `MERK54`. -/
noncomputable def merk54Beta5 : ℝ := (merk54Node 5 + merk54Node 6) /
  (merk54Node 4 * (merk54Node 4 - merk54Node 5) * (merk54Node 4 - merk54Node 6))
/-- Rational coefficient `β₆ = (c₅ + c₇) / (c₆ (c₆ - c₅) (c₆ - c₇))` for `MERK54`. -/
noncomputable def merk54Beta6 : ℝ := (merk54Node 4 + merk54Node 6) /
  (merk54Node 5 * (merk54Node 5 - merk54Node 4) * (merk54Node 5 - merk54Node 6))
/-- Rational coefficient `β₇ = (c₅ + c₆) / (c₇ (c₇ - c₅) (c₇ - c₆))` for `MERK54`. -/
noncomputable def merk54Beta7 : ℝ := (merk54Node 4 + merk54Node 5) /
  (merk54Node 6 * (merk54Node 6 - merk54Node 4) * (merk54Node 6 - merk54Node 5))
/-- Rational coefficient `β₈ = (c₉ + c₁₀) / (c₈ (c₈ - c₉) (c₈ - c₁₀))` for `MERK54`. -/
noncomputable def merk54Beta8 : ℝ := (merk54Node 8 + merk54Node 9) /
  (merk54Node 7 * (merk54Node 7 - merk54Node 8) * (merk54Node 7 - merk54Node 9))
/-- Rational coefficient `β₉ = (c₈ + c₁₀) / (c₉ (c₉ - c₈) (c₉ - c₁₀))` for `MERK54`. -/
noncomputable def merk54Beta9 : ℝ := (merk54Node 7 + merk54Node 9) /
  (merk54Node 8 * (merk54Node 8 - merk54Node 7) * (merk54Node 8 - merk54Node 9))
/-- Rational coefficient `β₁₀ = (c₈ + c₉) / (c₁₀ (c₁₀ - c₈) (c₁₀ - c₉))` for `MERK54`. -/
noncomputable def merk54Beta10 : ℝ := (merk54Node 7 + merk54Node 8) /
  (merk54Node 9 * (merk54Node 9 - merk54Node 7) * (merk54Node 9 - merk54Node 8))
/-- Rational coefficient `γ₅ = 1 / (c₅ (c₅ - c₆) (c₅ - c₇))` for `MERK54`. -/
noncomputable def merk54Gamma5 : ℝ := 1 /
  (merk54Node 4 * (merk54Node 4 - merk54Node 5) * (merk54Node 4 - merk54Node 6))
/-- Rational coefficient `γ₆ = 1 / (c₆ (c₆ - c₅) (c₆ - c₇))` for `MERK54`. -/
noncomputable def merk54Gamma6 : ℝ := 1 /
  (merk54Node 5 * (merk54Node 5 - merk54Node 4) * (merk54Node 5 - merk54Node 6))
/-- Rational coefficient `γ₇ = 1 / (c₇ (c₇ - c₅) (c₇ - c₆))` for `MERK54`. -/
noncomputable def merk54Gamma7 : ℝ := 1 /
  (merk54Node 6 * (merk54Node 6 - merk54Node 4) * (merk54Node 6 - merk54Node 5))
/-- Rational coefficient `γ₈ = 1 / (c₈ (c₈ - c₉) (c₈ - c₁₀))` for `MERK54`. -/
noncomputable def merk54Gamma8 : ℝ := 1 /
  (merk54Node 7 * (merk54Node 7 - merk54Node 8) * (merk54Node 7 - merk54Node 9))
/-- Rational coefficient `γ₉ = 1 / (c₉ (c₉ - c₈) (c₉ - c₁₀))` for `MERK54`. -/
noncomputable def merk54Gamma9 : ℝ := 1 /
  (merk54Node 8 * (merk54Node 8 - merk54Node 7) * (merk54Node 8 - merk54Node 9))
/-- Rational coefficient `γ₁₀ = 1 / (c₁₀ (c₁₀ - c₈) (c₁₀ - c₉))` for `MERK54`. -/
noncomputable def merk54Gamma10 : ℝ := 1 /
  (merk54Node 9 * (merk54Node 9 - merk54Node 7) * (merk54Node 9 - merk54Node 8))

/-- Exact reduced rational values of all 22 `MERK54` coefficients `α₃..α₁₀`, `β₃..β₁₀`, and
`γ₅..γ₁₀`. -/
theorem merk54_coeffs_eq :
    merk54Alpha3 = -4 ∧ merk54Alpha4 = 9 ∧ merk54Alpha5 = 4 ∧ merk54Alpha6 = -27 ∧
      merk54Alpha7 = 32 ∧ merk54Alpha8 = 500 / 7 ∧ merk54Alpha9 = 28 ∧
      merk54Alpha10 = -(189 / 2) ∧
      merk54Beta3 = 12 ∧ merk54Beta4 = 18 ∧ merk54Beta5 = 28 ∧ merk54Beta6 = -162 ∧
      merk54Beta7 = 160 ∧ merk54Beta8 = 250 ∧ merk54Beta9 = 82 ∧ merk54Beta10 = -324 ∧
      merk54Gamma5 = 48 ∧ merk54Gamma6 = -216 ∧ merk54Gamma7 = 192 ∧
      merk54Gamma8 = 1500 / 7 ∧ merk54Gamma9 = 60 ∧ merk54Gamma10 = -270 := by
  norm_num [merk54Alpha3, merk54Alpha4, merk54Alpha5, merk54Alpha6, merk54Alpha7, merk54Alpha8,
    merk54Alpha9, merk54Alpha10, merk54Beta3, merk54Beta4, merk54Beta5, merk54Beta6, merk54Beta7,
    merk54Beta8, merk54Beta9, merk54Beta10, merk54Gamma5, merk54Gamma6, merk54Gamma7, merk54Gamma8,
    merk54Gamma9, merk54Gamma10]

/-- Fifth-order 11-abscissa explicit embedded MRI method `MERK54` defined directly from the
rational coefficients `merk54Alpha3`..`merk54Gamma10` on
`c = [0, 1/2, 1/2, 1/3, 1/2, 1/3, 1/4, 7/10, 1/2, 2/3, 1]`. -/
noncomputable def merk54Method : ExplicitMRIMethod 11 4 where
  nodes := merk54Node
  stageStart := fun _ ↦ 0
  stageEnd := merk54Node
  initWeights := Matrix.of fun i j ↦ if 0 < i.1 ∧ j.1 = 0 then 1 else 0
  gamma := fun i j k ↦
    match i.1 with
    | 1 => if j.1 = 0 ∧ k.1 = 0 then 1 else 0
    | 2 | 3 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -(1 / merk54Node 1) | 1, 1 => 1 / merk54Node 1 | _, _ => 0
    | 4 | 5 | 6 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -(merk54Alpha3 + merk54Alpha4)
      | 2, 1 => merk54Alpha3 | 3, 1 => merk54Alpha4
      | 0, 2 => -(merk54Beta3 - merk54Beta4)
      | 2, 2 => merk54Beta3 | 3, 2 => -merk54Beta4 | _, _ => 0
    | 7 | 8 | 9 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -(merk54Alpha5 + merk54Alpha6 + merk54Alpha7)
      | 4, 1 => merk54Alpha5 | 5, 1 => merk54Alpha6 | 6, 1 => merk54Alpha7
      | 0, 2 => merk54Beta5 + merk54Beta6 + merk54Beta7
      | 4, 2 => -merk54Beta5 | 5, 2 => -merk54Beta6 | 6, 2 => -merk54Beta7
      | 0, 3 => -(merk54Gamma5 + merk54Gamma6 + merk54Gamma7)
      | 4, 3 => merk54Gamma5 | 5, 3 => merk54Gamma6 | 6, 3 => merk54Gamma7 | _, _ => 0
    | 10 =>
      match j.1, k.1 with
      | 0, 0 => 1 | 0, 1 => -(merk54Alpha8 + merk54Alpha9 + merk54Alpha10)
      | 7, 1 => merk54Alpha8 | 8, 1 => merk54Alpha9 | 9, 1 => merk54Alpha10
      | 0, 2 => merk54Beta8 + merk54Beta9 + merk54Beta10
      | 7, 2 => -merk54Beta8 | 8, 2 => -merk54Beta9 | 9, 2 => -merk54Beta10
      | 0, 3 => -(merk54Gamma8 + merk54Gamma9 + merk54Gamma10)
      | 7, 3 => merk54Gamma8 | 8, 3 => merk54Gamma9 | 9, 3 => merk54Gamma10 | _, _ => 0
    | _ => 0
  embedGamma := fun j k ↦
    match j.1, k.1 with
    | 0, 0 => 1 | 0, 1 => -(merk54Alpha5 + merk54Alpha6 + merk54Alpha7)
    | 4, 1 => merk54Alpha5 | 5, 1 => merk54Alpha6 | 6, 1 => merk54Alpha7
    | 0, 2 => merk54Beta5 + merk54Beta6 + merk54Beta7
    | 4, 2 => -merk54Beta5 | 5, 2 => -merk54Beta6 | 6, 2 => -merk54Beta7
    | 0, 3 => -(merk54Gamma5 + merk54Gamma6 + merk54Gamma7)
    | 4, 3 => merk54Gamma5 | 5, 3 => merk54Gamma6 | 6, 3 => merk54Gamma7 | _, _ => 0

end MERK54Defs

private lemma merk54_stage2_sum (f : Fin 11 → ℝ) (k : Fin 4) :
    (∑ j : Fin 11, merk54Method.gamma 2 j k * f j) =
      match k.1 with | 0 => f 0 | 1 => (-2) * f 0 + 2 * f 1 | _ => 0 := by
  rw [sum_fin11]; fin_cases k <;> simp [merk54Method]

private lemma merk54_stage4_sum (f : Fin 11 → ℝ) (k : Fin 4) :
    (∑ j : Fin 11, merk54Method.gamma 4 j k * f j) =
      match k.1 with
      | 0 => f 0 | 1 => (-5) * f 0 - 4 * f 2 + 9 * f 3
      | 2 => 6 * f 0 + 12 * f 2 - 18 * f 3 | _ => 0 := by
  obtain ⟨ha3, ha4, _, _, _, _, _, _, hb3, hb4, _⟩ := merk54_coeffs_eq
  rw [sum_fin11]; fin_cases k <;> simp [merk54Method, ha3, ha4, hb3, hb4] <;> ring

private lemma merk54_stage7_sum (f : Fin 11 → ℝ) (k : Fin 4) :
    (∑ j : Fin 11, merk54Method.gamma 7 j k * f j) =
      match k.1 with
      | 0 => f 0 | 1 => (-9) * f 0 + 4 * f 4 - 27 * f 5 + 32 * f 6
      | 2 => 26 * f 0 - 28 * f 4 + 162 * f 5 - 160 * f 6
      | _ => (-24) * f 0 + 48 * f 4 - 216 * f 5 + 192 * f 6 := by
  obtain ⟨_, _, ha5, ha6, ha7, _, _, _, _, _, hb5, hb6, hb7, _, _, _, hg5, hg6, hg7, _⟩ :=
    merk54_coeffs_eq
  rw [sum_fin11]
  fin_cases k <;> simp [merk54Method, ha5, ha6, ha7, hb5, hb6, hb7, hg5, hg6, hg7] <;> ring

private lemma merk54_stage10_sum (f : Fin 11 → ℝ) (k : Fin 4) :
    (∑ j : Fin 11, merk54Method.gamma 10 j k * f j) =
      match k.1 with
      | 0 => f 0 | 1 => (-(69 / 14)) * f 0 + (500 / 7) * f 7 + 28 * f 8 - (189 / 2) * f 9
      | 2 => 8 * f 0 - 250 * f 7 - 82 * f 8 + 324 * f 9
      | _ => (-(30 / 7)) * f 0 + (1500 / 7) * f 7 + 60 * f 8 - 270 * f 9 := by
  obtain ⟨_, _, _, _, _, ha8, ha9, ha10, _, _, _, _, _, hb8, hb9, hb10, _, _, _, hg8, hg9, hg10⟩ :=
    merk54_coeffs_eq
  rw [sum_fin11]
  fin_cases k <;> simp [merk54Method, ha8, ha9, ha10, hb8, hb9, hb10, hg8, hg9, hg10] <;> ring

/-- `merk54Method` is explicit. -/
theorem merk54Method_isExplicit : merk54Method.IsExplicit := by
  intro i j hij
  refine ⟨?_, fun k ↦ ?_⟩
  · simp only [merk54Method, Matrix.of_apply]
    exact ite_eq_right_iff.mpr fun ⟨_, _⟩ ↦ by have : i.1 ≤ j.1 := hij; omega
  · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩; rcases k with ⟨k, hk⟩
    have hle : i ≤ j := hij
    interval_cases i
    · rfl
    · cases j with | zero => omega | succ _ => simp [merk54Method]
    · match j with | 0 | 1 => omega | _ + 2 => interval_cases k <;> rfl
    · match j with | 0 | 1 => omega | _ + 2 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 => omega | _ + 4 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 => omega | _ + 4 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 => omega | _ + 4 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => interval_cases k <;> rfl
    · match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => omega | _ + 7 => interval_cases k <;> rfl
    · match j with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => omega
      | _ + 10 => interval_cases k <;> rfl

/-- `merk54Method` is normalized. -/
theorem merk54Method_isNormalized : merk54Method.IsNormalized := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, fun i ↦ ?_, fun i hi ↦ ?_⟩
  · norm_num [merk54Method]
  · norm_num [merk54Method]
  · fin_cases i <;> norm_num [merk54Method]
  · have heq : (fun j : Fin 11 ↦ merk54Method.initWeights i j) =
        fun j ↦ if j = 0 then (1 : ℝ) else 0 := funext fun j ↦ by
      simp only [merk54Method, Matrix.of_apply, hi, true_and, Fin.ext_iff, Fin.val_zero]
    rw [heq]; simp

/-- Stage-1 forcing evaluation for `merk54Method`: `r_{n,2}(θ) = fSlow(t_n, Y_0)`. -/
theorem merk54Method_stageForcing_one {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 1 θ = fSlow t_n (Y 0) := by
  simp only [ExplicitMRIMethod.stageForcing_apply, sum_fin11, Fin.sum_univ_four]
  simp [merk54Method]

/-- Stage-3 and stage-2 forcing functions coincide in `merk54Method`: `r_{n,4}(θ) = r_{n,3}(θ)`. -/
theorem merk54Method_stageForcing_three_eq_two {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 3 θ =
      merk54Method.stageForcing fSlow t_n H Y 2 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Stage-2 forcing evaluation (`r_{n,3}`) for `merk54Method` with `H ≠ 0`. -/
theorem merk54Method_stageForcing_two {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 11 → E) (τ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 2 (t_n + τ) =
      fSlow t_n (Y 0) +
        (2 * (τ / H)) • (fSlow (t_n + 1 / 2 * H) (Y 1) - fSlow t_n (Y 0)) := by
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left, sum_fin11,
    Fin.sum_univ_four, ExplicitMRIMethod.stageThetaEnd_apply, merk54Method, merk54Node_apply]
  norm_num; rw [smul_sub]; abel

/-- Stage-3 forcing evaluation (`r_{n,4}`) for `merk54Method` with `H ≠ 0`. -/
theorem merk54Method_stageForcing_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 11 → E) (τ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 3 (t_n + τ) =
      fSlow t_n (Y 0) +
        (2 * (τ / H)) • (fSlow (t_n + 1 / 2 * H) (Y 1) - fSlow t_n (Y 0)) := by
  rw [merk54Method_stageForcing_three_eq_two]
  exact merk54Method_stageForcing_two fSlow t_n hH Y τ

/-- Stage-5 and stage-4 forcing functions coincide in `merk54Method`: `r_{n,6}(θ) = r_{n,5}(θ)`. -/
theorem merk54Method_stageForcing_five_eq_four {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 5 θ =
      merk54Method.stageForcing fSlow t_n H Y 4 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Stage-6 and stage-4 forcing functions coincide in `merk54Method`: `r_{n,7}(θ) = r_{n,5}(θ)`. -/
theorem merk54Method_stageForcing_six_eq_four {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 6 θ =
      merk54Method.stageForcing fSlow t_n H Y 4 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Stage-4 forcing evaluation (`r_{n,5}`) for `merk54Method` with `H ≠ 0`. -/
theorem merk54Method_stageForcing_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 11 → E) (τ : ℝ) :
    let f0 := fSlow t_n (Y 0)
    let D3 := fSlow (t_n + 1 / 2 * H) (Y 2) - f0
    let D4 := fSlow (t_n + 1 / 3 * H) (Y 3) - f0
    merk54Method.stageForcing fSlow t_n H Y 4 (t_n + τ) =
      f0 + (τ / H) • (merk54Alpha3 • D3 + merk54Alpha4 • D4) +
        (τ ^ 2 / H ^ 2) • (merk54Beta3 • D3 - merk54Beta4 • D4) := by
  intro f0 D3 D4
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left, sum_fin11,
    Fin.sum_univ_four, ExplicitMRIMethod.stageThetaEnd_apply, merk54Method, merk54Node_apply]
  dsimp only [f0, D3, D4]; norm_num
  rw [show τ ^ 2 / H ^ 2 = (τ / H) ^ 2 from (div_pow τ H 2).symm]; module

/-- Stage-8 and stage-7 forcing functions coincide in `merk54Method`: `r_{n,9}(θ) = r_{n,8}(θ)`. -/
theorem merk54Method_stageForcing_eight_eq_seven {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 8 θ =
      merk54Method.stageForcing fSlow t_n H Y 7 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Stage-9 and stage-7 forcing functions coincide in `merk54Method`: `r_{n,10}(θ) = r_{n,8}(θ)`. -/
theorem merk54Method_stageForcing_nine_eq_seven {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.stageForcing fSlow t_n H Y 9 θ =
      merk54Method.stageForcing fSlow t_n H Y 7 θ := by
  simp only [ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> rfl

/-- Embedded and stage-7 forcing functions coincide in `merk54Method`: `r̃_n(θ) = r_{n,8}(θ)`. -/
theorem merk54Method_embedForcing_eq_stageForcing_seven {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n H : ℝ) (Y : Fin 11 → E) (θ : ℝ) :
    merk54Method.embedForcing fSlow t_n H Y θ =
      merk54Method.stageForcing fSlow t_n H Y 7 θ := by
  simp only [ExplicitMRIMethod.embedForcing_apply, ExplicitMRIMethod.stageForcing_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  fin_cases j <;> fin_cases k <;> rfl

/-- Stage-7 forcing evaluation (`r_{n,8}`) for `merk54Method` with `H ≠ 0`. -/
theorem merk54Method_stageForcing_seven {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 11 → E) (τ : ℝ) :
    let f0 := fSlow t_n (Y 0)
    let D5 := fSlow (t_n + 1 / 2 * H) (Y 4) - f0
    let D6 := fSlow (t_n + 1 / 3 * H) (Y 5) - f0
    let D7 := fSlow (t_n + 1 / 4 * H) (Y 6) - f0
    merk54Method.stageForcing fSlow t_n H Y 7 (t_n + τ) =
      f0 + (τ / H) • (merk54Alpha5 • D5 + merk54Alpha6 • D6 + merk54Alpha7 • D7) -
        (τ ^ 2 / H ^ 2) • (merk54Beta5 • D5 + merk54Beta6 • D6 + merk54Beta7 • D7) +
        (τ ^ 3 / H ^ 3) • (merk54Gamma5 • D5 + merk54Gamma6 • D6 + merk54Gamma7 • D7) := by
  intro f0 D5 D6 D7
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left, sum_fin11,
    Fin.sum_univ_four, ExplicitMRIMethod.stageThetaEnd_apply, merk54Method, merk54Node_apply]
  dsimp only [f0, D5, D6, D7]; norm_num
  rw [show τ ^ 2 / H ^ 2 = (τ / H) ^ 2 from (div_pow τ H 2).symm,
    show τ ^ 3 / H ^ 3 = (τ / H) ^ 3 from (div_pow τ H 3).symm]; module

/-- Stage-10 forcing evaluation (`r_n`) for `merk54Method` with `H ≠ 0`. -/
theorem merk54Method_stageForcing_ten {E : Type*} [AddCommGroup E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 11 → E) (τ : ℝ) :
    let f0 := fSlow t_n (Y 0)
    let D8 := fSlow (t_n + 7 / 10 * H) (Y 7) - f0
    let D9 := fSlow (t_n + 1 / 2 * H) (Y 8) - f0
    let D10 := fSlow (t_n + 2 / 3 * H) (Y 9) - f0
    merk54Method.stageForcing fSlow t_n H Y 10 (t_n + τ) =
      f0 + (τ / H) • (merk54Alpha8 • D8 + merk54Alpha9 • D9 + merk54Alpha10 • D10) -
        (τ ^ 2 / H ^ 2) • (merk54Beta8 • D8 + merk54Beta9 • D9 + merk54Beta10 • D10) +
        (τ ^ 3 / H ^ 3) • (merk54Gamma8 • D8 + merk54Gamma9 • D9 + merk54Gamma10 • D10) := by
  intro f0 D8 D9 D10
  simp only [ExplicitMRIMethod.stageForcing_apply, hH, ↓reduceIte, add_sub_cancel_left, sum_fin11,
    Fin.sum_univ_four, ExplicitMRIMethod.stageThetaEnd_apply, merk54Method, merk54Node_apply]
  dsimp only [f0, D8, D9, D10]; norm_num
  rw [show τ ^ 2 / H ^ 2 = (τ / H) ^ 2 from (div_pow τ H 2).symm,
    show τ ^ 3 / H ^ 3 = (τ / H) ^ 3 from (div_pow τ H 3).symm]; module

end MERKCoefficients

/-! ### Section 2: Node-Interpolation and Polynomial Exactness Identities -/

section NodeInterpolationAndPolynomialExactness

/-- General pointwise node reproduction criterion for `stageForcing` when `H ≠ 0`. -/
theorem ExplicitMRIMethod.stageForcing_at_node_eq {s K : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin s → E) (i j₀ : Fin s)
    (hnode : ∀ j : Fin s,
      (∑ k : Fin K, M.gamma i j k * M.stageEnd j₀ ^ k.1) = if j = j₀ then 1 else 0) :
    M.stageForcing fSlow t_n H Y i (t_n + M.stageEnd j₀ * H) =
      fSlow (t_n + M.stageEnd j₀ * H) (Y j₀) := by
  rw [ExplicitMRIMethod.stageForcing_apply]
  simp only [hH, ↓reduceIte, add_sub_cancel_left, mul_div_cancel_right₀ _ hH]
  calc
    ∑ j : Fin s, ∑ k : Fin K,
        (M.gamma i j k * M.stageEnd j₀ ^ k.1) • fSlow (M.stageThetaEnd t_n H j) (Y j)
        = ∑ j : Fin s,
            (∑ k : Fin K, M.gamma i j k * M.stageEnd j₀ ^ k.1) •
              fSlow (M.stageThetaEnd t_n H j) (Y j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul]
    _ = ∑ j : Fin s,
          (if j = j₀ then (1 : ℝ) else 0) • fSlow (M.stageThetaEnd t_n H j) (Y j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hnode j]
    _ = fSlow (t_n + M.stageEnd j₀ * H) (Y j₀) := by simp [ExplicitMRIMethod.stageThetaEnd_apply]

/-- General pointwise node reproduction criterion for `embedForcing` when `H ≠ 0`. -/
theorem ExplicitMRIMethod.embedForcing_at_node_eq {s K : ℕ} {E : Type*} [AddCommMonoid E]
    [Module ℝ E] (M : ExplicitMRIMethod s K) (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin s → E) (j₀ : Fin s)
    (hnode : ∀ j : Fin s,
      (∑ k : Fin K, M.embedGamma j k * M.stageEnd j₀ ^ k.1) = if j = j₀ then 1 else 0) :
    M.embedForcing fSlow t_n H Y (t_n + M.stageEnd j₀ * H) =
      fSlow (t_n + M.stageEnd j₀ * H) (Y j₀) := by
  rw [ExplicitMRIMethod.embedForcing_apply]
  simp only [hH, ↓reduceIte, add_sub_cancel_left, mul_div_cancel_right₀ _ hH]
  calc
    ∑ j : Fin s, ∑ k : Fin K,
        (M.embedGamma j k * M.stageEnd j₀ ^ k.1) • fSlow (M.stageThetaEnd t_n H j) (Y j)
        = ∑ j : Fin s,
            (∑ k : Fin K, M.embedGamma j k * M.stageEnd j₀ ^ k.1) •
              fSlow (M.stageThetaEnd t_n H j) (Y j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_smul]
    _ = ∑ j : Fin s,
          (if j = j₀ then (1 : ℝ) else 0) • fSlow (M.stageThetaEnd t_n H j) (Y j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hnode j]
    _ = fSlow (t_n + M.stageEnd j₀ * H) (Y j₀) := by simp [ExplicitMRIMethod.stageThetaEnd_apply]

/-- Pointwise node interpolation for `merk21Method` (`r_{n,2}`, `r_n`, and `r̃_n`). -/
theorem merk21Method_nodes_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 3 → E) :
    merk21Method.stageForcing fSlow t_n H Y 1 t_n = fSlow t_n (Y 0) ∧
      merk21Method.stageForcing fSlow t_n H Y 2 t_n = fSlow t_n (Y 0) ∧
      merk21Method.stageForcing fSlow t_n H Y 2 (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 1) ∧
      merk21Method.embedForcing fSlow t_n H Y t_n = fSlow t_n (Y 0) := by
  refine ⟨merk21Method_stageForcing_one fSlow t_n H Y t_n, ?_, ?_,
    merk21Method_embedForcing fSlow t_n H Y t_n⟩
  · simpa [merk21Method_stageEnd_eval] using merk21Method.stageForcing_at_node_eq fSlow t_n hH Y 2 0
      (fun j ↦ by fin_cases j <;> simp [merk21Method_gamma_eval, merk21Method_stageEnd_eval,
        Fin.sum_univ_two])
  · simpa [merk21Method_stageEnd_eval] using merk21Method.stageForcing_at_node_eq fSlow t_n hH Y 2 1
      (fun j ↦ by fin_cases j <;> simp [merk21Method_gamma_eval, merk21Method_stageEnd_eval,
        Fin.sum_univ_two])

/-- Pointwise node interpolation for `merk32Method` (`r_{n,2}`, `r_{n,3}`, `r̃_n`, and `r_n`). -/
theorem merk32Method_nodes_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 4 → E) :
    merk32Method.stageForcing fSlow t_n H Y 1 t_n = fSlow t_n (Y 0) ∧
      merk32Method.stageForcing fSlow t_n H Y 2 t_n = fSlow t_n (Y 0) ∧
      merk32Method.stageForcing fSlow t_n H Y 2 (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 1) ∧
      merk32Method.embedForcing fSlow t_n H Y t_n = fSlow t_n (Y 0) ∧
      merk32Method.embedForcing fSlow t_n H Y (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 1) ∧
      merk32Method.stageForcing fSlow t_n H Y 3 t_n = fSlow t_n (Y 0) ∧
      merk32Method.stageForcing fSlow t_n H Y 3 (t_n + 2 / 3 * H) =
        fSlow (t_n + 2 / 3 * H) (Y 2) := by
  have h20 : merk32Method.stageForcing fSlow t_n H Y 2 t_n = fSlow t_n (Y 0) := by
    simpa [merk32Method_stageEnd_eval] using merk32Method.stageForcing_at_node_eq fSlow t_n hH Y 2 0
      (fun j ↦ by fin_cases j <;> simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval,
        Fin.sum_univ_two])
  have h21 :
      merk32Method.stageForcing fSlow t_n H Y 2 (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 1) := by
    simpa [merk32Method_stageEnd_eval] using merk32Method.stageForcing_at_node_eq fSlow t_n hH Y 2 1
      (fun j ↦ by fin_cases j <;> simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval,
        Fin.sum_univ_two])
  refine ⟨merk32Method_stageForcing_one fSlow t_n H Y t_n, h20, h21, ?_, ?_, ?_, ?_⟩
  · rw [merk32Method_embedForcing_eq_stageForcing_two]; exact h20
  · rw [merk32Method_embedForcing_eq_stageForcing_two]; exact h21
  · simpa [merk32Method_stageEnd_eval] using merk32Method.stageForcing_at_node_eq fSlow t_n hH Y 3 0
      (fun j ↦ by fin_cases j <;> simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval,
        Fin.sum_univ_two])
  · simpa [merk32Method_stageEnd_eval] using merk32Method.stageForcing_at_node_eq fSlow t_n hH Y 3 2
      (fun j ↦ by fin_cases j <;> simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval,
        Fin.sum_univ_two]; norm_num)

private lemma merk43_gamma6_eval (j : Fin 7) (x : ℝ) :
    (∑ k : Fin 3, merk43Method.gamma 6 j k * x ^ k.1) =
      if j = 0 then 1 - (21 / 5) * x + (18 / 5) * x ^ 2
      else if j = 4 then -(4 / 5) * x + (12 / 5) * x ^ 2
      else if j = 5 then 5 * x - 6 * x ^ 2 else 0 := by
  rw [Fin.sum_univ_three]; fin_cases j <;> simp [merk43Method] <;> ring

/-- Pointwise node interpolation for `merk43Method` (`r_{n,2}`..`r_{n,6}`, `r̃_n`, and `r_n`). -/
theorem merk43Method_nodes_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 7 → E) :
    merk43Method.stageForcing fSlow t_n H Y 1 t_n = fSlow t_n (Y 0) ∧
      (∀ i : Fin 7, i = 2 ∨ i = 3 →
        merk43Method.stageForcing fSlow t_n H Y i t_n = fSlow t_n (Y 0) ∧
        merk43Method.stageForcing fSlow t_n H Y i (t_n + 1 / 2 * H) =
          fSlow (t_n + 1 / 2 * H) (Y 1)) ∧
      (∀ i : Fin 7, i = 4 ∨ i = 5 →
        merk43Method.stageForcing fSlow t_n H Y i t_n = fSlow t_n (Y 0) ∧
        merk43Method.stageForcing fSlow t_n H Y i (t_n + 1 / 2 * H) =
          fSlow (t_n + 1 / 2 * H) (Y 2) ∧
        merk43Method.stageForcing fSlow t_n H Y i (t_n + 1 / 3 * H) =
          fSlow (t_n + 1 / 3 * H) (Y 3)) ∧
      merk43Method.embedForcing fSlow t_n H Y t_n = fSlow t_n (Y 0) ∧
      merk43Method.embedForcing fSlow t_n H Y (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 2) ∧
      merk43Method.embedForcing fSlow t_n H Y (t_n + 1 / 3 * H) =
        fSlow (t_n + 1 / 3 * H) (Y 3) ∧
      merk43Method.stageForcing fSlow t_n H Y 6 t_n = fSlow t_n (Y 0) ∧
      merk43Method.stageForcing fSlow t_n H Y 6 (t_n + 5 / 6 * H) =
        fSlow (t_n + 5 / 6 * H) (Y 4) ∧
      merk43Method.stageForcing fSlow t_n H Y 6 (t_n + 1 / 3 * H) =
        fSlow (t_n + 1 / 3 * H) (Y 5) := by
  have hc0 : merk43Method.stageEnd 0 = 0 := rfl
  have hc1 : merk43Method.stageEnd 1 = 1 / 2 := rfl
  have hc2 : merk43Method.stageEnd 2 = 1 / 2 := rfl
  have hc3 : merk43Method.stageEnd 3 = 1 / 3 := rfl
  have hc4 : merk43Method.stageEnd 4 = 5 / 6 := rfl
  have hc5 : merk43Method.stageEnd 5 = 1 / 3 := rfl
  have h20 : merk43Method.stageForcing fSlow t_n H Y 2 t_n = fSlow t_n (Y 0) := by
    simpa [hc0] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 2 0
      (fun j ↦ by fin_cases j <;> simp [merk43Method, Fin.sum_univ_three])
  have h21 : merk43Method.stageForcing fSlow t_n H Y 2 (t_n + 1 / 2 * H) =
      fSlow (t_n + 1 / 2 * H) (Y 1) := by
    simpa [hc1] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 2 1
      (fun j ↦ by fin_cases j <;> simp [merk43Method, Fin.sum_univ_three])
  have h40 : merk43Method.stageForcing fSlow t_n H Y 4 t_n = fSlow t_n (Y 0) := by
    simpa [hc0] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 4 0
      (fun j ↦ by fin_cases j <;> simp [merk43Method, Fin.sum_univ_three])
  have h42 : merk43Method.stageForcing fSlow t_n H Y 4 (t_n + 1 / 2 * H) =
      fSlow (t_n + 1 / 2 * H) (Y 2) := by
    simpa [hc2] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 4 2
      (fun j ↦ by fin_cases j <;> simp [merk43Method, Fin.sum_univ_three] <;> norm_num)
  have h43 : merk43Method.stageForcing fSlow t_n H Y 4 (t_n + 1 / 3 * H) =
      fSlow (t_n + 1 / 3 * H) (Y 3) := by
    simpa [hc3] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 4 3
      (fun j ↦ by fin_cases j <;> simp [merk43Method, Fin.sum_univ_three] <;> norm_num)
  refine ⟨merk43Method_stageForcing_one fSlow t_n H Y t_n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i (rfl | rfl)
    · exact ⟨h20, h21⟩
    · simp only [merk43Method_stageForcing_three_eq_two]; exact ⟨h20, h21⟩
  · rintro i (rfl | rfl)
    · exact ⟨h40, h42, h43⟩
    · simp only [merk43Method_stageForcing_five_eq_four]; exact ⟨h40, h42, h43⟩
  · rw [merk43Method_embedForcing_eq_stageForcing_four]; exact h40
  · rw [merk43Method_embedForcing_eq_stageForcing_four]; exact h42
  · rw [merk43Method_embedForcing_eq_stageForcing_four]; exact h43
  · simpa [hc0] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 6 0
      (fun j ↦ by rw [merk43_gamma6_eval, hc0]; fin_cases j <;> simp)
  · simpa [hc4] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 6 4
      (fun j ↦ by rw [merk43_gamma6_eval, hc4]; fin_cases j <;> simp <;> norm_num)
  · simpa [hc5] using merk43Method.stageForcing_at_node_eq fSlow t_n hH Y 6 5
      (fun j ↦ by rw [merk43_gamma6_eval, hc5]; fin_cases j <;> simp <;> norm_num)

private lemma merk54_gamma4_eval (j : Fin 11) (x : ℝ) :
    (∑ k : Fin 4, merk54Method.gamma 4 j k * x ^ k.1) =
      if j = 0 then 1 - 5 * x + 6 * x ^ 2
      else if j = 2 then (-4) * x + 12 * x ^ 2
      else if j = 3 then 9 * x - 18 * x ^ 2 else 0 := by
  obtain ⟨ha3, ha4, _, _, _, _, _, _, hb3, hb4, _⟩ := merk54_coeffs_eq
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp [merk54Method, ha3, ha4, hb3, hb4] <;> ring

private lemma merk54_gamma7_eval (j : Fin 11) (x : ℝ) :
    (∑ k : Fin 4, merk54Method.gamma 7 j k * x ^ k.1) =
      if j = 0 then 1 - 9 * x + 26 * x ^ 2 - 24 * x ^ 3
      else if j = 4 then 4 * x - 28 * x ^ 2 + 48 * x ^ 3
      else if j = 5 then (-27) * x + 162 * x ^ 2 - 216 * x ^ 3
      else if j = 6 then 32 * x - 160 * x ^ 2 + 192 * x ^ 3 else 0 := by
  obtain ⟨_, _, ha5, ha6, ha7, _, _, _, _, _, hb5, hb6, hb7, _, _, _, hg5, hg6, hg7, _⟩ :=
    merk54_coeffs_eq
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp [merk54Method, ha5, ha6, ha7, hb5, hb6, hb7, hg5, hg6, hg7] <;> ring

private lemma merk54_gamma10_eval (j : Fin 11) (x : ℝ) :
    (∑ k : Fin 4, merk54Method.gamma 10 j k * x ^ k.1) =
      if j = 0 then 1 - (69 / 14) * x + 8 * x ^ 2 - (30 / 7) * x ^ 3
      else if j = 7 then (500 / 7) * x - 250 * x ^ 2 + (1500 / 7) * x ^ 3
      else if j = 8 then 28 * x - 82 * x ^ 2 + 60 * x ^ 3
      else if j = 9 then (-(189 / 2)) * x + 324 * x ^ 2 - 270 * x ^ 3 else 0 := by
  obtain ⟨_, _, _, _, _, ha8, ha9, ha10, _, _, _, _, _, hb8, hb9, hb10, _, _, _, hg8, hg9, hg10⟩ :=
    merk54_coeffs_eq
  rw [Fin.sum_univ_four]
  fin_cases j <;> simp [merk54Method, ha8, ha9, ha10, hb8, hb9, hb10, hg8, hg9, hg10] <;> ring

private lemma merk54_gamma10_node_0 (j : Fin 11) :
    (∑ k : Fin 4, merk54Method.gamma 10 j k * (0 : ℝ) ^ k.1) = if j = 0 then 1 else 0 := by
  rw [merk54_gamma10_eval]; fin_cases j <;> simp

private lemma merk54_gamma10_node_7 (j : Fin 11) :
    (∑ k : Fin 4, merk54Method.gamma 10 j k * (7 / 10 : ℝ) ^ k.1) =
      if j = 7 then 1 else 0 := by
  rw [merk54_gamma10_eval]; fin_cases j <;> simp <;> norm_num

private lemma merk54_gamma10_node_8 (j : Fin 11) :
    (∑ k : Fin 4, merk54Method.gamma 10 j k * (1 / 2 : ℝ) ^ k.1) =
      if j = 8 then 1 else 0 := by
  rw [merk54_gamma10_eval]; fin_cases j <;> simp <;> norm_num

private lemma merk54_gamma10_node_9 (j : Fin 11) :
    (∑ k : Fin 4, merk54Method.gamma 10 j k * (2 / 3 : ℝ) ^ k.1) =
      if j = 9 then 1 else 0 := by
  rw [merk54_gamma10_eval]
  by_cases h0 : j = 0
  · subst h0; simp; norm_num
  · by_cases h7 : j = 7
    · subst h7; simp; norm_num
    · by_cases h8 : j = 8
      · subst h8; simp; norm_num
      · by_cases h9 : j = 9
        · subst h9; simp; norm_num
        · simp [h0, h7, h8, h9]

/-- Pointwise node interpolation for `merk54Method` (`r_{n,2}`..`r_{n,10}`, `r̃_n`, and `r_n`). -/
theorem merk54Method_nodes_eval {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (fSlow : ℝ → E → E) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0) (Y : Fin 11 → E) :
    merk54Method.stageForcing fSlow t_n H Y 1 t_n = fSlow t_n (Y 0) ∧
      (∀ i : Fin 11, i = 2 ∨ i = 3 →
        merk54Method.stageForcing fSlow t_n H Y i t_n = fSlow t_n (Y 0) ∧
        merk54Method.stageForcing fSlow t_n H Y i (t_n + 1 / 2 * H) =
          fSlow (t_n + 1 / 2 * H) (Y 1)) ∧
      (∀ i : Fin 11, i = 4 ∨ i = 5 ∨ i = 6 →
        merk54Method.stageForcing fSlow t_n H Y i t_n = fSlow t_n (Y 0) ∧
        merk54Method.stageForcing fSlow t_n H Y i (t_n + 1 / 2 * H) =
          fSlow (t_n + 1 / 2 * H) (Y 2) ∧
        merk54Method.stageForcing fSlow t_n H Y i (t_n + 1 / 3 * H) =
          fSlow (t_n + 1 / 3 * H) (Y 3)) ∧
      (∀ i : Fin 11, i = 7 ∨ i = 8 ∨ i = 9 →
        merk54Method.stageForcing fSlow t_n H Y i t_n = fSlow t_n (Y 0) ∧
        merk54Method.stageForcing fSlow t_n H Y i (t_n + 1 / 2 * H) =
          fSlow (t_n + 1 / 2 * H) (Y 4) ∧
        merk54Method.stageForcing fSlow t_n H Y i (t_n + 1 / 3 * H) =
          fSlow (t_n + 1 / 3 * H) (Y 5) ∧
        merk54Method.stageForcing fSlow t_n H Y i (t_n + 1 / 4 * H) =
          fSlow (t_n + 1 / 4 * H) (Y 6)) ∧
      merk54Method.embedForcing fSlow t_n H Y t_n = fSlow t_n (Y 0) ∧
      merk54Method.embedForcing fSlow t_n H Y (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 4) ∧
      merk54Method.embedForcing fSlow t_n H Y (t_n + 1 / 3 * H) =
        fSlow (t_n + 1 / 3 * H) (Y 5) ∧
      merk54Method.embedForcing fSlow t_n H Y (t_n + 1 / 4 * H) =
        fSlow (t_n + 1 / 4 * H) (Y 6) ∧
      merk54Method.stageForcing fSlow t_n H Y 10 t_n = fSlow t_n (Y 0) ∧
      merk54Method.stageForcing fSlow t_n H Y 10 (t_n + 7 / 10 * H) =
        fSlow (t_n + 7 / 10 * H) (Y 7) ∧
      merk54Method.stageForcing fSlow t_n H Y 10 (t_n + 1 / 2 * H) =
        fSlow (t_n + 1 / 2 * H) (Y 8) ∧
      merk54Method.stageForcing fSlow t_n H Y 10 (t_n + 2 / 3 * H) =
        fSlow (t_n + 2 / 3 * H) (Y 9) := by
  have hc0 : merk54Method.stageEnd 0 = 0 := rfl
  have hc1 : merk54Method.stageEnd 1 = 1 / 2 := rfl
  have hc2 : merk54Method.stageEnd 2 = 1 / 2 := rfl
  have hc3 : merk54Method.stageEnd 3 = 1 / 3 := rfl
  have hc4 : merk54Method.stageEnd 4 = 1 / 2 := rfl
  have hc5 : merk54Method.stageEnd 5 = 1 / 3 := rfl
  have hc6 : merk54Method.stageEnd 6 = 1 / 4 := rfl
  have hc7 : merk54Method.stageEnd 7 = 7 / 10 := rfl
  have hc8 : merk54Method.stageEnd 8 = 1 / 2 := rfl
  have hc9 : merk54Method.stageEnd 9 = 2 / 3 := rfl
  have h20 : merk54Method.stageForcing fSlow t_n H Y 2 t_n = fSlow t_n (Y 0) := by
    simpa [hc0] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 2 0
      (fun j ↦ by fin_cases j <;> simp [merk54Method, Fin.sum_univ_four])
  have h21 : merk54Method.stageForcing fSlow t_n H Y 2 (t_n + 1 / 2 * H) =
      fSlow (t_n + 1 / 2 * H) (Y 1) := by
    simpa [hc1] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 2 1
      (fun j ↦ by fin_cases j <;> simp [merk54Method, Fin.sum_univ_four])
  have h40 : merk54Method.stageForcing fSlow t_n H Y 4 t_n = fSlow t_n (Y 0) := by
    simpa [hc0] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 4 0
      (fun j ↦ by rw [merk54_gamma4_eval, hc0]; fin_cases j <;> simp)
  have h42 : merk54Method.stageForcing fSlow t_n H Y 4 (t_n + 1 / 2 * H) =
      fSlow (t_n + 1 / 2 * H) (Y 2) := by
    simpa [hc2] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 4 2
      (fun j ↦ by rw [merk54_gamma4_eval, hc2]; fin_cases j <;> simp <;> norm_num)
  have h43 : merk54Method.stageForcing fSlow t_n H Y 4 (t_n + 1 / 3 * H) =
      fSlow (t_n + 1 / 3 * H) (Y 3) := by
    simpa [hc3] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 4 3
      (fun j ↦ by rw [merk54_gamma4_eval, hc3]; fin_cases j <;> simp <;> norm_num)
  have h70 : merk54Method.stageForcing fSlow t_n H Y 7 t_n = fSlow t_n (Y 0) := by
    simpa [hc0] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 7 0
      (fun j ↦ by rw [merk54_gamma7_eval, hc0]; fin_cases j <;> simp)
  have h74 : merk54Method.stageForcing fSlow t_n H Y 7 (t_n + 1 / 2 * H) =
      fSlow (t_n + 1 / 2 * H) (Y 4) := by
    simpa [hc4] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 7 4
      (fun j ↦ by rw [merk54_gamma7_eval, hc4]; fin_cases j <;> simp <;> norm_num)
  have h75 : merk54Method.stageForcing fSlow t_n H Y 7 (t_n + 1 / 3 * H) =
      fSlow (t_n + 1 / 3 * H) (Y 5) := by
    simpa [hc5] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 7 5
      (fun j ↦ by rw [merk54_gamma7_eval, hc5]; fin_cases j <;> simp <;> norm_num)
  have h76 : merk54Method.stageForcing fSlow t_n H Y 7 (t_n + 1 / 4 * H) =
      fSlow (t_n + 1 / 4 * H) (Y 6) := by
    simpa [hc6] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 7 6
      (fun j ↦ by rw [merk54_gamma7_eval, hc6]; fin_cases j <;> simp <;> norm_num)
  refine ⟨merk54Method_stageForcing_one fSlow t_n H Y t_n, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rintro i (rfl | rfl)
    · exact ⟨h20, h21⟩
    · simp only [merk54Method_stageForcing_three_eq_two]; exact ⟨h20, h21⟩
  · rintro i (rfl | rfl | rfl)
    · exact ⟨h40, h42, h43⟩
    · simp only [merk54Method_stageForcing_five_eq_four]; exact ⟨h40, h42, h43⟩
    · simp only [merk54Method_stageForcing_six_eq_four]; exact ⟨h40, h42, h43⟩
  · rintro i (rfl | rfl | rfl)
    · exact ⟨h70, h74, h75, h76⟩
    · simp only [merk54Method_stageForcing_eight_eq_seven]; exact ⟨h70, h74, h75, h76⟩
    · simp only [merk54Method_stageForcing_nine_eq_seven]; exact ⟨h70, h74, h75, h76⟩
  · rw [merk54Method_embedForcing_eq_stageForcing_seven]; exact h70
  · rw [merk54Method_embedForcing_eq_stageForcing_seven]; exact h74
  · rw [merk54Method_embedForcing_eq_stageForcing_seven]; exact h75
  · rw [merk54Method_embedForcing_eq_stageForcing_seven]; exact h76
  · simpa [hc0] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 10 0
      (by simpa [hc0] using merk54_gamma10_node_0)
  · simpa [hc7] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 10 7
      (by simpa [hc7] using merk54_gamma10_node_7)
  · simpa [hc8] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 10 8
      (by simpa [hc8] using merk54_gamma10_node_8)
  · simpa [hc9] using merk54Method.stageForcing_at_node_eq fSlow t_n hH Y 10 9
      (by simpa [hc9] using merk54_gamma10_node_9)

private lemma poly_eval_reproduce_of_moments {s K : ℕ} (c : Fin s → ℝ) (w : Fin s → Fin K → ℝ)
    {d : ℕ} (hd : d < K)
    (hmom : ∀ m : ℕ, m ≤ d → ∀ k : Fin K,
      (∑ j : Fin s, w j k * c j ^ m) = if k.1 = m then 1 else 0)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (x : ℝ) :
    (∑ j : Fin s, ∑ k : Fin K, w j k * x ^ k.1 * p.eval (c j)) = p.eval x := by
  have hp_lt : p.natDegree < d + 1 := Nat.lt_succ_of_le hp
  have eval_eq : ∀ z : ℝ, p.eval z = ∑ m ∈ Finset.range (d + 1), p.coeff m * z ^ m :=
    fun z ↦ Polynomial.eval_eq_sum_range' hp_lt z
  calc
    ∑ j : Fin s, ∑ k : Fin K, w j k * x ^ k.1 * p.eval (c j)
        = ∑ j : Fin s, ∑ k : Fin K,
            ∑ m ∈ Finset.range (d + 1), p.coeff m * (w j k * c j ^ m) * x ^ k.1 := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [eval_eq (c j), Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ m ∈ Finset.range (d + 1),
          ∑ k : Fin K, ∑ j : Fin s, p.coeff m * (w j k * c j ^ m) * x ^ k.1 := by
        rw [Finset.sum_comm]
        simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range (d + 1))]
    _ = ∑ m ∈ Finset.range (d + 1), p.coeff m * x ^ m := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        have hmK : m < K := lt_of_le_of_lt hmle hd
        have hsumj : ∀ k : Fin K,
            (∑ j : Fin s, p.coeff m * (w j k * c j ^ m) * x ^ k.1) =
              p.coeff m * (if k.1 = m then x ^ m else 0) := fun k ↦ by
          rw [← Finset.sum_mul, ← Finset.mul_sum, hmom m hmle k]
          split_ifs with hkm
          · rw [hkm, mul_one]
          · simp
        simp_rw [hsumj, ← Finset.mul_sum]
        rw [Finset.sum_eq_single ⟨m, hmK⟩]
        · simp
        · intro k _ hkne
          have hval : k.1 ≠ m := fun h ↦ hkne (Fin.ext h)
          simp [hval]
        · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    _ = p.eval x := (eval_eq x).symm

/-- General polynomial exactness lemma for `stageForcing`: if stage `i` reproduces all monomials
`1, X, ..., X ^ d`, then it reproduces every polynomial `p` with `p.natDegree ≤ d` for all `τ`. -/
theorem ExplicitMRIMethod.stageForcing_poly_exact_of_moments {s K : ℕ}
    (M : ExplicitMRIMethod s K) (i : Fin s) {d : ℕ} (hd : d < K)
    (hmom : ∀ m : ℕ, m ≤ d → ∀ k : Fin K,
      (∑ j : Fin s, M.gamma i j k * M.stageEnd j ^ m) = if k.1 = m then 1 else 0)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin s → ℝ) (τ : ℝ) :
    M.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y i (t_n + τ) =
      p.eval (τ / H) := by
  rw [ExplicitMRIMethod.stageForcing_apply]
  simp only [hH, ↓reduceIte, add_sub_cancel_left, ExplicitMRIMethod.stageThetaEnd_apply,
    mul_div_cancel_right₀ _ hH, smul_eq_mul]
  exact poly_eval_reproduce_of_moments M.stageEnd (M.gamma i) hd hmom p hp (τ / H)

/-- General polynomial exactness lemma for `embedForcing`: if the embedded forcing reproduces all
monomials `1, X, ..., X ^ d`, then it reproduces every polynomial `p` with `p.natDegree ≤ d` for
all `τ`. -/
theorem ExplicitMRIMethod.embedForcing_poly_exact_of_moments {s K : ℕ}
    (M : ExplicitMRIMethod s K) {d : ℕ} (hd : d < K)
    (hmom : ∀ m : ℕ, m ≤ d → ∀ k : Fin K,
      (∑ j : Fin s, M.embedGamma j k * M.stageEnd j ^ m) = if k.1 = m then 1 else 0)
    (p : Polynomial ℝ) (hp : p.natDegree ≤ d) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin s → ℝ) (τ : ℝ) :
    M.embedForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y (t_n + τ) =
      p.eval (τ / H) := by
  rw [ExplicitMRIMethod.embedForcing_apply]
  simp only [hH, ↓reduceIte, add_sub_cancel_left, ExplicitMRIMethod.stageThetaEnd_apply,
    mul_div_cancel_right₀ _ hH, smul_eq_mul]
  exact poly_eval_reproduce_of_moments M.stageEnd M.embedGamma hd hmom p hp (τ / H)

/-- Polynomial exactness for `merk21Method`: `r_n` reproduces degree `≤ 1` and `r̃_n` reproduces
degree `0`. -/
theorem merk21Method_poly_exact (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin 3 → ℝ) (τ : ℝ) :
    (p.natDegree ≤ 1 →
      merk21Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
        p.eval (τ / H)) ∧
      (p.natDegree = 0 →
        merk21Method.embedForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y (t_n + τ) =
          p.eval (τ / H)) := by
  refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
  · refine merk21Method.stageForcing_poly_exact_of_moments 2 (by decide) (fun m hm k ↦ ?_)
      p hp t_n hH Y τ
    interval_cases m <;> fin_cases k <;> simp [merk21Method_gamma_eval, merk21Method_stageEnd_eval,
      Fin.sum_univ_three]
  · refine merk21Method.embedForcing_poly_exact_of_moments (by decide) (fun m hm k ↦ ?_)
      p hp.le t_n hH Y τ
    interval_cases m; fin_cases k <;> simp [merk21Method_embedGamma_eval,
      merk21Method_stageEnd_eval, Fin.sum_univ_three]

/-- Polynomial exactness for `merk32Method`: `r_{n,3}`, `r̃_n`, and `r_n` reproduce degree `≤ 1`.
-/
theorem merk32Method_poly_exact (p : Polynomial ℝ) (hp : p.natDegree ≤ 1) (t_n : ℝ) {H : ℝ}
    (hH : H ≠ 0) (Y : Fin 4 → ℝ) (τ : ℝ) :
    merk32Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
        p.eval (τ / H) ∧
      merk32Method.embedForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y (t_n + τ) =
        p.eval (τ / H) ∧
      merk32Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 3 (t_n + τ) =
        p.eval (τ / H) := by
  have h2 :
      merk32Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
        p.eval (τ / H) := by
    refine merk32Method.stageForcing_poly_exact_of_moments 2 (by decide) (fun m hm k ↦ ?_)
      p hp t_n hH Y τ
    interval_cases m <;> fin_cases k <;> simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval,
      Fin.sum_univ_four]
  refine ⟨h2, ?_, ?_⟩
  · rw [merk32Method_embedForcing_eq_stageForcing_two]; exact h2
  · refine merk32Method.stageForcing_poly_exact_of_moments 3 (by decide) (fun m hm k ↦ ?_)
      p hp t_n hH Y τ
    interval_cases m
    · fin_cases k
      · simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval, Fin.sum_univ_four]
      · simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval, Fin.sum_univ_four]; norm_num
    · fin_cases k <;> simp [merk32Method_gamma_eval, merk32Method_stageEnd_eval, Fin.sum_univ_four]

/-- Polynomial exactness for `merk43Method`: `r_{n,3}, r_{n,4}` reproduce degree `≤ 1`, and
`r_{n,5}, r_{n,6}, r̃_n, r_n` reproduce degree `≤ 2`. -/
theorem merk43Method_poly_exact (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin 7 → ℝ) (τ : ℝ) :
    (p.natDegree ≤ 1 →
      merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
          p.eval (τ / H) ∧
        merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 3 (t_n + τ) =
          p.eval (τ / H)) ∧
      (p.natDegree ≤ 2 →
        merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 4 (t_n + τ) =
            p.eval (τ / H) ∧
          merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 5 (t_n + τ) =
            p.eval (τ / H) ∧
          merk43Method.embedForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y (t_n + τ) =
            p.eval (τ / H) ∧
          merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 6 (t_n + τ) =
            p.eval (τ / H)) := by
  refine ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_⟩
  · have h2 :
        merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
          p.eval (τ / H) := by
      refine merk43Method.stageForcing_poly_exact_of_moments 2 (by decide) (fun m hm k ↦ ?_)
        p hp1 t_n hH Y τ
      interval_cases m <;> fin_cases k <;> simp [merk43Method, Fin.sum_univ_seven]
    exact ⟨h2, by rw [merk43Method_stageForcing_three_eq_two]; exact h2⟩
  · have h4 :
        merk43Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 4 (t_n + τ) =
          p.eval (τ / H) := by
      refine merk43Method.stageForcing_poly_exact_of_moments 4 (by decide) (fun m hm k ↦ ?_)
        p hp2 t_n hH Y τ
      interval_cases m <;> fin_cases k <;> simp [merk43Method, Fin.sum_univ_seven] <;> norm_num
    refine ⟨h4, ?_, ?_, ?_⟩
    · rw [merk43Method_stageForcing_five_eq_four]; exact h4
    · rw [merk43Method_embedForcing_eq_stageForcing_four]; exact h4
    · refine merk43Method.stageForcing_poly_exact_of_moments 6 (by decide) (fun m hm k ↦ ?_)
        p hp2 t_n hH Y τ
      interval_cases m <;> fin_cases k <;> simp [merk43Method, Fin.sum_univ_seven] <;> norm_num

/-- Polynomial exactness for `merk54Method`: `r_{n,3}, r_{n,4}` reproduce degree `≤ 1`;
`r_{n,5}, r_{n,6}, r_{n,7}` reproduce degree `≤ 2`; and `r_{n,8}, r_{n,9}, r_{n,10}, r̃_n, r_n`
reproduce degree `≤ 3`. -/
theorem merk54Method_poly_exact (p : Polynomial ℝ) (t_n : ℝ) {H : ℝ} (hH : H ≠ 0)
    (Y : Fin 11 → ℝ) (τ : ℝ) :
    (p.natDegree ≤ 1 →
      merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
          p.eval (τ / H) ∧
        merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 3 (t_n + τ) =
          p.eval (τ / H)) ∧
      (p.natDegree ≤ 2 →
        merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 4 (t_n + τ) =
            p.eval (τ / H) ∧
          merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 5 (t_n + τ) =
            p.eval (τ / H) ∧
          merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 6 (t_n + τ) =
            p.eval (τ / H)) ∧
      (p.natDegree ≤ 3 →
        merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 7 (t_n + τ) =
            p.eval (τ / H) ∧
          merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 8 (t_n + τ) =
            p.eval (τ / H) ∧
          merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 9 (t_n + τ) =
            p.eval (τ / H) ∧
          merk54Method.embedForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y (t_n + τ) =
            p.eval (τ / H) ∧
          merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 10 (t_n + τ) =
            p.eval (τ / H)) := by
  have hc0 : merk54Method.stageEnd 0 = 0 := rfl
  have hc1 : merk54Method.stageEnd 1 = 1 / 2 := rfl
  have hc2 : merk54Method.stageEnd 2 = 1 / 2 := rfl
  have hc3 : merk54Method.stageEnd 3 = 1 / 3 := rfl
  have hc4 : merk54Method.stageEnd 4 = 1 / 2 := rfl
  have hc5 : merk54Method.stageEnd 5 = 1 / 3 := rfl
  have hc6 : merk54Method.stageEnd 6 = 1 / 4 := rfl
  have hc7 : merk54Method.stageEnd 7 = 7 / 10 := rfl
  have hc8 : merk54Method.stageEnd 8 = 1 / 2 := rfl
  have hc9 : merk54Method.stageEnd 9 = 2 / 3 := rfl
  refine ⟨fun hp1 ↦ ?_, fun hp2 ↦ ?_, fun hp3 ↦ ?_⟩
  · have h2 :
        merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 2 (t_n + τ) =
          p.eval (τ / H) := by
      refine merk54Method.stageForcing_poly_exact_of_moments 2 (by decide) (fun m hm k ↦ ?_)
        p hp1 t_n hH Y τ
      rw [merk54_stage2_sum, hc0, hc1]; interval_cases m <;> fin_cases k <;> norm_num
    exact ⟨h2, by rw [merk54Method_stageForcing_three_eq_two]; exact h2⟩
  · have h4 :
        merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 4 (t_n + τ) =
          p.eval (τ / H) := by
      refine merk54Method.stageForcing_poly_exact_of_moments 4 (by decide) (fun m hm k ↦ ?_)
        p hp2 t_n hH Y τ
      rw [merk54_stage4_sum, hc0, hc2, hc3]; interval_cases m <;> fin_cases k <;> norm_num
    exact ⟨h4, by rw [merk54Method_stageForcing_five_eq_four]; exact h4,
      by rw [merk54Method_stageForcing_six_eq_four]; exact h4⟩
  · have h7 :
        merk54Method.stageForcing (fun θ _ ↦ p.eval ((θ - t_n) / H)) t_n H Y 7 (t_n + τ) =
          p.eval (τ / H) := by
      refine merk54Method.stageForcing_poly_exact_of_moments 7 (by decide) (fun m hm k ↦ ?_)
        p hp3 t_n hH Y τ
      rw [merk54_stage7_sum, hc0, hc4, hc5, hc6]; interval_cases m <;> fin_cases k <;> norm_num
    refine ⟨h7, by rw [merk54Method_stageForcing_eight_eq_seven]; exact h7,
      by rw [merk54Method_stageForcing_nine_eq_seven]; exact h7,
      by rw [merk54Method_embedForcing_eq_stageForcing_seven]; exact h7, ?_⟩
    refine merk54Method.stageForcing_poly_exact_of_moments 10 (by decide) (fun m hm k ↦ ?_)
      p hp3 t_n hH Y τ
    rw [merk54_stage10_sum, hc0, hc7, hc8, hc9]; interval_cases m <;> fin_cases k <;> norm_num

end NodeInterpolationAndPolynomialExactness

section QuadratureHelpers

/-- Combined coefficient matrix weights for `merk43Method` last stage and embedding. -/
theorem merk43Method_quadrature_sums (f : Fin 7 → ℝ) :
    (∑ j : Fin 7, (∑ k : Fin 3, merk43Method.gamma 6 j k / ((k.1 : ℝ) + 1)) * f j) =
        (1 / 10 : ℝ) * f 0 + (2 / 5 : ℝ) * f 4 + (1 / 2 : ℝ) * f 5 ∧
      (∑ j : Fin 7, (∑ k : Fin 3, merk43Method.embedGamma j k / ((k.1 : ℝ) + 1)) * f j) =
        (1 / 2 : ℝ) * f 0 + 2 * f 2 - (3 / 2 : ℝ) * f 3 := by
  constructor <;> (simp [merk43Method, Fin.sum_univ_seven, Fin.sum_univ_three]; ring)

/-- Combined coefficient matrix weights for `merk21Method` last stage and embedding. -/
theorem merk21Method_quadrature_sums (f : Fin 3 → ℝ) :
    (∑ j : Fin 3, (∑ k : Fin 2, merk21Method.gamma 2 j k / ((k.1 : ℝ) + 1)) * f j) = f 1 ∧
      (∑ j : Fin 3, (∑ k : Fin 2, merk21Method.embedGamma j k / ((k.1 : ℝ) + 1)) * f j) =
        f 0 := by
  constructor
  · simp [merk21Method_gamma_eval, Fin.sum_univ_three, Fin.sum_univ_two]; ring
  · simp [merk21Method_embedGamma_eval, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Combined coefficient matrix weights for `merk32Method` last stage and embedding. -/
theorem merk32Method_quadrature_sums (f : Fin 4 → ℝ) :
    (∑ j : Fin 4, (∑ k : Fin 2, merk32Method.gamma 3 j k / ((k.1 : ℝ) + 1)) * f j) =
        (1 / 4 : ℝ) * f 0 + (3 / 4 : ℝ) * f 2 ∧
      (∑ j : Fin 4, (∑ k : Fin 2, merk32Method.embedGamma j k / ((k.1 : ℝ) + 1)) * f j) =
        f 1 := by
  constructor <;> (simp [merk32Method_gamma_eval, merk32Method_embedGamma_eval, Fin.sum_univ_four,
    Fin.sum_univ_two]; ring)

/-- Last-stage coefficient sums for `merk54Method` primary (`10`) and embedded (`7`) forcing. -/
theorem merk54Method_stage_sums (f : Fin 11 → ℝ) (k : Fin 4) :
    (∑ j : Fin 11, merk54Method.gamma 10 j k * f j) =
        (match k.1 with
        | 0 => f 0 | 1 => (-(69 / 14)) * f 0 + (500 / 7) * f 7 + 28 * f 8 - (189 / 2) * f 9
        | 2 => 8 * f 0 - 250 * f 7 - 82 * f 8 + 324 * f 9
        | _ => (-(30 / 7)) * f 0 + (1500 / 7) * f 7 + 60 * f 8 - 270 * f 9) ∧
      (∑ j : Fin 11, merk54Method.gamma 7 j k * f j) =
        (match k.1 with
        | 0 => f 0 | 1 => (-9) * f 0 + 4 * f 4 - 27 * f 5 + 32 * f 6
        | 2 => 26 * f 0 - 28 * f 4 + 162 * f 5 - 160 * f 6
        | _ => (-24) * f 0 + 48 * f 4 - 216 * f 5 + 192 * f 6) :=
  ⟨merk54_stage10_sum f k, merk54_stage7_sum f k⟩

/-- Stage-end abscissa evaluations for `merk21Method`, `merk32Method`, `merk43Method`, and
`merk54Method`. -/
theorem merk_stageEnd_eval :
    (∀ j : Fin 3, merk21Method.stageEnd j = match j.1 with | 0 => 0 | 1 => 1 / 2 | _ => 1) ∧
      (∀ j : Fin 4, merk32Method.stageEnd j =
        match j.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 2 / 3 | _ => 1) ∧
      (∀ j : Fin 7, merk43Method.stageEnd j =
        match j.1 with
        | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | 3 => 1 / 3 | 4 => 5 / 6 | 5 => 1 / 3 | _ => 1) ∧
      (∀ j : Fin 11, merk54Method.stageEnd j = merk54Node j) :=
  ⟨merk21Method_stageEnd_eval, merk32Method_stageEnd_eval, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Last-stage initial-weight evaluations (`δ_{j,0}`) for `merk21Method`, `merk32Method`,
`merk43Method`, and `merk54Method`. -/
theorem merk_last_initWeights_eval :
    (∀ j : Fin 3, merk21Method.initWeights (ExplicitMRIMethod.lastStage 3) j =
        if j.1 = 0 then 1 else 0) ∧
      (∀ j : Fin 4, merk32Method.initWeights (ExplicitMRIMethod.lastStage 4) j =
        if j.1 = 0 then 1 else 0) ∧
      (∀ j : Fin 7, merk43Method.initWeights (ExplicitMRIMethod.lastStage 7) j =
        if j.1 = 0 then 1 else 0) ∧
      (∀ j : Fin 11, merk54Method.initWeights (ExplicitMRIMethod.lastStage 11) j =
        if j.1 = 0 then 1 else 0) ∧
      merk54Method.stageEnd (ExplicitMRIMethod.lastStage 11) = 1 := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, by norm_num [merk54Method]⟩
  · simp [merk21Method_initWeights_eval]
  · simp [merk32Method_initWeights_eval]
  · simp [merk43Method, Matrix.of_apply, show ExplicitMRIMethod.lastStage 7 = 6 from rfl]
  · simp [merk54Method, Matrix.of_apply, show ExplicitMRIMethod.lastStage 11 = 10 from rfl]

end QuadratureHelpers

end Papers.arxiv_2510_14964
