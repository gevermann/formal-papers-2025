module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew M. Lin, Bing-Ze Lu, "Optimizing
   Mixed Quantum Channels via Projected Gradient Dynamics", arXiv:2506.21830,
   https://arxiv.org/abs/2506.21830, DOI: https://doi.org/10.1007/s11128-025-04995-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21830.Defs
public import TauCeti.Analysis.Complex.Wirtinger.Basic

import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Gradient Formulas, Unconstrained Discrepancy, and Tangent-Space Chain Rule

This module establishes the differential calculus of the mixed-unitary channel objective
`channelObj` and its unitary surrogate `unitarySurrogateObj` (`arXiv:2506.21830`), including:

* the exact surrogate identity `channelObj_eq_unitarySurrogateObj` on the unitary group;
* the real Fréchet and Wirtinger (`TauCeti.wirtingerDeriv`, `TauCeti.conjWirtingerDeriv`)
  derivatives of `unitarySurrogateObj` matching `paperGradU`, `paperGradUReal`, and
  `paperGradUImag`, together with the `p_k` derivative `paperGradP`;
* the exact unconstrained Fréchet derivative `trueGradU` of `channelObj`
  (`hasFDerivAt_channelObj_U`) and explicit counterexamples showing that literal
  `\label{thm:gradient}` omits `2 p_k^2 U_k ρ^2` off the unitary manifold and requires
  Hermiticity of `ρ` and `σ`;
* agreement of the Riemannian skew-Hermitian projections `skewPart_trueGradU_eq_paperGradU`,
  characterization of the unitary tangent space `tangentSpaceUnitary`, steepest descent
  `\label{eq:steep}`, and the trajectory chain rule `hasDerivWithinAt_channelObj_along_curve`.

## Main declarations

* `Papers.arxiv_2506_21830.channelObj_eq_unitarySurrogateObj`: unitary surrogate identity.
* `Papers.arxiv_2506_21830.realFrobInnerCLM`: continuous real-linear pairing
  `H ↦ realFrobInner G H`.
* `Papers.arxiv_2506_21830.hasFDerivAt_unitarySurrogateObj`: exact derivative of
  `unitarySurrogateObj` with respect to `U k`.
* `Papers.arxiv_2506_21830.wirtingerDeriv_unitarySurrogateObj_apply`,
  `Papers.arxiv_2506_21830.conjWirtingerDeriv_unitarySurrogateObj_apply`: Wirtinger formulas.
* `Papers.arxiv_2506_21830.hasDerivAt_channelObj_p`: exact `p k` partial derivative `paperGradP`.
* `Papers.arxiv_2506_21830.trueGradU` and `Papers.arxiv_2506_21830.hasFDerivAt_channelObj_U`:
  exact unconstrained derivative with respect to `U k`.
* `Papers.arxiv_2506_21830.exists_counterexample_literal_thm_gradient`,
  `Papers.arxiv_2506_21830.exists_counterexample_nonHermitian_gradU`: literal-statement
  counterexamples.
* `Papers.arxiv_2506_21830.skewPart_trueGradU_eq_paperGradU`: exact Riemannian gradient equality.
* `Papers.arxiv_2506_21830.tangentSpaceUnitary`,
  `Papers.arxiv_2506_21830.mem_tangentSpaceUnitary_iff`,
  `Papers.arxiv_2506_21830.projTangentUnitary`,
  `Papers.arxiv_2506_21830.steepestDescent_unitary`: tangent-space projection and steepest
  descent.
* `Papers.arxiv_2506_21830.hasDerivWithinAt_channelObj_along_curve`: chain rule along tangent
  curves.

## Source correspondence

* `\label{eq:objdec}`, `\label{eq:par2}` (`main0303.tex:124-180`):
  `channelObj_eq_unitarySurrogateObj`, `hasFDerivAt_unitarySurrogateObj`,
  `wirtingerDeriv_unitarySurrogateObj_apply`, `conjWirtingerDeriv_unitarySurrogateObj_apply`,
  `hasDerivAt_channelObj_p`, `hasFDerivAt_channelObj_U`.
* `\label{eq:DFT}`, `\label{eq:sdf}`
  (`main0303.tex:196-250`): `tangentSpaceUnitary`, `mem_tangentSpaceUnitary_iff`,
  `realFrobInner_projTangent_eq`, `steepestDescent_unitary`,
  `hasDerivWithinAt_channelObj_along_curve`.

## Formalization Notes

* `\label{thm:gradient}` (`main0303.tex:124-180`): the proof substitutes the unitary-manifold
  surrogate `\label{eq:objdec}` (which replaces `‖U_k ρ U_k^*‖_F^2` by `‖ρ‖_F^2`) and treats
  `ρ, σ` as Hermitian without stating it. Unconstrained, the true `U_k`-gradient carries the
  extra term `2 p_k^2 U_k ρ^2` (`exists_counterexample_literal_thm_gradient`), and without
  Hermitian `ρ, σ` the surrogate formula fails (`exists_counterexample_nonHermitian_gradU`);
  however, the Riemannian projection `skewPart (U_k^* ·)` agrees identically on the unitary
  manifold (`skewPart_trueGradU_eq_paperGradU`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21830

open Complex Finset Matrix
open scoped Matrix.Norms.Frobenius ComplexConjugate ComplexOrder InnerProductSpace

/-! ### Unitary surrogate identity and real Frobenius pairing CLM -/

section SurrogateAndPairing

/-- Cauchy-Schwarz inequality for `realFrobInner`. -/
theorem realFrobInner_abs_le {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℂ) : |realFrobInner A B| ≤ ‖A‖ * ‖B‖ := by
  rw [realFrobInner_def]
  exact (Complex.abs_re_le_norm ⟪A, B⟫_ℂ).trans (norm_inner_le_norm A B)

/-- The continuous `ℝ`-linear functional `H ↦ realFrobInner G H` on complex matrices. -/
def realFrobInnerCLM {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℂ) : Matrix m n ℂ →L[ℝ] ℝ where
  toFun H := realFrobInner G H
  map_add' H₁ H₂ := realFrobInner_add_right G H₁ H₂
  map_smul' c H := by
    simp only [RingHom.id_apply, smul_eq_mul]
    exact realFrobInner_smul_real_right c G H
  cont := by
    have hfun : (fun H : Matrix m n ℂ ↦ realFrobInner G H) =
        fun H ↦ ∑ i, ∑ j, (G i j * conj (H i j)).re := by
      ext H; exact realFrobInner_eq_sum_re_mul_conj G H
    rw [hfun]
    refine continuous_multiset_sum _ fun i _ ↦ continuous_multiset_sum _ fun j _ ↦ ?_
    exact Complex.continuous_re.comp (continuous_const.mul
      (Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))))

theorem realFrobInnerCLM_def {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℂ) :
    realFrobInnerCLM G =
      { toFun := fun H ↦ realFrobInner G H
        map_add' := fun H₁ H₂ ↦ realFrobInner_add_right G H₁ H₂
        map_smul' := fun c H ↦ by
          simp only [RingHom.id_apply, smul_eq_mul]
          exact realFrobInner_smul_real_right c G H
        cont := by
          have hfun : (fun H : Matrix m n ℂ ↦ realFrobInner G H) =
              fun H ↦ ∑ i, ∑ j, (G i j * conj (H i j)).re := by
            ext H; exact realFrobInner_eq_sum_re_mul_conj G H
          rw [hfun]
          refine continuous_multiset_sum _ fun i _ ↦ continuous_multiset_sum _ fun j _ ↦ ?_
          exact Complex.continuous_re.comp (continuous_const.mul
            (Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i)))) } := by
  rfl

@[simp]
theorem realFrobInnerCLM_apply {m n : Type*} [Fintype m] [Fintype n]
    (G H : Matrix m n ℂ) : realFrobInnerCLM G H = realFrobInner G H := by
  rw [realFrobInnerCLM_def]
  rfl

/-- Updating index `k` in `U` does not alter `channelRemainder ρ p U k`. -/
theorem channelRemainder_update_U_eq {n r : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    channelRemainder ρ p (Function.update U k X) k = channelRemainder ρ p U k := by
  rw [channelRemainder_def, channelRemainder_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj
  simp [Function.update_of_ne hjk]

/-- Updating index `k` in `p` does not alter `channelRemainder ρ p U k`. -/
theorem channelRemainder_update_p_eq {n r : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (t : ℝ) :
    channelRemainder ρ (Function.update p k t) U k = channelRemainder ρ p U k := by
  rw [channelRemainder_def, channelRemainder_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≠ k := Finset.ne_of_mem_erase hj
  simp [Function.update_of_ne hjk]

/-- Unitary-surrogate decomposition when `U k` is unitary. -/
theorem channelObj_eq_unitarySurrogateObj_of_unitary {n r : ℕ}
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    channelObj ρ σ p U = unitarySurrogateObj ρ σ p U k := by
  rw [channelObj_def, unitarySurrogateObj_def, ← channelRemainder_add_term ρ p U k]
  set A : Matrix (Fin n) (Fin n) ℂ := σ - channelRemainder ρ p U k
  set B : Matrix (Fin n) (Fin n) ℂ := (p k : ℂ) • (U k * ρ * (U k)ᴴ)
  have hsub : σ - (channelRemainder ρ p U k + B) = A - B := by dsimp only [A]; abel
  have hBnorm : ‖B‖ ^ 2 = p k ^ 2 * ‖ρ‖ ^ 2 := by
    dsimp only [B]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs,
      frobenius_norm_sq_conj_unitary_left hUk ρ]
  rw [hsub, frobenius_norm_sq_sub, realFrobInner_neg_right, realFrobInner_neg_left,
    realFrobInner_comm B A, hBnorm]
  ring_nf

/-- Unitary-surrogate decomposition when every `U j` is unitary. -/
theorem channelObj_eq_unitarySurrogateObj {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hU : ∀ j, U j ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    channelObj ρ σ p U = unitarySurrogateObj ρ σ p U k :=
  channelObj_eq_unitarySurrogateObj_of_unitary ρ σ p U k (hU k)

/-- Simplified form of `unitarySurrogateObj` isolated at matrix argument `X` in slot `k`. -/
theorem unitarySurrogateObj_update_eq {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (X : Matrix (Fin n) (Fin n) ℂ) :
    unitarySurrogateObj ρ σ p (Function.update U k X) k =
      p k * realFrobInner (channelRemainder ρ p U k - σ) (X * ρ * Xᴴ) +
        (1 / 2 : ℝ) * (‖σ - channelRemainder ρ p U k‖ ^ 2 + p k ^ 2 * ‖ρ‖ ^ 2) := by
  rw [unitarySurrogateObj_def, channelRemainder_update_U_eq, Function.update_self]
  set R : Matrix (Fin n) (Fin n) ℂ := channelRemainder ρ p U k
  set T : Matrix (Fin n) (Fin n) ℂ := X * ρ * Xᴴ
  have h1 : realFrobInner (σ - R) (-((p k : ℂ) • T)) = p k * realFrobInner (R - σ) T := by
    rw [realFrobInner_neg_right, realFrobInner_ofReal_smul_right, ← neg_sub R σ,
      realFrobInner_neg_left]
    ring
  have h2 : realFrobInner (-((p k : ℂ) • T)) (σ - R) = p k * realFrobInner (R - σ) T := by
    rw [realFrobInner_comm, h1]
  rw [h1, h2]
  ring

end SurrogateAndPairing

/-! ### Fréchet calculus helpers for matrix conjugation and Frobenius norm squared -/

section MatrixCalculusHelpers

private lemma hasFDerivAt_of_eq {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] {f : E → F} {f' : E →L[ℝ] F} {x : E}
    (hf : HasFDerivAt f f' x) (g' : E →L[ℝ] F) (h : ∀ v, f' v = g' v) :
    HasFDerivAt f g' x :=
  hf.congr_fderiv (ContinuousLinearMap.ext h)

private lemma isBoundedBilinearMap_matrix_mul {n : ℕ} :
    IsBoundedBilinearMap ℝ
      (fun q : Matrix (Fin n) (Fin n) ℂ × Matrix (Fin n) (Fin n) ℂ ↦ q.1 * q.2) where
  add_left x₁ x₂ y := add_mul x₁ x₂ y
  smul_left c x y := smul_mul_assoc c x y
  add_right x y₁ y₂ := mul_add x y₁ y₂
  smul_right c x y := mul_smul_comm c x y
  bound := ⟨1, zero_lt_one, fun x y ↦ by
    simpa only [one_mul] using Matrix.frobenius_norm_mul x y⟩

private def matrixMulDerivCLM {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ)
    (f' g' : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ) : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun v := a * g' v + f' v * b
  map_add' v₁ v₂ := by simp only [map_add, add_mul, mul_add]; abel
  map_smul' c v := by
    simp only [RingHom.id_apply, map_smul, smul_mul_assoc, mul_smul_comm, smul_add]
  cont := (continuous_const.matrix_mul g'.continuous).add
    (f'.continuous.matrix_mul continuous_const)

@[simp]
private lemma matrixMulDerivCLM_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ)
    (f' g' : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ) (v : E) :
    matrixMulDerivCLM a b f' g' v = a * g' v + f' v * b := rfl

private lemma hasFDerivAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → Matrix (Fin n) (Fin n) ℂ}
    {f' g' : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y) (matrixMulDerivCLM (f x) (g x) f' g') x := by
  have h := (isBoundedBilinearMap_matrix_mul.hasFDerivAt (f x, g x)).comp x (hf.prodMk hg)
  refine hasFDerivAt_of_eq h (matrixMulDerivCLM (f x) (g x) f' g') fun _ ↦ rfl

private lemma hasFDerivWithinAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {f g : E → Matrix (Fin n) (Fin n) ℂ}
    {f' g' : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {S : Set E} {x : E}
    (hf : HasFDerivWithinAt f f' S x) (hg : HasFDerivWithinAt g g' S x) :
    HasFDerivWithinAt (fun y ↦ f y * g y) (matrixMulDerivCLM (f x) (g x) f' g') S x := by
  have h := (isBoundedBilinearMap_matrix_mul.hasFDerivAt (f x, g x)).comp_hasFDerivWithinAt
    x (hf.prodMk hg)
  exact h.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)

private lemma hasFDerivAt_matrix_conjTranspose {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n : ℕ} {f : E → Matrix (Fin n) (Fin n) ℂ}
    {f' : E →L[ℝ] Matrix (Fin n) (Fin n) ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (f y)ᴴ)
      (((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) ∘L f') x :=
  HasFDerivAt.star hf

private def mulRightCLM {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun X := X * ρ
  map_add' _ _ := add_mul _ _ _
  map_smul' c X := by
    simp only [RingHom.id_apply]
    exact smul_mul_assoc c X ρ
  cont := continuous_id.matrix_mul continuous_const

@[simp]
private lemma mulRightCLM_apply {n : ℕ} (ρ X : Matrix (Fin n) (Fin n) ℂ) :
    mulRightCLM ρ X = X * ρ := rfl

private def conjSameDerivCLM {n : ℕ} (ρ X : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun H := H * ρ * Xᴴ + X * ρ * Hᴴ
  map_add' H₁ H₂ := by simp only [add_mul, mul_add, Matrix.conjTranspose_add]; abel
  map_smul' c H := by
    simp only [RingHom.id_apply]
    change (c • H) * ρ * Xᴴ + X * ρ * (c • H)ᴴ = c • (H * ρ * Xᴴ + X * ρ * Hᴴ)
    rw [smul_mul_assoc, smul_mul_assoc, Matrix.conjTranspose_smul, star_trivial,
      mul_smul_comm, smul_add]
  cont :=
    ((continuous_id.matrix_mul continuous_const).matrix_mul continuous_const).add
      (continuous_const.matrix_mul continuous_star)

@[simp]
private lemma conjSameDerivCLM_apply {n : ℕ} (ρ X H : Matrix (Fin n) (Fin n) ℂ) :
    conjSameDerivCLM ρ X H = H * ρ * Xᴴ + X * ρ * Hᴴ := rfl

private lemma hasFDerivAt_conj_same {n : ℕ} (ρ X : Matrix (Fin n) (Fin n) ℂ) :
    HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y * ρ * Yᴴ)
      (conjSameDerivCLM ρ X) X := by
  have hL : HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Y * ρ) (mulRightCLM ρ) X :=
    (mulRightCLM ρ).hasFDerivAt
  have hR : HasFDerivAt (fun Y : Matrix (Fin n) (Fin n) ℂ ↦ Yᴴ)
      (((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ] Matrix (Fin n) (Fin n) ℂ) :
        Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) ∘L
          ContinuousLinearMap.id ℝ (Matrix (Fin n) (Fin n) ℂ)) X :=
    hasFDerivAt_matrix_conjTranspose (hasFDerivAt_id X)
  have hprod := hasFDerivAt_matrix_mul hL hR
  refine hasFDerivAt_of_eq hprod (conjSameDerivCLM ρ X) fun H ↦ ?_
  change (X * ρ) * Hᴴ + (H * ρ) * Xᴴ = H * ρ * Xᴴ + X * ρ * Hᴴ
  rw [add_comm]

private lemma realFrobInner_conj_linear_part {n : ℕ}
    (E ρ X H : Matrix (Fin n) (Fin n) ℂ) :
    realFrobInner E (H * ρ * Xᴴ + X * ρ * Hᴴ) =
      realFrobInner (E * X * ρᴴ + Eᴴ * X * ρ) H := by
  rw [realFrobInner_add_right, realFrobInner_add_left]
  have h1 : realFrobInner E (H * ρ * Xᴴ) = realFrobInner (E * X * ρᴴ) H := by
    rw [realFrobInner_comm, Matrix.mul_assoc H ρ Xᴴ, realFrobInner_mul_right,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      realFrobInner_comm]
  have h2 : realFrobInner E (X * ρ * Hᴴ) = realFrobInner (Eᴴ * X * ρ) H := by
    rw [← realFrobInner_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, realFrobInner_comm, realFrobInner_mul_right,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc Eᴴ X ρ, realFrobInner_comm]
  rw [h1, h2]

private lemma hasFDerivAt_half_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m n : Type*} [Fintype m] [Fintype n] {f : E → Matrix m n ℂ}
    {f' : E →L[ℝ] Matrix m n ℂ} {x : E} (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖f y‖ ^ 2) ((realFrobInnerCLM (f x)).comp f') x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem :
      (fun h : E ↦
        (1 / 2 : ℝ) * ‖f (x + h)‖ ^ 2 - (1 / 2 : ℝ) * ‖f x‖ ^ 2 -
          ((realFrobInnerCLM (f x)).comp f') h) =
      (fun h : E ↦
        realFrobInner (f x) (f (x + h) - f x - f' h) +
          (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2) := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, realFrobInnerCLM_apply]
    have hsq : ‖f (x + h)‖ ^ 2 =
        ‖f x‖ ^ 2 + 2 * realFrobInner (f x) (f (x + h) - f x) + ‖f (x + h) - f x‖ ^ 2 := by
      have heq : f (x + h) = f x + (f (x + h) - f x) := by abel
      nth_rw 1 [heq]
      rw [← realFrobInner_self, realFrobInner_add_left, realFrobInner_add_right,
        realFrobInner_add_right, realFrobInner_self, realFrobInner_self,
        realFrobInner_comm (f (x + h) - f x) (f x)]
      ring
    have hlin : realFrobInner (f x) (f (x + h) - f x - f' h) =
        realFrobInner (f x) (f (x + h) - f x) - realFrobInner (f x) (f' h) :=
      realFrobInner_sub_right _ _ _
    rw [hsq, hlin]
    ring
  rw [hrem]
  have hf_o : (fun h : E ↦ f (x + h) - f x - f' h) =o[nhds (0 : E)] fun h ↦ h :=
    hasFDerivAt_iff_isLittleO_nhds_zero.mp hf
  have h1 : (fun h : E ↦ realFrobInner (f x) (f (x + h) - f x - f' h)) =o[nhds (0 : E)]
      fun h ↦ h := by
    refine Asymptotics.IsLittleO.trans_isBigO ?_ (Asymptotics.isBigO_refl (fun h : E ↦ h) _)
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    by_cases hfx : ‖f x‖ = 0
    · filter_upwards with h
      have h0 : f x = 0 := norm_eq_zero.mp hfx
      simp [h0, mul_nonneg hc.le (norm_nonneg h)]
    · have hpos : 0 < ‖f x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hfx)
      have hbd := Asymptotics.isLittleO_iff.mp hf_o (div_pos hc hpos)
      filter_upwards [hbd] with h hh
      calc ‖realFrobInner (f x) (f (x + h) - f x - f' h)‖
          = |realFrobInner (f x) (f (x + h) - f x - f' h)| := Real.norm_eq_abs _
        _ ≤ ‖f x‖ * ‖f (x + h) - f x - f' h‖ := realFrobInner_abs_le _ _
        _ ≤ ‖f x‖ * ((c / ‖f x‖) * ‖h‖) := mul_le_mul_of_nonneg_left hh (norm_nonneg _)
        _ = c * ‖h‖ := by field_simp [hfx]
  have hdiff_O : (fun h : E ↦ f (x + h) - f x) =O[nhds (0 : E)] fun h ↦ h := by
    have hsub : (fun h : E ↦ f (x + h) - f x) =
        (fun h : E ↦ (f (x + h) - f x - f' h) + f' h) := by
      ext h i j
      simp only [Matrix.sub_apply, Matrix.add_apply]
      ring
    rw [hsub]
    exact (hf_o.isBigO).add (f'.isBigO_comp _ _)
  have hdiff_tendsto :
      Filter.Tendsto (fun h : E ↦ f (x + h) - f x) (nhds (0 : E)) (nhds 0) := by
    have htend : Filter.Tendsto (fun h : E ↦ x + h) (nhds (0 : E)) (nhds x) := by
      simpa only [add_zero] using (continuous_const_add x).tendsto (0 : E)
    simpa only [Function.comp_def, sub_self] using
      (hf.continuousAt.tendsto.comp htend).sub_const (f x)
  have h2 : (fun h : E ↦ (1 / 2 : ℝ) * ‖f (x + h) - f x‖ ^ 2) =o[nhds (0 : E)] fun h ↦ h := by
    have ho1 : (fun h : E ↦ ‖f (x + h) - f x‖) =o[nhds (0 : E)] fun _ : E ↦ (1 : ℝ) :=
      (Asymptotics.isLittleO_one_iff (F := ℝ)).2
        (by simpa only [norm_zero] using hdiff_tendsto.norm)
    have hmul := (hdiff_O.norm_norm).mul_isLittleO ho1
    have hsqn : (fun h : E ↦ ‖f (x + h) - f x‖ ^ 2) =o[nhds (0 : E)] fun h ↦ ‖h‖ := by
      simpa only [sq, mul_one] using hmul
    exact (Asymptotics.isLittleO_norm_right.mp hsqn).const_mul_left (1 / 2 : ℝ)
  exact h1.add h2

end MatrixCalculusHelpers

/-! ### Derivatives of `unitarySurrogateObj` and Wirtinger correspondence -/

section UnitarySurrogateDerivatives

/-- Real Fréchet derivative of `unitarySurrogateObj` with respect to `U k` when `ρ` and `σ` are
Hermitian. -/
theorem hasFDerivAt_unitarySurrogateObj {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    HasFDerivAt (fun X ↦ unitarySurrogateObj ρ σ p (Function.update U k X) k)
      (realFrobInnerCLM (paperGradU ρ σ p U k)) (U k) := by
  have hconj := hasFDerivAt_conj_same ρ (U k)
  set A : Matrix (Fin n) (Fin n) ℂ := channelRemainder ρ p U k - σ
  have hA : A.IsHermitian := (channelRemainder_isHermitian hρ p U k).sub hσ
  have hlin : HasFDerivAt
      (fun X ↦ p k * realFrobInner A (X * ρ * Xᴴ) +
        (1 / 2 : ℝ) * (‖σ - channelRemainder ρ p U k‖ ^ 2 + p k ^ 2 * ‖ρ‖ ^ 2))
      ((p k : ℝ) • ((realFrobInnerCLM A).comp (conjSameDerivCLM ρ (U k)))) (U k) :=
    (((realFrobInnerCLM A).hasFDerivAt.comp (U k) hconj).const_smul (p k)).add_const _
  have hfun : (fun X ↦ unitarySurrogateObj ρ σ p (Function.update U k X) k) =
      (fun X ↦ p k * realFrobInner A (X * ρ * Xᴴ) +
        (1 / 2 : ℝ) * (‖σ - channelRemainder ρ p U k‖ ^ 2 + p k ^ 2 * ‖ρ‖ ^ 2)) := by
    ext X
    exact unitarySurrogateObj_update_eq ρ σ p U k X
  rw [hfun]
  refine hasFDerivAt_of_eq hlin (realFrobInnerCLM (paperGradU ρ σ p U k)) fun H ↦ ?_
  change p k * realFrobInner A (conjSameDerivCLM ρ (U k) H) =
    realFrobInner (paperGradU ρ σ p U k) H
  rw [conjSameDerivCLM_apply, realFrobInner_conj_linear_part, hA.eq, hρ.eq,
    realFrobInner_add_left, paperGradU_def, ← Complex.ofReal_ofNat,
    realFrobInner_ofReal_smul_left, realFrobInner_ofReal_smul_left]
  ring

private lemma realFrobInner_I_smul_right {m n : Type*} [Fintype m] [Fintype n]
    (G H : Matrix m n ℂ) :
    realFrobInner G (Complex.I • H) = ∑ i, ∑ j, (G i j * conj (H i j)).im := by
  rw [realFrobInner_eq_sum_re_mul_conj]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, map_mul, Complex.conj_I]
  have hmul : G i j * (-Complex.I * conj (H i j)) = -(Complex.I * (G i j * conj (H i j))) := by
    ring
  rw [hmul, Complex.neg_re, Complex.I_mul_re, neg_neg]

/-- Holomorphic Wirtinger derivative (`TauCeti.wirtingerDeriv`) of `unitarySurrogateObj` with
respect to `U k` when `ρ` and `σ` are Hermitian. -/
theorem wirtingerDeriv_unitarySurrogateObj_apply {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (ΔU : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.wirtingerDeriv
      (fun X ↦ (unitarySurrogateObj ρ σ p (Function.update U k X) k : ℂ)) (U k) ΔU =
      ⟪(p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ), ΔU⟫_ℂ := by
  have hφ := hasFDerivAt_unitarySurrogateObj hρ hσ p U k
  have hfc := (Complex.ofRealCLM.hasFDerivAt.comp (U k) hφ).fderiv
  rw [Function.comp_def] at hfc
  simp_rw [Complex.ofRealCLM_apply] at hfc
  rw [TauCeti.wirtingerDeriv_apply, hfc]
  change (2 : ℂ)⁻¹ *
      ((realFrobInner (paperGradU ρ σ p U k) ΔU : ℂ) -
        Complex.I * (realFrobInner (paperGradU ρ σ p U k) (Complex.I • ΔU) : ℂ)) =
    ⟪(p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ), ΔU⟫_ℂ
  rw [realFrobInner_eq_sum_re_mul_conj, realFrobInner_I_smul_right, Complex.ofReal_sum,
    Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Matrix.frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set G : Matrix (Fin n) (Fin n) ℂ := paperGradU ρ σ p U k
  set z : ℂ := G i j * conj (ΔU i j)
  have hz : (z.re : ℂ) - Complex.I * (z.im : ℂ) = conj z := by
    apply Complex.ext <;> simp
  rw [hz, map_mul, Complex.conj_conj]
  have hG : (2 : ℂ)⁻¹ * conj (G i j) =
      conj (((p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)) i j) := by
    dsimp only [G]
    rw [paperGradU_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_mul, map_mul,
      Complex.conj_ofReal, map_ofNat]
    ring
  rw [← mul_assoc, hG]

/-- Conjugate Wirtinger derivative (`TauCeti.conjWirtingerDeriv`) of `unitarySurrogateObj` with
respect to `U k` when `ρ` and `σ` are Hermitian. -/
theorem conjWirtingerDeriv_unitarySurrogateObj_apply {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (ΔU : Matrix (Fin n) (Fin n) ℂ) :
    TauCeti.conjWirtingerDeriv
      (fun X ↦ (unitarySurrogateObj ρ σ p (Function.update U k X) k : ℂ)) (U k) ΔU =
      ⟪ΔU, (p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)⟫_ℂ := by
  have hφ := hasFDerivAt_unitarySurrogateObj hρ hσ p U k
  have hfc := (Complex.ofRealCLM.hasFDerivAt.comp (U k) hφ).fderiv
  rw [Function.comp_def] at hfc
  simp_rw [Complex.ofRealCLM_apply] at hfc
  rw [TauCeti.conjWirtingerDeriv_apply, hfc]
  change (2 : ℂ)⁻¹ *
      ((realFrobInner (paperGradU ρ σ p U k) ΔU : ℂ) +
        Complex.I * (realFrobInner (paperGradU ρ σ p U k) (Complex.I • ΔU) : ℂ)) =
    ⟪ΔU, (p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)⟫_ℂ
  rw [realFrobInner_eq_sum_re_mul_conj, realFrobInner_I_smul_right, Complex.ofReal_sum,
    Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Matrix.frobenius_inner_eq_sum_conj_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  set G : Matrix (Fin n) (Fin n) ℂ := paperGradU ρ σ p U k
  set z : ℂ := G i j * conj (ΔU i j)
  have hz : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
    apply Complex.ext <;> simp
  rw [hz]
  have hG : (2 : ℂ)⁻¹ * G i j =
      ((p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)) i j := by
    dsimp only [G]
    rw [paperGradU_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  dsimp only [z]
  rw [← mul_assoc, hG, mul_comm]

private lemma sum_single_conj_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (∑ i', ∑ j', conj (M i' j') * (if i = i' ∧ j = j' then (1 : ℂ) else 0)) = conj (M i j) := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hb; exact absurd (Finset.mem_univ j) hb
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ ↦ by simp [hb.symm]
  · intro hb; exact absurd (Finset.mem_univ i) hb

private lemma sum_conj_single_mul {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    (∑ i', ∑ j', conj (if i = i' ∧ j = j' then (1 : ℂ) else 0) * M i' j') = M i j := by
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hb; exact absurd (Finset.mem_univ j) hb
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ ↦ by simp [hb.symm]
  · intro hb; exact absurd (Finset.mem_univ i) hb

/-- Sum of Wirtinger derivatives on the `(i, j)` basis matrix recovers `paperGradUReal`. -/
theorem wirtinger_add_conjWirtinger_unitarySurrogateObj_single {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    TauCeti.wirtingerDeriv
        (fun X ↦ (unitarySurrogateObj ρ σ p (Function.update U k X) k : ℂ))
        (U k) (Matrix.single i j (1 : ℂ)) +
      TauCeti.conjWirtingerDeriv
        (fun X ↦ (unitarySurrogateObj ρ σ p (Function.update U k X) k : ℂ))
        (U k) (Matrix.single i j (1 : ℂ)) =
      (paperGradUReal ρ σ p U k i j : ℂ) := by
  rw [wirtingerDeriv_unitarySurrogateObj_apply hρ hσ,
    conjWirtingerDeriv_unitarySurrogateObj_apply hρ hσ,
    Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_sum_conj_mul]
  simp only [Matrix.single_apply, paperGradUReal_apply, paperGradU_apply]
  rw [sum_single_conj_mul, sum_conj_single_mul]
  set w : ℂ := ((p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)) i j
  have hw : w = (p k : ℂ) * ((channelRemainder ρ p U k - σ) * U k * ρ) i j := rfl
  rw [hw]
  apply Complex.ext <;> simp; ring

/-- Imaginary Wirtinger combination on the `(i, j)` basis matrix recovers `paperGradUImag`. -/
theorem I_mul_wirtinger_sub_conjWirtinger_unitarySurrogateObj_single {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    Complex.I * (TauCeti.wirtingerDeriv
        (fun X ↦ (unitarySurrogateObj ρ σ p (Function.update U k X) k : ℂ))
        (U k) (Matrix.single i j (1 : ℂ)) -
      TauCeti.conjWirtingerDeriv
        (fun X ↦ (unitarySurrogateObj ρ σ p (Function.update U k X) k : ℂ))
        (U k) (Matrix.single i j (1 : ℂ))) =
      (paperGradUImag ρ σ p U k i j : ℂ) := by
  rw [wirtingerDeriv_unitarySurrogateObj_apply hρ hσ,
    conjWirtingerDeriv_unitarySurrogateObj_apply hρ hσ,
    Matrix.frobenius_inner_eq_sum_conj_mul, Matrix.frobenius_inner_eq_sum_conj_mul]
  simp only [Matrix.single_apply, paperGradUImag_apply, paperGradU_apply]
  rw [sum_single_conj_mul, sum_conj_single_mul]
  set w : ℂ := ((p k : ℂ) • ((channelRemainder ρ p U k - σ) * U k * ρ)) i j
  have hw : w = (p k : ℂ) * ((channelRemainder ρ p U k - σ) * U k * ρ) i j := rfl
  rw [hw]
  apply Complex.ext <;> simp; ring

/-- Real coordinate derivative of `unitarySurrogateObj` equals `paperGradUReal`. -/
theorem fderiv_unitarySurrogateObj_single_eq_paperGradUReal {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    fderiv ℝ (fun X ↦ unitarySurrogateObj ρ σ p (Function.update U k X) k) (U k)
        (Matrix.single i j (1 : ℂ)) =
      paperGradUReal ρ σ p U k i j := by
  have hv := congrArg (fun L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ ↦
    L (Matrix.single i j (1 : ℂ))) (hasFDerivAt_unitarySurrogateObj hρ hσ p U k).fderiv
  rw [hv, realFrobInnerCLM_apply, realFrobInner_eq_sum_re_mul_conj]
  simp only [Matrix.single_apply, paperGradUReal_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hb; exact absurd (Finset.mem_univ j) hb
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ ↦ by simp [hb.symm]
  · intro hb; exact absurd (Finset.mem_univ i) hb

/-- Imaginary coordinate derivative of `unitarySurrogateObj` equals `paperGradUImag`. -/
theorem fderiv_unitarySurrogateObj_I_smul_single_eq_paperGradUImag {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) (i j : Fin n) :
    fderiv ℝ (fun X ↦ unitarySurrogateObj ρ σ p (Function.update U k X) k) (U k)
        (Complex.I • Matrix.single i j (1 : ℂ)) =
      paperGradUImag ρ σ p U k i j := by
  have hv := congrArg (fun L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℝ ↦
    L (Complex.I • Matrix.single i j (1 : ℂ))) (hasFDerivAt_unitarySurrogateObj hρ hσ p U k).fderiv
  rw [hv, realFrobInnerCLM_apply, realFrobInner_I_smul_right]
  simp only [Matrix.single_apply, paperGradUImag_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb.symm]
    · intro hb; exact absurd (Finset.mem_univ j) hb
  · intro b _ hb
    exact Finset.sum_eq_zero fun c _ ↦ by simp [hb.symm]
  · intro hb; exact absurd (Finset.mem_univ i) hb

end UnitarySurrogateDerivatives

/-! ### Exact joint & unconstrained derivatives of `channelObj` and literal-statement
counterexamples -/

section UnconstrainedDerivatives

/-- Exact unconstrained `p k`-partial derivative of `channelObj ρ σ p U` before enforcing
`U k ∈ Matrix.unitaryGroup (Fin n) ℂ`. -/
def trueGradP {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : ℝ :=
  realFrobInner (channelRemainder ρ p U k - σ) (U k * ρ * (U k)ᴴ) +
    p k * ‖U k * ρ * (U k)ᴴ‖ ^ 2

theorem trueGradP_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    trueGradP ρ σ p U k =
      realFrobInner (channelRemainder ρ p U k - σ) (U k * ρ * (U k)ᴴ) +
        p k * ‖U k * ρ * (U k)ᴴ‖ ^ 2 := by rfl

/-- When `U k` is unitary, `trueGradP` coincides with `paperGradP`. -/
theorem trueGradP_eq_paperGradP_of_unitary {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    trueGradP ρ σ p U k = paperGradP ρ σ p U k := by
  rw [trueGradP_def, paperGradP_def, frobenius_norm_sq_conj_unitary_left hUk ρ]

/-- Exact unconstrained `U k`-gradient of `channelObj ρ σ p U` for arbitrary matrices `ρ, σ, U`. -/
def trueGradU {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) : Matrix (Fin n) (Fin n) ℂ :=
  let E := mixedUnitaryChannel p U ρ - σ
  (p k : ℂ) • (E * U k * ρᴴ + Eᴴ * U k * ρ)

theorem trueGradU_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    trueGradU ρ σ p U k =
      (p k : ℂ) • ((mixedUnitaryChannel p U ρ - σ) * U k * ρᴴ +
        (mixedUnitaryChannel p U ρ - σ)ᴴ * U k * ρ) := by rfl

/-- For Hermitian `ρ` and `σ`, `trueGradU` decomposes into `paperGradU` plus the extra cubic
term `2 p_k^2 U_k ρ (U_k)^* U_k ρ`. -/
theorem trueGradU_eq_of_isHermitian {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    trueGradU ρ σ p U k =
      paperGradU ρ σ p U k +
        (2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * (U k)ᴴ * U k * ρ) := by
  have hE : (mixedUnitaryChannel p U ρ - σ).IsHermitian :=
    (mixedUnitaryChannel_isHermitian hρ p U).sub hσ
  rw [trueGradU_def, paperGradU_def, hE.eq, hρ.eq, ← two_smul ℂ,
    ← channelRemainder_add_term ρ p U k]
  set R : Matrix (Fin n) (Fin n) ℂ := channelRemainder ρ p U k
  set T : Matrix (Fin n) (Fin n) ℂ := U k * ρ * (U k)ᴴ
  have hsplit : (R + (p k : ℂ) • T - σ) * U k * ρ =
      (R - σ) * U k * ρ + (p k : ℂ) • (T * U k * ρ) := by
    rw [add_sub_right_comm, add_mul, add_mul, smul_mul_assoc, smul_mul_assoc]
  rw [hsplit, smul_add, smul_add]
  congr 1
  · ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    ring
  · ext i j
    simp only [T, Matrix.mul_assoc, Complex.ofReal_pow, Matrix.smul_apply, smul_eq_mul]
    ring

/-- At unitary `U k` with Hermitian `ρ` and `σ`, `trueGradU` equals
`paperGradU ρ σ p U k + (2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * ρ)`. -/
theorem trueGradU_eq_of_isHermitian_unitary {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    trueGradU ρ σ p U k =
      paperGradU ρ σ p U k + (2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * ρ) := by
  rw [trueGradU_eq_of_isHermitian hρ hσ p U k]
  have hUU : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUk)
  have hterm : U k * ρ * (U k)ᴴ * U k * ρ = U k * ρ * ρ := by
    calc U k * ρ * (U k)ᴴ * U k * ρ
        = U k * ρ * ((U k)ᴴ * U k) * ρ := by simp only [Matrix.mul_assoc]
      _ = U k * ρ * ρ := by rw [hUU, Matrix.mul_one]
  rw [hterm]

private lemma realFrobInner_sum_right {m n ι : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℂ) (s : Finset ι) (B : ι → Matrix m n ℂ) :
    realFrobInner A (∑ i ∈ s, B i) = ∑ i ∈ s, realFrobInner A (B i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, realFrobInner_add_right, ih]

/-- Continuous `ℝ`-linear map representing the exact joint gradient of `channelObj` at `(p, U)`. -/
def channelObjGradCLM {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℝ where
  toFun v :=
    ∑ k : Fin r, trueGradP ρ σ p U k * v.1 k +
      ∑ k : Fin r, realFrobInner (trueGradU ρ σ p U k) (v.2 k)
  map_add' v₁ v₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, realFrobInner_add_right,
      Finset.sum_add_distrib]
    ring
  map_smul' c v := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      realFrobInner_smul_real_right, mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  cont := by
    refine (continuous_multiset_sum _ fun k _ ↦ continuous_const.mul
      ((continuous_apply k).comp continuous_fst)).add
      (continuous_multiset_sum _ fun k _ ↦ ?_)
    exact (realFrobInnerCLM (trueGradU ρ σ p U k)).continuous.comp
      ((continuous_apply k).comp continuous_snd)

theorem channelObjGradCLM_def {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    channelObjGradCLM ρ σ p U =
      { toFun := fun v ↦
          ∑ k : Fin r, trueGradP ρ σ p U k * v.1 k +
            ∑ k : Fin r, realFrobInner (trueGradU ρ σ p U k) (v.2 k)
        map_add' := fun v₁ v₂ ↦ by
          simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, realFrobInner_add_right,
            Finset.sum_add_distrib]
          ring
        map_smul' := fun c v ↦ by
          simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
            realFrobInner_smul_real_right, mul_add, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        cont := by
          refine (continuous_multiset_sum _ fun k _ ↦ continuous_const.mul
            ((continuous_apply k).comp continuous_fst)).add
            (continuous_multiset_sum _ fun k _ ↦ ?_)
          have hfun : (fun v : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
              realFrobInner (trueGradU ρ σ p U k) (v.2 k)) =
              fun v ↦ ∑ i, ∑ j, (trueGradU ρ σ p U k i j * conj (v.2 k i j)).re := by
            ext v; exact realFrobInner_eq_sum_re_mul_conj _ _
          rw [hfun]
          refine continuous_multiset_sum _ fun i _ ↦ continuous_multiset_sum _ fun j _ ↦ ?_
          exact Complex.continuous_re.comp (continuous_const.mul (Complex.continuous_conj.comp
            ((continuous_apply j).comp ((continuous_apply i).comp
              ((continuous_apply k).comp continuous_snd))))) } := by rfl

@[simp]
theorem channelObjGradCLM_apply {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ)
    (v : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ)) :
    channelObjGradCLM ρ σ p U v =
      ∑ k : Fin r, trueGradP ρ σ p U k * v.1 k +
        ∑ k : Fin r, realFrobInner (trueGradU ρ σ p U k) (v.2 k) := by
  rw [channelObjGradCLM_def]
  rfl

private def mixedUnitaryChannelDerivCLM {n r : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) →L[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun v :=
    ∑ k : Fin r, v.1 k • (U k * ρ * (U k)ᴴ) + ∑ k : Fin r, p k • conjSameDerivCLM ρ (U k) (v.2 k)
  map_add' v₁ v₂ := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_smul, map_add, smul_add,
      Finset.sum_add_distrib]
    abel
  map_smul' c v := by
    simp only [RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
      map_smul, smul_add, Finset.smul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [mul_smul]
    · refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]
  cont := by
    refine (continuous_multiset_sum _ fun k _ ↦
      ((continuous_apply k).comp continuous_fst).smul continuous_const).add
      (continuous_multiset_sum _ fun k _ ↦ ?_)
    exact ((conjSameDerivCLM ρ (U k)).continuous.comp
      ((continuous_apply k).comp continuous_snd)).const_smul (p k)

private lemma hasFDerivAt_mixedUnitaryChannel {n r : ℕ}
    (ρ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    HasFDerivAt
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        mixedUnitaryChannel x.1 x.2 ρ)
      (mixedUnitaryChannelDerivCLM ρ p U) (p, U) := by
  have hterm (k : Fin r) :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ ℝ) k).hasFDerivAt.comp
        (p, U) hasFDerivAt_fst).smul
      ((hasFDerivAt_conj_same ρ (U k)).comp (p, U)
        ((ContinuousLinearMap.proj (R := ℝ)
            (φ := fun _ : Fin r ↦ Matrix (Fin n) (Fin n) ℂ) k).hasFDerivAt.comp
          (p, U) hasFDerivAt_snd)))
  have hsum := HasFDerivAt.fun_sum fun k (_ : k ∈ (Finset.univ : Finset (Fin r))) ↦ hterm k
  have hfun :
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        mixedUnitaryChannel x.1 x.2 ρ) =
      (fun x ↦ ∑ k : Fin r, x.1 k • (x.2 k * ρ * (x.2 k)ᴴ)) := by
    ext x i j
    rw [mixedUnitaryChannel_def, Matrix.sum_apply, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.coe_smul]
  rw [hfun]
  refine hasFDerivAt_of_eq hsum (mixedUnitaryChannelDerivCLM ρ p U) fun ⟨dp, dU⟩ ↦ ?_
  simp only [sum_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.coe_fst']
  rw [Finset.sum_add_distrib, add_comm]
  rfl

/-- Exact joint `ℝ`-Fréchet derivative of `(p, U) ↦ channelObj ρ σ p U`. -/
theorem hasFDerivAt_channelObj {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) :
    HasFDerivAt
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        channelObj ρ σ x.1 x.2)
      (channelObjGradCLM ρ σ p U) (p, U) := by
  have hfun :
      (fun x : (Fin r → ℝ) × (Fin r → Matrix (Fin n) (Fin n) ℂ) ↦
        channelObj ρ σ x.1 x.2) =
      (fun x ↦ (1 / 2 : ℝ) * ‖mixedUnitaryChannel x.1 x.2 ρ - σ‖ ^ 2) := by
    ext x
    rw [channelObj_def, norm_sub_rev]
  rw [hfun]
  have hE := (hasFDerivAt_mixedUnitaryChannel ρ p U).sub_const σ
  have hnorm := hasFDerivAt_half_norm_sq hE
  refine hasFDerivAt_of_eq hnorm (channelObjGradCLM ρ σ p U) fun ⟨dp, dU⟩ ↦ ?_
  change realFrobInner (mixedUnitaryChannel p U ρ - σ)
      (∑ k : Fin r, dp k • (U k * ρ * (U k)ᴴ) +
        ∑ k : Fin r, p k • conjSameDerivCLM ρ (U k) (dU k)) =
    ∑ k : Fin r, trueGradP ρ σ p U k * dp k +
      ∑ k : Fin r, realFrobInner (trueGradU ρ σ p U k) (dU k)
  rw [realFrobInner_add_right, realFrobInner_sum_right, realFrobInner_sum_right]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realFrobInner_smul_real_right, ← channelRemainder_add_term ρ p U k, trueGradP_def]
    set R : Matrix (Fin n) (Fin n) ℂ := channelRemainder ρ p U k
    set T : Matrix (Fin n) (Fin n) ℂ := U k * ρ * (U k)ᴴ
    have hsplit : R + (p k : ℂ) • T - σ = (R - σ) + (p k : ℂ) • T := by abel
    rw [hsplit, realFrobInner_add_left, realFrobInner_ofReal_smul_left, realFrobInner_self]
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [realFrobInner_smul_real_right, conjSameDerivCLM_apply,
      realFrobInner_conj_linear_part, trueGradU_def, realFrobInner_ofReal_smul_left]

private def singleMatrixCLM {n r : ℕ} (k : Fin r) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin r → Matrix (Fin n) (Fin n) ℂ) where
  toFun H j := if j = k then H else 0
  map_add' H₁ H₂ := by ext j i₁ i₂; dsimp; split_ifs <;> simp
  map_smul' c H := by
    ext j i₁ i₂
    simp only [RingHom.id_apply, Pi.smul_apply, Matrix.smul_apply]
    split_ifs <;> simp
  cont := by
    refine continuous_pi fun j ↦ ?_
    split_ifs
    · exact continuous_id
    · exact continuous_const

@[simp]
private lemma singleMatrixCLM_apply {n r : ℕ} (k : Fin r)
    (H : Matrix (Fin n) (Fin n) ℂ) (j : Fin r) :
    singleMatrixCLM k H j = if j = k then H else 0 := rfl

private lemma hasFDerivAt_update_matrix {n r : ℕ}
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ Function.update U k X)
      (singleMatrixCLM k) (U k) := by
  classical
  refine hasFDerivAt_of_eq (hasFDerivAt_update U (U k)) (singleMatrixCLM k) fun H ↦ ?_
  ext j i₁ i₂
  rw [ContinuousLinearMap.pi_apply]
  by_cases hj : j = k
  · subst hj
    rw [Pi.single_eq_same, ContinuousLinearMap.id_apply]
    change H i₁ i₂ = (singleMatrixCLM j H j) i₁ i₂
    rw [singleMatrixCLM_apply]
    simp
  · rw [Pi.single_eq_of_ne hj]
    change (0 : Matrix (Fin n) (Fin n) ℂ) i₁ i₂ = (singleMatrixCLM k H j) i₁ i₂
    rw [singleMatrixCLM_apply]
    simp [hj]

/-- Exact `p k`-derivative of `channelObj` without assuming `U k` unitary. -/
theorem hasDerivAt_channelObj_p_general {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    HasDerivAt (fun t ↦ channelObj ρ σ (Function.update p k t) U)
      (trueGradP ρ σ p U k) (p k) := by
  classical
  have hpair : HasDerivAt (fun t : ℝ ↦ (Function.update p k t, U))
      ((Pi.single k (1 : ℝ) : Fin r → ℝ), (0 : Fin r → Matrix (Fin n) (Fin n) ℂ)) (p k) :=
    (hasDerivAt_update p k (p k)).prodMk (hasDerivAt_const (p k) U)
  have hf := hasFDerivAt_channelObj ρ σ p U
  rw [← Function.update_eq_self k p] at hf
  have hcomp := hf.comp_hasDerivAt (p k) hpair
  change HasDerivAt (fun t ↦ channelObj ρ σ (Function.update p k t) U) _ (p k) at hcomp
  refine hcomp.congr_deriv ?_
  change ∑ j : Fin r,
        trueGradP ρ σ (Function.update p k (p k)) U j * (Pi.single k (1 : ℝ) : Fin r → ℝ) j +
      ∑ j : Fin r, realFrobInner (trueGradU ρ σ (Function.update p k (p k)) U j) 0 =
    trueGradP ρ σ p U k
  rw [Function.update_eq_self]
  simp only [realFrobInner_zero_right, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- Exact `p k`-derivative of `channelObj` when `U k` is unitary. -/
theorem hasDerivAt_channelObj_p {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    HasDerivAt (fun t ↦ channelObj ρ σ (Function.update p k t) U)
      (paperGradP ρ σ p U k) (p k) := by
  rw [← trueGradP_eq_paperGradP_of_unitary ρ σ p U k hUk]
  exact hasDerivAt_channelObj_p_general ρ σ p U k

/-- Exact unconstrained Fréchet derivative of `channelObj` with respect to `U k` for general `U`. -/
theorem hasFDerivAt_channelObj_U {n r : ℕ} (ρ σ : Matrix (Fin n) (Fin n) ℂ)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    HasFDerivAt (fun X ↦ channelObj ρ σ p (Function.update U k X))
      (realFrobInnerCLM (trueGradU ρ σ p U k)) (U k) := by
  have hpair : HasFDerivAt (fun X : Matrix (Fin n) (Fin n) ℂ ↦ (p, Function.update U k X))
      ((0 : Matrix (Fin n) (Fin n) ℂ →L[ℝ] (Fin r → ℝ)).prod (singleMatrixCLM k)) (U k) :=
    (hasFDerivAt_const p (U k)).prodMk (hasFDerivAt_update_matrix U k)
  have hf := hasFDerivAt_channelObj ρ σ p U
  rw [← Function.update_eq_self k U] at hf
  have hcomp := hf.comp (U k) hpair
  change HasFDerivAt (fun X ↦ channelObj ρ σ p (Function.update U k X)) _ (U k) at hcomp
  refine hasFDerivAt_of_eq hcomp (realFrobInnerCLM (trueGradU ρ σ p U k)) fun H ↦ ?_
  change ∑ j : Fin r, trueGradP ρ σ p (Function.update U k (U k)) j * 0 +
      ∑ j : Fin r, realFrobInner (trueGradU ρ σ p (Function.update U k (U k)) j)
        (singleMatrixCLM k H j) =
    realFrobInner (trueGradU ρ σ p U k) H
  rw [Function.update_eq_self]
  simp only [mul_zero, Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- At unitary `U k` with Hermitian `ρ` and `σ`, the unconstrained `U k`-gradient of `channelObj`
is `paperGradU ρ σ p U k + (2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * ρ)`. -/
theorem hasFDerivAt_channelObj_U_of_isHermitian_unitary {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    HasFDerivAt (fun X ↦ channelObj ρ σ p (Function.update U k X))
      (realFrobInnerCLM
        (paperGradU ρ σ p U k + (2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * ρ)))
      (U k) := by
  rw [← trueGradU_eq_of_isHermitian_unitary hρ hσ p U k hUk]
  exact hasFDerivAt_channelObj_U ρ σ p U k

end UnconstrainedDerivatives

/-! ### Counterexamples to literal `\label{thm:gradient}` and Riemannian agreement -/

section CounterexamplesAndAgreement

private lemma channelObj_fin1_one_line_val (t : ℝ) :
    channelObj (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ![1]
      (Function.update ![1] 0 ((1 + t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))) =
      (1 / 2 : ℝ) * (1 - (1 + t) ^ 2) ^ 2 := by
  rw [channelObj_def, mixedUnitaryChannel_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
    Function.update_self, Matrix.mul_one, Matrix.cons_val_zero, Complex.ofReal_one, one_smul]
  have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ = 1 := by
    have hsq : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2 = 1 := by
      rw [← realFrobInner_self, realFrobInner_eq_sum_re_mul_conj]
      simp
    nlinarith [norm_nonneg (1 : Matrix (Fin 1) (Fin 1) ℂ)]
  have hmat :
      ((1 + t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) *
        ((1 + t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ))ᴴ =
        ((1 + t) ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    ext i j; fin_cases i; fin_cases j
    simp [Matrix.conjTranspose_smul]
    ring
  have hsub : (1 : Matrix (Fin 1) (Fin 1) ℂ) -
      ((1 + t) ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
      (1 - (1 + t) ^ 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
    rw [sub_smul, one_smul]
  rw [hmat, hsub, norm_smul, Real.norm_eq_abs, hnorm1, mul_one, sq_abs]

/-- Counterexample (`n = 1, r = 1, ρ = 1, σ = 1, p = ![1], U = ![1]`) showing that the literal
unconstrained `U_k`-derivative in `\label{thm:gradient}` omits `2 p_k^2 U_k ρ^2`: all standing
hypotheses (`ρ.IsDensityMatrix`, `σ.IsDensityMatrix`, `p` in the simplex, `U 0` unitary) hold,
yet the unconstrained directional derivative along `1` is
`0 ≠ -2 = realFrobInner (paperGradU ...) 1`. -/
theorem exists_counterexample_literal_thm_gradient :
    ∃ (ρ σ : Matrix (Fin 1) (Fin 1) ℂ) (p : Fin 1 → ℝ)
      (U : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      ρ.IsDensityMatrix ∧ σ.IsDensityMatrix ∧
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
        (∀ j, U j ∈ Matrix.unitaryGroup (Fin 1) ℂ) ∧
        HasDerivAt (fun t : ℝ ↦ channelObj ρ σ p (Function.update U 0 ((1 + t : ℝ) • 1)))
          (0 : ℝ) 0 ∧
        realFrobInner (paperGradU ρ σ p U 0) 1 = -2 ∧
        ¬ HasFDerivAt (fun X ↦ channelObj ρ σ p (Function.update U 0 X))
            (realFrobInnerCLM (paperGradU ρ σ p U 0)) (U 0) := by
  have hd1 : (1 : Matrix (Fin 1) (Fin 1) ℂ).IsDensityMatrix := by
    rw [isDensityMatrix_iff]
    exact ⟨Matrix.PosSemidef.one, by simp [Matrix.trace_one]⟩
  have hderiv0 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - (1 + t) ^ 2) ^ 2) 0 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 0 := (hasDerivAt_id 0).const_add 1
    have h2 : HasDerivAt (fun t : ℝ ↦ 1 - (1 + t) ^ 2) (-2) 0 := by
      convert (h1.pow 2).const_sub 1 using 1
      norm_num
    convert (h2.pow 2).const_mul (1 / 2 : ℝ) using 1
    norm_num
  refine ⟨1, 1, ![1], ![1], hd1, hd1,
    fun j ↦ by fin_cases j; norm_num, by simp,
    fun j ↦ by fin_cases j; exact Submonoid.one_mem _, ?_, ?_, ?_⟩
  · simp_rw [channelObj_fin1_one_line_val]
    exact hderiv0
  · rw [paperGradU_def, channelRemainder_def, realFrobInner_eq_sum_re_mul_conj]
    simp
  · intro hf
    have hline : HasDerivAt
        (fun t : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℂ) + t • (1 : Matrix (Fin 1) (Fin 1) ℂ))
        (1 : Matrix (Fin 1) (Fin 1) ℂ) 0 := by
      have hsm := (hasDerivAt_id (0 : ℝ)).smul_const (1 : Matrix (Fin 1) (Fin 1) ℂ)
      exact (hsm.const_add (1 : Matrix (Fin 1) (Fin 1) ℂ)).congr_deriv (one_smul _ _)
    have hf0 : HasFDerivAt
        (fun X ↦ channelObj (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ![1] (Function.update ![1] 0 X))
        (realFrobInnerCLM (paperGradU 1 1 ![1] ![1] 0))
        ((1 : Matrix (Fin 1) (Fin 1) ℂ) + (0 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
      simpa only [zero_smul, add_zero, Matrix.cons_val_zero] using hf
    have hcomp := hf0.comp_hasDerivAt (0 : ℝ) hline
    have hfun :
        (fun t : ℝ ↦
          channelObj (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ![1]
            (Function.update ![1] 0
              ((1 : Matrix (Fin 1) (Fin 1) ℂ) + t • (1 : Matrix (Fin 1) (Fin 1) ℂ)))) =
        (fun t : ℝ ↦ (1 / 2 : ℝ) * (1 - (1 + t) ^ 2) ^ 2) := by
      ext t
      have heq : (1 : Matrix (Fin 1) (Fin 1) ℂ) + t • (1 : Matrix (Fin 1) (Fin 1) ℂ) =
          (1 + t : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) := by rw [add_smul, one_smul]
      rw [heq, channelObj_fin1_one_line_val]
    have hderiv_line :
        HasDerivAt
          (fun t : ℝ ↦
            channelObj (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ![1]
              (Function.update ![1] 0
                ((1 : Matrix (Fin 1) (Fin 1) ℂ) + t • (1 : Matrix (Fin 1) (Fin 1) ℂ))))
          (0 : ℝ) 0 := by
      rw [hfun]
      exact hderiv0
    have heq := hcomp.unique hderiv_line
    change realFrobInner (paperGradU (1 : Matrix (Fin 1) (Fin 1) ℂ) 1 ![1] ![1] 0) 1 = 0 at heq
    rw [paperGradU_def, channelRemainder_def, realFrobInner_eq_sum_re_mul_conj] at heq
    simp at heq

/-- Counterexample (`n = 1, r = 1, ρ = Complex.I • 1, σ = 1, p = ![1], U = ![1]`) showing that
without Hermiticity of `ρ`, `paperGradU` fails even as the gradient of `unitarySurrogateObj`. -/
theorem exists_counterexample_nonHermitian_gradU :
    ∃ (ρ σ : Matrix (Fin 1) (Fin 1) ℂ) (p : Fin 1 → ℝ)
      (U : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ),
      ρ = Complex.I • 1 ∧ σ.IsHermitian ∧
        (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧
        (∀ j, U j ∈ Matrix.unitaryGroup (Fin 1) ℂ) ∧
        HasFDerivAt (fun X ↦ unitarySurrogateObj ρ σ p (Function.update U 0 X) 0)
          (0 : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ) (U 0) ∧
        realFrobInner (paperGradU ρ σ p U 0) (Complex.I • 1) = -2 ∧
        ¬ HasFDerivAt (fun X ↦ unitarySurrogateObj ρ σ p (Function.update U 0 X) 0)
            (realFrobInnerCLM (paperGradU ρ σ p U 0)) (U 0) := by
  have hconst :
      (fun X : Matrix (Fin 1) (Fin 1) ℂ ↦
        unitarySurrogateObj (Complex.I • 1) 1 ![1] (Function.update ![1] 0 X) 0) =
      fun _ ↦ (1 : ℝ) := by
    ext X
    rw [unitarySurrogateObj_update_eq, channelRemainder_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, zero_sub, sub_zero, Matrix.cons_val_zero, one_mul, one_pow]
    have hre : realFrobInner (-1 : Matrix (Fin 1) (Fin 1) ℂ) (X * (Complex.I • 1) * Xᴴ) = 0 := by
      rw [realFrobInner_eq_sum_re_mul_conj]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.neg_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.smul_apply,
        smul_eq_mul, Matrix.conjTranspose_apply, Complex.star_def]
      have hmul : X 0 0 * (Complex.I * 1) * conj (X 0 0) =
          Complex.I * (X 0 0 * conj (X 0 0)) := by ring
      rw [hmul, Complex.mul_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
      simp
    have hnorm1 : ‖(1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2 = 1 := by
      rw [← realFrobInner_self, realFrobInner_eq_sum_re_mul_conj]
      simp
    have hnormI : ‖Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)‖ ^ 2 = 1 := by
      rw [norm_smul, Complex.norm_I, one_mul, hnorm1]
    rw [hre, hnorm1, hnormI]
    norm_num
  refine ⟨Complex.I • 1, 1, ![1], ![1], rfl, isHermitian_one,
    fun j ↦ by fin_cases j; norm_num, by simp,
    fun j ↦ by fin_cases j; exact Submonoid.one_mem _, ?_, ?_, ?_⟩
  · rw [hconst]
    exact hasFDerivAt_const 1 _
  · rw [paperGradU_def, channelRemainder_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, zero_sub, Matrix.cons_val_zero, Complex.ofReal_one, one_smul,
      Matrix.mul_one]
    rw [realFrobInner_eq_sum_re_mul_conj]
    simp
  · intro hf
    rw [hconst] at hf
    have h0 := hf.unique (hasFDerivAt_const (1 : ℝ) ((![1] : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ) 0))
    have hval := congrArg (fun L : Matrix (Fin 1) (Fin 1) ℂ →L[ℝ] ℝ ↦ L (Complex.I • 1)) h0
    change realFrobInner (paperGradU (Complex.I • 1) 1 ![1] ![1] 0) (Complex.I • 1) = 0 at hval
    rw [paperGradU_def, channelRemainder_def] at hval
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.erase_singleton,
      Finset.sum_empty, zero_sub, Matrix.cons_val_zero, Complex.ofReal_one, one_smul,
      Matrix.mul_one, realFrobInner_eq_sum_re_mul_conj, Finset.sum_singleton,
      Matrix.smul_apply, Matrix.one_apply_eq] at hval
    norm_num at hval

/-- On the unitary group with Hermitian `ρ` and `σ`, the skew-Hermitian Riemannian part
`skewPart ((U k)ᴴ * ·)` of the true unconstrained gradient equals that of `paperGradU`. -/
theorem skewPart_trueGradU_eq_paperGradU {n r : ℕ} {ρ σ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    skewPart ((U k)ᴴ * trueGradU ρ σ p U k) =
      skewPart ((U k)ᴴ * paperGradU ρ σ p U k) := by
  rw [trueGradU_eq_of_isHermitian_unitary hρ hσ p U k hUk, Matrix.mul_add, skewPart_add]
  have hUU : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUk)
  have hterm : (U k)ᴴ * ((2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * ρ)) =
      ((2 * p k ^ 2 : ℝ) : ℂ) • (ρ * ρ) := by
    rw [Matrix.mul_smul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    congr 1
    calc (U k)ᴴ * (U k * ρ * ρ) = ((U k)ᴴ * U k) * ρ * ρ := by simp only [Matrix.mul_assoc]
      _ = ρ * ρ := by rw [hUU, Matrix.one_mul]
  have hherm : (((2 * p k ^ 2 : ℝ) : ℂ) • (ρ * ρ)).IsHermitian := by
    change (((2 * p k ^ 2 : ℝ) : ℂ) • (ρ * ρ))ᴴ = _
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.conjTranspose_mul, hρ.eq]
  rw [hterm, skewPart_eq_zero_of_isHermitian hherm, add_zero]

end CounterexamplesAndAgreement

/-! ### Unitary tangent space, steepest descent, and chain rule along curves -/

section TangentAndChainRule

/-- Tangent space `T_U S_n = {Z | U^* Z + Z^* U = 0}` to the unitary group at `U`. -/
def tangentSpaceUnitary {n : Type*} [Fintype n] (U : Matrix n n ℂ) : Set (Matrix n n ℂ) :=
  {Z : Matrix n n ℂ | Uᴴ * Z + Zᴴ * U = 0}

theorem tangentSpaceUnitary_def {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    tangentSpaceUnitary U = {Z : Matrix n n ℂ | Uᴴ * Z + Zᴴ * U = 0} := by rfl

@[simp]
theorem mem_tangentSpaceUnitary {n : Type*} [Fintype n] {U Z : Matrix n n ℂ} :
    Z ∈ tangentSpaceUnitary U ↔ Uᴴ * Z + Zᴴ * U = 0 := by rfl

/-- Characterization `T_U S_n = U * H_n^⊥` of tangent vectors at a unitary matrix `U`. -/
theorem mem_tangentSpaceUnitary_iff {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (Z : Matrix n n ℂ) :
    Z ∈ tangentSpaceUnitary U ↔ ∃ S : Matrix n n ℂ, Sᴴ = -S ∧ Z = U * S := by
  have hU1 : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  have hU2 : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp hU)
  constructor
  · intro hZ
    rw [mem_tangentSpaceUnitary] at hZ
    refine ⟨Uᴴ * Z, ?_, ?_⟩
    · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      exact eq_neg_of_add_eq_zero_right hZ
    · rw [← Matrix.mul_assoc, hU2, Matrix.one_mul]
  · rintro ⟨S, hS, rfl⟩
    rw [mem_tangentSpaceUnitary, Matrix.conjTranspose_mul, hS]
    calc Uᴴ * (U * S) + -S * Uᴴ * U
        = (Uᴴ * U) * S + -S * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
      _ = 1 * S + -S * 1 := by rw [hU1]
      _ = 0 := by simp

theorem zero_mem_tangentSpaceUnitary {n : Type*} [Fintype n] (U : Matrix n n ℂ) :
    (0 : Matrix n n ℂ) ∈ tangentSpaceUnitary U := by
  rw [mem_tangentSpaceUnitary, Matrix.conjTranspose_zero, Matrix.mul_zero, Matrix.zero_mul,
    add_zero]

theorem add_mem_tangentSpaceUnitary {n : Type*} [Fintype n] {U Z₁ Z₂ : Matrix n n ℂ}
    (h₁ : Z₁ ∈ tangentSpaceUnitary U) (h₂ : Z₂ ∈ tangentSpaceUnitary U) :
    Z₁ + Z₂ ∈ tangentSpaceUnitary U := by
  rw [mem_tangentSpaceUnitary] at h₁ h₂ ⊢
  rw [Matrix.mul_add, Matrix.conjTranspose_add, Matrix.add_mul]
  calc Uᴴ * Z₁ + Uᴴ * Z₂ + (Z₁ᴴ * U + Z₂ᴴ * U)
      = (Uᴴ * Z₁ + Z₁ᴴ * U) + (Uᴴ * Z₂ + Z₂ᴴ * U) := by abel
    _ = 0 + 0 := by rw [h₁, h₂]
    _ = 0 := add_zero 0

theorem neg_mem_tangentSpaceUnitary {n : Type*} [Fintype n] {U Z : Matrix n n ℂ}
    (hZ : Z ∈ tangentSpaceUnitary U) : -Z ∈ tangentSpaceUnitary U := by
  rw [mem_tangentSpaceUnitary] at hZ ⊢
  rw [Matrix.mul_neg, Matrix.conjTranspose_neg, Matrix.neg_mul, ← neg_add, hZ, neg_zero]

theorem smul_real_mem_tangentSpaceUnitary {n : Type*} [Fintype n] {U Z : Matrix n n ℂ}
    (c : ℝ) (hZ : Z ∈ tangentSpaceUnitary U) : c • Z ∈ tangentSpaceUnitary U := by
  rw [mem_tangentSpaceUnitary] at hZ ⊢
  rw [← Complex.coe_smul, Matrix.mul_smul, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.smul_mul, ← smul_add, hZ, smul_zero]

/-- Orthogonal projection `U * skewPart (Uᴴ * G)` onto the unitary tangent space at `U`. -/
def projTangentUnitary {n : Type*} [Fintype n] (U G : Matrix n n ℂ) : Matrix n n ℂ :=
  U * skewPart (Uᴴ * G)

theorem projTangentUnitary_def {n : Type*} [Fintype n] (U G : Matrix n n ℂ) :
    projTangentUnitary U G = U * skewPart (Uᴴ * G) := by rfl

theorem projTangentUnitary_mem_tangentSpaceUnitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (G : Matrix n n ℂ) :
    projTangentUnitary U G ∈ tangentSpaceUnitary U :=
  (mem_tangentSpaceUnitary_iff hU _).2 ⟨skewPart (Uᴴ * G), skewPart_conjTranspose _, rfl⟩

theorem neg_projTangentUnitary_paperGradU_eq_flowFieldU {n r : ℕ}
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r) :
    -projTangentUnitary (U k) (paperGradU ρ σ p U k) = flowFieldU ρ σ p U k := by
  rw [projTangentUnitary_def, flowFieldU_def, Matrix.neg_mul]

/-- The ambient matrix `G` and its tangent projection `projTangentUnitary U G` have identical
`realFrobInner` pairing with every tangent vector `Z ∈ tangentSpaceUnitary U`. -/
theorem realFrobInner_projTangent_eq {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (G : Matrix n n ℂ) {Z : Matrix n n ℂ} (hZ : Z ∈ tangentSpaceUnitary U) :
    realFrobInner G Z = realFrobInner (projTangentUnitary U G) Z := by
  obtain ⟨S, hS, rfl⟩ := (mem_tangentSpaceUnitary_iff hU Z).1 hZ
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hU)
  let sym : Matrix n n ℂ := (1 / 2 : ℂ) • (Uᴴ * G + (Uᴴ * G)ᴴ)
  have hsym : sym.IsHermitian := by
    change symᴴ = sym
    simp [sym, Matrix.conjTranspose_smul, add_comm]
  have hsplit : Uᴴ * G = sym + skewPart (Uᴴ * G) := by
    ext i j
    simp only [sym, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, skewPart_apply]
    change (Uᴴ * G) i j =
      (1 / 2 : ℂ) * ((Uᴴ * G) i j + star ((Uᴴ * G) j i)) +
        (1 / 2 : ℂ) * ((Uᴴ * G) i j - star ((Uᴴ * G) j i))
    ring
  rw [projTangentUnitary_def]
  have hL : realFrobInner G (U * S) = realFrobInner (Uᴴ * G) S := by
    rw [realFrobInner_comm, realFrobInner_mul_left, realFrobInner_comm]
  have hR : realFrobInner (U * skewPart (Uᴴ * G)) (U * S) =
      realFrobInner (skewPart (Uᴴ * G)) S := by
    rw [realFrobInner_mul_left, ← Matrix.mul_assoc, hUU, Matrix.one_mul]
  rw [hL, hR]
  nth_rw 1 [hsplit]
  rw [realFrobInner_add_left, realFrobInner_hermitian_skewHermitian hsym hS, zero_add]

/-- Steepest descent characterization on `T_U S_n`: when
`P = projTangentUnitary U G ≠ 0`, `ξ₀ = (-‖P‖⁻¹) • P` is the unique unit-norm minimizer of
`ξ ↦ realFrobInner G ξ` over `tangentSpaceUnitary U`. -/
theorem steepestDescent_unitary {n : Type*} [Fintype n] [DecidableEq n]
    {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ) (G : Matrix n n ℂ)
    (hP : projTangentUnitary U G ≠ 0) :
    let P := projTangentUnitary U G
    let ξ₀ := (-(‖P‖⁻¹)) • P
    ξ₀ ∈ tangentSpaceUnitary U ∧ ‖ξ₀‖ = 1 ∧
      ∀ ξ ∈ tangentSpaceUnitary U, ‖ξ‖ = 1 →
        realFrobInner G ξ₀ ≤ realFrobInner G ξ ∧
          (realFrobInner G ξ = realFrobInner G ξ₀ ↔ ξ = ξ₀) := by
  intro P ξ₀
  have hPnorm : 0 < ‖P‖ := norm_pos_iff.mpr hP
  have hξ₀_mem : ξ₀ ∈ tangentSpaceUnitary U :=
    smul_real_mem_tangentSpaceUnitary _ (projTangentUnitary_mem_tangentSpaceUnitary hU G)
  have hξ₀_norm : ‖ξ₀‖ = 1 := by
    dsimp only [ξ₀]
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_inv, abs_of_pos hPnorm,
      inv_mul_cancel₀ hPnorm.ne']
  refine ⟨hξ₀_mem, hξ₀_norm, fun ξ hξ_mem hξ_norm ↦ ?_⟩
  have hval0 : realFrobInner G ξ₀ = -‖P‖ := by
    rw [realFrobInner_projTangent_eq hU G hξ₀_mem]
    dsimp only [ξ₀, P]
    rw [realFrobInner_smul_real_right, realFrobInner_self, sq, ← mul_assoc,
      neg_mul, inv_mul_cancel₀ hPnorm.ne', neg_one_mul]
  rw [realFrobInner_projTangent_eq hU G hξ_mem, hval0]
  have hcs : -‖P‖ ≤ realFrobInner P ξ := by
    have habs : |realFrobInner P ξ| ≤ ‖P‖ * ‖ξ‖ := realFrobInner_abs_le P ξ
    rw [hξ_norm, mul_one] at habs
    exact neg_le_of_abs_le habs
  refine ⟨hcs, ?_⟩
  constructor
  · intro heq
    have hsq : ‖P + ‖P‖ • ξ‖ ^ 2 = 0 := by
      rw [← realFrobInner_self, realFrobInner_add_left, realFrobInner_add_right,
        realFrobInner_add_right, realFrobInner_self, realFrobInner_smul_real_left,
        realFrobInner_smul_real_right, realFrobInner_smul_real_left,
        realFrobInner_smul_real_right, realFrobInner_self, hξ_norm,
        realFrobInner_comm ξ P, heq]
      ring
    have hsum0 : P + ‖P‖ • ξ = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hmul : ‖P‖ • ξ = -P := eq_neg_of_add_eq_zero_right hsum0
    have hξeq : ξ = (‖P‖⁻¹) • (‖P‖ • ξ) := by
      rw [smul_smul, inv_mul_cancel₀ hPnorm.ne', one_smul]
    rw [hξeq, hmul, smul_neg, ← neg_smul]
  · rintro rfl
    rw [← realFrobInner_projTangent_eq hU G hξ₀_mem, hval0]

/-- Orthogonal pairing agreement: along any unitary tangent vector `Z`, `trueGradU` and
`paperGradU` have the same `realFrobInner` pairing when `ρ, σ` are Hermitian and `U k` is unitary.
-/
theorem realFrobInner_trueGradU_eq_paperGradU_of_mem_tangentSpaceUnitary {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    (p : Fin r → ℝ) (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (hUk : U k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Z ∈ tangentSpaceUnitary (U k)) :
    realFrobInner (trueGradU ρ σ p U k) Z = realFrobInner (paperGradU ρ σ p U k) Z := by
  obtain ⟨S, hS, rfl⟩ := (mem_tangentSpaceUnitary_iff hUk Z).1 hZ
  have hUU : (U k)ᴴ * U k = 1 := by
    simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp hUk)
  rw [trueGradU_eq_of_isHermitian_unitary hρ hσ p U k hUk, realFrobInner_add_left]
  have hzero : realFrobInner ((2 : ℂ) • ((p k ^ 2 : ℝ) : ℂ) • (U k * ρ * ρ)) (U k * S) = 0 := by
    rw [smul_smul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.coe_smul,
      realFrobInner_smul_real_left]
    have hm : realFrobInner (U k * ρ * ρ) (U k * S) = realFrobInner (ρ * ρ) S := by
      rw [Matrix.mul_assoc (U k) ρ ρ, realFrobInner_mul_left, ← Matrix.mul_assoc, hUU,
        Matrix.one_mul]
    have hherm : (ρ * ρ).IsHermitian := by
      change (ρ * ρ)ᴴ = ρ * ρ
      rw [Matrix.conjTranspose_mul, hρ.eq]
    rw [hm, realFrobInner_hermitian_skewHermitian hherm hS, mul_zero]
  rw [hzero, add_zero]

/-- Trace formula relating `realFrobInner (paperGradU ρ σ p U k) Z` to `paperGradUReal` and
`paperGradUImag`. -/
theorem realFrobInner_paperGradU_eq_trace_real_add_trace_imag {n r : ℕ}
    (ρ σ : Matrix (Fin n) (Fin n) ℂ) (p : Fin r → ℝ)
    (U : Fin r → Matrix (Fin n) (Fin n) ℂ) (k : Fin r)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    realFrobInner (paperGradU ρ σ p U k) Z =
      ((paperGradUReal ρ σ p U k)ᵀ * Matrix.of fun i j ↦ (Z i j).re).trace +
        ((paperGradUImag ρ σ p U k)ᵀ * Matrix.of fun i j ↦ (Z i j).im).trace := by
  rw [realFrobInner_eq_sum_re_mul_conj, Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    paperGradUReal_apply, paperGradUImag_apply]
  rw [← Finset.sum_add_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Any differentiable curve inside `Matrix.unitaryGroup` has derivative in `tangentSpaceUnitary`.
-/
theorem mem_tangentSpaceUnitary_of_hasDerivWithinAt_unitary {n : ℕ}
    {U : ℝ → Matrix (Fin n) (Fin n) ℂ} {U' : Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ} (ht : t ∈ S) (hS : UniqueDiffWithinAt ℝ S t)
    (hU : ∀ s ∈ S, U s ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hderiv : HasDerivWithinAt U U' S t) :
    U' ∈ tangentSpaceUnitary (U t) := by
  have hstar : HasDerivWithinAt (fun s ↦ (U s)ᴴ) U'ᴴ S t := hderiv.star
  have hL : HasFDerivWithinAt (fun s ↦ (U s)ᴴ)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight U'ᴴ) S t := hstar.hasFDerivWithinAt
  have hR : HasFDerivWithinAt U ((ContinuousLinearMap.id ℝ ℝ).smulRight U') S t :=
    hderiv.hasFDerivWithinAt
  have hmul := hasFDerivWithinAt_matrix_mul hL hR
  have hconst : HasFDerivWithinAt (fun s ↦ (U s)ᴴ * U s)
      (0 : ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℂ) S t := by
    refine (hasFDerivWithinAt_const (1 : Matrix (Fin n) (Fin n) ℂ) t S).congr ?_ ?_
    · intro s hs
      simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (hU s hs))
    · simpa only [star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (hU t ht))
  have heq := hS.eq hmul hconst
  have hval := congrArg (fun L ↦ L (1 : ℝ)) heq
  change (U t)ᴴ * ((1 : ℝ) • U') + ((1 : ℝ) • U'ᴴ) * U t = 0 at hval
  rw [one_smul, one_smul] at hval
  rw [mem_tangentSpaceUnitary]
  exact hval

/-- Chain rule along a curve `(p, U)` tangent to `Matrix.unitaryGroup`. -/
theorem hasDerivWithinAt_channelObj_along_curve {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {p : ℝ → Fin r → ℝ} {p' : Fin r → ℝ}
    {U : ℝ → Fin r → Matrix (Fin n) (Fin n) ℂ} {U' : Fin r → Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ}
    (hp : ∀ k, HasDerivWithinAt (fun s ↦ p s k) (p' k) S t)
    (hU : ∀ k, HasDerivWithinAt (fun s ↦ U s k) (U' k) S t)
    (hU_unitary : ∀ k, U t k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU'_tan : ∀ k, U' k ∈ tangentSpaceUnitary (U t k)) :
    HasDerivWithinAt (fun s ↦ channelObj ρ σ (p s) (U s))
      (∑ k, paperGradP ρ σ (p t) (U t) k * p' k +
        ∑ k, realFrobInner (paperGradU ρ σ (p t) (U t) k) (U' k)) S t := by
  have hp_pi : HasDerivWithinAt p p' S t := hasDerivWithinAt_pi.2 hp
  have hU_pi : HasDerivWithinAt U U' S t := hasDerivWithinAt_pi.2 hU
  have hpair : HasDerivWithinAt (fun s ↦ (p s, U s)) (p', U') S t := hp_pi.prodMk hU_pi
  have hcomp := (hasFDerivAt_channelObj ρ σ (p t) (U t)).comp_hasDerivWithinAt t hpair
  change HasDerivWithinAt (fun s ↦ channelObj ρ σ (p s) (U s)) _ S t at hcomp
  refine hcomp.congr_deriv ?_
  change ∑ k : Fin r, trueGradP ρ σ (p t) (U t) k * p' k +
      ∑ k : Fin r, realFrobInner (trueGradU ρ σ (p t) (U t) k) (U' k) =
    ∑ k, paperGradP ρ σ (p t) (U t) k * p' k +
      ∑ k, realFrobInner (paperGradU ρ σ (p t) (U t) k) (U' k)
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [trueGradP_eq_paperGradP_of_unitary ρ σ (p t) (U t) k (hU_unitary k)]
  · refine Finset.sum_congr rfl fun k _ ↦
      realFrobInner_trueGradU_eq_paperGradU_of_mem_tangentSpaceUnitary hρ hσ
        (p t) (U t) k (hU_unitary k) (hU'_tan k)

/-- Real-and-imaginary trace form of `hasDerivWithinAt_channelObj_along_curve` matching
`\label{eq:DFT}` (`main0303.tex:202-204`). -/
theorem hasDerivWithinAt_channelObj_along_curve_trace {n r : ℕ}
    {ρ σ : Matrix (Fin n) (Fin n) ℂ} (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian)
    {p : ℝ → Fin r → ℝ} {p' : Fin r → ℝ}
    {U : ℝ → Fin r → Matrix (Fin n) (Fin n) ℂ} {U' : Fin r → Matrix (Fin n) (Fin n) ℂ}
    {S : Set ℝ} {t : ℝ}
    (hp : ∀ k, HasDerivWithinAt (fun s ↦ p s k) (p' k) S t)
    (hU : ∀ k, HasDerivWithinAt (fun s ↦ U s k) (U' k) S t)
    (hU_unitary : ∀ k, U t k ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (hU'_tan : ∀ k, U' k ∈ tangentSpaceUnitary (U t k)) :
    HasDerivWithinAt (fun s ↦ channelObj ρ σ (p s) (U s))
      (∑ k, paperGradP ρ σ (p t) (U t) k * p' k +
        ∑ k, ((paperGradUReal ρ σ (p t) (U t) k)ᵀ * Matrix.of fun i j ↦ (U' k i j).re).trace +
        ∑ k, ((paperGradUImag ρ σ (p t) (U t) k)ᵀ * Matrix.of fun i j ↦ (U' k i j).im).trace)
      S t := by
  have h := hasDerivWithinAt_channelObj_along_curve hρ hσ hp hU hU_unitary hU'_tan
  refine h.congr_deriv ?_
  rw [add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦
    realFrobInner_paperGradU_eq_trace_real_add_trace_imag ρ σ (p t) (U t) k (U' k)

end TangentAndChainRule

end Papers.arxiv_2506_21830
