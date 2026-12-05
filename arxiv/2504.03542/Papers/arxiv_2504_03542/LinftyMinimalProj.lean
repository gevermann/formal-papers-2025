module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomasz Kobos, Grzegorz Lewicki, "$2$-strong
   uniqueness of a best approximation and of minimal projections in complex polytope norms and
   their duals", arXiv:2504.03542, https://arxiv.org/abs/2504.03542, DOI:
   https://doi.org/10.1016/j.jat.2025.106245. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
public import Papers.arxiv_2504_03542.ChalmersMetcalf

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Hyperplane Minimal Projections in Complex `ℓ_∞^n`

Formalization of the `ℓ_∞^n` hyperplane minimal-projection theorem of Kobos and Lewicki:
for `f : Fin n → ℂ` with `∑ j, ‖f j‖ = 1` and `0 < ‖f j‖ < 1 / 2`, the unique minimal
projection onto `ker (coordDotCLM f)` has norm `1 + linftyHyperplaneLambda f`, is `2`-strongly
unique, and fails `α`-strong uniqueness for every `α < 2`. Standard Lean axioms only.
-/

namespace Papers.arxiv_2504_03542

public section

open Finset

/-! ### Dimension lower bound, coordinate functionals, and hyperplane projections -/

/-- Any `f : Fin n → ℂ` with `∑ j, ‖f j‖ = 1` and `∀ j, ‖f j‖ < 1 / 2` satisfies `3 ≤ n`. -/
theorem three_le_of_sum_norm_eq_one_of_lt_half {n : ℕ} {f : Fin n → ℂ}
    (hsum : ∑ j : Fin n, ‖f j‖ = 1) (hf : ∀ j : Fin n, ‖f j‖ < 1 / 2) : 3 ≤ n := by
  by_cases hn : n = 0; · subst hn; simp at hsum
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  have hlt := sum_lt_sum_of_nonempty univ_nonempty fun j (_ : j ∈ univ) ↦ hf j
  rw [hsum, sum_const, card_fin, nsmul_eq_mul] at hlt
  have : 2 < n := by exact_mod_cast (by linarith : (2 : ℝ) < n)
  omega

/-- Coordinate dot-product functional `z ↦ ∑ j, f j * z j` on `Fin n → ℂ`. -/
noncomputable def coordDotCLM {n : ℕ} (f : Fin n → ℂ) : StrongDual ℂ (Fin n → ℂ) :=
  ∑ j : Fin n, f j • ContinuousLinearMap.proj (R := ℂ) j

/-- Definitional characterization of `coordDotCLM`. -/
theorem coordDotCLM_def {n : ℕ} (f : Fin n → ℂ) :
    coordDotCLM f = ∑ j : Fin n, f j • ContinuousLinearMap.proj (R := ℂ) j := by rfl

/-- Evaluation formula for `coordDotCLM`. -/
@[simp] theorem coordDotCLM_apply {n : ℕ} (f z : Fin n → ℂ) :
    coordDotCLM f z = ∑ j : Fin n, f j * z j := by simp [coordDotCLM_def]

/-- Scaling parameter `(∑ j, ‖f j‖ / (1 - 2 * ‖f j‖))⁻¹` for `ker (coordDotCLM f)`. -/
noncomputable def linftyHyperplaneLambda {n : ℕ} (f : Fin n → ℂ) : ℝ :=
  (∑ j : Fin n, ‖f j‖ / (1 - 2 * ‖f j‖))⁻¹

/-- Definitional characterization of `linftyHyperplaneLambda`. -/
theorem linftyHyperplaneLambda_def {n : ℕ} (f : Fin n → ℂ) :
    linftyHyperplaneLambda f = (∑ j : Fin n, ‖f j‖ / (1 - 2 * ‖f j‖))⁻¹ := by rfl

/-- Positivity of `linftyHyperplaneLambda f` under `∑ j, ‖f j‖ = 1` and `0 < ‖f j‖ < 1 / 2`. -/
theorem linftyHyperplaneLambda_pos {n : ℕ} {f : Fin n → ℂ}
    (hsum : ∑ j : Fin n, ‖f j‖ = 1) (hf : ∀ j : Fin n, 0 < ‖f j‖ ∧ ‖f j‖ < 1 / 2) :
    0 < linftyHyperplaneLambda f := by
  have := three_le_of_sum_norm_eq_one_of_lt_half hsum fun j ↦ (hf j).2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; rw [linftyHyperplaneLambda_def, inv_pos]
  exact sum_pos (fun j _ ↦ div_pos (hf j).1 (by linarith [(hf j).2])) univ_nonempty

/-- Dual vector `w : Fin n → ℂ` defining the minimal projection onto `ker (coordDotCLM f)`. -/
noncomputable def linftyHyperplaneMinimalVec {n : ℕ} (f : Fin n → ℂ) : Fin n → ℂ :=
  fun j ↦ ((linftyHyperplaneLambda f / (1 - 2 * ‖f j‖) : ℝ) : ℂ) * (star (f j) / (‖f j‖ : ℂ))

/-- Definitional characterization of `linftyHyperplaneMinimalVec`. -/
theorem linftyHyperplaneMinimalVec_def {n : ℕ} (f : Fin n → ℂ) :
    linftyHyperplaneMinimalVec f = fun j ↦ ((linftyHyperplaneLambda f /
      (1 - 2 * ‖f j‖) : ℝ) : ℂ) * (star (f j) / (‖f j‖ : ℂ)) := by rfl

/-- Coordinatewise evaluation formula for `linftyHyperplaneMinimalVec`. -/
@[simp] theorem linftyHyperplaneMinimalVec_apply {n : ℕ} (f : Fin n → ℂ) (j : Fin n) :
    linftyHyperplaneMinimalVec f j = ((linftyHyperplaneLambda f /
      (1 - 2 * ‖f j‖) : ℝ) : ℂ) * (star (f j) / (‖f j‖ : ℂ)) := by rfl

/-- `linftyHyperplaneMinimalVec f` pairs to `1` with `coordDotCLM f`. -/
theorem coordDotCLM_linftyHyperplaneMinimalVec {n : ℕ} {f : Fin n → ℂ}
    (hsum : ∑ j : Fin n, ‖f j‖ = 1) (hf : ∀ j : Fin n, 0 < ‖f j‖ ∧ ‖f j‖ < 1 / 2) :
    coordDotCLM f (linftyHyperplaneMinimalVec f) = 1 := by
  have hpos := linftyHyperplaneLambda_pos hsum hf
  rw [linftyHyperplaneLambda_def, inv_pos] at hpos
  have hterm : ∀ j, f j * linftyHyperplaneMinimalVec f j =
      ((linftyHyperplaneLambda f * (‖f j‖ / (1 - 2 * ‖f j‖)) : ℝ) : ℂ) := fun j ↦ by
    rw [linftyHyperplaneMinimalVec_apply, mul_left_comm, show f j * (star (f j) / (‖f j‖ : ℂ)) =
      (‖f j‖ : ℂ) by rw [mul_div_assoc', Complex.star_def, Complex.mul_conj',
        div_eq_iff (Complex.ofReal_ne_zero.mpr (hf j).1.ne')]; ring]; push_cast; ring
  rw [coordDotCLM_apply]; simp_rw [hterm, ← Complex.ofReal_sum, ← mul_sum]
  rw [linftyHyperplaneLambda_def, inv_mul_cancel₀ hpos.ne', Complex.ofReal_one]

/-- Explicit hyperplane projection `z ↦ z - coordDotCLM f z • v` onto `ker (coordDotCLM f)`. -/
noncomputable def linftyHyperplaneProj {n : ℕ} (f v : Fin n → ℂ) (hv : coordDotCLM f v = 1) :
    (Fin n → ℂ) →L[ℂ] LinearMap.ker (coordDotCLM f).toLinearMap :=
  (ContinuousLinearMap.id ℂ (Fin n → ℂ) - (coordDotCLM f).smulRight v).codRestrict _ fun z ↦ by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, map_sub, map_smul,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, hv, mul_one,
      sub_self]

/-- Definitional characterization of `linftyHyperplaneProj`. -/
theorem linftyHyperplaneProj_def {n : ℕ} (f v : Fin n → ℂ) (hv : coordDotCLM f v = 1) :
    linftyHyperplaneProj f v hv = (ContinuousLinearMap.id ℂ (Fin n → ℂ) -
      (coordDotCLM f).smulRight v).codRestrict _ fun z ↦ by simp only [LinearMap.mem_ker,
        ContinuousLinearMap.coe_coe, sub_apply, map_sub, map_smul, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul, hv, mul_one, sub_self] := by rfl

/-- Evaluation formula for `linftyHyperplaneProj`. -/
@[simp] theorem linftyHyperplaneProj_apply {n : ℕ} (f v : Fin n → ℂ)
    (hv : coordDotCLM f v = 1) (z : Fin n → ℂ) :
    (linftyHyperplaneProj f v hv z : Fin n → ℂ) = z - coordDotCLM f z • v := by rfl

/-- `linftyHyperplaneProj f v hv` is a linear projection onto `ker (coordDotCLM f)`. -/
theorem isLinearProj_linftyHyperplaneProj {n : ℕ} (f v : Fin n → ℂ) (hv : coordDotCLM f v = 1) :
    IsLinearProj (LinearMap.ker (coordDotCLM f).toLinearMap) (linftyHyperplaneProj f v hv) := by
  rw [isLinearProj_iff]; intro y
  exact Subtype.ext <| by have hy : coordDotCLM f (y : Fin n → ℂ) = 0 := y.2; simp [hy]

/-- Every linear projection onto `ker (coordDotCLM f)` (`f ≠ 0`) has the form
`linftyHyperplaneProj f v hv`. -/
theorem exists_eq_linftyHyperplaneProj_of_isLinearProj {n : ℕ} {f : Fin n → ℂ} (hf : f ≠ 0)
    {Q : (Fin n → ℂ) →L[ℂ] LinearMap.ker (coordDotCLM f).toLinearMap}
    (hQ : IsLinearProj (LinearMap.ker (coordDotCLM f).toLinearMap) Q) :
    ∃ (v : Fin n → ℂ) (hv : coordDotCLM f v = 1), Q = linftyHyperplaneProj f v hv := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hf
  let z₀ : Fin n → ℂ := fun j ↦ if j = j₀ then (f j₀)⁻¹ else 0
  have hz₀ : coordDotCLM f z₀ = 1 := by simp [z₀, mul_inv_cancel₀ hj₀]
  let v : Fin n → ℂ := z₀ - (Q z₀ : Fin n → ℂ)
  have hv : coordDotCLM f v = 1 := by
    simp only [v, map_sub, hz₀, show coordDotCLM f (Q z₀ : Fin n → ℂ) = 0 from (Q z₀).2, sub_zero]
  refine ⟨v, hv, ContinuousLinearMap.ext fun z ↦ Subtype.ext ?_⟩
  have hQy := congrArg Subtype.val <| hQ.apply ⟨z - coordDotCLM f z • z₀, by
    simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, map_sub, map_smul, smul_eq_mul,
      hz₀, mul_one, sub_self]⟩
  change (Q (z - coordDotCLM f z • z₀) : Fin n → ℂ) = z - coordDotCLM f z • z₀ at hQy
  rw [map_sub, map_smul, Submodule.coe_sub, Submodule.coe_smul] at hQy
  rw [linftyHyperplaneProj_apply, eq_add_of_sub_eq hQy]; simp only [v, smul_sub]; abel

private noncomputable def unitConj (z : ℂ) : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ)

private lemma norm_unitConj (z : ℂ) : ‖unitConj z‖ = 1 := by
  by_cases h : z = 0; · simp [unitConj, h]
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr h; simp only [unitConj, h, ↓reduceIte]
  rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg hp.le, div_self hp.ne']

private lemma mul_unitConj (z : ℂ) : z * unitConj z = (‖z‖ : ℂ) := by
  by_cases h : z = 0; · simp [unitConj, h]
  simp only [unitConj, h, ↓reduceIte]; rw [mul_div_assoc', Complex.star_def, Complex.mul_conj',
    div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h))]; ring

/-- Exact operator norm formula for `linftyHyperplaneProj f v hv` when `∑ j, ‖f j‖ = 1`. -/
theorem norm_linftyHyperplaneProj {n : ℕ} {f v : Fin n → ℂ} (hsum : ∑ j : Fin n, ‖f j‖ = 1)
    (hv : coordDotCLM f v = 1) :
    ‖linftyHyperplaneProj f v hv‖ = ⨆ j : Fin n, ((1 - ‖f j‖) * ‖v j‖ + ‖1 - f j * v j‖) := by
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero fun h ↦ by subst h; simp at hsum⟩⟩
  let term : Fin n → ℝ := fun j ↦ (1 - ‖f j‖) * ‖v j‖ + ‖1 - f j * v j‖
  have hterm_nn : ∀ j, 0 ≤ term j := fun j ↦ add_nonneg (mul_nonneg (sub_nonneg.mpr
    (hsum ▸ single_le_sum (fun _ _ ↦ norm_nonneg _) (mem_univ j))) (norm_nonneg _)) (norm_nonneg _)
  have hsup_nn : 0 ≤ ⨆ j, term j :=
    le_ciSup_of_le (Finite.bddAbove_range term) (Classical.arbitrary _) (hterm_nn _)
  have her : ∀ j, ∑ k ∈ univ.erase j, ‖f k‖ = 1 - ‖f j‖ := fun j ↦ by
    linarith [add_sum_erase univ (fun k ↦ ‖f k‖) (mem_univ j)]
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ hsup_nn fun z ↦
      (pi_norm_le_iff_of_nonneg (mul_nonneg hsup_nn (norm_nonneg z))).2 fun j ↦ ?_)
    (ciSup_le fun j ↦ ?_)
  · have h2 : ‖∑ k ∈ univ.erase j, f k * z k‖ ≤ (1 - ‖f j‖) * ‖z‖ := (norm_sum_le _ _).trans <|
      (sum_le_sum fun k _ ↦ (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left
        (norm_le_pi_norm z k) (norm_nonneg _))).trans_eq (by rw [← sum_mul, her j])
    have hle : ‖(linftyHyperplaneProj f v hv z : Fin n → ℂ) j‖ ≤ term j * ‖z‖ := by
      rw [linftyHyperplaneProj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordDotCLM_apply,
        show z j - (∑ k, f k * z k) * v j = (1 - f j * v j) * z j -
          (∑ k ∈ univ.erase j, f k * z k) * v j by rw [← add_sum_erase _ _ (mem_univ j)]; ring]
      refine (norm_sub_le _ _).trans ?_; rw [norm_mul, norm_mul]
      have := mul_le_mul_of_nonneg_left (norm_le_pi_norm z j) (norm_nonneg (1 - f j * v j))
      have := mul_le_mul_of_nonneg_right h2 (norm_nonneg (v j)); dsimp only [term]; linarith
    exact hle.trans <|
      mul_le_mul_of_nonneg_right (le_ciSup (Finite.bddAbove_range _) j) (norm_nonneg z)
  · let z : Fin n → ℂ := fun k ↦
      if k = j then unitConj (1 - f j * v j) else unitConj (-v j) * unitConj (f k)
    have hz : ‖z‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun k ↦ by
      by_cases hk : k = j <;> simp [z, hk, norm_unitConj])
      (by simpa [z, norm_unitConj] using norm_le_pi_norm z j)
    have hse : ∑ k ∈ univ.erase j, f k * z k = unitConj (-v j) * ((1 - ‖f j‖ : ℝ) : ℂ) := by
      rw [← her j, Complex.ofReal_sum, mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
      simp only [z, (mem_erase.mp hk).1, ↓reduceIte]; rw [mul_left_comm, mul_unitConj]
    have hc : (linftyHyperplaneProj f v hv z : Fin n → ℂ) j = (term j : ℂ) := by
      rw [linftyHyperplaneProj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coordDotCLM_apply,
        ← add_sum_erase _ _ (mem_univ j), hse, show z j - (f j * z j + unitConj (-v j) *
          ((1 - ‖f j‖ : ℝ) : ℂ)) * v j = (1 - f j * v j) * unitConj (1 - f j * v j) +
          ((1 - ‖f j‖ : ℝ) : ℂ) * ((-v j) * unitConj (-v j)) by simp only [z, ↓reduceIte]; ring,
        mul_unitConj, mul_unitConj, norm_neg]; dsimp only [term]; push_cast; ring
    calc term j = ‖(linftyHyperplaneProj f v hv z : Fin n → ℂ) j‖ := by
          rw [hc, Complex.norm_real, Real.norm_of_nonneg (hterm_nn j)]
      _ ≤ ‖linftyHyperplaneProj f v hv‖ := ((norm_le_pi_norm _ j).trans
          ((linftyHyperplaneProj f v hv).le_opNorm z)).trans_eq (by rw [hz, mul_one])

/-! ### Diagonal unimodular isometry and projection conjugation -/

/-- Diagonal unimodular linear isometry equivalence `z j ↦ a j * z j` on `Fin n → ℂ`. -/
noncomputable def diagUnimodularLIE {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ = 1) :
    (Fin n → ℂ) ≃ₗᵢ[ℂ] (Fin n → ℂ) where
  toFun z j := a j * z j
  map_add' _ _ := by ext j; simp [mul_add]
  map_smul' _ _ := by ext j; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  invFun z j := star (a j) * z j
  left_inv _ := by ext j; dsimp; rw [← mul_assoc, mul_comm _ (a j), Complex.mul_conj', ha j]; simp
  right_inv _ := by ext j; dsimp; rw [← mul_assoc, Complex.mul_conj', ha j]; simp
  norm_map' z := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg z)).2 fun j ↦ by
      simpa [norm_mul, ha j] using norm_le_pi_norm z j)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j ↦ by
      simpa [norm_mul, ha j] using norm_le_pi_norm (fun j ↦ a j * z j) j)

/-- Pointwise evaluation formula for `diagUnimodularLIE`. -/
@[simp] theorem diagUnimodularLIE_apply {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (z : Fin n → ℂ) (j : Fin n) : diagUnimodularLIE a ha z j = a j * z j := by rfl

/-- Pointwise inverse evaluation formula for `diagUnimodularLIE`. -/
@[simp] theorem diagUnimodularLIE_symm_apply {n : ℕ} (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (z : Fin n → ℂ) (j : Fin n) : (diagUnimodularLIE a ha).symm z j = star (a j) * z j := by rfl

/-- Restriction of a `LinearIsometryEquiv` `U : X ≃ₗᵢ[𝕜] X'` to `Y ≃ₗᵢ[𝕜] Y.map U`. -/
noncomputable def subspaceLIE {𝕜 X X' : Type*} [Ring 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [SeminormedAddCommGroup X'] [Module 𝕜 X'] (U : X ≃ₗᵢ[𝕜] X')
    (Y : Submodule 𝕜 X) : Y ≃ₗᵢ[𝕜] Y.map U.toLinearEquiv.toLinearMap where
  toFun y := ⟨U y, Submodule.mem_map_of_mem y.2⟩
  map_add' y₁ y₂ := Subtype.ext (U.map_add y₁ y₂)
  map_smul' c y := Subtype.ext (U.map_smul c y)
  invFun y' := ⟨U.symm y', let ⟨_, hy, hy'⟩ := Submodule.mem_map.mp y'.2; by simpa [← hy'] using hy⟩
  left_inv y := Subtype.ext (U.symm_apply_apply y)
  right_inv y' := Subtype.ext (U.apply_symm_apply y')
  norm_map' y := U.norm_map (y : X)

/-- Evaluation formula for `subspaceLIE`. -/
@[simp] theorem subspaceLIE_apply {𝕜 X X' : Type*} [Ring 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [SeminormedAddCommGroup X'] [Module 𝕜 X'] (U : X ≃ₗᵢ[𝕜] X')
    (Y : Submodule 𝕜 X) (y : Y) :
    ((subspaceLIE U Y y : Y.map U.toLinearEquiv.toLinearMap) : X') = U (y : X) := by rfl

/-- Inverse evaluation formula for `subspaceLIE`. -/
@[simp] theorem subspaceLIE_symm_apply {𝕜 X X' : Type*} [Ring 𝕜] [SeminormedAddCommGroup X]
    [Module 𝕜 X] [SeminormedAddCommGroup X'] [Module 𝕜 X'] (U : X ≃ₗᵢ[𝕜] X')
    (Y : Submodule 𝕜 X) (y' : Y.map U.toLinearEquiv.toLinearMap) :
    (((subspaceLIE U Y).symm y' : Y) : X) = U.symm (y' : X') := by rfl

section ConjProj

variable {𝕜 X X' : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup X'] [NormedSpace 𝕜 X']

/-- Conjugation of `P : X →L[𝕜] Y` by a `LinearIsometryEquiv` `U : X ≃ₗᵢ[𝕜] X'`. -/
noncomputable def conjProj (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    X' →L[𝕜] Y.map U.toLinearEquiv.toLinearMap :=
  (subspaceLIE U Y).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (P.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)

/-- Definitional characterization of `conjProj`. -/
theorem conjProj_def (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    conjProj U Y P = (subspaceLIE U Y).toContinuousLinearEquiv.toContinuousLinearMap.comp
      (P.comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap) := by rfl

/-- Evaluation formula for `conjProj`. -/
@[simp] theorem conjProj_apply (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) (x' : X') :
    ((conjProj U Y P x' : Y.map U.toLinearEquiv.toLinearMap) : X') = U (P (U.symm x') : X) := by
  rfl

/-- Linearity of `conjProj` with respect to subtraction. -/
theorem conjProj_sub (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (Q P : X →L[𝕜] Y) :
    conjProj U Y (Q - P) = conjProj U Y Q - conjProj U Y P := by ext1; apply Subtype.ext; simp

/-- Conjugation by a `LinearIsometryEquiv` preserves operator norm. -/
theorem norm_conjProj (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    ‖conjProj U Y P‖ = ‖P‖ := le_antisymm
  (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg P) fun x' ↦ by
    change ‖(conjProj U Y P x' : X')‖ ≤ ‖P‖ * ‖x'‖
    rw [conjProj_apply, U.norm_map, ← U.symm.norm_map x']; exact P.le_opNorm _)
  (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
    have h1 : ‖P x‖ = ‖conjProj U Y P (U x)‖ := by
      change ‖(P x : X)‖ = ‖(conjProj U Y P (U x) : X')‖
      rw [conjProj_apply, U.symm_apply_apply, U.norm_map]
    rw [h1, ← U.norm_map x]; exact (conjProj U Y P).le_opNorm _)

private lemma exists_eq_conjProj (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X)
    (Q' : X' →L[𝕜] Y.map U.toLinearEquiv.toLinearMap) : ∃ Q : X →L[𝕜] Y, Q' = conjProj U Y Q :=
  ⟨(subspaceLIE U Y).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Q'.comp U.toContinuousLinearEquiv.toContinuousLinearMap), ContinuousLinearMap.ext fun x' ↦
    Subtype.ext <| by change (Q' x' : X') = U (U.symm (Q' (U (U.symm x')) : X')); simp⟩

/-- Conjugation by a `LinearIsometryEquiv` preserves `IsLinearProj`. -/
theorem isLinearProj_conjProj_iff (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    IsLinearProj (Y.map U.toLinearEquiv.toLinearMap) (conjProj U Y P) ↔ IsLinearProj Y P := by
  rw [isLinearProj_iff, isLinearProj_iff]; refine ⟨fun h y ↦ Subtype.ext ?_, fun h y' ↦ ?_⟩
  · have hy := congrArg Subtype.val (h (subspaceLIE U Y y))
    change (conjProj U Y P (U (y : X)) : X') = U (y : X) at hy
    rw [conjProj_apply, U.symm_apply_apply] at hy; exact U.injective hy
  · obtain ⟨y, hy, hy'⟩ := Submodule.mem_map.mp y'.2
    have hPy := congrArg Subtype.val (h ⟨y, hy⟩); change (P y : X) = y at hPy
    exact Subtype.ext <| by
      rw [conjProj_apply,
        show U.symm (y' : X') = y by rw [← hy']; exact U.symm_apply_apply y, hPy]
      exact hy'

/-- Conjugation by a `LinearIsometryEquiv` preserves `IsMinimalProj`. -/
theorem isMinimalProj_conjProj_iff (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (P : X →L[𝕜] Y) :
    IsMinimalProj (Y.map U.toLinearEquiv.toLinearMap) (conjProj U Y P) ↔ IsMinimalProj Y P := by
  rw [isMinimalProj_def, isMinimalProj_def, isLinearProj_conjProj_iff]
  refine and_congr_right fun _ ↦ ⟨fun h Q hQ ↦ ?_, fun h Q' hQ' ↦ ?_⟩
  · simpa only [norm_conjProj] using h _ ((isLinearProj_conjProj_iff U Y Q).mpr hQ)
  · obtain ⟨Q, rfl⟩ := exists_eq_conjProj U Y Q'
    simpa only [norm_conjProj] using h Q ((isLinearProj_conjProj_iff U Y Q).mp hQ')

/-- Conjugation by a `LinearIsometryEquiv` preserves `IsStronglyUniqueMinimalProjWith`. -/
theorem isStronglyUniqueMinimalProjWith_conjProj_iff (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X)
    (α r : ℝ) (P : X →L[𝕜] Y) :
    IsStronglyUniqueMinimalProjWith (Y.map U.toLinearEquiv.toLinearMap) α r (conjProj U Y P) ↔
      IsStronglyUniqueMinimalProjWith Y α r P := by
  rw [isStronglyUniqueMinimalProjWith_def, isStronglyUniqueMinimalProjWith_def,
    isLinearProj_conjProj_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h Q hQ ↦ ?_, fun h Q' hQ' ↦ ?_⟩
  · simpa only [norm_conjProj, ← conjProj_sub] using h _ ((isLinearProj_conjProj_iff U Y Q).mpr hQ)
  · obtain ⟨Q, rfl⟩ := exists_eq_conjProj U Y Q'
    simpa only [norm_conjProj, ← conjProj_sub] using h Q ((isLinearProj_conjProj_iff U Y Q).mp hQ')

/-- Conjugation by a `LinearIsometryEquiv` preserves `IsStronglyUniqueMinimalProj`. -/
theorem isStronglyUniqueMinimalProj_conjProj_iff (U : X ≃ₗᵢ[𝕜] X') (Y : Submodule 𝕜 X) (α : ℝ)
    (P : X →L[𝕜] Y) :
    IsStronglyUniqueMinimalProj (Y.map U.toLinearEquiv.toLinearMap) α (conjProj U Y P) ↔
      IsStronglyUniqueMinimalProj Y α P := by
  rw [isStronglyUniqueMinimalProj_def, isStronglyUniqueMinimalProj_def]
  exact exists_congr fun r ↦ isStronglyUniqueMinimalProjWith_conjProj_iff U Y α r P

end ConjProj

/-! ### Positive real hyperplane case: minimality, `2`-strong uniqueness, and `< 2` failure -/

private lemma norm_real_add_mul_I_le {a t b : ℝ} (ha : 0 < a) (hb : |b| ≤ 1) :
    ‖(a : ℂ) + ((t * b : ℝ) : ℂ) * Complex.I‖ ≤ a + t ^ 2 / (2 * a) := by
  rw [Complex.norm_add_mul_I, Real.sqrt_le_iff]; refine ⟨by positivity, ?_⟩
  have hb_sq : b ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb]
  have h1 : a ^ 2 + (t * b) ^ 2 ≤ a ^ 2 + t ^ 2 := by rw [mul_pow]; nlinarith [sq_nonneg t]
  have h2 : (a + t ^ 2 / (2 * a)) ^ 2 - (a ^ 2 + t ^ 2) = (t ^ 2 / (2 * a)) ^ 2 := by
    field_simp [ha.ne']; ring
  linarith [sq_nonneg (t ^ 2 / (2 * a))]

private lemma twrlinfty_real_core {n : ℕ} {r : Fin n → ℝ}
    (hsum : ∑ j : Fin n, r j = 1) (hr : ∀ j : Fin n, 0 < r j ∧ r j < 1 / 2) :
    let fc : Fin n → ℂ := fun j ↦ (r j : ℂ)
    let Y' := LinearMap.ker (coordDotCLM fc).toLinearMap
    let lam := linftyHyperplaneLambda fc
    let wc : Fin n → ℂ := fun j ↦ ((lam / (1 - 2 * r j) : ℝ) : ℂ)
    ∃ (hwc : coordDotCLM fc wc = 1), let P₀ := linftyHyperplaneProj fc wc hwc
      IsMinimalProj Y' P₀ ∧ ‖P₀‖ = 1 + lam ∧ (∀ Q, IsMinimalProj Y' Q → Q = P₀) ∧
        IsStronglyUniqueMinimalProj Y' 2 P₀ ∧
        ∀ α : ℝ, α < 2 → ¬ IsStronglyUniqueMinimalProj Y' α P₀ := by
  intro fc Y' lam wc
  have hfc_norm : ∀ j, ‖fc j‖ = r j := fun j ↦ by simp [fc, Complex.norm_real, abs_of_pos (hr j).1]
  have hfc_sum : ∑ j, ‖fc j‖ = 1 := by simp_rw [hfc_norm]; exact hsum
  have hn := three_le_of_sum_norm_eq_one_of_lt_half hfc_sum fun j ↦ (hfc_norm j ▸ hr j).2
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hlam_pos : 0 < lam := linftyHyperplaneLambda_pos hfc_sum fun j ↦ hfc_norm j ▸ hr j
  let w : Fin n → ℝ := fun j ↦ lam / (1 - 2 * r j)
  have h12_pos : ∀ j, 0 < 1 - 2 * r j := fun j ↦ by linarith [(hr j).2]
  have hw_pos : ∀ j, 0 < w j := fun j ↦ div_pos hlam_pos (h12_pos j)
  have hw_id : ∀ j, w j * (1 - 2 * r j) = lam := fun j ↦ div_mul_cancel₀ _ (h12_pos j).ne'
  have hsum_div : ∑ j, r j / (1 - 2 * r j) = lam⁻¹ := by
    dsimp only [lam]; rw [linftyHyperplaneLambda_def]; simp_rw [hfc_norm, inv_inv]
  have hrw_sum : ∑ j, r j * w j = 1 := by
    have hmul : ∑ j, r j * w j = lam * ∑ j, r j / (1 - 2 * r j) := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ ↦ by dsimp [w]; ring
    rw [hmul, hsum_div, mul_inv_cancel₀ hlam_pos.ne']
  have h1rw_pos : ∀ i, 0 < 1 - r i * w i := fun i ↦ sub_pos.mpr <| by
    obtain ⟨k, hki⟩ := exists_ne i
    have hlt : r i / (1 - 2 * r i) < lam⁻¹ := by
      rw [← hsum_div, ← add_sum_erase _ _ (mem_univ i)]
      linarith [sum_pos (fun j _ ↦ div_pos (hr j).1 (h12_pos j))
        ⟨k, mem_erase.mpr ⟨hki, mem_univ k⟩⟩]
    exact (show r i * w i = lam * (r i / (1 - 2 * r i)) by dsimp [w]; ring) ▸
      (mul_lt_mul_of_pos_left hlt hlam_pos).trans_eq (mul_inv_cancel₀ hlam_pos.ne')
  have hwc : coordDotCLM fc wc = 1 := by
    rw [coordDotCLM_apply, ← Complex.ofReal_one, ← hrw_sum, Complex.ofReal_sum]
    exact sum_congr rfl fun j _ ↦ by simp [fc, wc, w]
  refine ⟨hwc, ?_⟩; intro P₀
  have hP₀_norm : ‖P₀‖ = 1 + lam := by
    rw [norm_linftyHyperplaneProj hfc_sum hwc]
    refine (congrArg iSup (funext fun j ↦ ?_)).trans ciSup_const
    have h1 : ‖wc j‖ = w j := by
      dsimp only [wc]; rw [Complex.norm_real, Real.norm_of_nonneg (hw_pos j).le]
    have h2 : ‖1 - fc j * wc j‖ = 1 - r j * w j := by
      rw [show 1 - fc j * wc j = ((1 - r j * w j : ℝ) : ℂ) by simp [fc, wc, w],
        Complex.norm_real, Real.norm_of_nonneg (h1rw_pos j).le]
    rw [hfc_norm j, h1, h2]; linarith [hw_id j]
  have her : ∀ j, ∑ i ∈ univ.erase j, r i = 1 - r j := fun j ↦ by
    linarith [add_sum_erase univ r (mem_univ j)]
  let xVec : Fin n → Fin n → ℂ := fun j i ↦ if i = j then 1 else -1
  have hx_norm : ∀ j, ‖xVec j‖ = 1 := fun j ↦ le_antisymm
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by by_cases hi : i = j <;> simp [xVec, hi])
    (by simpa [xVec] using norm_le_pi_norm (xVec j) j)
  have hfx : ∀ j, coordDotCLM fc (xVec j) = ((2 * r j - 1 : ℝ) : ℂ) := fun j ↦ by
    rw [coordDotCLM_apply, ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun i hi ↦
        show fc i * xVec j i = -(r i : ℂ) by simp [fc, xVec, (mem_erase.mp hi).1],
      sum_neg_distrib, ← Complex.ofReal_sum, her j,
      show fc j * xVec j j = (r j : ℂ) by simp [fc, xVec]]; push_cast; ring
  let fDual : Fin n → StrongDual ℂ Y' :=
    fun j ↦ (ContinuousLinearMap.proj (R := ℂ) j).comp Y'.subtypeL
  have hf_norm : ∀ j, ‖fDual j‖ = 1 := fun j ↦ le_antisymm (ContinuousLinearMap.opNorm_le_bound
    _ zero_le_one fun y ↦ by rw [one_mul]; exact norm_le_pi_norm (y : Fin n → ℂ) j) <| by
    let qj := r j / (1 - r j)
    have hqj : 0 < qj ∧ qj ≤ 1 := ⟨div_pos (hr j).1 (by linarith [(hr j).2]),
      (div_le_one (by linarith [(hr j).2])).2 (by linarith [(hr j).2])⟩
    let yVec : Fin n → ℂ := fun i ↦ if i = j then 1 else (-qj : ℝ)
    have hy_mem : yVec ∈ Y' := by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, coordDotCLM_apply,
        ← add_sum_erase _ _ (mem_univ j), sum_congr rfl fun i hi ↦ show fc i * yVec i =
          ((r i * (-qj) : ℝ) : ℂ) by simp [fc, yVec, (mem_erase.mp hi).1], ← Complex.ofReal_sum,
        ← sum_mul, her j, show fc j * yVec j = (r j : ℂ) by simp [fc, yVec]]
      exact_mod_cast (show r j + (1 - r j) * -qj = 0 by
        dsimp [qj]; field_simp [(by linarith [(hr j).2] : 1 - r j ≠ 0)]; ring)
    have hy_norm : ‖yVec‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
      by_cases hi : i = j <;> simp [yVec, hi, Complex.norm_real, abs_of_pos hqj.1, hqj.2])
      (by simpa [yVec] using norm_le_pi_norm yVec j)
    have hle := (fDual j).le_opNorm ⟨yVec, hy_mem⟩
    change ‖fDual j ⟨yVec, hy_mem⟩‖ ≤ ‖fDual j‖ * ‖yVec‖ at hle
    rw [hy_norm, mul_one] at hle; simpa [fDual, yVec] using hle
  let β : Fin n → ℝ := fun j ↦ r j * w j
  have hβ_pos : ∀ j, 0 < β j := fun j ↦ mul_pos (hr j).1 (hw_pos j)
  have hnorming : ∀ j, fDual j (P₀ (xVec j)) = (‖P₀‖ : ℂ) := fun j ↦ by
    change (P₀ (xVec j) : Fin n → ℂ) j = (‖P₀‖ : ℂ)
    rw [linftyHyperplaneProj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hfx j,
      show xVec j j = 1 by simp [xVec], show wc j = (w j : ℂ) from rfl, hP₀_norm]
    exact_mod_cast (show 1 - (2 * r j - 1) * w j = 1 + lam by linarith [hw_id j])
  let T : Y' →L[ℂ] (Fin n → ℂ) := ∑ j : Fin n, (β j : ℂ) • rankOneOp (xVec j) (fDual j)
  have hinv : ∀ y : Y', (T y : Fin n → ℂ) ∈ Y' := fun y ↦ by
    have hy0 : ∑ j, (r j : ℂ) * (y : Fin n → ℂ) j = 0 := by
      have hy := y.2; rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, coordDotCLM_apply] at hy
    have hTy : (T y : Fin n → ℂ) = ∑ j, ((β j : ℂ) * (y : Fin n → ℂ) j) • xVec j := by
      simp only [T, sum_apply, FunLike.coe_smul, Pi.smul_apply, rankOneOp_apply, fDual,
        ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, ContinuousLinearMap.proj_apply]
      exact sum_congr rfl fun j _ ↦ by rw [smul_smul]
    have hterm : ∀ j, ((β j : ℂ) * (y : Fin n → ℂ) j) * coordDotCLM fc (xVec j) =
        -(lam : ℂ) * ((r j : ℂ) * (y : Fin n → ℂ) j) := fun j ↦ by
      rw [hfx j, mul_right_comm, show (β j : ℂ) * ((2 * r j - 1 : ℝ) : ℂ) =
        -(lam : ℂ) * (r j : ℂ) from by exact_mod_cast (show β j * (2 * r j - 1) = -lam * r j by
          have h1 : β j * (2 * r j - 1) = -(r j * (w j * (1 - 2 * r j))) := by dsimp [β]; ring
          rw [h1, hw_id j]; ring)]; ring
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, hTy, map_sum]
    simp_rw [map_smul, smul_eq_mul, hterm, ← mul_sum, hy0, mul_zero]
  have hP₀_min : IsMinimalProj Y' P₀ := by
    rw [isMinimalProj_def]; refine ⟨isLinearProj_linftyHyperplaneProj fc wc hwc, fun Q hQ ↦ ?_⟩
    have htr : LinearMap.trace ℂ Y' (LinearMap.codRestrict Y' T.toLinearMap hinv) = (‖P₀‖ : ℂ) :=
      trace_eq_norm_of_isChalmersMetcalfOperator (isLinearProj_linftyHyperplaneProj fc wc hwc)
        (isChalmersMetcalfOperator_iff.mpr ⟨n, β, xVec, fDual, by omega, hβ_pos, hrw_sum, hx_norm,
          hf_norm, hnorming, rfl, hinv⟩)
    have hT_Q : LinearMap.codRestrict Y' T.toLinearMap hinv =
        ∑ j, (β j : ℂ) • ((fDual j).toLinearMap.smulRight (Q (xVec j))) := by
      ext1 y; apply Subtype.ext; have hq := congrArg Subtype.val (hQ.apply ⟨T y, hinv y⟩)
      change (Q (T y : Fin n → ℂ) : Fin n → ℂ) = (T y : Fin n → ℂ) at hq
      change (T y : Fin n → ℂ) = _; rw [← hq]; dsimp only [T]
      simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, rankOneOp_apply,
        LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.smulRight_apply,
        ContinuousLinearMap.coe_coe, map_sum, map_smul, Submodule.coe_sum, Submodule.coe_smul]
    have heq : (‖P₀‖ : ℂ) = ∑ j, (β j : ℂ) * fDual j (Q (xVec j)) := by
      rw [← htr, hT_Q, map_sum]; refine sum_congr rfl fun j _ ↦ ?_
      rw [map_smul, LinearMap.trace_smulRight, smul_eq_mul]; rfl
    calc ‖P₀‖ = ‖(‖P₀‖ : ℂ)‖ := by rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
      _ = ‖∑ j, (β j : ℂ) * fDual j (Q (xVec j))‖ := by rw [heq]
      _ ≤ ∑ j, β j * ‖Q‖ := (norm_sum_le _ _).trans <| sum_le_sum fun j _ ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hβ_pos j).le]
          exact mul_le_mul_of_nonneg_left (((fDual j).le_opNorm _).trans <| by
            rw [hf_norm j, one_mul]; exact (Q.le_opNorm _).trans_eq (by rw [hx_norm j, mul_one]))
            (hβ_pos j).le
      _ = ‖Q‖ := by rw [← sum_mul, hrw_sum, one_mul]
  have hP₀_gt : 1 < ‖P₀‖ := by rw [hP₀_norm]; linarith
  have hcodim : Module.finrank ℂ (Fin n → ℂ) = Module.finrank ℂ Y' + 1 := by
    have hrng : LinearMap.range (coordDotCLM fc).toLinearMap = ⊤ := Submodule.eq_top_iff'.mpr
      fun c ↦ ⟨c • wc, by change coordDotCLM fc (c • wc) = c; simp [hwc]⟩
    have hs := LinearMap.finrank_range_add_finrank_ker (coordDotCLM fc).toLinearMap
    change Module.finrank ℂ (LinearMap.range (coordDotCLM fc).toLinearMap) +
      Module.finrank ℂ Y' = Module.finrank ℂ (Fin n → ℂ) at hs
    rw [hrng, finrank_top, Module.finrank_self ℂ] at hs; omega
  have hP₀_su2 : IsStronglyUniqueMinimalProj Y' 2 P₀ :=
    lemproj hcodim hP₀_min hP₀_gt β xVec fDual hβ_pos hrw_sum hx_norm hf_norm hnorming hinv
      fun ⟨y₀, hy₀_ne, hy₀_zero⟩ ↦ hy₀_ne (Subtype.ext (funext fun j ↦ hy₀_zero j))
  refine ⟨hP₀_min, hP₀_norm, fun Q hQ ↦ hP₀_su2.eq_of_isMinimalProj hQ, hP₀_su2, ?_⟩
  intro α hα hsu; by_cases hα1 : α < 1; · linarith [hsu.one_le]
  push Not at hα1; rw [isStronglyUniqueMinimalProj_def] at hsu; obtain ⟨ρ, hρ⟩ := hsu
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let u₀ : Fin n → ℝ := fun i ↦ if i = i₀ then r i₁ else if i = i₁ then -r i₀ else 0
  let u : Fin n → ℂ := fun i ↦ (u₀ i : ℂ)
  have hu₀_le : ∀ i, |u₀ i| ≤ 1 := fun i ↦ by
    by_cases hi0 : i = i₀
    · simp only [u₀, hi0, ↓reduceIte, abs_of_pos (hr i₁).1]; linarith [(hr i₁).2]
    · by_cases hi1 : i = i₁
      · subst hi1; simp only [u₀, hi₀₁.symm, ↓reduceIte, abs_neg, abs_of_pos (hr i₀).1]
        linarith [(hr i₀).2]
      · simp [u₀, hi0, hi1]
  have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le (hr i₁).1 <| le_of_eq_of_le
    (by simp [u, u₀, Complex.norm_real, abs_of_pos (hr i₁).1]) (norm_le_pi_norm u i₀)
  have hu_dot : coordDotCLM fc u = 0 := by
    have hsum_r : ∑ i, r i * u₀ i = 0 := by
      rw [← sum_subset (subset_univ ({i₀, i₁} : Finset (Fin n))) fun i _ hi ↦ by
        simp only [mem_insert, mem_singleton, not_or] at hi; simp [u₀, hi.1, hi.2], sum_pair hi₀₁]
      simp only [u₀, ↓reduceIte, hi₀₁.symm]; ring
    rw [coordDotCLM_apply, ← Complex.ofReal_zero, ← hsum_r, Complex.ofReal_sum]
    exact sum_congr rfl fun i _ ↦ by simp [fc, u]
  let Cj : Fin n → ℝ := fun j ↦ (1 - r j) / (2 * w j) + 1 / (2 * (1 - r j * w j))
  let C := univ.sup' univ_nonempty Cj
  have hC : 0 < C := lt_of_lt_of_le (add_pos (div_pos (by linarith [(hr i₀).2])
    (by linarith [hw_pos i₀])) (div_pos zero_lt_one (by linarith [h1rw_pos i₀])))
    (le_sup' Cj (mem_univ i₀))
  have hP₀_pos : 0 < ‖P₀‖ := by linarith
  let K := C / ‖P₀‖; have hK : 0 < K := div_pos hC hP₀_pos
  let M := 3 * ‖P₀‖ ^ α * K; have hM : 0 < M := by positivity
  have h2α : 0 < 2 - α := sub_pos.mpr hα
  let ρ' := ρ * ‖u‖ ^ α; have hρ' : 0 < ρ' := mul_pos hρ.pos (Real.rpow_pos_of_pos hu_pos α)
  let t := min 1 (min (1 / K) ((ρ' / (2 * M)) ^ (1 / (2 - α))))
  have ht : 0 < t := lt_min zero_lt_one (lt_min (div_pos zero_lt_one hK) (by positivity))
  let vt : Fin n → ℂ := fun j ↦ wc j + ((t : ℂ) * Complex.I) * u j
  have hvt : coordDotCLM fc vt = 1 := by
    rw [coordDotCLM_apply]; simp_rw [vt, mul_add, mul_left_comm (fc _)]
    rw [sum_add_distrib, ← mul_sum, ← coordDotCLM_apply, hwc, ← coordDotCLM_apply, hu_dot,
      mul_zero, add_zero]
  let Qt := linftyHyperplaneProj fc vt hvt
  have hQt_sub : t * ‖u‖ ≤ ‖Qt - P₀‖ := by
    let z₁ : Fin n → ℂ := fun _ ↦ 1
    have hz₁_n : ‖z₁‖ = 1 := le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2
      fun _ ↦ by simp [z₁]) (by simp [z₁])
    have hz₁_d : coordDotCLM fc z₁ = 1 := by simp [fc, z₁, ← Complex.ofReal_sum, hsum]
    have hval : ((Qt - P₀) z₁ : Fin n → ℂ) = (-((t : ℂ) * Complex.I)) • u := by
      ext j; change (Qt z₁ : Fin n → ℂ) j - (P₀ z₁ : Fin n → ℂ) j = _
      simp only [Qt, P₀, linftyHyperplaneProj_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        hz₁_d, vt]; ring
    calc t * ‖u‖ = ‖((Qt - P₀) z₁ : Fin n → ℂ)‖ := by rw [hval, norm_smul, norm_neg, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg ht.le, Complex.norm_I, mul_one]
      _ ≤ ‖Qt - P₀‖ := ((Qt - P₀).le_opNorm z₁).trans_eq (by rw [hz₁_n, mul_one])
  have hQt_norm : ‖Qt‖ ≤ ‖P₀‖ * (1 + K * t ^ 2) := by
    rw [norm_linftyHyperplaneProj hfc_sum hvt]; refine ciSup_le fun j ↦ ?_
    have hvt_n : ‖vt j‖ ≤ w j + t ^ 2 / (2 * w j) :=
      (show vt j = (w j : ℂ) + ((t * u₀ j : ℝ) : ℂ) * Complex.I by
        simp only [vt, wc, w, u]; push_cast; ring) ▸ norm_real_add_mul_I_le (hw_pos j) (hu₀_le j)
    have h1vt_n : ‖1 - fc j * vt j‖ ≤ (1 - r j * w j) + t ^ 2 / (2 * (1 - r j * w j)) := by
      rw [show 1 - fc j * vt j = ((1 - r j * w j : ℝ) : ℂ) +
          ((t * -(r j * u₀ j) : ℝ) : ℂ) * Complex.I by
        simp only [vt, fc, wc, w, u]; push_cast; ring]
      refine norm_real_add_mul_I_le (h1rw_pos j) ?_
      rw [abs_neg, abs_mul, abs_of_pos (hr j).1]; nlinarith [hu₀_le j, (hr j).1, (hr j).2]
    have hCj : (1 - r j) * (w j + t ^ 2 / (2 * w j)) +
        ((1 - r j * w j) + t ^ 2 / (2 * (1 - r j * w j))) = (1 + lam) + Cj j * t ^ 2 := by
      dsimp only [Cj]; linarith [hw_id j, show (1 - r j) * (t ^ 2 / (2 * w j)) +
        t ^ 2 / (2 * (1 - r j * w j)) = Cj j * t ^ 2 by dsimp only [Cj]; ring]
    have := mul_le_mul_of_nonneg_left hvt_n (by linarith [(hr j).2] : 0 ≤ 1 - r j)
    have := mul_le_mul_of_nonneg_right (le_sup' Cj (mem_univ j)) (sq_nonneg t)
    have : ‖P₀‖ + C * t ^ 2 = ‖P₀‖ * (1 + K * t ^ 2) := by dsimp only [K]; field_simp [hP₀_pos.ne']
    rw [hfc_norm j]; linarith
  have hKt : K * t ^ 2 ≤ 1 := by
    have : t ≤ 1 := min_le_left _ _
    have : K * t ≤ 1 := (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_left _ _)) hK.le).trans_eq (by field_simp [hK.ne'])
    nlinarith [ht]
  have hα0 : 0 < α := by linarith
  have hQtp : ‖Qt‖ ^ α ≤ ‖P₀‖ ^ α + M * t ^ 2 := by
    have h1 := Real.rpow_le_rpow_of_exponent_le
      (by linarith [mul_nonneg hK.le (sq_nonneg t)] : 1 ≤ 1 + K * t ^ 2) hα.le
    rw [Real.rpow_two] at h1
    calc ‖Qt‖ ^ α ≤ (‖P₀‖ * (1 + K * t ^ 2)) ^ α :=
          Real.rpow_le_rpow (norm_nonneg _) hQt_norm hα0.le
      _ = ‖P₀‖ ^ α * (1 + K * t ^ 2) ^ α := Real.mul_rpow (norm_nonneg _) (by positivity)
      _ ≤ ‖P₀‖ ^ α * (1 + 3 * K * t ^ 2) := mul_le_mul_of_nonneg_left
          (by nlinarith [mul_nonneg hK.le (sq_nonneg t)]) (Real.rpow_nonneg (norm_nonneg _) _)
      _ = ‖P₀‖ ^ α + M * t ^ 2 := by dsimp only [M]; ring
  have hlow : ‖P₀‖ ^ α + ρ' * t ^ α ≤ ‖Qt‖ ^ α := by
    have := hρ.le_of_isLinearProj (isLinearProj_linftyHyperplaneProj fc vt hvt)
    have := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg ht.le hu_pos.le)
      hQt_sub hα0.le) hρ.pos.le
    rw [Real.mul_rpow ht.le hu_pos.le] at this; dsimp only [ρ']; linarith
  have hrt : ρ' ≤ M * t ^ (2 - α) := le_of_mul_le_mul_right (by
    rw [mul_assoc M, ← Real.rpow_add ht, sub_add_cancel, Real.rpow_two]; linarith)
    (Real.rpow_pos_of_pos ht α)
  have htp : M * t ^ (2 - α) ≤ ρ' / 2 := (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow ht.le
    ((min_le_right _ _).trans (min_le_right _ _)) h2α.le).trans_eq <| by
      rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h2α.ne', Real.rpow_one])
    hM.le).trans_eq (by field_simp [hM.ne'])
  linarith

/-! ### General complex `ℓ_∞^n` hyperplane theorem (`twrlinfty`) -/

private theorem twrlinfty_transfer_of_eq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] {Y₁ Y₂ : Submodule 𝕜 X} (h : Y₁ = Y₂)
    {P₁ : X →L[𝕜] Y₁} (P₂ : X →L[𝕜] Y₂) (hP : ∀ x, (P₂ x : X) = (P₁ x : X)) :
    (IsMinimalProj Y₂ P₂ ↔ IsMinimalProj Y₁ P₁) ∧ (‖P₂‖ = ‖P₁‖) ∧
      ((∀ Q₂, IsMinimalProj Y₂ Q₂ → Q₂ = P₂) ↔ (∀ Q₁, IsMinimalProj Y₁ Q₁ → Q₁ = P₁)) ∧
      (∀ α : ℝ, IsStronglyUniqueMinimalProj Y₂ α P₂ ↔ IsStronglyUniqueMinimalProj Y₁ α P₁) := by
  subst h; have heq : P₂ = P₁ := ContinuousLinearMap.ext fun x ↦ Subtype.ext (hP x)
  subst heq; exact ⟨Iff.rfl, rfl, Iff.rfl, fun _ ↦ Iff.rfl⟩

/-- Complete minimal-projection characterization for `Y = ker (coordDotCLM f)` in `Fin n → ℂ`
with `∑ j, ‖f j‖ = 1` and `∀ j, 0 < ‖f j‖ < 1 / 2`: `linftyHyperplaneProj f
(linftyHyperplaneMinimalVec f)` is the unique minimal projection onto `Y`, has norm
`1 + linftyHyperplaneLambda f`, is `2`-strongly unique, and fails `α`-strong uniqueness for every
`α < 2`. -/
theorem twrlinfty_exists_unique {n : ℕ} {f : Fin n → ℂ}
    (hsum : ∑ j : Fin n, ‖f j‖ = 1) (hf : ∀ j : Fin n, 0 < ‖f j‖ ∧ ‖f j‖ < 1 / 2) :
    let Y := LinearMap.ker (coordDotCLM f).toLinearMap
    let P := linftyHyperplaneProj f (linftyHyperplaneMinimalVec f)
      (coordDotCLM_linftyHyperplaneMinimalVec hsum hf)
    IsMinimalProj Y P ∧ ‖P‖ = 1 + linftyHyperplaneLambda f ∧
      (∀ Q : (Fin n → ℂ) →L[ℂ] Y, IsMinimalProj Y Q → Q = P) ∧
      IsStronglyUniqueMinimalProj Y 2 P ∧
      ∀ α : ℝ, α < 2 → ¬ IsStronglyUniqueMinimalProj Y α P := by
  intro Y P; let r : Fin n → ℝ := fun j ↦ ‖f j‖
  obtain ⟨hwc, hP₀_min, hP₀_norm, hP₀_uniq, hP₀_su2, hP₀_not⟩ := twrlinfty_real_core hsum hf
  let fc : Fin n → ℂ := fun j ↦ (r j : ℂ); let Y' := LinearMap.ker (coordDotCLM fc).toLinearMap
  let wc : Fin n → ℂ := fun j ↦ ((linftyHyperplaneLambda fc / (1 - 2 * r j) : ℝ) : ℂ)
  let P₀ := linftyHyperplaneProj fc wc hwc
  have hlam_eq : linftyHyperplaneLambda fc = linftyHyperplaneLambda f := by
    rw [linftyHyperplaneLambda_def, linftyHyperplaneLambda_def]
    simp_rw [show ∀ j, ‖fc j‖ = ‖f j‖ from fun j ↦ by simp [fc, r, Complex.norm_real]]
  let a : Fin n → ℂ := fun j ↦ f j / (‖f j‖ : ℂ)
  have ha_norm : ∀ j, ‖a j‖ = 1 := fun j ↦ by
    have hpos : 0 < ‖f j‖ := (hf j).1; dsimp only [a]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
  let U := diagUnimodularLIE a ha_norm
  have hdot_U : ∀ z : Fin n → ℂ, coordDotCLM fc (U z) = coordDotCLM f z := fun z ↦ by
    rw [coordDotCLM_apply, coordDotCLM_apply]; refine sum_congr rfl fun j _ ↦ ?_
    simp only [fc, r, U, diagUnimodularLIE_apply, a]
    rw [← mul_assoc, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hf j).1.ne')]
  have hmap : Y'.map U.symm.toLinearEquiv.toLinearMap = Y := by
    ext z; simp only [Submodule.mem_map, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv, Y', Y, LinearMap.mem_ker, ContinuousLinearMap.coe_coe]
    exact ⟨fun ⟨w', hw', h⟩ ↦ h ▸ (by rw [← hdot_U (U.symm w'), U.apply_symm_apply]; exact hw'),
      fun hz ↦ ⟨U z, by rw [hdot_U]; exact hz, U.symm_apply_apply z⟩⟩
  let Q := conjProj U.symm Y' P₀
  have hPQ : ∀ z : Fin n → ℂ, (P z : Fin n → ℂ) = (Q z : Fin n → ℂ) := fun z ↦ by
    rw [linftyHyperplaneProj_apply]; change _ = U.symm (P₀ (U z) : Fin n → ℂ)
    rw [linftyHyperplaneProj_apply, map_sub, map_smul, hdot_U z, U.symm_apply_apply]; ext j
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, U, diagUnimodularLIE_symm_apply, a, wc,
      linftyHyperplaneMinimalVec_apply, hlam_eq]
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, ← Complex.star_def]; ring
  obtain ⟨hmin_iff, hnorm_eq, huniq_iff, hsu_iff⟩ := twrlinfty_transfer_of_eq hmap P hPQ
  refine ⟨hmin_iff.mpr ((isMinimalProj_conjProj_iff U.symm Y' P₀).mpr hP₀_min),
    by rw [hnorm_eq, norm_conjProj, hP₀_norm, hlam_eq],
    huniq_iff.mpr fun Q₁ hQ₁ ↦ by
      obtain ⟨R, rfl⟩ := exists_eq_conjProj U.symm Y' Q₁
      congr 1; exact hP₀_uniq R ((isMinimalProj_conjProj_iff U.symm Y' R).mp hQ₁),
    (hsu_iff 2).mpr ((isStronglyUniqueMinimalProj_conjProj_iff U.symm Y' 2 P₀).mpr hP₀_su2),
    fun α hα hsu ↦ hP₀_not α hα ((isStronglyUniqueMinimalProj_conjProj_iff U.symm Y' α P₀).mp
      ((hsu_iff α).mp hsu))⟩

/-- **Kobos–Lewicki hyperplane projection theorem**: for `f : Fin n → ℂ` with `∑ j, ‖f j‖ = 1`
and `0 < ‖f j‖ < 1 / 2` for all `j`, every minimal projection onto `Y = ker (coordDotCLM f)` is
`2`-strongly unique, and is not `α`-strongly unique for any `α < 2`. -/
theorem twrlinfty {n : ℕ} {f : Fin n → ℂ}
    (hsum : ∑ j : Fin n, ‖f j‖ = 1) (hf : ∀ j : Fin n, 0 < ‖f j‖ ∧ ‖f j‖ < 1 / 2)
    {P : (Fin n → ℂ) →L[ℂ] LinearMap.ker (coordDotCLM f).toLinearMap}
    (hP : IsMinimalProj (LinearMap.ker (coordDotCLM f).toLinearMap) P) :
    IsStronglyUniqueMinimalProj (LinearMap.ker (coordDotCLM f).toLinearMap) 2 P ∧
      ∀ α : ℝ, α < 2 →
        ¬ IsStronglyUniqueMinimalProj (LinearMap.ker (coordDotCLM f).toLinearMap) α P := by
  obtain ⟨_, _, huniq, hsu2, hnot⟩ := twrlinfty_exists_unique hsum hf
  rcases huniq P hP with rfl; exact ⟨hsu2, hnot⟩

end

end Papers.arxiv_2504_03542
