module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Brunello, Vsevolod Chestnov, Giulio
   Crisanti, Mathieu Giroux, Sid Smith, "Gravitational waveforms from restriction theory and
   rapid-decay homology", arXiv:2510.26874 (v1), https://arxiv.org/abs/2510.26874. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26874.BoundaryAndCompanion
public import Papers.arxiv_2510_26874.KinematicsAndAmplitude
public import Papers.arxiv_2510_26874.RestrictionTheory
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Soft Expansion of the Tree-Level Gravitational Waveform

Formalizes Section 5 (`Sections/Soft_expansion.tex:1-441`) of
`arXiv:2510.26874v1`: soft parametrization (`L19-42`), gauge normal form `G` and residue
`Ω₁^{(-1)}` (`L55-107`), hard region `λ = 0` (`L111-260`), soft region `λ = -2ε` (`L262-382`),
pole cancellation and soft coefficients `c₁, c₂, c₃` (`L384-439`), and Case-1 errata (`L70`,
`L213/L238`, `L246`, `L302`, `L368`).
-/

namespace Papers.arxiv_2510_26874

open Filter Matrix Polynomial
open scoped Topology

public section

private lemma fin3_vec {α : Type*} (a b c : α) :
    ![a, b, c] 0 = a ∧ ![a, b, c] 1 = b ∧ ![a, b, c] 2 = c := ⟨rfl, rfl, rfl⟩
private lemma fin4_vec {α : Type*} (a b c d : α) : ![a, b, c, d] 0 = a ∧
    ![a, b, c, d] 1 = b ∧ ![a, b, c, d] 2 = c ∧ ![a, b, c, d] 3 = d := ⟨rfl, rfl, rfl, rfl⟩
private lemma fin6_vec {α : Type*} (a b c d e f : α) : ![a, b, c, d, e, f] 0 = a ∧
    ![a, b, c, d, e, f] 1 = b ∧ ![a, b, c, d, e, f] 2 = c ∧ ![a, b, c, d, e, f] 3 = d ∧
    ![a, b, c, d, e, f] 4 = e ∧ ![a, b, c, d, e, f] 5 = f := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
private lemma forall_fin3 {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (i : Fin 3) :
    P i := by fin_cases i <;> assumption
private lemma forall_fin4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (i : Fin 4) : P i := by fin_cases i <;> assumption
private lemma forall_fin6 {P : Fin 6 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (i : Fin 6) : P i := by fin_cases i <;> assumption
private lemma vec3_ext {u v : Fin 3 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := funext (forall_fin3 h0 h1 h2)
private lemma vec6_ext {u v : Fin 6 → ℂ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2)
    (h3 : u 3 = v 3) (h4 : u 4 = v 4) (h5 : u 5 = v 5) : u = v :=
  funext (forall_fin6 h0 h1 h2 h3 h4 h5)
private lemma natAdd3_vals : Fin.natAdd 3 (0 : Fin 3) = 3 ∧ Fin.natAdd 3 (1 : Fin 3) = 4 ∧
    Fin.natAdd 3 (2 : Fin 3) = 5 := by decide
private lemma castAdd3_vals : Fin.castAdd 3 (0 : Fin 3) = 0 ∧ Fin.castAdd 3 (1 : Fin 3) = 1 ∧
    Fin.castAdd 3 (2 : Fin 3) = 2 := by decide

/-! ### 1. Soft Parametrization, Denominator `X`, and Chain Rule -/

/-- Soft variables `(z₁, z₂, z₃, z₄) = (ŵ₁, ŵ₂ / ŵ₁, γ, i b̂ · k / ŵ₁)` (`eq:soft_vars`, L21)
and inverse map `softVarsInv` (`L25`). -/
noncomputable def softVars (w₁ w₂ γ bk : ℂ) : Fin 4 → ℂ :=
  ![w₁, w₂ / w₁, γ, Complex.I * bk / w₁]
theorem softVars_def (w₁ w₂ γ bk : ℂ) :
    softVars w₁ w₂ γ bk = ![w₁, w₂ / w₁, γ, Complex.I * bk / w₁] := by unfold softVars; rfl
/-- Inverse map `(z₁, z₂, z₃, z₄) ↦ (z₁, z₁ z₂, z₃, -i z₁ z₄)` of `softVars` (`L25`). -/
def softVarsInv (z : Fin 4 → ℂ) : Fin 4 → ℂ := ![z 0, z 0 * z 1, z 2, -Complex.I * z 0 * z 3]
theorem softVarsInv_def (z : Fin 4 → ℂ) :
    softVarsInv z = ![z 0, z 0 * z 1, z 2, -Complex.I * z 0 * z 3] := by unfold softVarsInv; rfl

theorem softVarsInv_softVars {w₁ w₂ γ bk : ℂ} (hw₁ : w₁ ≠ 0) :
    softVarsInv (softVars w₁ w₂ γ bk) = ![w₁, w₂, γ, bk] := by
  rw [softVars_def, softVarsInv_def]; refine funext (forall_fin4 rfl ?_ rfl ?_) <;>
    simp only [fin4_vec]
  · exact mul_div_cancel₀ w₂ hw₁
  · field_simp [hw₁]; linear_combination -bk * Complex.I_mul_I

theorem softVars_softVarsInv {z : Fin 4 → ℂ} (hz₀ : z 0 ≠ 0) :
    let w := softVarsInv z; softVars (w 0) (w 1) (w 2) (w 3) = z := by
  dsimp only; rw [softVars_def, softVarsInv_def]; refine funext (forall_fin4 rfl ?_ rfl ?_) <;>
    simp only [fin4_vec]
  · exact mul_div_cancel_left₀ (z 1) hz₀
  · field_simp [hz₀]; linear_combination -(z 3) * Complex.I_mul_I

/-- Common denominator `X = 1 + z₂² - 2 z₂ z₃` (`L80`) and link to `k_⊥²` (`kPerp_normSq_eq`). -/
def softDenomX (z₂ z₃ : ℂ) : ℂ := 1 + z₂ ^ 2 - 2 * z₂ * z₃
theorem softDenomX_def (z₂ z₃ : ℂ) : softDenomX z₂ z₃ = 1 + z₂ ^ 2 - 2 * z₂ * z₃ := by
  unfold softDenomX; rfl
theorem softDenomX_eq_kPerp_normSq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : WaveformKinematics E) (hw₁ : K.wHat₁ ≠ 0) :
    (K.wHat₁ : ℂ) ^ 2 * softDenomX ((K.wHat₂ : ℂ) / K.wHat₁) K.gamma =
      (TauCeti.minkowskiNormSq (K.bMag • transversePart K.u₁ K.u₂ K.k) : ℂ) := by
  have hw₁_ne : (K.wHat₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₁
  rw [softDenomX_def, K.kPerp_normSq_eq]; push_cast; field_simp [hw₁_ne]

/-- Jacobian matrix `∂(softVarsInv z)_a / ∂z_i` and determinant `-i z₁²` (`L31-35`). -/
def softVarsInvJacobian (z : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of ![![1, 0, 0, 0], ![z 1, z 0, 0, 0], ![0, 0, 1, 0],
    ![-Complex.I * z 3, 0, 0, -Complex.I * z 0]]
theorem softVarsInvJacobian_det (z : Fin 4 → ℂ) :
    (softVarsInvJacobian z).det = -Complex.I * z 0 ^ 2 := by
  have htri : (softVarsInvJacobian z).IsLowerTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | rfl
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_four]
  simp only [softVarsInvJacobian, Matrix.of_apply, fin4_vec]; ring

theorem hasFDerivAt_softVarsInv (z : Fin 4 → ℂ) :
    HasFDerivAt softVarsInv (Matrix.toLin' (softVarsInvJacobian z)).toContinuousLinearMap z := by
  have hp : ∀ k : Fin 4, HasFDerivAt (fun w : Fin 4 → ℂ ↦ w k)
      (ContinuousLinearMap.proj k : (Fin 4 → ℂ) →L[ℂ] ℂ) z := fun k ↦ hasFDerivAt_apply k z
  rw [hasFDerivAt_pi']; refine forall_fin4 ((hp 0).congr_fderiv ?_)
    (((hp 0).mul (hp 1)).congr_fderiv ?_) ((hp 2).congr_fderiv ?_)
    ((((hp 0).const_mul (-Complex.I)).mul (hp 3)).congr_fderiv ?_)
  all_goals (ext h; simp [softVarsInvJacobian, dotProduct, Fin.sum_univ_four, fin4_vec])
  all_goals ring

/-- Chain-rule pullback of `∂_a J = Ω_a · J` to `z`-coordinates (`L31-35`). -/
theorem hasDerivAt_comp_softVarsInv_update {ν : ℕ} {J : (Fin 4 → ℂ) → Fin ν → ℂ}
    {dJ : (Fin 4 → ℂ) →L[ℂ] (Fin ν → ℂ)} {Ω : Fin 4 → Matrix (Fin ν) (Fin ν) ℂ}
    {z : Fin 4 → ℂ} (hJ : HasFDerivAt J dJ (softVarsInv z))
    (hpde : ∀ a : Fin 4, dJ (Pi.single a 1) = Ω a *ᵥ J (softVarsInv z)) (i : Fin 4) :
    HasDerivAt (fun t : ℂ ↦ J (softVarsInv (Function.update z i t)))
      ((∑ a : Fin 4, softVarsInvJacobian z a i • Ω a) *ᵥ J (softVarsInv z)) (z i) := by
  have hupd : HasDerivAt (fun t : ℂ ↦ Function.update z i t) (Pi.single i (1 : ℂ)) (z i) := by
    rw [hasDerivAt_pi]; intro k; rcases eq_or_ne k i with rfl | hk
    · exact ((hasDerivAt_id (z k)).congr_of_eventuallyEq (Eventually.of_forall fun t ↦
        Function.update_self k t z)).congr_deriv (by simp)
    · simpa [Function.update_of_ne hk, Pi.single_eq_of_ne hk] using hasDerivAt_const (z i) (z k)
  have hJF : HasFDerivAt (fun w ↦ J (softVarsInv w))
      (dJ.comp (Matrix.toLin' (softVarsInvJacobian z)).toContinuousLinearMap)
      (Function.update z i (z i)) := by
    rw [Function.update_eq_self]; exact hJ.comp z (hasFDerivAt_softVarsInv z)
  refine (hJF.comp_hasDerivAt (z i) hupd).congr_deriv ?_
  have hmat : (Matrix.toLin' (softVarsInvJacobian z)).toContinuousLinearMap (Pi.single i 1) =
      ∑ a : Fin 4, softVarsInvJacobian z a i • Pi.single a (1 : ℂ) := by
    ext k; simp [Matrix.toLin'_apply, Matrix.mulVec_single, Finset.sum_apply, Pi.smul_apply,
      Pi.single_apply]
  simp only [ContinuousLinearMap.comp_apply, hmat, map_sum, map_smul, hpde,
    ← Matrix.smul_mulVec, ← Matrix.sum_mulVec]

/-! ### 2. Soft Gauge Transformation and Residue Matrix `Ω₁^{(-1)}` -/

/-- Soft-limit gauge transformation `G` and inverse `G⁻¹` (`eq:gauge_soft`, L57-64). -/
noncomputable def softGaugeG (z₁ z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![0, 0, 0, 0, -2 * X / z₄, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1],
    ![0, 1, 0, 0, 0, 0], ![1 / (z₁ * (1 + 2 * eps)), 0, 0, 1 / z₁ ^ 2, 1 / z₁, 0],
    ![1 / z₁, 0, 0, 0, 1 / z₁, 0]]
/-- Explicit inverse `G⁻¹` of the soft-limit gauge matrix `softGaugeG` (`L57-64`). -/
noncomputable def softGaugeGInv (z₁ z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![z₄ / (2 * X), 0, 0, 0, 0, z₁], ![0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 0, 0],
    ![eps * z₁ * z₄ / (X * (1 + 2 * eps)), 0, 0, 0, z₁ ^ 2, -z₁ ^ 2 / (1 + 2 * eps)],
    ![-z₄ / (2 * X), 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]]

theorem softGaugeG_mul_inv {z₁ z₂ z₃ z₄ eps : ℂ} (hz₁ : z₁ ≠ 0)
    (hX : softDenomX z₂ z₃ ≠ 0) (hz₄ : z₄ ≠ 0) (heps : 1 + 2 * eps ≠ 0) :
    softGaugeG z₁ z₂ z₃ z₄ eps * softGaugeGInv z₁ z₂ z₃ z₄ eps = 1 := by
  refine Matrix.ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [softGaugeG, softGaugeGInv, Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte, fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
  all_goals field_simp [hz₁, hX, hz₄, heps]
  all_goals ring1

theorem softGaugeGInv_mul {z₁ z₂ z₃ z₄ eps : ℂ} (hz₁ : z₁ ≠ 0)
    (hX : softDenomX z₂ z₃ ≠ 0) (hz₄ : z₄ ≠ 0) (heps : 1 + 2 * eps ≠ 0) :
    softGaugeGInv z₁ z₂ z₃ z₄ eps * softGaugeG z₁ z₂ z₃ z₄ eps = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (softGaugeG_mul_inv hz₁ hX hz₄ heps)

/-- Residue matrix `Ω₁^{(-1)}` (`L69-76`, restoring `0` at `(0, 2)`) and printed 5-col row 0. -/
noncomputable def softResidueOm1 (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![0, z₄ / (2 * X), 0, 2 * eps * z₂ * z₄ * (z₃ - z₂) / X, 0, -eps * z₄ / X],
    ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, -2 * eps, 0, 0],
    ![0, 0, -z₄ / (2 * X), 0, -2 * eps, 0], ![0, 1, 0, 0, 0, -2 * eps]]
/-- Printed five-column row 0 of `Ω₁^{(-1)}` (`Soft_expansion.tex:70`, Case-1 erratum). -/
noncomputable def softResidueOm1PrintedRow0 (z₂ z₃ z₄ eps : ℂ) : Fin 5 → ℂ :=
  let X := softDenomX z₂ z₃
  ![0, z₄ / (2 * X), 2 * eps * z₂ * z₄ * (z₃ - z₂) / X, 0, -eps * z₄ / X]

theorem softResidueOm1_minpoly (z₂ z₃ z₄ eps : ℂ) :
    softResidueOm1 z₂ z₃ z₄ eps * (softResidueOm1 z₂ z₃ z₄ eps + (2 * eps) • 1) = 0 := by
  refine Matrix.ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [softResidueOm1, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.reduceEq, ↓reduceIte, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_six,
      Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
  all_goals ring1

/-- **Case-1 erratum at `Soft_expansion.tex:70`**: inserting `0` at position `k : Fin 6` in the
printed 5-column row 0 satisfies `A (A + 2ε I₆) = 0` and annihilates `ker(R^{(0)})` iff `k = 2`. -/
theorem softResidueOm1_printed_five_col_erratum {z₂ z₃ z₄ eps : ℂ}
    (hX : softDenomX z₂ z₃ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₂₃ : z₃ - z₂ ≠ 0)
    (hz₄ : z₄ ≠ 0) (heps : eps ≠ 0) (k : Fin 6) :
    let row : Fin 6 → ℂ := fun j ↦
      if h : (j : ℕ) < k then softResidueOm1PrintedRow0 z₂ z₃ z₄ eps ⟨j, by omega⟩
      else if (j : ℕ) = k then 0
      else softResidueOm1PrintedRow0 z₂ z₃ z₄ eps ⟨j - 1, by omega⟩
    let A : Matrix (Fin 6) (Fin 6) ℂ :=
      Matrix.of fun i j ↦ if i = 0 then row j else softResidueOm1 z₂ z₃ z₄ eps i j
    (A * (A + (2 * eps) • 1) = 0 ∧ A *ᵥ ![0, 2 * eps, 0, 0, 0, 1] = 0 ∧
      A *ᵥ ![0, 0, -4 * eps * softDenomX z₂ z₃ / z₄, 0, 1, 0] = 0) ↔ k = 2 := by
  intro row A; refine ⟨fun ⟨_, h1, h2⟩ ↦ ?_, fun hk ↦ ?_⟩
  · replace h1 := congrFun h1 0; replace h2 := congrFun h2 0
    simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply, ↓reduceIte,
      fin6_vec, Pi.zero_apply] at h1 h2
    have h01 : -(eps * z₄ / softDenomX z₂ z₃) ≠ 0 :=
      neg_ne_zero.mpr (div_ne_zero (mul_ne_zero heps hz₄) hX)
    have h34 : 2 * eps * z₂ * z₄ * (z₃ - z₂) / softDenomX z₂ z₃ *
        (-4 * eps * softDenomX z₂ z₃ / z₄) ≠ 0 := by
      rw [show 2 * eps * z₂ * z₄ * (z₃ - z₂) / softDenomX z₂ z₃ *
          (-4 * eps * softDenomX z₂ z₃ / z₄) = -8 * eps ^ 2 * z₂ * (z₃ - z₂) by
        field_simp [hX, hz₄]; ring1]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 heps)) hz₂) hz₂₃
    have h5 : z₄ / (2 * softDenomX z₂ z₃) * (2 * eps) ≠ 0 := by
      rw [show z₄ / (2 * softDenomX z₂ z₃) * (2 * eps) = eps * z₄ / softDenomX z₂ z₃ by
        field_simp [hX]]
      exact div_ne_zero (mul_ne_zero heps hz₄) hX
    fin_cases k <;> dsimp [row, softResidueOm1PrintedRow0] at h1 h2 <;>
      simp only [mul_zero, zero_mul, add_zero, zero_add] at h1 h2
    · exact absurd (by linear_combination h1) h01
    · exact absurd (by linear_combination h1) h01
    · rfl
    · exact absurd (by linear_combination h2) h34
    · exact absurd (by linear_combination h2) h34
    · exact absurd (by linear_combination h1) h5
  · subst hk
    have hA : A = softResidueOm1 z₂ z₃ z₄ eps := by
      refine Matrix.ext (forall_fin6 (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) ?_ ?_ ?_ ?_ ?_) <;>
        simp [A, row, softResidueOm1, softResidueOm1PrintedRow0]
    rw [hA]; refine ⟨softResidueOm1_minpoly z₂ z₃ z₄ eps, ?_, ?_⟩ <;>
      refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softResidueOm1, Matrix.mulVec, dotProduct,
        Fin.sum_univ_six, Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero, zero_add,
        Pi.zero_apply]
    all_goals first | ring1 | (field_simp [hX, hz₄]; ring1)

theorem softResidueOm1_trace (z₂ z₃ z₄ eps : ℂ) :
    Matrix.trace (softResidueOm1 z₂ z₃ z₄ eps) = -6 * eps := by
  simp only [softResidueOm1, Matrix.trace, Matrix.diag_apply, Fin.sum_univ_six, Matrix.of_apply,
    fin6_vec]; ring

theorem softResidueOm1_charpoly (z₂ z₃ z₄ eps : ℂ) :
    (softResidueOm1 z₂ z₃ z₄ eps).charpoly =
      Polynomial.X ^ 3 * (Polynomial.X + Polynomial.C (2 * eps)) ^ 3 := by
  rw [Matrix.charpoly, Matrix.charmatrix]
  let e : Fin 6 ≃ Fin 6 := Equiv.addLeft (1 : Fin 6)
  have he : e 0 = 1 ∧ e 1 = 2 ∧ e 2 = 3 ∧ e 3 = 4 ∧ e 4 = 5 ∧ e 5 = 0 := by decide
  rw [← Matrix.det_reindex_self e.symm]
  have htri : (Matrix.reindex e.symm e.symm (Matrix.scalar (Fin 6) Polynomial.X -
      Polynomial.C.mapMatrix (softResidueOm1 z₂ z₃ z₄ eps))).IsLowerTriangular := by
    intro i j hij; fin_cases i <;> fin_cases j <;>
      first | exact absurd hij (by decide) |
        simp [he, softResidueOm1, Matrix.scalar_apply, fin6_vec]
  rw [Matrix.det_of_isLowerTriangular _ htri, Fin.prod_univ_six]
  simp [he, softResidueOm1, Matrix.scalar_apply, fin6_vec]; ring

private lemma shifted_residue_det (z₂ z₃ z₄ eps lam : ℂ) :
    (lam • (1 : Matrix (Fin 6) (Fin 6) ℂ) - softResidueOm1 z₂ z₃ z₄ eps).det =
      lam ^ 3 * (lam + 2 * eps) ^ 3 := by
  have hchar := congrArg (Polynomial.eval lam) (softResidueOm1_charpoly z₂ z₃ z₄ eps)
  have hev : (softResidueOm1 z₂ z₃ z₄ eps).charpoly.eval lam =
      (lam • (1 : Matrix (Fin 6) (Fin 6) ℂ) - softResidueOm1 z₂ z₃ z₄ eps).det := by
    rw [Matrix.charpoly, Matrix.charmatrix, ← Polynomial.coe_evalRingHom, RingHom.map_det]
    congr 1; ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hev] at hchar; simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C] using hchar

private lemma conj_and_gaugeTransformedConn {M MInv Ω W : Matrix (Fin 6) (Fin 6) ℂ}
    (hM_inv : M * MInv = 1) (hMinv_mul : MInv * M = 1) (hcomm : M * Ω = W * M) :
    M * Ω * MInv = W ∧ gaugeTransformedConn M⁻¹ 0 Ω = W := by
  have hconj : M * Ω * MInv = W := by rw [hcomm, Matrix.mul_assoc, hM_inv, Matrix.mul_one]
  have hgt := gaugeTransformedConn_inv_eq (Matrix.isUnit_det_of_left_inverse hMinv_mul) 0 Ω
  simp only [Matrix.mul_zero, Matrix.zero_mul, neg_zero, zero_add] at hgt
  exact ⟨hconj, by rw [hgt, Matrix.inv_eq_right_inv hM_inv, hconj]⟩

/-! ### 3. Hard Region (`λ = 0`) and Errata at `L213, L238, L246` -/

/-- Rational rotation `M^{(0)}` and inverse `(M^{(0)})⁻¹` (`Soft_expansion.tex:118-153`). -/
noncomputable def softHardRotM0 (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![0, 2 * eps, 0, 0, 0, 1], ![0, 0, -4 * eps * X / z₄, 0, 1, 0],
    ![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, -2 * eps],
    ![0, 0, 1, 0, 4 * eps * X / z₄, 0], ![0, 0, 0, 1, 0, 0]]
/-- Explicit inverse `(M^{(0)})⁻¹` of `softHardRotM0` (`Soft_expansion.tex:140-153`). -/
noncomputable def softHardRotM0Inv (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃; let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
  Matrix.of ![![0, 0, 1, 0, 0, 0], ![2 * eps / d1, 0, 0, 1 / d1, 0, 0],
    ![0, -4 * eps * X * z₄ / d2, 0, 0, z₄ ^ 2 / d2, 0], ![0, 0, 0, 0, 0, 1],
    ![0, z₄ ^ 2 / d2, 0, 0, 4 * eps * X * z₄ / d2, 0], ![1 / d1, 0, 0, -2 * eps / d1, 0, 0]]

private lemma softHard_denoms_ne {X z₄ eps : ℂ} (h1 : 1 + 4 * eps ^ 2 ≠ 0)
    (h2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 ≠ 0) :
    (1 + eps ^ 2 * 4 ≠ 0) ∧ (z₄ ^ 2 + eps ^ 2 * X ^ 2 * 16 ≠ 0) ∧
      (z₄ ^ 2 + X ^ 2 * eps ^ 2 * 16 ≠ 0) :=
  ⟨by rwa [mul_comm], by convert h2 using 1; ring, by convert h2 using 1; ring⟩

theorem softHardRotM0_mul_inv {z₂ z₃ z₄ eps : ℂ} (hz₄ : z₄ ≠ 0)
    (h1 : 1 + 4 * eps ^ 2 ≠ 0) (h2 : z₄ ^ 2 + 16 * eps ^ 2 * softDenomX z₂ z₃ ^ 2 ≠ 0) :
    softHardRotM0 z₂ z₃ z₄ eps * softHardRotM0Inv z₂ z₃ z₄ eps = 1 := by
  rcases softHard_denoms_ne h1 h2 with ⟨hd1, hd2a, hd2b⟩
  refine Matrix.ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [softHardRotM0, softHardRotM0Inv, Matrix.mul_apply, Fin.sum_univ_six,
      Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, fin6_vec, mul_zero, zero_mul,
      add_zero, zero_add]
  all_goals field_simp [hz₄, h1, h2, hd1, hd2a, hd2b]
  all_goals ring1

theorem softHardRotM0Inv_mul {z₂ z₃ z₄ eps : ℂ} (hz₄ : z₄ ≠ 0)
    (h1 : 1 + 4 * eps ^ 2 ≠ 0) (h2 : z₄ ^ 2 + 16 * eps ^ 2 * softDenomX z₂ z₃ ^ 2 ≠ 0) :
    softHardRotM0Inv z₂ z₃ z₄ eps * softHardRotM0 z₂ z₃ z₄ eps = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (softHardRotM0_mul_inv hz₄ h1 h2)

theorem softHardRotM0_conj_softResidueOm1 {z₂ z₃ z₄ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (h1 : 1 + 4 * eps ^ 2 ≠ 0)
    (h2 : z₄ ^ 2 + 16 * eps ^ 2 * softDenomX z₂ z₃ ^ 2 ≠ 0) :
    let X := softDenomX z₂ z₃
    let W := Matrix.of ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -z₄ / (2 * X), 0],
      ![0, 0, 0, z₄ / (2 * X), 0, 2 * eps * z₂ * z₄ * (z₃ - z₂) / X],
      ![0, 0, 0, -2 * eps, 0, 0], ![0, 0, 0, 0, -2 * eps, 0], ![0, 0, 0, 0, 0, -2 * eps]]
    softHardRotM0 z₂ z₃ z₄ eps * softResidueOm1 z₂ z₃ z₄ eps *
        softHardRotM0Inv z₂ z₃ z₄ eps = W ∧
      gaugeTransformedConn (softHardRotM0 z₂ z₃ z₄ eps)⁻¹ 0
        (softResidueOm1 z₂ z₃ z₄ eps) = W := by
  intro X W; dsimp only [X, W]; clear X W
  refine conj_and_gaugeTransformedConn (softHardRotM0_mul_inv hz₄ h1 h2)
    (softHardRotM0Inv_mul hz₄ h1 h2) ?_
  refine Matrix.ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [softHardRotM0, softResidueOm1, Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply,
      fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
  all_goals first | ring1 | (field_simp [hX, hz₄]; ring1)

/-- Left-factor matrix `C^{(0)}` in `R^{(0)} = C^{(0)} (0 ⋅ I - Ω₁^{(-1)})`
(`Soft_expansion.tex:156-165`). -/
noncomputable def softHardFactorC0 (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 3) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 2 * X / z₄, 0],
    ![0, 0, 0, (2 * eps)⁻¹, 0, 0]]

/-- Hard-sector subsystem reduction via `RestrictionTheory.eigenspace_restriction_subsystem`
(`Soft_expansion.tex:156-185`). -/
theorem softHard_eigenspace_restriction {z₂ z₃ z₄ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (heps : eps ≠ 0) (h1 : 1 + 4 * eps ^ 2 ≠ 0)
    (h2 : z₄ ^ 2 + 16 * eps ^ 2 * softDenomX z₂ z₃ ^ 2 ≠ 0)
    {dM Ωᵢ₀ dΩ₁_res : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℂ} {dC : Matrix (Fin 3) (Fin (3 + 3)) ℂ}
    (hdR : bottomRows (N := 3) (r := 3) dM =
        dC * ((0 : ℂ) • 1 - softResidueOm1 z₂ z₃ z₄ eps) -
        softHardFactorC0 z₂ z₃ z₄ eps * dΩ₁_res)
    (hint : dΩ₁_res + (softResidueOm1 z₂ z₃ z₄ eps * Ωᵢ₀ - Ωᵢ₀ * softResidueOm1 z₂ z₃ z₄ eps) = 0)
    {J₀ : Fin (3 + 3) → ℂ} (hJ₀ : ((0 : ℂ) • 1 - softResidueOm1 z₂ z₃ z₄ eps) *ᵥ J₀ = 0) :
    let M : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℂ := softHardRotM0 z₂ z₃ z₄ eps; let F₀ := M *ᵥ J₀
    (∀ a : Fin 3, F₀ (Fin.natAdd 3 a) = 0) ∧
      (∀ a : Fin 3, (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F₀) (Fin.natAdd 3 a) = 0) ∧
      topVec (N := 3) (r := 3) (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F₀) =
        topLeftBlock (N := 3) (r := 3) ((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ
          topVec (N := 3) (r := 3) F₀ ∧ M⁻¹ *ᵥ F₀ = J₀ := by
  have hM_inv : IsUnit (softHardRotM0 z₂ z₃ z₄ eps).det :=
    Matrix.isUnit_det_of_left_inverse (softHardRotM0Inv_mul hz₄ h1 h2)
  have hR : bottomRows (N := 3) (r := 3) (softHardRotM0 z₂ z₃ z₄ eps) =
      softHardFactorC0 z₂ z₃ z₄ eps * ((0 : ℂ) • 1 - softResidueOm1 z₂ z₃ z₄ eps) := by
    refine Matrix.ext (forall_fin3 ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [bottomRows_apply, natAdd3_vals, softHardRotM0, softHardFactorC0, softResidueOm1,
        Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, fin3_vec, fin6_vec, zero_mul, add_zero, zero_add]
    all_goals field_simp [hX, hz₄, heps]
    all_goals ring1
  have hker : ∀ v : Fin 6 → ℂ,
      bottomRows (N := 3) (r := 3) (softHardRotM0 z₂ z₃ z₄ eps) *ᵥ v = 0 ↔
        ((0 : ℂ) • 1 - softResidueOm1 z₂ z₃ z₄ eps) *ᵥ v = 0 := by
    intro v; refine ⟨fun hv ↦ ?_, fun hv ↦ by
      rw [hR, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
    simp only [bottomRows_apply, natAdd3_vals, castAdd3_vals, softHardRotM0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_add, Fin.sum_univ_three, Matrix.of_apply, fin6_vec,
      Pi.zero_apply] at h0 h1 h2
    have hv1 : v 1 = 2 * eps * v 5 := by linear_combination h0
    have hv2 : v 2 = -(4 * eps * softDenomX z₂ z₃ / z₄ * v 4) := by linear_combination h1
    have hv3 : v 3 = 0 := by linear_combination h2
    refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softResidueOm1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, fin6_vec, Pi.zero_apply, hv1, hv2, hv3]
    all_goals field_simp [hX, hz₄]
    all_goals ring1
  exact eigenspace_restriction_subsystem (N := 3) (r := 3) hM_inv rfl rfl hR hdR hker hint hJ₀

/-- Hard-sector `3×3` matrices `Ω₂, Ω₃, Ω₄^{(3×3)}` (`L190-204`) and leading `F₀` (`L238-242`). -/
noncomputable def softHardOmega2 (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let X := softDenomX z₂ z₃; let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
  Matrix.of ![![0, 0, 0], ![0, 2 * (z₃ - z₂) * (z₄ ^ 2 - 16 * eps ^ 2 * X ^ 2) / (X * d2), 0],
    ![(1 + 2 * eps) * (z₃ - z₂) * z₄ / (2 * d1 * X * (X - z₄ ^ 2)),
      2 * eps * (z₃ - z₂) * z₄ ^ 2 / (X * d2),
      (z₃ - z₂) * (X - 2 * (1 + eps) * z₄ ^ 2) / (X * (X - z₄ ^ 2))]]
/-- Hard-sector `3 × 3` connection matrix `Ω₃^{(3×3)}` in `z₃` (`Soft_expansion.tex:195-199`). -/
noncomputable def softHardOmega3 (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let X := softDenomX z₂ z₃; let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
  Matrix.of ![![0, 0, 0], ![0, 2 * z₂ * (z₄ ^ 2 - 16 * eps ^ 2 * X ^ 2) / (X * d2), 0],
    ![(1 + 2 * eps) * z₂ * z₄ / (2 * d1 * X * (X - z₄ ^ 2)), 2 * eps * z₂ * z₄ ^ 2 / (X * d2),
      z₂ * (X - 2 * (1 + eps) * z₄ ^ 2) / (X * (X - z₄ ^ 2))]]
/-- Hard-sector `3 × 3` connection matrix `Ω₄^{(3×3)}` in `z₄` (`Soft_expansion.tex:200-204`). -/
noncomputable def softHardOmega4 (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let X := softDenomX z₂ z₃; let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
  Matrix.of ![![0, 0, 0], ![0, (z₄ ^ 2 - 16 * eps ^ 2 * X ^ 2) / (z₄ * d2), 0],
    ![(1 + 2 * eps) / (2 * d1 * (X - z₄ ^ 2)), 2 * eps * z₄ / d2,
      -(1 + 2 * eps) * z₄ / (X - z₄ ^ 2)]]
/-- Leading hard-region vector `F₀^{(0)} = (1, -z₄/(2X), z₄/(2X))` (`Soft_expansion.tex:238-242`).
-/
noncomputable def softHardF0 (z₂ z₃ z₄ : ℂ) : Fin 3 → ℂ :=
  ![1, -z₄ / (2 * softDenomX z₂ z₃), z₄ / (2 * softDenomX z₂ z₃)]

private lemma hasDerivAt_softHardF0_all {z₂ z₃ z₄ : ℂ} (hX : softDenomX z₂ z₃ ≠ 0) :
    HasDerivAt (fun t ↦ softHardF0 t z₃ z₄)
        ![0, -(z₃ - z₂) * z₄ / softDenomX z₂ z₃ ^ 2, (z₃ - z₂) * z₄ / softDenomX z₂ z₃ ^ 2] z₂ ∧
      HasDerivAt (fun t ↦ softHardF0 z₂ t z₄)
        ![0, -z₂ * z₄ / softDenomX z₂ z₃ ^ 2, z₂ * z₄ / softDenomX z₂ z₃ ^ 2] z₃ ∧
      HasDerivAt (fun t ↦ softHardF0 z₂ z₃ t)
        ![0, -1 / (2 * softDenomX z₂ z₃), 1 / (2 * softDenomX z₂ z₃)] z₄ := by
  have hX2 : HasDerivAt (fun t ↦ 2 * softDenomX t z₃) (-4 * (z₃ - z₂)) z₂ := by
    simpa [softDenomX_def] using ((((hasDerivAt_const z₂ (1 : ℂ)).add
      ((hasDerivAt_id z₂).pow 2)).sub (((hasDerivAt_id z₂).const_mul 2).mul_const z₃)).const_mul
      2).congr_deriv (by dsimp; ring)
  have hX3 : HasDerivAt (fun t ↦ 2 * softDenomX z₂ t) (-4 * z₂) z₃ := by
    simpa [softDenomX_def] using (((hasDerivAt_const z₃ (1 + z₂ ^ 2)).sub
      ((hasDerivAt_id z₃).const_mul (2 * z₂))).const_mul 2).congr_deriv (by ring)
  have d2 : HasDerivAt (fun t ↦ z₄ / (2 * softDenomX t z₃))
      ((z₃ - z₂) * z₄ / softDenomX z₂ z₃ ^ 2) z₂ :=
    ((hasDerivAt_const _ _).div hX2 (mul_ne_zero two_ne_zero hX)).congr_deriv
      (by field_simp [hX]; ring1)
  have d3 : HasDerivAt (fun t ↦ z₄ / (2 * softDenomX z₂ t))
      (z₂ * z₄ / softDenomX z₂ z₃ ^ 2) z₃ :=
    ((hasDerivAt_const _ _).div hX3 (mul_ne_zero two_ne_zero hX)).congr_deriv
      (by field_simp [hX]; ring1)
  refine ⟨hasDerivAt_pi.mpr (forall_fin3 (hasDerivAt_const z₂ 1) ?_ d2),
      hasDerivAt_pi.mpr (forall_fin3 (hasDerivAt_const z₃ 1) ?_ d3),
      hasDerivAt_pi.mpr (forall_fin3 (hasDerivAt_const z₄ 1)
        (((hasDerivAt_id z₄).neg.div_const _).congr_deriv (by rw [neg_div]; rfl))
        ((hasDerivAt_id z₄).div_const _))⟩
  · exact (d2.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ neg_div _ _)).congr_deriv
      (by simp only [fin3_vec]; ring)
  · exact (d3.neg.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ neg_div _ _)).congr_deriv
      (by simp only [fin3_vec]; ring)

/-- Exact `ε = 0` PDE verification and `O(ε²)` residual of `softHardF0` (`L189-245`). -/
theorem softHardF0_solves_eps_zero {z₂ z₃ z₄ : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hXz₄ : softDenomX z₂ z₃ - z₄ ^ 2 ≠ 0) :
    HasDerivAt (fun t ↦ softHardF0 t z₃ z₄)
        (softHardOmega2 z₂ z₃ z₄ 0 *ᵥ softHardF0 z₂ z₃ z₄) z₂ ∧
      HasDerivAt (fun t ↦ softHardF0 z₂ t z₄)
        (softHardOmega3 z₂ z₃ z₄ 0 *ᵥ softHardF0 z₂ z₃ z₄) z₃ ∧
      HasDerivAt (fun t ↦ softHardF0 z₂ z₃ t)
        (softHardOmega4 z₂ z₃ z₄ 0 *ᵥ softHardF0 z₂ z₃ z₄) z₄ := by
  rcases hasDerivAt_softHardF0_all hX (z₄ := z₄) with ⟨h2, h3, h4⟩
  refine ⟨h2.congr_deriv ?_, h3.congr_deriv ?_, h4.congr_deriv ?_⟩ <;> refine vec3_ext ?_ ?_ ?_ <;>
    simp only [softHardOmega2, softHardOmega3, softHardOmega4, softHardF0, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three, Matrix.of_apply, fin3_vec]
  all_goals field_simp [hX, hz₄, hXz₄]
  all_goals ring1

private lemma softHard_res_comp3 {X z₄ eps : ℂ} (hX : X ≠ 0) (hXz₄ : X - z₄ ^ 2 ≠ 0)
    (h1 : 1 + 4 * eps ^ 2 ≠ 0) (h2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 ≠ 0) :
    let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
    1 / X - ((1 + 2 * eps) / (2 * d1 * (X - z₄ ^ 2)) - eps * z₄ ^ 2 / (X * d2) +
        (X - 2 * (1 + eps) * z₄ ^ 2) / (2 * X * (X - z₄ ^ 2))) =
      eps ^ 2 * (2 * (X + 2 * eps * z₄ ^ 2) / (X * d1 * (X - z₄ ^ 2)) +
        4 * eps * (z₄ ^ 2 - 4 * X ^ 2) / (X * d1 * d2)) := by
  intro d1 d2
  have s1 : 1 / X - (X - 2 * (1 + eps) * z₄ ^ 2) / (2 * X * (X - z₄ ^ 2)) =
      (X + 2 * eps * z₄ ^ 2) / (2 * X * (X - z₄ ^ 2)) := by field_simp [hX, hXz₄]; ring1
  have s2 : (X + 2 * eps * z₄ ^ 2) / (2 * X * (X - z₄ ^ 2)) -
      (1 + 2 * eps) / (2 * d1 * (X - z₄ ^ 2)) =
      eps ^ 2 * (2 * (X + 2 * eps * z₄ ^ 2) / (X * d1 * (X - z₄ ^ 2))) - eps / (X * d1) := by
    dsimp only [d1]; generalize hD1 : 1 + 4 * eps ^ 2 = D1 at h1 ⊢
    field_simp [hX, hXz₄, h1]; rw [← hD1]; ring1
  have s3 : -eps / (X * d1) + eps * z₄ ^ 2 / (X * d2) =
      eps ^ 2 * (4 * eps * (z₄ ^ 2 - 4 * X ^ 2) / (X * d1 * d2)) := by
    dsimp only [d1, d2]; generalize hD1 : 1 + 4 * eps ^ 2 = D1 at h1 ⊢
    generalize hD2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 = D2 at h2 ⊢
    field_simp [hX, h1, h2]; rw [← hD1, ← hD2]; ring1
  linear_combination s1 + s2 + s3

private lemma softHard_res_scale (X z₄ eps c : ℂ) (hX : X ≠ 0) (hXz₄ : X - z₄ ^ 2 ≠ 0)
    (h1 : 1 + 4 * eps ^ 2 ≠ 0) (h2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 ≠ 0) :
    let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
    c * z₄ / X ^ 2 - ((1 + 2 * eps) * c * z₄ / (2 * d1 * X * (X - z₄ ^ 2)) * 1 +
        2 * eps * c * z₄ ^ 2 / (X * d2) * (-z₄ / (2 * X)) +
        c * (X - 2 * (1 + eps) * z₄ ^ 2) / (X * (X - z₄ ^ 2)) * (z₄ / (2 * X))) =
      eps ^ 2 * (c * z₄ / X * (2 * (X + 2 * eps * z₄ ^ 2) / (X * d1 * (X - z₄ ^ 2)) +
        4 * eps * (z₄ ^ 2 - 4 * X ^ 2) / (X * d1 * d2))) := by
  intro d1 d2
  have p1 : c * z₄ / X ^ 2 = c * z₄ / X * (1 / X) := by field_simp [hX]
  have p2 : (1 + 2 * eps) * c * z₄ / (2 * d1 * X * (X - z₄ ^ 2)) * 1 =
      c * z₄ / X * ((1 + 2 * eps) / (2 * d1 * (X - z₄ ^ 2))) := by
    rw [mul_one, div_mul_div_comm]; congr 1 <;> ring1
  have p3 : 2 * eps * c * z₄ ^ 2 / (X * d2) * (-z₄ / (2 * X)) =
      c * z₄ / X * -(eps * z₄ ^ 2 / (X * d2)) := by field_simp [hX, h2]
  have p4 : c * (X - 2 * (1 + eps) * z₄ ^ 2) / (X * (X - z₄ ^ 2)) * (z₄ / (2 * X)) =
      c * z₄ / X * ((X - 2 * (1 + eps) * z₄ ^ 2) / (2 * X * (X - z₄ ^ 2))) := by
    rw [div_mul_div_comm, div_mul_div_comm]; congr 1 <;> ring1
  rw [p1, p2, p3, p4]
  have hsc := congrArg (fun u ↦ c * z₄ / X * u) (softHard_res_comp3 hX hXz₄ h1 h2)
  dsimp only [d1, d2] at hsc ⊢; linear_combination hsc

theorem softHardF0_eps_residual {z₂ z₃ z₄ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hXz₄ : softDenomX z₂ z₃ - z₄ ^ 2 ≠ 0) (h1 : 1 + 4 * eps ^ 2 ≠ 0)
    (h2 : z₄ ^ 2 + 16 * eps ^ 2 * softDenomX z₂ z₃ ^ 2 ≠ 0) :
    let X := softDenomX z₂ z₃; let d1 := 1 + 4 * eps ^ 2; let d2 := z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2
    deriv (fun t ↦ softHardF0 t z₃ z₄) z₂ - softHardOmega2 z₂ z₃ z₄ eps *ᵥ softHardF0 z₂ z₃ z₄ =
        eps ^ 2 • ![0, -32 * (z₃ - z₂) * z₄ / d2,
          (z₃ - z₂) * z₄ / X * (2 * (X + 2 * eps * z₄ ^ 2) / (X * d1 * (X - z₄ ^ 2)) +
            4 * eps * (z₄ ^ 2 - 4 * X ^ 2) / (X * d1 * d2))] ∧
      deriv (fun t ↦ softHardF0 z₂ t z₄) z₃ - softHardOmega3 z₂ z₃ z₄ eps *ᵥ softHardF0 z₂ z₃ z₄ =
        eps ^ 2 • ![0, -32 * z₂ * z₄ / d2,
          z₂ * z₄ / X * (2 * (X + 2 * eps * z₄ ^ 2) / (X * d1 * (X - z₄ ^ 2)) +
            4 * eps * (z₄ ^ 2 - 4 * X ^ 2) / (X * d1 * d2))] ∧
      deriv (fun t ↦ softHardF0 z₂ z₃ t) z₄ - softHardOmega4 z₂ z₃ z₄ eps *ᵥ softHardF0 z₂ z₃ z₄ =
        eps ^ 2 • ![0, -16 * X / d2,
          2 * (X + 2 * eps * z₄ ^ 2) / (X * d1 * (X - z₄ ^ 2)) +
            4 * eps * (z₄ ^ 2 - 4 * X ^ 2) / (X * d1 * d2)] := by
  intro X d1 d2
  rcases hasDerivAt_softHardF0_all hX (z₄ := z₄) with ⟨hd2, hd3, hd4⟩
  rw [hd2.deriv, hd3.deriv, hd4.deriv]
  refine ⟨?_, ?_, ?_⟩ <;> refine vec3_ext ?_ ?_ ?_ <;> simp only [softHardOmega2, softHardOmega3,
    softHardOmega4, softHardF0, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.of_apply, fin3_vec]
  · ring1
  · dsimp only [d2]; generalize hD2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 = D2 at h2 ⊢
    field_simp [hX, h2]; rw [← hD2]; ring1
  · exact softHard_res_scale X z₄ eps (z₃ - z₂) hX hXz₄ h1 h2
  · ring1
  · dsimp only [d2]; generalize hD2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 = D2 at h2 ⊢
    field_simp [hX, h2]; rw [← hD2]; ring1
  · exact softHard_res_scale X z₄ eps z₂ hX hXz₄ h1 h2
  · ring1
  · dsimp only [d2]; generalize hD2 : z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2 = D2 at h2 ⊢
    field_simp [hX, hz₄, h2]; rw [← hD2]; ring1
  · have hc3 := softHard_res_comp3 hX hXz₄ h1 h2
    have p1 : (1 + 2 * eps) / (2 * d1 * (X - z₄ ^ 2)) * 1 =
        (1 + 2 * eps) / (2 * d1 * (X - z₄ ^ 2)) := mul_one _
    have p2 : 2 * eps * z₄ / d2 * (-z₄ / (2 * X)) = -(eps * z₄ ^ 2 / (X * d2)) := by
      field_simp [hX, h2]
    have h4 : 1 / (2 * X) - (-(1 + 2 * eps) * z₄ / (X - z₄ ^ 2) * (z₄ / (2 * X))) =
        1 / X - (X - 2 * (1 + eps) * z₄ ^ 2) / (2 * X * (X - z₄ ^ 2)) := by
      generalize hXZ : X - z₄ ^ 2 = XZ at hXz₄ ⊢; field_simp [hX, hXz₄]; rw [← hXZ]; ring1
    rw [p1, p2]; dsimp only [X, d1, d2] at hc3 h4 ⊢; linear_combination hc3 + h4

/-- Hard-region boundary vector (`L214-220`) and printed `J₀^{(0)}` (`L246-253`). -/
noncomputable def softHardBoundaryVec (eps : ℂ) : Fin 6 → ℂ :=
  ![1, 2 * eps, 1, 2 * eps, 1 / (4 * (1 + eps)), 1 / 2]
/-- Printed hard-region vector `J₀^{(0)}` omitting `C_ε^hard` and `O(ε²)` factors (`L246-253`). -/
noncomputable def softHardJ0Printed (z₂ z₃ z₄ eps : ℂ) : Fin 6 → ℂ :=
  ![z₄ / (2 * softDenomX z₂ z₃), 2 * eps, 2 * eps, 0, -z₄ / (2 * softDenomX z₂ z₃), 1]

theorem softHardRotM0_mul_gaugeInv_boundary {z₁ z₂ z₃ z₄ eps : ℂ}
    (hz₁ : z₁ ≠ 0) (hX : softDenomX z₂ z₃ ≠ 0) (hz₄ : z₄ ≠ 0)
    (h12e : 1 + 2 * eps ≠ 0) (h1e : 1 + eps ≠ 0) :
    let X := softDenomX z₂ z₃
    let r5 := eps * z₁ * z₄ / (X * (1 + 2 * eps)) + z₁ ^ 2 / (4 * (1 + eps)) -
      z₁ ^ 2 / (2 * (1 + 2 * eps))
    softHardRotM0 z₂ z₃ z₄ eps *ᵥ ((softGaugeG z₁ z₂ z₃ z₄ eps)⁻¹ *ᵥ softHardBoundaryVec eps) =
      ![1 + 4 * eps ^ 2, -z₄ / (2 * X) - 8 * eps ^ 2 * X / z₄, z₄ / (2 * X) + z₁ / 2,
        0, 0, r5] := by
  intro X r5; dsimp only [X, r5]; clear X r5
  rw [Matrix.inv_eq_right_inv (softGaugeG_mul_inv hz₁ hX hz₄ h12e), Matrix.mulVec_mulVec]
  refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softHardRotM0, softGaugeGInv,
    softHardBoundaryVec, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_six,
    Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
  all_goals field_simp [hz₁, hX, hz₄, h12e, h1e]
  all_goals ring1

/-- **Case-1 erratum at `Soft_expansion.tex:213, 238`**: row 1 of `M^{(0)} G⁻¹ b_hard` diverges
as `z₄ → 0` for `ε ≠ 0`, whereas `ε → 0` first vanishes. -/
theorem softHard_limit_order_erratum {z₂ z₃ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (heps : eps ≠ 0) :
    Tendsto (fun z₄ : ℂ ↦ ‖-z₄ / (2 * softDenomX z₂ z₃) -
        8 * eps ^ 2 * softDenomX z₂ z₃ / z₄‖) (𝓝[≠] 0) atTop ∧
      (∀ z₄ : ℂ, (-z₄ / (2 * softDenomX z₂ z₃) - 8 * (0 : ℂ) ^ 2 * softDenomX z₂ z₃ / z₄ =
          -z₄ / (2 * softDenomX z₂ z₃)) ∧
        Tendsto (fun z₄ : ℂ ↦ -z₄ / (2 * softDenomX z₂ z₃)) (𝓝 0) (𝓝 0)) := by
  refine ⟨?_, fun z₄ ↦ ⟨by ring, by
    simpa using (by fun_prop : Continuous fun z₄ : ℂ ↦ -z₄ / (2 * softDenomX z₂ z₃)).tendsto 0⟩⟩
  have hc : 8 * eps ^ 2 * softDenomX z₂ z₃ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 heps)) hX
  have hinv := Filter.Tendsto.const_mul_atTop (norm_pos_iff.mpr hc)
    (tendsto_norm_inv_nhdsNE_zero_atTop (α := ℂ))
  have hlin : Tendsto (fun z₄ : ℂ ↦ ‖z₄ / (2 * softDenomX z₂ z₃)‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((by fun_prop : Continuous fun z₄ : ℂ ↦
      ‖z₄ / (2 * softDenomX z₂ z₃)‖).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [Filter.tendsto_atTop]; intro b
  filter_upwards [(Filter.tendsto_atTop.mp hinv) (b + 1),
    hlin.eventually (Iio_mem_nhds zero_lt_one)] with z₄ hz₁ hz₂
  have htr := norm_sub_norm_le ((8 * eps ^ 2 * softDenomX z₂ z₃) * z₄⁻¹)
    (-(z₄ / (2 * softDenomX z₂ z₃)))
  rw [norm_neg, norm_mul] at htr
  have heq : ‖(8 * eps ^ 2 * softDenomX z₂ z₃) * z₄⁻¹ - -(z₄ / (2 * softDenomX z₂ z₃))‖ =
      ‖-z₄ / (2 * softDenomX z₂ z₃) - 8 * eps ^ 2 * softDenomX z₂ z₃ / z₄‖ := by
    rw [← norm_neg]; congr 1; ring
  linarith [htr.trans_eq heq]

/-- **Case-1 erratum at `Soft_expansion.tex:246`**: printed `J₀^{(0)}` omits `C_ε^hard` and
`1/(1+4ε²)`, `z₄²/(z₄²+16ε²X²)` denominators when `ε² ≠ 0`. -/
theorem softHard_J0_L246_erratum {z₂ z₃ z₄ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (h1 : 1 + 4 * eps ^ 2 ≠ 0)
    (h2 : z₄ ^ 2 + 16 * eps ^ 2 * softDenomX z₂ z₃ ^ 2 ≠ 0) :
    let X := softDenomX z₂ z₃
    let F_trunc : Fin 6 → ℂ := ![1, -z₄ / (2 * X), z₄ / (2 * X), 0, 0, 0]
    softHardRotM0 z₂ z₃ z₄ eps *ᵥ softHardJ0Printed z₂ z₃ z₄ eps =
        ![1 + 4 * eps ^ 2, -z₄ / (2 * X) - 8 * eps ^ 2 * X / z₄, z₄ / (2 * X), 0, 0, 0] ∧
      softHardRotM0Inv z₂ z₃ z₄ eps *ᵥ F_trunc =
        ![z₄ / (2 * X), 2 * eps / (1 + 4 * eps ^ 2),
          2 * eps * z₄ ^ 2 / (z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2), 0,
          -z₄ ^ 3 / (2 * X * (z₄ ^ 2 + 16 * eps ^ 2 * X ^ 2)), 1 / (1 + 4 * eps ^ 2)] ∧
      (eps ^ 2 ≠ 0 → softHardRotM0Inv z₂ z₃ z₄ eps *ᵥ F_trunc ≠
        softHardJ0Printed z₂ z₃ z₄ eps) := by
  intro X F_trunc; dsimp only [X, F_trunc]; clear X F_trunc
  rcases softHard_denoms_ne h1 h2 with ⟨hd1, hd2a, hd2b⟩
  refine ⟨?_, ?_, fun heps heq ↦ ?_⟩
  · refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softHardRotM0, softHardJ0Printed,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply, fin6_vec, mul_zero, zero_mul,
      add_zero, zero_add]
    all_goals field_simp [hX, hz₄]
    all_goals ring1
  · refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softHardRotM0Inv, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
    all_goals field_simp [hX, hz₄, h1, h2, hd1, hd2a, hd2b]
    ring1
  · have h5 := congrFun heq 5
    simp only [softHardRotM0Inv, softHardJ0Printed, Matrix.mulVec, dotProduct, Fin.sum_univ_six,
      Matrix.of_apply, fin6_vec, mul_zero, add_zero, mul_one] at h5
    have hmul := (div_eq_one_iff_eq h1).mp
      (by linear_combination h5 : (1 : ℂ) / (1 + 4 * eps ^ 2) = 1)
    exact heps ((mul_eq_zero.mp (by linear_combination -hmul : 4 * eps ^ 2 = 0)).resolve_left
      (by norm_num))

theorem softHard_recursion_isUnit (z₂ z₃ z₄ eps : ℂ) (k : ℕ)
    (hk : (k : ℂ) + 1 + 2 * eps ≠ 0) :
    IsUnit (((k : ℂ) + 1) • (1 : Matrix (Fin 6) (Fin 6) ℂ) - softResidueOm1 z₂ z₃ z₄ eps).det := by
  rw [shifted_residue_det]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 (by exact_mod_cast Nat.succ_ne_zero k))
    (pow_ne_zero 3 hk))

/-! ### 4. Soft Region (`λ = -2ε`), Golden Ratio, and Errata at `L302, L368` -/

/-- Determinant denominator, rotation `M^{(-2ε)}`, and inverse `(M^{(-2ε)})⁻¹` (`L270-288`). -/
def softSoftDenom (z₂ z₃ z₄ : ℂ) : ℂ :=
  z₄ ^ 2 + 4 * softDenomX z₂ z₃ ^ 2 + 4 * z₂ ^ 2 * z₄ ^ 2 * (z₃ - z₂) ^ 2
/-- Soft-region (`λ = -2ε`) rotation matrix `M^{(-2ε)}` (`Soft_expansion.tex:270-280`). -/
noncomputable def softSoftRotMm (z₂ z₃ z₄ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![1, 0, 0, 0, 0, 2 * X / z₄], ![0, 0, 0, 1, 0, 2 * z₂ * (z₃ - z₂)],
    ![0, 0, 0, 0, 1, 0], ![1, 0, 0, z₂ * z₄ * (z₃ - z₂) / X, 0, -z₄ / (2 * X)],
    ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]]
/-- Explicit inverse `(M^{(-2ε)})⁻¹` of `softSoftRotMm` (`Soft_expansion.tex:282-288`). -/
noncomputable def softSoftRotMmInv (z₂ z₃ z₄ : ℂ) : Matrix (Fin 6) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃; let D := softSoftDenom z₂ z₃ z₄
  Matrix.of ![![z₄ ^ 2 * (1 + 4 * z₂ ^ 2 * (z₃ - z₂) ^ 2) / D,
      -4 * X * z₂ * z₄ * (z₃ - z₂) / D, 0, 4 * X ^ 2 / D, 0, 0],
    ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1],
    ![-4 * X * z₂ * z₄ * (z₃ - z₂) / D, (z₄ ^ 2 + 4 * X ^ 2) / D, 0,
      4 * X * z₂ * z₄ * (z₃ - z₂) / D, 0, 0], ![0, 0, 1, 0, 0, 0],
    ![2 * X * z₄ / D, 2 * z₂ * z₄ ^ 2 * (z₃ - z₂) / D, 0, -2 * X * z₄ / D, 0, 0]]

theorem softSoftRotMm_mul_inv {z₂ z₃ z₄ : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hD : softSoftDenom z₂ z₃ z₄ ≠ 0) :
    softSoftRotMm z₂ z₃ z₄ * softSoftRotMmInv z₂ z₃ z₄ = 1 := by
  refine Matrix.ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [softSoftRotMm, softSoftRotMmInv, Matrix.mul_apply, Fin.sum_univ_six,
      Matrix.of_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, fin6_vec, mul_zero, zero_mul,
      add_zero, zero_add]
  all_goals field_simp [hX, hz₄, hD]
  all_goals (unfold softSoftDenom; ring1)

theorem softSoftRotMmInv_mul {z₂ z₃ z₄ : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hD : softSoftDenom z₂ z₃ z₄ ≠ 0) :
    softSoftRotMmInv z₂ z₃ z₄ * softSoftRotMm z₂ z₃ z₄ = 1 :=
  (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (softSoftRotMm_mul_inv hX hz₄ hD)

theorem softSoftRotMm_conj_softResidueOm1 {z₂ z₃ z₄ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hD : softSoftDenom z₂ z₃ z₄ ≠ 0) :
    let X := softDenomX z₂ z₃
    let W := Matrix.of ![![-2 * eps, 0, 0, 2 * eps, z₄ / (2 * X) + 2 * X / z₄, 0],
      ![0, -2 * eps, 0, 0, 2 * z₂ * (z₃ - z₂), 0], ![0, 0, -2 * eps, 0, 0, -z₄ / (2 * X)],
      ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]
    softSoftRotMm z₂ z₃ z₄ * softResidueOm1 z₂ z₃ z₄ eps * softSoftRotMmInv z₂ z₃ z₄ = W ∧
      gaugeTransformedConn (softSoftRotMm z₂ z₃ z₄)⁻¹ 0 (softResidueOm1 z₂ z₃ z₄ eps) = W := by
  intro X W; dsimp only [X, W]; clear X W
  refine conj_and_gaugeTransformedConn (softSoftRotMm_mul_inv hX hz₄ hD)
    (softSoftRotMmInv_mul hX hz₄ hD) ?_
  refine Matrix.ext (forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [softSoftRotMm, softResidueOm1, Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply,
      fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
  all_goals ring1

/-- Left-factor matrix `C^{(-2ε)}` in `R^{(-2ε)} = C^{(-2ε)} (-2ε I - Ω₁^{(-1)})`
(`Soft_expansion.tex:290-296`). -/
noncomputable def softSoftFactorCm (z₂ z₃ z₄ eps : ℂ) : Matrix (Fin 3) (Fin 6) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![-(2 * eps)⁻¹, 0, 0, 0, 0, z₄ / (4 * eps * X)],
    ![0, -(2 * eps)⁻¹, 0, 0, 0, 0], ![0, 0, -(2 * eps)⁻¹, 0, 0, 0]]

/-- Soft-sector subsystem reduction via `RestrictionTheory.eigenspace_restriction_subsystem`
at `λ = -2ε` (`Soft_expansion.tex:290-296`). -/
theorem softSoft_eigenspace_restriction {z₂ z₃ z₄ eps : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (heps : eps ≠ 0) (hD : softSoftDenom z₂ z₃ z₄ ≠ 0)
    {dM Ωᵢ₀ dΩ₁_res : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℂ} {dC : Matrix (Fin 3) (Fin (3 + 3)) ℂ}
    (hdR : bottomRows (N := 3) (r := 3) dM =
        dC * ((-2 * eps) • 1 - softResidueOm1 z₂ z₃ z₄ eps) -
        softSoftFactorCm z₂ z₃ z₄ eps * dΩ₁_res)
    (hint : dΩ₁_res + (softResidueOm1 z₂ z₃ z₄ eps * Ωᵢ₀ - Ωᵢ₀ * softResidueOm1 z₂ z₃ z₄ eps) = 0)
    {J₀ : Fin (3 + 3) → ℂ} (hJ₀ : ((-2 * eps) • 1 - softResidueOm1 z₂ z₃ z₄ eps) *ᵥ J₀ = 0) :
    let M : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℂ := softSoftRotMm z₂ z₃ z₄; let F₀ := M *ᵥ J₀
    (∀ a : Fin 3, F₀ (Fin.natAdd 3 a) = 0) ∧
      (∀ a : Fin 3, (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F₀) (Fin.natAdd 3 a) = 0) ∧
      topVec (N := 3) (r := 3) (((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ F₀) =
        topLeftBlock (N := 3) (r := 3) ((dM + M * Ωᵢ₀) * M⁻¹) *ᵥ
          topVec (N := 3) (r := 3) F₀ ∧ M⁻¹ *ᵥ F₀ = J₀ := by
  have hM_inv : IsUnit (softSoftRotMm z₂ z₃ z₄).det :=
    Matrix.isUnit_det_of_left_inverse (softSoftRotMmInv_mul hX hz₄ hD)
  have hR : bottomRows (N := 3) (r := 3) (softSoftRotMm z₂ z₃ z₄) =
      softSoftFactorCm z₂ z₃ z₄ eps * ((-2 * eps) • 1 - softResidueOm1 z₂ z₃ z₄ eps) := by
    refine Matrix.ext (forall_fin3 ?_ ?_ ?_) <;> refine forall_fin6 ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [bottomRows_apply, natAdd3_vals, softSoftRotMm, softSoftFactorCm, softResidueOm1,
        Matrix.mul_apply, Fin.sum_univ_six, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul, fin3_vec, fin6_vec, mul_zero,
        zero_mul, add_zero, zero_add]
    all_goals field_simp [hX, hz₄, heps]
    all_goals ring1
  have hker : ∀ v : Fin 6 → ℂ,
      bottomRows (N := 3) (r := 3) (softSoftRotMm z₂ z₃ z₄) *ᵥ v = 0 ↔
        ((-2 * eps) • 1 - softResidueOm1 z₂ z₃ z₄ eps) *ᵥ v = 0 := by
    intro v; refine ⟨fun hv ↦ ?_, fun hv ↦ by
      rw [hR, ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]⟩
    have h0 := congrFun hv 0; have h1 := congrFun hv 1; have h2 := congrFun hv 2
    simp only [bottomRows_apply, natAdd3_vals, castAdd3_vals, softSoftRotMm, Matrix.mulVec,
      dotProduct, Fin.sum_univ_add, Fin.sum_univ_three, Matrix.of_apply, fin6_vec,
      Pi.zero_apply] at h0 h1 h2
    have hv1 : v 1 = 0 := by linear_combination h1
    have hv2 : v 2 = 0 := by linear_combination h2
    have hv0 : v 0 = -(z₂ * z₄ * (z₃ - z₂) / softDenomX z₂ z₃ * v 3) +
        z₄ / (2 * softDenomX z₂ z₃) * v 5 := by linear_combination h0
    refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softResidueOm1, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.reduceEq, ↓reduceIte, smul_eq_mul, fin6_vec, Pi.zero_apply, hv0, hv1, hv2]
    all_goals field_simp [hX]
    all_goals ring1
  exact eigenspace_restriction_subsystem (N := 3) (r := 3) hM_inv rfl rfl hR hdR hker hint hJ₀

/-- Soft-region period matrix `P`, dlog matrix `Ω_f`, `f₀`, and `L368` vector (`L336-375`). -/
noncomputable def softPeriodP (z₂ z₃ z₄ κ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![z₄ * (z₂ - z₃) / (3 * κ * X), -X / z₄ - z₄ / (4 * X), 0],
    ![1 / (3 * z₂ * κ), z₂ * (z₂ - z₃), 0], ![0, 0, z₄ / X]]
/-- Logarithm matrix `Ω_f` in the soft-region `dlog` factor `(1 + ε Ω_f) f₀`
(`Soft_expansion.tex:345-355`). -/
noncomputable def softOmegaF (z₂ z₃ κ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let X := softDenomX z₂ z₃
  Matrix.of ![![Complex.log (X / (z₂ ^ 2 * κ ^ 2)),
      -(3 / 4 : ℂ) * Complex.log (((z₂ - z₃ - κ) * (-1 + 2 * z₃ * (z₃ - κ))) / (z₂ - z₃ + κ)),
      3 * Complex.log ((z₂ - z₃ - κ) / (z₂ - z₃ + κ))],
    ![0, 0, 0], ![0, 0, -2 * Complex.log z₂]]
/-- Constant boundary seed vector `f₀ = (0, -2, -1/2)` (`Soft_expansion.tex:358`). -/
noncomputable def softBoundaryF0 : Fin 3 → ℂ := ![0, -2, -1 / 2]
/-- Printed top three components of `P (1 + ε Ω_f) f₀` (`Soft_expansion.tex:362-367`). -/
noncomputable def softSoftF0PrintedTop (z₂ z₃ z₄ κ eps : ℂ) : Fin 3 → ℂ :=
  let X := softDenomX z₂ z₃
  ![(z₄ ^ 2 + 4 * X ^ 2) / (2 * X * z₄) +
      eps * (z₂ - z₃) * z₄ / (2 * X * κ) * Complex.log (-1 + 2 * z₃ * (z₃ - κ)),
    2 * z₂ * (z₃ - z₂) + eps / (2 * z₂ * κ) * Complex.log (-1 + 2 * z₃ * (z₃ - κ)),
    -z₄ / (2 * X) + eps * z₄ / X * Complex.log z₂]
/-- Six-component vector padding `softSoftF0PrintedTop` with zeros (`Soft_expansion.tex:368`). -/
noncomputable def softSoftJ0Printed (z₂ z₃ z₄ κ eps : ℂ) : Fin 6 → ℂ :=
  let t := softSoftF0PrintedTop z₂ z₃ z₄ κ eps; ![t 0, t 1, t 2, 0, 0, 0]

/-- **Case-1 erratum at `Soft_expansion.tex:302`**: hard-sector `Ωᵢ^{(3×3)}` has zero first row,
contradicting the non-constant soft-sector leading entry `(z₄² + 4 X²)/(2 X z₄)`. -/
theorem softSoft_L302_notation_erratum (z₂ z₃ z₄ eps : ℂ) (v : Fin 3 → ℂ) :
    (softHardOmega2 z₂ z₃ z₄ eps *ᵥ v) 0 = 0 ∧ (softHardOmega3 z₂ z₃ z₄ eps *ᵥ v) 0 = 0 ∧
      (softHardOmega4 z₂ z₃ z₄ eps *ᵥ v) 0 = 0 ∧
      deriv (fun t : ℂ ↦ (t ^ 2 + 4 * softDenomX 1 (3 / 2) ^ 2) /
          (2 * softDenomX 1 (3 / 2) * t)) 1 ≠
        (softHardOmega4 1 (3 / 2) 1 0 *ᵥ
          softSoftF0PrintedTop 1 (3 / 2) 1 (Real.sqrt 5 / 2 : ℝ) 0) 0 := by
  refine ⟨by simp [softHardOmega2, Matrix.mulVec, dotProduct, Fin.sum_univ_three, fin3_vec],
    by simp [softHardOmega3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, fin3_vec],
    by simp [softHardOmega4, Matrix.mulVec, dotProduct, Fin.sum_univ_three, fin3_vec], ?_⟩
  have hX : softDenomX 1 (3 / 2) = -1 := by rw [softDenomX_def]; norm_num
  have hd : HasDerivAt (fun t : ℂ ↦ (t ^ 2 + 4 * (-1 : ℂ) ^ 2) / (2 * (-1 : ℂ) * t)) (3 / 2) 1 :=
    ((((hasDerivAt_id (1 : ℂ)).pow 2).add_const (4 * (-1 : ℂ) ^ 2)).div
      ((hasDerivAt_id (1 : ℂ)).const_mul (2 * (-1 : ℂ))) (by norm_num)).congr_deriv (by norm_num)
  rw [hX, hd.deriv]
  simp [softHardOmega4, Matrix.mulVec, dotProduct, Fin.sum_univ_three, fin3_vec]

theorem softPeriodP_mul_softBoundaryF0 {z₂ z₃ z₄ κ : ℂ}
    (hX : softDenomX z₂ z₃ ≠ 0) (hz₄ : z₄ ≠ 0) :
    softPeriodP z₂ z₃ z₄ κ *ᵥ softBoundaryF0 =
      ![(z₄ ^ 2 + 4 * softDenomX z₂ z₃ ^ 2) / (2 * softDenomX z₂ z₃ * z₄),
        2 * z₂ * (z₃ - z₂), -z₄ / (2 * softDenomX z₂ z₃)] := by
  refine vec3_ext ?_ ?_ ?_ <;> simp only [softPeriodP, softBoundaryF0, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three, Matrix.of_apply, fin3_vec, mul_zero, zero_mul, add_zero, zero_add]
  all_goals field_simp [hX, hz₄]
  all_goals ring1

theorem softPeriodP_mul_dlog_eq_F0 {z₂ z₃ z₄ κ eps : ℂ}
    (hX : softDenomX z₂ z₃ ≠ 0) (hz₂ : z₂ ≠ 0) (hz₄ : z₄ ≠ 0) (hκ : κ ≠ 0)
    (ha : (z₂ - z₃ - κ) / (z₂ - z₃ + κ) ≠ 0) (hb : -1 + 2 * z₃ * (z₃ - κ) ≠ 0)
    (harg : Complex.arg ((z₂ - z₃ - κ) / (z₂ - z₃ + κ)) +
      Complex.arg (-1 + 2 * z₃ * (z₃ - κ)) ∈ Set.Ioc (-Real.pi) Real.pi) :
    softPeriodP z₂ z₃ z₄ κ *ᵥ ((1 + eps • softOmegaF z₂ z₃ κ) *ᵥ softBoundaryF0) =
      softSoftF0PrintedTop z₂ z₃ z₄ κ eps := by
  have hlog : Complex.log (((z₂ - z₃ - κ) * (-1 + 2 * z₃ * (z₃ - κ))) / (z₂ - z₃ + κ)) =
      Complex.log ((z₂ - z₃ - κ) / (z₂ - z₃ + κ)) + Complex.log (-1 + 2 * z₃ * (z₃ - κ)) := by
    rw [mul_div_right_comm, Complex.log_mul ha hb harg]
  refine vec3_ext ?_ ?_ ?_ <;> simp only [softPeriodP, softOmegaF, softBoundaryF0,
    softSoftF0PrintedTop, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, Fin.reduceEq, ↓reduceIte, smul_eq_mul, Matrix.of_apply,
    fin3_vec]
  all_goals rw [hlog]
  all_goals field_simp [hX, hz₂, hz₄, hκ]
  all_goals ring1

/-- **Case-1 erratum at `Soft_expansion.tex:368`**: `P (1 + ε Ω_f) f₀` is `F₀^{(-2ε)} / C_ε^soft`,
not `J₀^{(-2ε)} = (M^{(-2ε)})⁻¹ F₀^{(-2ε)}`. -/
theorem softSoft_L368_erratum {z₂ z₃ z₄ κ : ℂ} (hX : softDenomX z₂ z₃ ≠ 0)
    (hz₄ : z₄ ≠ 0) (hD : softSoftDenom z₂ z₃ z₄ ≠ 0) :
    softSoftRotMmInv z₂ z₃ z₄ *ᵥ softSoftJ0Printed z₂ z₃ z₄ κ 0 =
        ![z₄ / (2 * softDenomX z₂ z₃), 0, 0, 0, -z₄ / (2 * softDenomX z₂ z₃), 1] ∧
      softSoftRotMmInv z₂ z₃ z₄ *ᵥ softSoftJ0Printed z₂ z₃ z₄ κ 0 ≠
        softSoftJ0Printed z₂ z₃ z₄ κ 0 := by
  have heq : softSoftRotMmInv z₂ z₃ z₄ *ᵥ softSoftJ0Printed z₂ z₃ z₄ κ 0 =
      ![z₄ / (2 * softDenomX z₂ z₃), 0, 0, 0, -z₄ / (2 * softDenomX z₂ z₃), 1] := by
    refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softSoftRotMmInv, softSoftJ0Printed,
      softSoftF0PrintedTop, Matrix.mulVec, dotProduct, Fin.sum_univ_six, Matrix.of_apply, fin3_vec,
      fin6_vec, zero_div, mul_zero, zero_mul, add_zero, zero_add]
    all_goals field_simp [hX, hz₄, hD]
    all_goals first | ring1 | (unfold softSoftDenom; ring1)
  refine ⟨heq, fun hbad ↦ ?_⟩
  have h5 := congrFun (heq.symm.trans hbad) 5; simp [softSoftJ0Printed, fin6_vec] at h5

/-- Golden-ratio identities at `z* = (0, 1, 3/2, 0)` (`Soft_expansion.tex:318, 369`). -/
theorem softGoldenRatio_pow_neg_four :
    -1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2) = Real.goldenRatio ^ (-4 : ℤ) ∧
      Real.log (-1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2)) = -4 * Real.log Real.goldenRatio ∧
      (1 / √5) * Real.log (-1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2)) =
        ∫ x in (0 : ℝ)..1, (x ^ 2 - x - 1)⁻¹ := by
  have h5sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hprod : (-1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2)) * Real.goldenRatio ^ (4 : ℕ) = 1 := by
    rw [Real.goldenRatio]; ring_nf; rw [show √5 ^ 4 = (√5 ^ 2) ^ 2 by ring,
      show √5 ^ 3 = √5 ^ 2 * √5 by ring, show √5 ^ 5 = (√5 ^ 2) ^ 2 * √5 by ring, h5sq]; ring
  have hpow : -1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2) = Real.goldenRatio ^ (-4 : ℤ) := by
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num, _root_.zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left hprod
  have hlog : Real.log (-1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2)) =
      -4 * Real.log Real.goldenRatio := by rw [hpow, Real.log_zpow]; push_cast; ring
  exact ⟨hpow, hlog, by rw [hlog, integral_inv_sq_sub_sub_one_eq_log_phi]; ring⟩

/-- Soft-region boundary vector `b_soft` at `z* = (0, 1, 3/2, 0)` (`Soft_expansion.tex:372`). -/
noncomputable def softBoundaryVec (z₁ eps : ℂ) : Fin 6 → ℂ :=
  ![1, 0, 1, 0, -4 * eps * (Real.log Real.goldenRatio : ℂ) / (√5 * z₁ ^ 2), 0]

theorem softSoftRotMm_mul_gaugeInv_boundary_zStar {z₁ z₄ eps : ℂ} (hz₁ : z₁ ≠ 0)
    (hz₄ : z₄ ≠ 0) (h12e : 1 + 2 * eps ≠ 0) :
    let v := softSoftRotMm 1 (3 / 2) z₄ *ᵥ (softGaugeGInv z₁ 1 (3 / 2) z₄ eps *ᵥ
      softBoundaryVec z₁ eps)
    let r := eps * z₁ * z₄ / (-(1 + 2 * eps)) - 4 * eps * (Real.log Real.goldenRatio : ℂ) / √5
    v = ![(z₄ ^ 2 + 4) / (-2 * z₄), 1 + r, z₄ / 2, -(z₄ / 2) * r, 0, 0] ∧
      softSoftF0PrintedTop 1 (3 / 2) z₄ (√5 / 2 : ℝ) eps 1 =
        1 - 4 * eps * (Real.log Real.goldenRatio : ℂ) / √5 ∧
      softSoftF0PrintedTop 1 (3 / 2) z₄ (√5 / 2 : ℝ) eps 2 = z₄ / 2 := by
  intro v r; dsimp only [v, r]; clear v r
  have hX : softDenomX 1 (3 / 2) = -1 := by rw [softDenomX_def]; norm_num
  have h5ne : (√5 : ℂ) ≠ 0 := by norm_num
  refine ⟨?_, ?_, by dsimp [softSoftF0PrintedTop]; rw [hX, Complex.log_one]; ring⟩
  · rw [Matrix.mulVec_mulVec]; refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp only [softSoftRotMm, softGaugeGInv, softBoundaryVec, hX, Matrix.mulVec, Matrix.mul_apply,
        dotProduct, Fin.sum_univ_six, Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero,
        zero_add]
    all_goals field_simp [hz₁, hz₄, h12e, h5ne]
    all_goals ring1
  · have harg : ((-1 + 2 * (3 / 2 : ℂ) * (3 / 2 - ((√5 / 2 : ℝ) : ℂ))) : ℂ) =
        (((-1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2) : ℝ) : ℂ)) := by push_cast; ring
    have hpos : 0 < -1 + 2 * (3 / 2 : ℝ) * (3 / 2 - √5 / 2) := by
      rw [softGoldenRatio_pow_neg_four.1]; exact zpow_pos Real.goldenRatio_pos (-4)
    dsimp [softSoftF0PrintedTop]; rw [harg, ← Complex.ofReal_log hpos.le,
      softGoldenRatio_pow_neg_four.2.1]; push_cast; field_simp [h5ne]; ring

theorem softSoft_recursion_isUnit (z₂ z₃ z₄ eps : ℂ) (k : ℕ)
    (hk : (k : ℂ) + 1 - 2 * eps ≠ 0) :
    IsUnit (((k : ℂ) + 1 - 2 * eps) • (1 : Matrix (Fin 6) (Fin 6) ℂ) -
      softResidueOm1 z₂ z₃ z₄ eps).det := by
  rw [shifted_residue_det, show (k : ℂ) + 1 - 2 * eps + 2 * eps = (k : ℂ) + 1 by ring]
  exact isUnit_iff_ne_zero.mpr (mul_ne_zero (pow_ne_zero 3 hk)
    (pow_ne_zero 3 (by exact_mod_cast Nat.succ_ne_zero k)))

/-! ### 5. Pole Cancellation and Soft Waveform Coefficients `c₁, c₂, c₃` -/

private lemma tendsto_cpow_one_sub {c : ℂ} (hc : c ≠ 0) :
    Tendsto (fun ε : ℂ ↦ c ^ (1 - ε)) (𝓝[≠] 0) (𝓝 c) := by
  simpa [Complex.cpow_def_of_ne_zero hc, Complex.exp_log hc] using ((by fun_prop : Continuous
    fun ε : ℂ ↦ Complex.exp (Complex.log c * (1 - ε))).tendsto 0).mono_left nhdsWithin_le_nhds

/-- Exact `ε`-residue identity and cancellation over `ℂ` (`Soft_expansion.tex:393`). -/
theorem softBoundaryConst_add_hardBoundaryConst_mul_eps {ε : ℂ} (hε : ε ≠ 0) :
    ε * (softBoundaryConst ε + hardBoundaryConst ε) = Complex.I * (-1 : ℂ) ^ ε *
      (Complex.Gamma (1 + ε) / (4 * (Real.pi : ℂ)) ^ (1 - ε) -
        Complex.Gamma (1 - ε) / (4 * (Real.pi : ℂ) ^ (1 - ε))) := by
  have hGp := Complex.Gamma_add_one ε hε; rw [add_comm] at hGp
  have hGm := Complex.Gamma_add_one (-ε) (neg_ne_zero.mpr hε)
  rw [add_comm, ← sub_eq_add_neg] at hGm
  rw [softBoundaryConst_def, hardBoundaryConst_def, hGp, hGm]; ring

theorem tendsto_mul_softBoundaryConst_add_hardBoundaryConst :
    Tendsto (fun ε : ℂ ↦ ε * (softBoundaryConst ε + hardBoundaryConst ε)) (𝓝[≠] 0) (𝓝 0) := by
  have hG1 : ContinuousAt Complex.Gamma 1 := (Complex.differentiableAt_Gamma 1 fun m hm ↦ by
    have := congrArg Complex.re hm
    simp only [Complex.one_re, Complex.neg_re, Complex.natCast_re] at this; linarith).continuousAt
  have hlin : ∀ a b : ℂ, Tendsto (fun ε : ℂ ↦ a + b * ε) (𝓝[≠] 0) (𝓝 a) := fun a b ↦ by
    simpa using ((by fun_prop : Continuous fun ε : ℂ ↦ a + b * ε).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hGp : Tendsto (fun ε : ℂ ↦ Complex.Gamma (1 + ε)) (𝓝[≠] 0) (𝓝 1) := by
    have h := hG1.tendsto.comp (by simpa using hlin 1 1); rw [Complex.Gamma_one] at h; exact h
  have hGm : Tendsto (fun ε : ℂ ↦ Complex.Gamma (1 - ε)) (𝓝[≠] 0) (𝓝 1) := by
    have h := hG1.tendsto.comp (by simpa [sub_eq_add_neg] using hlin 1 (-1))
    rw [Complex.Gamma_one] at h; exact h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h4pi : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) hpi
  have hm1 : Tendsto (fun ε : ℂ ↦ (-1 : ℂ) ^ ε) (𝓝[≠] 0) (𝓝 1) := by
    simpa [Complex.cpow_def_of_ne_zero (by norm_num : (-1 : ℂ) ≠ 0)] using ((by fun_prop :
      Continuous fun ε : ℂ ↦ Complex.exp (Complex.log (-1 : ℂ) * ε)).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hfull := ((tendsto_const_nhds (x := Complex.I)).mul hm1).mul (by
    simpa [sub_self] using (hGp.div (tendsto_cpow_one_sub h4pi) h4pi).sub
      (hGm.div (tendsto_const_nhds.mul (tendsto_cpow_one_sub hpi)) h4pi))
  rw [mul_zero] at hfull; exact hfull.congr' (Eventually.mono self_mem_nhdsWithin fun ε hε ↦
    (softBoundaryConst_add_hardBoundaryConst_mul_eps hε).symm)

/-- At `ε = 0`, hard and soft leading vectors agree and `G v₀` cancels `z₁⁻¹` poles (`L389-393`).
-/
theorem softLeadingJ0_eq_hardLeadingJ0 {z₁ z₂ z₃ z₄ : ℂ}
    (hX : softDenomX z₂ z₃ ≠ 0) (hz₄ : z₄ ≠ 0) (hD : softSoftDenom z₂ z₃ z₄ ≠ 0) :
    let X := softDenomX z₂ z₃; let v₀ : Fin 6 → ℂ := ![z₄ / (2 * X), 0, 0, 0, -z₄ / (2 * X), 1]
    softHardRotM0Inv z₂ z₃ z₄ 0 *ᵥ ![1, -z₄ / (2 * X), z₄ / (2 * X), 0, 0, 0] = v₀ ∧
      softSoftRotMmInv z₂ z₃ z₄ *ᵥ
        ![(z₄ ^ 2 + 4 * X ^ 2) / (2 * X * z₄), 2 * z₂ * (z₃ - z₂), -z₄ / (2 * X), 0, 0, 0] =
        v₀ ∧ softGaugeG z₁ z₂ z₃ z₄ 0 *ᵥ v₀ = ![1, 0, 1, 0, 0, 0] := by
  intro X v₀; dsimp only [X, v₀]; clear X v₀; refine ⟨?_, ?_, ?_⟩
  · refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softHardRotM0Inv, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.of_apply, fin6_vec, sq, mul_zero, zero_mul, add_zero, zero_add]
    all_goals first | ring1 | field_simp [hX, hz₄]
  · refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softSoftRotMmInv, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
    all_goals field_simp [hX, hz₄, hD]
    all_goals first | ring1 | (unfold softSoftDenom; ring1)
  · refine vec6_ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [softGaugeG, Matrix.mulVec, dotProduct,
      Fin.sum_univ_six, Matrix.of_apply, fin6_vec, mul_zero, zero_mul, add_zero, zero_add]
    all_goals first | ring1 | field_simp [hX, hz₄]

theorem tendsto_softExpansion_combined_leading (z₁ z₂ z₃ z₄ : ℂ) :
    let X := softDenomX z₂ z₃; let v₀ : Fin 6 → ℂ := ![z₄ / (2 * X), 0, 0, 0, -z₄ / (2 * X), 1]
    Tendsto (fun ε : ℝ ↦ (softBoundaryConst (ε : ℂ) + hardBoundaryConst (ε : ℂ)) •
        (softGaugeG z₁ z₂ z₃ z₄ 0 *ᵥ v₀)) (𝓝[≠] 0)
      (𝓝 ((Complex.I * (((2 * deriv Real.Gamma 1 + Real.log 4) / (4 * Real.pi) : ℝ) : ℂ)) •
        (softGaugeG z₁ z₂ z₃ z₄ 0 *ᵥ v₀))) :=
  tendsto_softBoundaryConst_add_hardBoundaryConst.smul_const _

/-- Waveform contraction `T ⋅ (C_ibp J)` with `classicalTensorBasis` (`Soft_expansion.tex:405`). -/
def softWaveformPairing (u₁ u₂ b k epsK : Fin 4 → ℂ) (C_ibp : Matrix (Fin 3) (Fin 6) ℂ)
    (J : Fin 6 → ℂ) : ℂ := dotProduct (classicalTensorBasis u₁ u₂ b k epsK) (C_ibp *ᵥ J)

/-- Self-contraction of the graviton field strength vanishes by antisymmetry. -/
theorem fieldStrengthContract_self (k epsK u : Fin 4 → ℂ) :
    fieldStrengthContract k epsK u u = 0 :=
  (mul_eq_zero.mp (by linear_combination fieldStrengthContract_antisymm k epsK u u :
    (2 : ℂ) * _ = 0)).resolve_left two_ne_zero

/-- Leading soft waveform coefficient `c₁` of `ω⁻¹` (`Soft_expansion.tex:411-419`). -/
noncomputable def softCoeffC1 (u₁ u₂ b k epsK : Fin 4 → ℂ) (w₁ w₂ γ : ℂ) : ℂ :=
  Complex.I * (2 * γ ^ 2 - 1) * (minkDotC epsK u₂ * w₁ - minkDotC epsK u₁ * w₂) /
    (16 * Real.pi * w₁ ^ 2 * w₂ ^ 2 * (γ ^ 2 - 1) ^ ((1 : ℂ) / 2)) *
    (-2 * minkDotC epsK b * w₁ * w₂ + minkDotC epsK u₁ * minkDotC k b * w₂ +
      minkDotC epsK u₂ * minkDotC k b * w₁)

/-- Subleading soft waveform coefficient `c₂` of `log ω` (`Soft_expansion.tex:421-425`). -/
noncomputable def softCoeffC2 (u₁ u₂ epsK : Fin 4 → ℂ) (w₁ w₂ γ : ℂ) : ℂ :=
  γ * (2 * γ ^ 2 - 3) * (minkDotC epsK u₂ * w₁ - minkDotC epsK u₁ * w₂) ^ 2 /
    (16 * Real.pi * w₁ * w₂ * (γ ^ 2 - 1) ^ ((3 : ℂ) / 2))

/-- Sub-subleading soft waveform coefficient `c₃` of `ω log ω` (`Soft_expansion.tex:426-435`). -/
noncomputable def softCoeffC3 (u₁ u₂ b b₂ k epsK : Fin 4 → ℂ) (w₁ w₂ γ : ℂ) : ℂ :=
  -Complex.I * γ * (2 * γ ^ 2 - 3) * (minkDotC epsK u₂ * w₁ - minkDotC epsK u₁ * w₂) /
    (16 * Real.pi * w₁ * w₂ * (γ ^ 2 - 1) ^ ((3 : ℂ) / 2)) *
    (minkDotC b₂ k * (minkDotC epsK u₂ * w₁ - minkDotC epsK u₁ * w₂) +
      w₂ * (minkDotC epsK b * w₁ - minkDotC epsK u₁ * minkDotC k b))

/-- Reconstructed soft-expanded tree waveform `κ³ m₁ m₂ (c₁/ω + c₂ log ω + c₃ ω log ω)`
(`Soft_expansion.tex:411-435`). -/
noncomputable def softTreeWaveform (kappa m₁ m₂ : ℂ) (u₁ u₂ b b₂ k epsK : Fin 4 → ℂ)
    (w₁ w₂ γ ω : ℂ) : ℂ :=
  kappa ^ 3 * m₁ * m₂ * (softCoeffC1 u₁ u₂ b k epsK w₁ w₂ γ / ω +
    softCoeffC2 u₁ u₂ epsK w₁ w₂ γ * Complex.log ω +
    softCoeffC3 u₁ u₂ b b₂ k epsK w₁ w₂ γ * ω * Complex.log ω)

theorem fieldStrengthContract_gauge_invariant (k epsK u v : Fin 4 → ℂ) (α : ℂ) :
    fieldStrengthContract k (epsK + α • k) u v = fieldStrengthContract k epsK u v := by
  rw [fieldStrengthContract_def, fieldStrengthContract_def, minkDotC_add_left, minkDotC_smul_left,
    minkDotC_add_right, minkDotC_smul_right]
  ring

theorem classicalTensorBasis_gauge_invariant (u₁ u₂ b k epsK : Fin 4 → ℂ) (α : ℂ) :
    classicalTensorBasis u₁ u₂ b k (epsK + α • k) = classicalTensorBasis u₁ u₂ b k epsK := by
  simp only [classicalTensorBasis_def, fieldStrengthContract_gauge_invariant]

theorem softWaveformPairing_gauge_invariant (u₁ u₂ b k epsK : Fin 4 → ℂ)
    (C_ibp : Matrix (Fin 3) (Fin 6) ℂ) (J : Fin 6 → ℂ) (α : ℂ) :
    softWaveformPairing u₁ u₂ b k (epsK + α • k) C_ibp J =
      softWaveformPairing u₁ u₂ b k epsK C_ibp J := by
  simp only [softWaveformPairing, classicalTensorBasis_gauge_invariant]

theorem softCoeffC1_eq_fieldStrength {u₁ u₂ b k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) :
    softCoeffC1 u₁ u₂ b k epsK w₁ w₂ γ =
      Complex.I * (2 * γ ^ 2 - 1) * fieldStrengthContract k epsK u₁ u₂ /
        (16 * Real.pi * w₁ ^ 2 * w₂ ^ 2 * (γ ^ 2 - 1) ^ ((1 : ℂ) / 2)) *
        (w₂ * fieldStrengthContract k epsK b u₁ + w₁ * fieldStrengthContract k epsK b u₂) := by
  rw [softCoeffC1, hw₁, hw₂]
  simp only [fieldStrengthContract_def]
  rw [minkDotC_comm u₁ epsK, minkDotC_comm k u₂, minkDotC_comm b k, minkDotC_comm b epsK,
    minkDotC_comm k u₁]
  ring

theorem softCoeffC2_eq_tensorBasis {u₁ u₂ b k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) :
    softCoeffC2 u₁ u₂ epsK w₁ w₂ γ =
      γ * (2 * γ ^ 2 - 3) * classicalTensorBasis u₁ u₂ b k epsK 0 /
        (16 * Real.pi * w₁ * w₂ * (γ ^ 2 - 1) ^ ((3 : ℂ) / 2)) := by
  rw [softCoeffC2, hw₁, hw₂]
  simp only [classicalTensorBasis_def, fieldStrengthContract_def, fin3_vec]
  rw [minkDotC_comm u₁ epsK, minkDotC_comm k u₂]
  ring

theorem softCoeffC3_eq_tensorBasis {u₁ u₂ b b₂ k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) :
    softCoeffC3 u₁ u₂ b b₂ k epsK w₁ w₂ γ =
      -Complex.I * γ * (2 * γ ^ 2 - 3) /
          (16 * Real.pi * w₁ * w₂ * (γ ^ 2 - 1) ^ ((3 : ℂ) / 2)) *
        (minkDotC b₂ k * classicalTensorBasis u₁ u₂ b k epsK 0 -
          w₂ * classicalTensorBasis u₁ u₂ b k epsK 1) := by
  rw [softCoeffC3, hw₁, hw₂]
  simp only [classicalTensorBasis_def, fieldStrengthContract_def, fin3_vec]
  rw [minkDotC_comm u₁ epsK, minkDotC_comm k u₂, minkDotC_comm b k, minkDotC_comm b epsK,
    minkDotC_comm k u₁]
  ring

/-- Symmetric `b = b₁ - b₂` field-strength form of `c₃` (`Soft_expansion.tex:433-434`). -/
theorem softCoeffC3_eq_symmetric_of_sub {u₁ u₂ b b₁ b₂ k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hb : b = b₁ - b₂) (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) :
    softCoeffC3 u₁ u₂ b b₂ k epsK w₁ w₂ γ =
      -Complex.I * γ * (2 * γ ^ 2 - 3) * fieldStrengthContract k epsK u₁ u₂ /
        (16 * Real.pi * w₁ * w₂ * (γ ^ 2 - 1) ^ ((3 : ℂ) / 2)) *
        (w₁ * fieldStrengthContract k epsK b₂ u₂ -
          w₂ * fieldStrengthContract k epsK b₁ u₁) := by
  rw [softCoeffC3, hb, hw₁, hw₂]
  simp only [fieldStrengthContract_def, minkDotC_sub_right]
  rw [minkDotC_comm u₁ epsK, minkDotC_comm k u₂, minkDotC_comm b₂ epsK, minkDotC_comm b₁ epsK,
    minkDotC_comm k u₁, minkDotC_comm k b₁, minkDotC_comm k b₂]
  ring

theorem softCoeffC1_gauge_invariant {u₁ u₂ b k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) (α : ℂ) :
    softCoeffC1 u₁ u₂ b k (epsK + α • k) w₁ w₂ γ = softCoeffC1 u₁ u₂ b k epsK w₁ w₂ γ := by
  simp only [softCoeffC1_eq_fieldStrength hw₁ hw₂, fieldStrengthContract_gauge_invariant]

theorem softCoeffC2_gauge_invariant {u₁ u₂ k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) (α : ℂ) :
    softCoeffC2 u₁ u₂ (epsK + α • k) w₁ w₂ γ = softCoeffC2 u₁ u₂ epsK w₁ w₂ γ := by
  simp only [softCoeffC2_eq_tensorBasis (b := u₁) hw₁ hw₂, classicalTensorBasis_gauge_invariant]

theorem softCoeffC3_gauge_invariant {u₁ u₂ b b₂ k epsK : Fin 4 → ℂ} {w₁ w₂ γ : ℂ}
    (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k) (α : ℂ) :
    softCoeffC3 u₁ u₂ b b₂ k (epsK + α • k) w₁ w₂ γ = softCoeffC3 u₁ u₂ b b₂ k epsK w₁ w₂ γ := by
  simp only [softCoeffC3_eq_tensorBasis hw₁ hw₂, classicalTensorBasis_gauge_invariant]

theorem softTreeWaveform_gauge_invariant {kappa m₁ m₂ w₁ w₂ γ ω : ℂ}
    {u₁ u₂ b b₂ k epsK : Fin 4 → ℂ} (hw₁ : w₁ = minkDotC u₁ k) (hw₂ : w₂ = minkDotC u₂ k)
    (α : ℂ) : softTreeWaveform kappa m₁ m₂ u₁ u₂ b b₂ k (epsK + α • k) w₁ w₂ γ ω =
      softTreeWaveform kappa m₁ m₂ u₁ u₂ b b₂ k epsK w₁ w₂ γ ω := by
  simp only [softTreeWaveform, softCoeffC1_gauge_invariant hw₁ hw₂,
    softCoeffC2_gauge_invariant hw₁ hw₂, softCoeffC3_gauge_invariant hw₁ hw₂]

end

end Papers.arxiv_2510_26874
