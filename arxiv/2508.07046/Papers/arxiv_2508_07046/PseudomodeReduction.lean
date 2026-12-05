module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07046.PseudomodeDynamics
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Schur/Feshbach Reduction and Near-Node Dark-Mode Scaling (`arXiv:2508.07046v2`)

Formalization of the energy-dependent Schur (Feshbach) reduction of the four-mode pseudomode
evolution matrix `M(φ)`, the on-shell effective `2 × 2` reduction and its quartic near-node
Taylor expansion, the `O(ε⁴)` asymptotic proof of the dark-branch decay prefactor `Λ₀`, the
static Schur (`z = 0`) discrepancy, strong-coupling and weak-exchange scaling limits, and the
optimal dipole-dipole exchange peak (`Manuscript.tex` lines 235–274, Appendix C.2–C.4).

## Formalization Notes and repairs formalized here
- **Eq. `(eq:feshbach)` sign (`Manuscript.tex` line 716)**: the paper writes
  `det[z I₂ - A(φ) - Σ(z, φ)] det[z I₂ - D] = 0`; the exact Schur factorization is
  `det[z I₂ - A(φ) + Σ(z, φ)] det[z I₂ - D] = 0` (`det_fourModeMatrix_sub_scalar_eq_schur`
  and `eq_feshbach_sign_counterexample`).
- **Node label (`Manuscript.tex` lines 741, 760)**: the text writes `φ₀ = π / 2` while using
  `z₀ = -i(ω₀ - J)` and expanding `cos² φ = 1 - ε² + ε⁴/3`, which holds at `φ₀ = 0, π`
  (`node_label_pi_div_two_counterexample`), whereas `φ = π / 2` is the symmetric dark node
  (`fourMode_symDarkBranch_asymptotics`).
- **Eq. `(eq:MeffOnShell)` sign (`Manuscript.tex` line 778)**: the paper writes
  `A(φ) - (g² / (-λ + i(2ω₀ - J))) (...)`; since `λ - i(2ω₀ - J) = -(-λ + i(2ω₀ - J))`,
  `A(φ) - Σ(z₀, φ)` carries a `+` sign (`effectiveTwoLevelMatrix_onShell`), and the minus
  sign in Eq. `(eq:MeffOnShell)` flips the decay rate negative
  (`eq_MeffOnShell_sign_counterexample`).
-/

namespace Papers.arxiv_2508_07046

open Complex Filter Asymptotics
open scoped Topology

public section

/-! ### 1. Exact energy-dependent Schur (Feshbach) reduction -/

private lemma bathSubScalar_eq_smul (ω₀ lam : ℝ) (z : ℂ) :
    bathBlockMatrix ω₀ lam - z • (1 : Matrix (Fin 2) (Fin 2) ℂ) =
      (-(z + (lam : ℂ) - I * (ω₀ : ℂ))) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma smul_one_inv {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hc, one_smul]

/-- Explicit matrix formula for the energy-dependent self-energy
`Σ(z, φ) = B(φ)(D - z I₂)⁻¹ C` (`Manuscript.tex`, Eqs. `eq:selfenergy`). -/
theorem fourModeSelfEnergy_eq_mul (ω₀ g lam φ : ℝ) {z : ℂ}
    (hz : z + (lam : ℂ) - I * (ω₀ : ℂ) ≠ 0) :
    couplingBlockMatrix g φ *
        (bathBlockMatrix ω₀ lam - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹ *
        sensorBlockMatrix g =
      fourModeSelfEnergy ω₀ g lam φ z := by
  have hc : -(z + (lam : ℂ) - I * (ω₀ : ℂ)) ≠ 0 := neg_ne_zero.mpr hz
  rw [bathSubScalar_eq_smul, smul_one_inv hc, inv_neg, sensorBlockMatrix_def, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.mul_one, Matrix.mul_one, smul_smul]
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Matrix.smul_apply, couplingBlockMatrix_apply, fourModeSelfEnergy_apply,
      smul_eq_mul, Fin.isValue, Fin.zero_eta, ↓reduceIte, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hz]
    ring_nf
    rw [Complex.I_sq]
    ring
  · simp only [Matrix.smul_apply, couplingBlockMatrix_apply, fourModeSelfEnergy_apply,
      smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
    field_simp [hz]
  · simp only [Matrix.smul_apply, couplingBlockMatrix_apply, fourModeSelfEnergy_apply,
      smul_eq_mul, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, one_ne_zero]
    field_simp [hz]
  · simp only [Matrix.smul_apply, couplingBlockMatrix_apply, fourModeSelfEnergy_apply,
      smul_eq_mul, Fin.isValue, Fin.mk_one, ↓reduceIte, one_ne_zero, Complex.ofReal_mul,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    field_simp [hz]
    ring_nf
    rw [Complex.I_sq]
    ring

/-- Exact energy-dependent Schur (Feshbach) determinant factorization of `M(φ) - z I₄`:
`det(M(φ) - z I₄) = det(z I₂ - A(φ) + Σ(z, φ)) det(z I₂ - D)`.
This repairs the `- Σ(z, φ)` sign in `Manuscript.tex` Eq. `(eq:feshbach)` (line 716). -/
theorem det_fourModeMatrix_sub_scalar_eq_schur (ω₀ J g lam φ : ℝ) {z : ℂ}
    (hz : z + (lam : ℂ) - I * (ω₀ : ℂ) ≠ 0) :
    (fourModeMatrix ω₀ J g lam φ - z • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitBlockMatrix ω₀ J +
          fourModeSelfEnergy ω₀ g lam φ z).det *
        (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bathBlockMatrix ω₀ lam).det := by
  have hsub :
      (fourModeMatrix ω₀ J g lam φ - z • (1 : Matrix (Fin 4) (Fin 4) ℂ)).submatrix
          fourModeSplitEquiv fourModeSplitEquiv =
        Matrix.fromBlocks
          (qubitBlockMatrix ω₀ J - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (couplingBlockMatrix g φ)
          (sensorBlockMatrix g)
          (bathBlockMatrix ω₀ lam - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [fourModeMatrix_def, fourModeSplitEquiv_def, Matrix.one_apply]
  have hdet_eq :
      (fourModeMatrix ω₀ J g lam φ - z • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
        (Matrix.fromBlocks
          (qubitBlockMatrix ω₀ J - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))
          (couplingBlockMatrix g φ)
          (sensorBlockMatrix g)
          (bathBlockMatrix ω₀ lam - z • (1 : Matrix (Fin 2) (Fin 2) ℂ))).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  let Dmat : Matrix (Fin 2) (Fin 2) ℂ :=
    bathBlockMatrix ω₀ lam - z • (1 : Matrix (Fin 2) (Fin 2) ℂ)
  have hc : -(z + (lam : ℂ) - I * (ω₀ : ℂ)) ≠ 0 := neg_ne_zero.mpr hz
  let c : ℂ := -(z + (lam : ℂ) - I * (ω₀ : ℂ))
  have hDmat : Dmat = c • (1 : Matrix (Fin 2) (Fin 2) ℂ) := bathSubScalar_eq_smul ω₀ lam z
  let instDmat : Invertible Dmat :=
    ⟨c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℂ),
      by rw [hDmat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
           inv_mul_cancel₀ hc, one_smul],
      by rw [hDmat, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
           mul_inv_cancel₀ hc, one_smul]⟩
  have hinv_eq : ⅟Dmat = Dmat⁻¹ := (Matrix.inv_eq_left_inv (invOf_mul_self Dmat)).symm
  rw [hdet_eq, Matrix.det_fromBlocks₂₂, hinv_eq]
  dsimp only [Dmat]
  rw [fourModeSelfEnergy_eq_mul ω₀ g lam φ hz]
  have hneg2 : ∀ X : Matrix (Fin 2) (Fin 2) ℂ, (-X).det = X.det := by
    intro X
    rw [Matrix.det_neg, Fintype.card_fin]
    norm_num
  have h1 : Dmat.det = (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bathBlockMatrix ω₀ lam).det := by
    rw [← hneg2 Dmat]
    congr 1
    ext i j
    simp [Dmat]
  have h2 :
      (qubitBlockMatrix ω₀ J - z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
          fourModeSelfEnergy ω₀ g lam φ z).det =
        (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitBlockMatrix ω₀ J +
          fourModeSelfEnergy ω₀ g lam φ z).det := by
    rw [← hneg2 (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitBlockMatrix ω₀ J +
      fourModeSelfEnergy ω₀ g lam φ z)]
    congr 1
    ext i j
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply]
    ring
  rw [h1, h2, mul_comm]

/-- Exact closed-form characteristic polynomial of `M(φ)` valid for all `z : ℂ`:
`det(M(φ) - z I₄) =
  (z + λ - i ω₀) [ (z + λ - i ω₀)(z + i(ω₀ + J))(z + i(ω₀ - J)) + 2 g² ((z + i(ω₀ + J)) sin² φ +
    (z + i(ω₀ - J)) cos² φ) ]`. -/
theorem det_fourModeMatrix_sub_scalar_poly (ω₀ J g lam φ : ℝ) (z : ℂ) :
    (fourModeMatrix ω₀ J g lam φ - z • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
      (z + (lam : ℂ) - I * (ω₀ : ℂ)) *
        ((z + (lam : ℂ) - I * (ω₀ : ℂ)) *
            (z + I * ((ω₀ + J : ℝ) : ℂ)) * (z + I * ((ω₀ - J : ℝ) : ℂ)) +
          2 * (g : ℂ) ^ 2 *
            ((z + I * ((ω₀ + J : ℝ) : ℂ)) * ((Real.sin φ ^ 2 : ℝ) : ℂ) +
              (z + I * ((ω₀ - J : ℝ) : ℂ)) * ((Real.cos φ ^ 2 : ℝ) : ℂ))) := by
  have h_ne : ∀ w : ℂ, w + (lam : ℂ) - I * (ω₀ : ℂ) ≠ 0 →
      (fourModeMatrix ω₀ J g lam φ - w • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det =
        (w + (lam : ℂ) - I * (ω₀ : ℂ)) *
          ((w + (lam : ℂ) - I * (ω₀ : ℂ)) *
              (w + I * ((ω₀ + J : ℝ) : ℂ)) * (w + I * ((ω₀ - J : ℝ) : ℂ)) +
            2 * (g : ℂ) ^ 2 *
              ((w + I * ((ω₀ + J : ℝ) : ℂ)) * ((Real.sin φ ^ 2 : ℝ) : ℂ) +
                (w + I * ((ω₀ - J : ℝ) : ℂ)) * ((Real.cos φ ^ 2 : ℝ) : ℂ))) := by
    intro w hw
    rw [det_fourModeMatrix_sub_scalar_eq_schur ω₀ J g lam φ hw, Matrix.det_fin_two,
      Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
      qubitBlockMatrix_apply, bathBlockMatrix_apply, fourModeSelfEnergy_apply,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_add, Complex.ofReal_sub]
    have htrig : ((Real.sin (2 * φ) : ℝ) : ℂ) ^ 2 =
        4 * ((Real.sin φ ^ 2 : ℝ) : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) := by
      have hre : Real.sin (2 * φ) ^ 2 = 4 * Real.sin φ ^ 2 * Real.cos φ ^ 2 := by
        rw [Real.sin_two_mul]; ring
      exact_mod_cast hre
    have hsum : ((Real.cos φ ^ 2 : ℝ) : ℂ) + ((Real.sin φ ^ 2 : ℝ) : ℂ) = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq φ
    have hc2 : ((Real.cos φ ^ 2 : ℝ) : ℂ) = 1 - ((Real.sin φ ^ 2 : ℝ) : ℂ) :=
      eq_sub_of_add_eq hsum
    rw [hc2] at htrig ⊢
    have hd : w + (lam : ℂ) - I * (ω₀ : ℂ) ≠ 0 := hw
    have htrig' : ((Real.sin (2 * φ) : ℝ) : ℂ) ^ 2 -
        4 * ((Real.sin φ ^ 2 : ℝ) : ℂ) * (1 - ((Real.sin φ ^ 2 : ℝ) : ℂ)) = 0 :=
      sub_eq_zero.mpr htrig
    field_simp [hd]
    linear_combination
      ((g : ℂ) ^ 4 * (w + (lam : ℂ) - I * (ω₀ : ℂ)) ^ 2 *
        ((Real.sin (2 * φ) : ℝ) : ℂ) ^ 2) * I_sq -
      ((g : ℂ) ^ 4 * (w + (lam : ℂ) - I * (ω₀ : ℂ)) ^ 2) * htrig'
  let F : ℂ → ℂ := fun w ↦
    (fourModeMatrix ω₀ J g lam φ - w • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det
  let G : ℂ → ℂ := fun w ↦
    (w + (lam : ℂ) - I * (ω₀ : ℂ)) *
      ((w + (lam : ℂ) - I * (ω₀ : ℂ)) *
          (w + I * ((ω₀ + J : ℝ) : ℂ)) * (w + I * ((ω₀ - J : ℝ) : ℂ)) +
        2 * (g : ℂ) ^ 2 *
          ((w + I * ((ω₀ + J : ℝ) : ℂ)) * ((Real.sin φ ^ 2 : ℝ) : ℂ) +
            (w + I * ((ω₀ - J : ℝ) : ℂ)) * ((Real.cos φ ^ 2 : ℝ) : ℂ)))
  have hF_cont : Continuous F := by
    simp only [F, Matrix.det_apply]
    fun_prop
  have hG_cont : Continuous G := by fun_prop
  let seq : ℕ → ℂ := fun n ↦ z + (((n : ℝ) + 1)⁻¹ : ℂ)
  have hseq_lim : Tendsto seq atTop (𝓝 z) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [seq] using
      tendsto_const_nhds.add (Complex.continuous_ofReal.continuousAt.tendsto.comp h0)
  have hev : ∀ᶠ n : ℕ in atTop, F (seq n) = G (seq n) := by
    by_cases hz0 : z + (lam : ℂ) - I * (ω₀ : ℂ) = 0
    · filter_upwards with n
      refine h_ne (seq n) ?_
      have hnz : (((n : ℝ) + 1)⁻¹ : ℂ) ≠ 0 := by
        exact_mod_cast (inv_ne_zero (by positivity : (n : ℝ) + 1 ≠ 0))
      have heq : seq n + (lam : ℂ) - I * (ω₀ : ℂ) = (((n : ℝ) + 1)⁻¹ : ℂ) := by
        simp only [seq]
        linear_combination hz0
      rw [heq]
      exact hnz
    · have hcont : ContinuousAt (fun w : ℂ ↦ w + (lam : ℂ) - I * (ω₀ : ℂ)) z := by fun_prop
      have hlim_nz : Tendsto (fun n : ℕ ↦ seq n + (lam : ℂ) - I * (ω₀ : ℂ)) atTop
          (𝓝 (z + (lam : ℂ) - I * (ω₀ : ℂ))) := hcont.tendsto.comp hseq_lim
      have hev_nz : ∀ᶠ n : ℕ in atTop, seq n + (lam : ℂ) - I * (ω₀ : ℂ) ≠ 0 :=
        hlim_nz.eventually_ne hz0
      filter_upwards [hev_nz] with n hn
      exact h_ne (seq n) hn
  exact tendsto_nhds_unique (hF_cont.continuousAt.tendsto.comp hseq_lim)
    ((hG_cont.continuousAt.tendsto.comp hseq_lim).congr' (hev.mono fun _ h ↦ h.symm))

/-- Explicit numerical values witnessing the `- Σ(z, φ)` sign discrepancy in
`Manuscript.tex` Eq. `(eq:feshbach)` (line 716) at `ω₀ = 1, J = 0, g = 1, λ = 1, φ = 0, z = 0`:
the true determinant is `2 + 4 i`, whereas `det[z I₂ - A - Σ] det[z I₂ - D]` evaluates to `-2`. -/
theorem eq_feshbach_sign_discrepancy :
    (fourModeMatrix 1 0 1 1 0 - (0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = 2 + 4 * I ∧
      ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitBlockMatrix 1 0 -
          fourModeSelfEnergy 1 1 1 0 0).det *
        ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bathBlockMatrix 1 1).det = -2 := by
  constructor
  · rw [det_fourModeMatrix_sub_scalar_poly]
    simp only [Real.sin_zero, Real.cos_zero]
    norm_num [Complex.ext_iff]
  · rw [Matrix.det_fin_two, Matrix.det_fin_two]
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Fin.isValue, ↓reduceIte,
      zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero, qubitBlockMatrix_apply,
      bathBlockMatrix_apply, fourModeSelfEnergy_apply, Real.cos_zero, Real.sin_zero]
    have hden : (1 - I : ℂ) ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp at this
    push_cast
    simp only [zero_add, add_zero, sub_zero, mul_one, one_pow, mul_zero]
    field_simp [hden]
    apply Complex.ext
    · simp only [Complex.mul_re, sq]
      norm_num
    · simp only [Complex.mul_im, sq]
      norm_num

/-- Case-1 counterexample refuting the `- Σ(z, φ)` sign in `Manuscript.tex` Eq. `(eq:feshbach)`
(line 716), demonstrating that `+ Σ(z, φ)` (`det_fourModeMatrix_sub_scalar_eq_schur`) is
required. -/
theorem eq_feshbach_sign_counterexample :
    (fourModeMatrix 1 0 1 1 0 - (0 : ℂ) • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det ≠
      ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - qubitBlockMatrix 1 0 -
          fourModeSelfEnergy 1 1 1 0 0).det *
        ((0 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - bathBlockMatrix 1 1).det := by
  obtain ⟨h1, h2⟩ := eq_feshbach_sign_discrepancy
  rw [h1, h2]
  intro h
  have him := congrArg Complex.im h
  norm_num at him

/-- Energy-dependent effective `2 × 2` qubit Hamiltonian `M_eff(z, φ) = A(φ) - Σ(z, φ)`. -/
@[expose] noncomputable def effectiveTwoLevelMatrix (ω₀ J g lam φ : ℝ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  qubitBlockMatrix ω₀ J - fourModeSelfEnergy ω₀ g lam φ z

theorem effectiveTwoLevelMatrix_def (ω₀ J g lam φ : ℝ) (z : ℂ) :
    effectiveTwoLevelMatrix ω₀ J g lam φ z =
      qubitBlockMatrix ω₀ J - fourModeSelfEnergy ω₀ g lam φ z := rfl

@[simp]
theorem effectiveTwoLevelMatrix_apply (ω₀ J g lam φ : ℝ) (z : ℂ) (i j : Fin 2) :
    effectiveTwoLevelMatrix ω₀ J g lam φ z i j =
      qubitBlockMatrix ω₀ J i j - fourModeSelfEnergy ω₀ g lam φ z i j := rfl

/-- On-shell self-energy `Σ(z₀, φ)` evaluated at `z₀ = -i(ω₀ - J)`
(`Manuscript.tex`, Eq. `eq:sigmaOnShell`, line 746). -/
theorem fourModeSelfEnergy_onShell (ω₀ J g lam φ : ℝ) :
    fourModeSelfEnergy ω₀ g lam φ (-I * ((ω₀ - J : ℝ) : ℂ)) =
      ((g : ℂ) ^ 2 / ((lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ))) •
        Matrix.of fun i j ↦
          if i = 0 then
            (if j = 0 then ((2 * Real.cos φ ^ 2 : ℝ) : ℂ) else I * ((Real.sin (2 * φ) : ℝ) : ℂ))
          else
            (if j = 0 then -I * ((Real.sin (2 * φ) : ℝ) : ℂ)
             else ((2 * Real.sin φ ^ 2 : ℝ) : ℂ)) := by
  rw [fourModeSelfEnergy_def]
  congr 2
  push_cast
  ring

/-- On-shell effective `2 × 2` matrix `M_eff(z₀, φ) = A(φ) - Σ(z₀, φ)` at `z₀ = -i(ω₀ - J)`.
Because `λ - i(2ω₀ - J) = -(-λ + i(2ω₀ - J))`, writing the denominator as `-λ + i(2ω₀ - J)`
carries a `+` sign rather than the `-` sign written in `Manuscript.tex` Eq. `(eq:MeffOnShell)`
(line 778). -/
theorem effectiveTwoLevelMatrix_onShell (ω₀ J g lam φ : ℝ) :
    effectiveTwoLevelMatrix ω₀ J g lam φ (-I * ((ω₀ - J : ℝ) : ℂ)) =
      qubitBlockMatrix ω₀ J +
        ((g : ℂ) ^ 2 / (-(lam : ℂ) + I * ((2 * ω₀ - J : ℝ) : ℂ))) •
          Matrix.of fun i j ↦
            if i = 0 then
              (if j = 0 then ((2 * Real.cos φ ^ 2 : ℝ) : ℂ)
               else I * ((Real.sin (2 * φ) : ℝ) : ℂ))
            else
              (if j = 0 then -I * ((Real.sin (2 * φ) : ℝ) : ℂ)
               else ((2 * Real.sin φ ^ 2 : ℝ) : ℂ)) := by
  rw [effectiveTwoLevelMatrix_def, fourModeSelfEnergy_onShell, sub_eq_add_neg, ← neg_smul]
  congr 2
  rw [show -(lam : ℂ) + I * ((2 * ω₀ - J : ℝ) : ℂ) =
      -((lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)) by ring, div_neg]

/-! ### 2. Quartic near-node Taylor expansions and node-label note -/

private lemma complex_exp_five_bound {x : ℝ} (hx : |x| ≤ 1) :
    ‖Complex.exp ((x : ℂ) * I) -
        (1 + (x : ℂ) * I + ((x : ℂ) * I) ^ 2 / 2 + ((x : ℂ) * I) ^ 3 / 6 +
          ((x : ℂ) * I) ^ 4 / 24)‖ ≤
      |x| ^ 5 * (6 / 600 : ℝ) := by
  have hnorm : ‖(x : ℂ) * I‖ = |x| := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  have hb := Complex.exp_bound (x := (x : ℂ) * I) (by rw [hnorm]; exact hx) (n := 5) (by norm_num)
  have hsum :
      (∑ m ∈ Finset.range 5, ((x : ℂ) * I) ^ m / (m.factorial : ℂ)) =
        1 + (x : ℂ) * I + ((x : ℂ) * I) ^ 2 / 2 + ((x : ℂ) * I) ^ 3 / 6 +
          ((x : ℂ) * I) ^ 4 / 24 := by
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one, Nat.cast_mul,
      pow_zero, pow_one, div_one]
    norm_num
  rw [hsum, hnorm] at hb
  convert hb using 2
  norm_num

private lemma abs_re_le_norm (z : ℂ) : |z.re| ≤ ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.abs_le_sqrt (by linarith [sq_nonneg z.im])

private lemma abs_im_le_norm (z : ℂ) : |z.im| ≤ ‖z‖ := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  exact Real.abs_le_sqrt (by linarith [sq_nonneg z.re])

private lemma taylor_poly_split (t : ℝ) :
    1 + (t : ℂ) * I + ((t : ℂ) * I) ^ 2 / 2 + ((t : ℂ) * I) ^ 3 / 6 +
      ((t : ℂ) * I) ^ 4 / 24 =
      ((1 - t ^ 2 / 2 + t ^ 4 / 24 : ℝ) : ℂ) + ((t - t ^ 3 / 6 : ℝ) : ℂ) * I := by
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, I_sq]; ring
  push_cast
  linear_combination ((t : ℂ) ^ 2 / 2) * I_sq + ((t : ℂ) ^ 3 / 6) * hI3 +
    ((t : ℂ) ^ 4 / 24) * hI4

private lemma abs_cos_sub_quartic_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24)| ≤ |t| ^ 5 * (6 / 600 : ℝ) := by
  have hre :
      (Complex.exp ((t : ℂ) * I) -
          (1 + (t : ℂ) * I + ((t : ℂ) * I) ^ 2 / 2 + ((t : ℂ) * I) ^ 3 / 6 +
            ((t : ℂ) * I) ^ 4 / 24)).re =
        Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24) := by
    rw [taylor_poly_split, Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero, add_zero]
  rw [← hre]
  exact (abs_re_le_norm _).trans (complex_exp_five_bound ht)

private lemma abs_sin_sub_cubic_le {t : ℝ} (ht : |t| ≤ 1) :
    |Real.sin t - (t - t ^ 3 / 6)| ≤ |t| ^ 5 * (6 / 600 : ℝ) := by
  have him :
      (Complex.exp ((t : ℂ) * I) -
          (1 + (t : ℂ) * I + ((t : ℂ) * I) ^ 2 / 2 + ((t : ℂ) * I) ^ 3 / 6 +
            ((t : ℂ) * I) ^ 4 / 24)).im =
        Real.sin t - (t - t ^ 3 / 6) := by
    rw [taylor_poly_split, Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.add_im,
      Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  rw [← him]
  exact (abs_im_le_norm _).trans (complex_exp_five_bound ht)

private lemma eventually_abs_two_mul_le_one : ∀ᶠ ε : ℝ in 𝓝 0, |2 * ε| ≤ 1 := by
  refine Metric.eventually_nhds_iff.mpr ⟨1 / 2, by norm_num, fun {ε} hε ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hε
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- Quartic Taylor expansion of `cos²(π + ε)` (`Manuscript.tex`, lines 764–766). -/
theorem cos_sq_add_pi_sub_taylor_isBigO :
    (fun ε : ℝ ↦ Real.cos (Real.pi + ε) ^ 2 - (1 - ε ^ 2 + ε ^ 4 / 3)) =O[𝓝 0]
      (fun ε ↦ ε ^ 5) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(4 / 25 : ℝ), ?_⟩
  filter_upwards [eventually_abs_two_mul_le_one] with ε hε
  have hcos : Real.cos (Real.pi + ε) ^ 2 = 1 / 2 + Real.cos (2 * ε) / 2 := by
    rw [Real.cos_add]
    simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, neg_sq, Real.cos_sq]
  have hdiff :
      Real.cos (Real.pi + ε) ^ 2 - (1 - ε ^ 2 + ε ^ 4 / 3) =
        (Real.cos (2 * ε) - (1 - (2 * ε) ^ 2 / 2 + (2 * ε) ^ 4 / 24)) / 2 := by
    rw [hcos]
    ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hdiff, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    |Real.cos (2 * ε) - (1 - (2 * ε) ^ 2 / 2 + (2 * ε) ^ 4 / 24)| / 2
      ≤ (|2 * ε| ^ 5 * (6 / 600 : ℝ)) / 2 := by
          gcongr
          exact abs_cos_sub_quartic_le hε
    _ = (4 / 25 : ℝ) * |ε ^ 5| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow, abs_pow]
          ring

/-- Quartic Taylor expansion of `sin²(π + ε)` (`Manuscript.tex`, lines 764–766). -/
theorem sin_sq_add_pi_sub_taylor_isBigO :
    (fun ε : ℝ ↦ Real.sin (Real.pi + ε) ^ 2 - (ε ^ 2 - ε ^ 4 / 3)) =O[𝓝 0]
      (fun ε ↦ ε ^ 5) := by
  have h :
      (fun ε : ℝ ↦ Real.sin (Real.pi + ε) ^ 2 - (ε ^ 2 - ε ^ 4 / 3)) =
        fun ε : ℝ ↦ -(Real.cos (Real.pi + ε) ^ 2 - (1 - ε ^ 2 + ε ^ 4 / 3)) := by
    ext ε
    rw [Real.sin_sq]
    ring
  rw [h]
  exact cos_sq_add_pi_sub_taylor_isBigO.neg_left

/-- Quartic Taylor expansion of `sin(2(π + ε))` (`Manuscript.tex`, lines 764–766). -/
theorem sin_two_mul_add_pi_sub_taylor_isBigO :
    (fun ε : ℝ ↦ Real.sin (2 * (Real.pi + ε)) - (2 * ε - 4 / 3 * ε ^ 3)) =O[𝓝 0]
      (fun ε ↦ ε ^ 5) := by
  refine Asymptotics.isBigO_iff.mpr ⟨(8 / 25 : ℝ), ?_⟩
  filter_upwards [eventually_abs_two_mul_le_one] with ε hε
  have hsin : Real.sin (2 * (Real.pi + ε)) = Real.sin (2 * ε) := by
    rw [mul_add, add_comm, Real.sin_add_two_pi]
  have hpoly : 2 * ε - 4 / 3 * ε ^ 3 = 2 * ε - (2 * ε) ^ 3 / 6 := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hsin, hpoly]
  calc
    |Real.sin (2 * ε) - (2 * ε - (2 * ε) ^ 3 / 6)|
      ≤ |2 * ε| ^ 5 * (6 / 600 : ℝ) := abs_sin_sub_cubic_le hε
    _ = (8 / 25 : ℝ) * |ε ^ 5| := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow, abs_pow]
          ring

/-- Quartic Taylor expansion of `cos² ε` around `φ₀ = 0`. -/
theorem cos_sq_zero_sub_taylor_isBigO :
    (fun ε : ℝ ↦ Real.cos ε ^ 2 - (1 - ε ^ 2 + ε ^ 4 / 3)) =O[𝓝 0] (fun ε ↦ ε ^ 5) := by
  have heq : (fun ε : ℝ ↦ Real.cos ε ^ 2 - (1 - ε ^ 2 + ε ^ 4 / 3)) =
      fun ε : ℝ ↦ Real.cos (Real.pi + ε) ^ 2 - (1 - ε ^ 2 + ε ^ 4 / 3) := by
    ext ε
    rw [Real.cos_add]
    simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, neg_sq]
  rw [heq]
  exact cos_sq_add_pi_sub_taylor_isBigO

/-- Quartic Taylor expansion of `sin² ε` around `φ₀ = 0`. -/
theorem sin_sq_zero_sub_taylor_isBigO :
    (fun ε : ℝ ↦ Real.sin ε ^ 2 - (ε ^ 2 - ε ^ 4 / 3)) =O[𝓝 0] (fun ε ↦ ε ^ 5) := by
  have heq : (fun ε : ℝ ↦ Real.sin ε ^ 2 - (ε ^ 2 - ε ^ 4 / 3)) =
      fun ε : ℝ ↦ Real.sin (Real.pi + ε) ^ 2 - (ε ^ 2 - ε ^ 4 / 3) := by
    ext ε
    rw [Real.sin_add]
    simp only [Real.sin_pi, Real.cos_pi, zero_mul, zero_add]
    ring
  rw [heq]
  exact sin_sq_add_pi_sub_taylor_isBigO

/-- Quartic Taylor expansion of `sin(2ε)` around `φ₀ = 0`. -/
private lemma sin_two_mul_zero_sub_taylor_isBigO :
    (fun ε : ℝ ↦ Real.sin (2 * ε) - (2 * ε - 4 / 3 * ε ^ 3)) =O[𝓝 0] (fun ε ↦ ε ^ 5) := by
  simpa [mul_add, add_comm, Real.sin_add_two_pi] using sin_two_mul_add_pi_sub_taylor_isBigO

/-- Counterexample explaining the node-label mixup at `Manuscript.tex` lines 741 and 760:
at `φ₀ = π / 2`, `cos²(φ₀) = 0 ≠ 1`, so the expansion `cos²(φ₀ + ε) = 1 - ε² + ε⁴ / 3`
(`Manuscript.tex` line 764) and the antisymmetric dark-state decoupling `sin(φ₀) = 0` hold at
`φ₀ = 0` or `π` (`d_node = π / k₀`), whereas `φ₀ = π / 2` is the symmetric dark node. -/
theorem node_label_pi_div_two_counterexample :
    Real.cos (Real.pi / 2 + 0) ^ 2 ≠ 1 - (0 : ℝ) ^ 2 + (0 : ℝ) ^ 4 / 3 ∧
      Real.sin (Real.pi / 2) ≠ 0 := by
  simp

/-! ### 3. Near-node `O(ε⁴)` dark-eigenvalue and decay-rate asymptotics -/

/-- Quadratic complex eigenvalue shift coefficient of the antisymmetric dark branch around
`z₀ = -i(ω₀ - J)` at `φ = π + ε`:
`δz(ε) = darkEigenShift ω₀ J g lam * ε² + O(ε⁴)`. -/
@[expose] noncomputable def darkEigenShift (ω₀ J g lam : ℝ) : ℂ :=
  -2 * I * (g : ℂ) ^ 2 * (J : ℂ) /
    ((g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 + I * (J : ℂ) * (lam : ℂ))

theorem darkEigenShift_def (ω₀ J g lam : ℝ) :
    darkEigenShift ω₀ J g lam =
      -2 * I * (g : ℂ) ^ 2 * (J : ℂ) /
        ((g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 + I * (J : ℂ) * (lam : ℂ)) := rfl

private lemma neg_imag_div_re (a b c : ℝ) :
    -((c : ℂ) * I / ((a : ℂ) + (b : ℂ) * I)).re = -(c * b) / (a ^ 2 + b ^ 2) := by
  rw [Complex.div_re, Complex.normSq_apply]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.add_re, Complex.add_im, neg_zero, add_zero, zero_add]
  ring

/-- The negative real part of `darkEigenShift` equals the dark-branch decay prefactor `Λ₀`
(`Manuscript.tex`, Eqs. `eq:gammadark_correct` and `eq:Tdf_exact`). -/
theorem darkEigenShift_neg_re (ω₀ J g lam : ℝ) :
    -(darkEigenShift ω₀ J g lam).re = darkDecayPrefactor ω₀ J g lam := by
  rw [darkEigenShift_def, darkDecayPrefactor_def]
  have hden :
      (g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 + I * (J : ℂ) * (lam : ℂ) =
        ((g ^ 2 + 2 * J * ω₀ - J ^ 2 : ℝ) : ℂ) + ((J * lam : ℝ) : ℂ) * I := by
    push_cast; ring
  have hnum : -2 * I * (g : ℂ) ^ 2 * (J : ℂ) = ((-2 * g ^ 2 * J : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [hden, hnum, neg_imag_div_re]
  ring

private lemma cos_pi_add_sq (ε : ℝ) : Real.cos (Real.pi + ε) ^ 2 = 1 - Real.sin ε ^ 2 := by
  rw [Real.cos_add]
  simp only [Real.cos_pi, Real.sin_pi, neg_one_mul, zero_mul, sub_zero, neg_sq, Real.cos_sq']

private lemma sin_pi_add_sq (ε : ℝ) : Real.sin (Real.pi + ε) ^ 2 = Real.sin ε ^ 2 := by
  rw [Real.sin_add]
  simp only [Real.sin_pi, Real.cos_pi, zero_mul, zero_add]
  ring

private lemma sin_two_pi_add_sq (ε : ℝ) :
    Real.sin (2 * (Real.pi + ε)) ^ 2 = 4 * Real.sin ε ^ 2 * (1 - Real.sin ε ^ 2) := by
  rw [mul_add, add_comm, Real.sin_add_two_pi, Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']
  ring

/-- Exact shifted cubic polynomial identity around `z₀ = -i(ω₀ - J)` at `φ = π + ε`:
all `δ * sin²(ε)` terms cancel identically, leaving the polynomial linear in `sin²(ε)`. -/
theorem fourModeChar_shifted_antisym (ω₀ J g lam ε : ℝ) (δ : ℂ) :
    let z : ℂ := -I * ((ω₀ - J : ℝ) : ℂ) + δ
    (z + (lam : ℂ) - I * (ω₀ : ℂ)) *
        (z + I * ((ω₀ + J : ℝ) : ℂ)) * (z + I * ((ω₀ - J : ℝ) : ℂ)) +
      2 * (g : ℂ) ^ 2 *
        ((z + I * ((ω₀ + J : ℝ) : ℂ)) * ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) +
          (z + I * ((ω₀ - J : ℝ) : ℂ)) * ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ)) =
      δ * ((δ + (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)) *
          (δ + 2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2) +
        4 * I * (g : ℂ) ^ 2 * (J : ℂ) * ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
  dsimp only
  have hcos : ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ) = 1 - ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast cos_pi_add_sq ε
  have hsin : ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) = ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast sin_pi_add_sq ε
  rw [hcos, hsin]
  simp only [Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

private lemma sin_sq_sub_sq_isBigO :
    (fun ε : ℝ ↦ ((Real.sin ε ^ 2 : ℝ) : ℂ) - ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0]
      (fun ε ↦ ε ^ 4) := by
  have hsin := sin_sq_zero_sub_taylor_isBigO
  have hev1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
    refine Metric.eventually_nhds_iff.mpr ⟨1, by norm_num, fun {ε} hε ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hε
    exact le_of_lt hε
  have h5 : (fun ε : ℝ ↦ ε ^ 5) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [hev1] with ε hε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, show ε ^ 5 = ε ^ 4 * ε by ring, abs_mul,
      abs_pow]
    exact mul_le_of_le_one_right (by positivity) hε
  have h4 : (fun ε : ℝ ↦ -(ε ^ 4 / 3 : ℝ)) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(1 / 3 : ℝ), ?_⟩
    filter_upwards with ε
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), div_eq_inv_mul]
    linarith [abs_nonneg (ε ^ 4)]
  have hreal : (fun ε : ℝ ↦ Real.sin ε ^ 2 - ε ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    have heq : (fun ε : ℝ ↦ Real.sin ε ^ 2 - ε ^ 2) =
        fun ε : ℝ ↦ (Real.sin ε ^ 2 - (ε ^ 2 - ε ^ 4 / 3)) + (-(ε ^ 4 / 3)) := by
      ext ε; ring
    rw [heq]
    exact (hsin.trans h5).add h4
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hreal
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with ε hε
  rw [← Complex.ofReal_sub, Complex.norm_real]
  exact hε

private lemma solve_shifted_branch_isBigO {D₀ c : ℂ} (hD : D₀ ≠ 0)
    {δ R u E : ℝ → ℂ} (hδ0 : Tendsto δ (𝓝 0) (𝓝 0))
    (hR : R =O[𝓝 0] (fun ε : ℝ ↦ ‖δ ε‖ + ε ^ 2))
    (hu : (fun ε : ℝ ↦ u ε - ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0] (fun ε ↦ ε ^ 4))
    (hE : E =O[𝓝 0] (fun ε ↦ ε ^ 4))
    (heq : ∀ᶠ ε : ℝ in 𝓝 0, δ ε * (D₀ + R ε) + c * u ε + E ε = 0) :
    (fun ε : ℝ ↦ δ ε - (-c / D₀) * ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
  have hDpos : 0 < ‖D₀‖ := norm_pos_iff.mpr hD
  have hR0 : Tendsto R (𝓝 0) (𝓝 0) := by
    have hnorm0 : Tendsto (fun ε : ℝ ↦ ‖δ ε‖ + ε ^ 2) (𝓝 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ‖δ ε‖) (𝓝 0) (𝓝 0) := by simpa using hδ0.norm
      have h2 : Tendsto (fun ε : ℝ ↦ ε ^ 2) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_pow 2 : Continuous fun x : ℝ ↦ x ^ 2).tendsto 0
      simpa using h1.add h2
    exact hR.trans_tendsto hnorm0
  have hden_lb : ∀ᶠ ε : ℝ in 𝓝 0, ‖D₀‖ / 2 ≤ ‖D₀ + R ε‖ := by
    have hlim : Tendsto (fun ε : ℝ ↦ ‖D₀ + R ε‖) (𝓝 0) (𝓝 ‖D₀‖) := by
      simpa using (tendsto_const_nhds.add hR0).norm
    exact (hlim.eventually (Ioi_mem_nhds (by linarith : ‖D₀‖ / 2 < ‖D₀‖))).mono
      fun _ h ↦ le_of_lt h
  have h42 : (fun ε : ℝ ↦ ε ^ 4) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    have hev : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
      refine Metric.eventually_nhds_iff.mpr ⟨1, by norm_num, fun {ε} hε ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hε
      exact le_of_lt hε
    filter_upwards [hev] with ε hε
    have hε_le : ε ^ 2 ≤ 1 := by
      have habs := abs_le.mp hε
      nlinarith
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, show ε ^ 4 = ε ^ 2 * ε ^ 2 by ring,
      abs_mul, abs_of_nonneg (sq_nonneg ε)]
    exact mul_le_of_le_one_right (by positivity) hε_le
  have hu2 : u =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    have heq_u : u = fun ε : ℝ ↦ (u ε - ((ε ^ 2 : ℝ) : ℂ)) + ((ε ^ 2 : ℝ) : ℂ) := by
      ext ε; ring
    have hsq : (fun ε : ℝ ↦ ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards with ε
      rw [Complex.norm_real, one_mul]
    rw [heq_u]
    exact (hu.trans h42).add hsq
  have hE2 : E =O[𝓝 0] (fun ε ↦ ε ^ 2) := hE.trans h42
  have hδ2 : δ =O[𝓝 0] (fun ε ↦ ε ^ 2) := by
    obtain ⟨Cu, hCu⟩ := Asymptotics.isBigO_iff.mp hu2
    obtain ⟨CE, hCE⟩ := Asymptotics.isBigO_iff.mp hE2
    refine Asymptotics.isBigO_iff.mpr ⟨(‖c‖ * max Cu 0 + max CE 0) / (‖D₀‖ / 2), ?_⟩
    filter_upwards [heq, hden_lb, hCu, hCE] with ε heqε hlb h1 h2
    have hprod : δ ε * (D₀ + R ε) = -(c * u ε + E ε) := by linear_combination heqε
    have hnorm_lhs : ‖δ ε‖ * (‖D₀‖ / 2) ≤ ‖δ ε * (D₀ + R ε)‖ := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hlb (norm_nonneg _)
    have hnorm_rhs : ‖-(c * u ε + E ε)‖ ≤ (‖c‖ * max Cu 0 + max CE 0) * ‖ε ^ 2‖ := by
      rw [norm_neg]
      calc
        ‖c * u ε + E ε‖ ≤ ‖c * u ε‖ + ‖E ε‖ := norm_add_le _ _
        _ = ‖c‖ * ‖u ε‖ + ‖E ε‖ := by rw [norm_mul]
        _ ≤ ‖c‖ * (max Cu 0 * ‖ε ^ 2‖) + max CE 0 * ‖ε ^ 2‖ := by
            gcongr
            · exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
            · exact h2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
        _ = (‖c‖ * max Cu 0 + max CE 0) * ‖ε ^ 2‖ := by ring
    have hhalf_pos : 0 < ‖D₀‖ / 2 := by positivity
    rw [div_mul_eq_mul_div, le_div_iff₀ hhalf_pos]
    calc
      ‖δ ε‖ * (‖D₀‖ / 2) ≤ ‖δ ε * (D₀ + R ε)‖ := hnorm_lhs
      _ = ‖-(c * u ε + E ε)‖ := by rw [hprod]
      _ ≤ (‖c‖ * max Cu 0 + max CE 0) * ‖ε ^ 2‖ := hnorm_rhs
  have hR2 : R =O[𝓝 0] (fun ε : ℝ ↦ ε ^ 2) := by
    have hsum : (fun ε : ℝ ↦ ‖δ ε‖ + ε ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 2) :=
      hδ2.norm_left.add (Asymptotics.isBigO_refl _ _)
    exact hR.trans hsum
  have hδR4 : (fun ε : ℝ ↦ δ ε * R ε) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    have hmul := hδ2.mul hR2
    simpa [← pow_add, show (2 : ℕ) + 2 = 4 by norm_num] using hmul
  have hmain : (fun ε : ℝ ↦ D₀ * (δ ε - (-c / D₀) * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0]
      (fun ε ↦ ε ^ 4) := by
    have hcomb : (fun ε : ℝ ↦ -(δ ε * R ε) - c * (u ε - ((ε ^ 2 : ℝ) : ℂ)) - E ε) =O[𝓝 0]
        (fun ε ↦ ε ^ 4) :=
      ((hδR4.neg_left.sub (hu.const_mul_left c)).sub hE)
    refine hcomb.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
    filter_upwards [heq] with ε heqε
    have hD_cancel : D₀ * ((-c / D₀) * ((ε ^ 2 : ℝ) : ℂ)) = -c * ((ε ^ 2 : ℝ) : ℂ) := by
      field_simp [hD]
    calc
      -(δ ε * R ε) - c * (u ε - ((ε ^ 2 : ℝ) : ℂ)) - E ε
        = δ ε * D₀ + c * ((ε ^ 2 : ℝ) : ℂ) - (δ ε * (D₀ + R ε) + c * u ε + E ε) := by ring
      _ = δ ε * D₀ + c * ((ε ^ 2 : ℝ) : ℂ) := by rw [heqε, sub_zero]
      _ = D₀ * (δ ε - (-c / D₀) * ((ε ^ 2 : ℝ) : ℂ)) := by rw [mul_sub, hD_cancel]; ring
  obtain ⟨Cm, hCm⟩ := Asymptotics.isBigO_iff.mp hmain
  refine Asymptotics.isBigO_iff.mpr ⟨max Cm 0 / ‖D₀‖, ?_⟩
  filter_upwards [hCm] with ε hε
  rw [norm_mul, mul_comm ‖D₀‖] at hε
  have hle : max Cm 0 / ‖D₀‖ * ‖ε ^ 4‖ = (max Cm 0 * ‖ε ^ 4‖) / ‖D₀‖ := by ring
  rw [hle, le_div_iff₀ hDpos]
  exact hε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

private lemma fourMode_d_ne_zero {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    (lam : ℂ) - I * (x : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.zero_re] at hre
  linarith

private lemma neg_re_isBigO_of_shift {z : ℝ → ℂ} {s : ℂ} {ω₀ J r : ℝ} (hr : -s.re = r)
    (hz : (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) + s * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0]
      (fun ε ↦ ε ^ 4)) :
    (fun ε : ℝ ↦ -(z ε).re - r * ε ^ 2) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hz
  refine Asymptotics.isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with ε hε
  have hre :
      -(z ε).re - r * ε ^ 2 =
        -((z ε - (-I * ((ω₀ - J : ℝ) : ℂ) + s * ((ε ^ 2 : ℝ) : ℂ))).re) := by
    rw [← hr]
    simp only [Complex.sub_re, Complex.add_re, Complex.neg_re, Complex.mul_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_self, neg_zero, zero_add,
      mul_zero, sub_zero]
    ring
  rw [Real.norm_eq_abs, hre, abs_neg]
  exact (abs_re_le_norm _).trans hε

private lemma decay_rate_isBigO_of_eigenShift {z : ℝ → ℂ} {ω₀ J g lam : ℝ}
    (hz : (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
      darkEigenShift ω₀ J g lam * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4)) :
    (fun ε : ℝ ↦ -(z ε).re - darkDecayPrefactor ω₀ J g lam * ε ^ 2) =O[𝓝 0]
      (fun ε ↦ ε ^ 4) :=
  neg_re_isBigO_of_shift (darkEigenShift_neg_re ω₀ J g lam) hz

/-- Exact `O(ε⁴)` asymptotic expansion of the antisymmetric dark eigenvalue branch `z(ε)` of the
full four-mode matrix `M(π + ε)` (`Manuscript.tex`, Eqs. `eq:gammadark_correct`, `eq:Tdf_exact`,
and `eq:D1:alpha`). Holds for ANY branch `z` satisfying `det(M(π + ε) - z(ε) I₄) = 0` and
`z(ε) → -i(ω₀ - J)` as `ε → 0`. -/
theorem fourMode_darkBranch_asymptotics (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnd : (g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 +
      I * (J : ℂ) * (lam : ℂ) ≠ 0)
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (fourModeMatrix ω₀ J g lam (Real.pi + ε) -
        z ε • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
        darkEigenShift ω₀ J g lam * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ -(z ε).re - darkDecayPrefactor ω₀ J g lam * ε ^ 2) =O[𝓝 0]
        (fun ε ↦ ε ^ 4) := by
  let δ : ℝ → ℂ := fun ε ↦ z ε + I * ((ω₀ - J : ℝ) : ℂ)
  have hδ0 : Tendsto δ (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ z ε + I * ((ω₀ - J : ℝ) : ℂ)) (𝓝 0)
        (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ) + I * ((ω₀ - J : ℝ) : ℂ))) :=
      htend.add tendsto_const_nhds
    simpa [δ] using this
  let D₀ : ℂ := ((lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)) * (2 * I * (J : ℂ)) +
    2 * (g : ℂ) ^ 2
  have hD₀_eq : D₀ = 2 * ((g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 +
      I * (J : ℂ) * (lam : ℂ)) := by
    simp only [D₀]
    push_cast
    linear_combination (-2 * (2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2)) * I_sq
  have hD : D₀ ≠ 0 := by rw [hD₀_eq]; exact mul_ne_zero (by norm_num) hnd
  let c : ℂ := 4 * I * (g : ℂ) ^ 2 * (J : ℂ)
  have hshift : -c / D₀ = darkEigenShift ω₀ J g lam := by
    rw [hD₀_eq, darkEigenShift_def]
    simp only [c]
    field_simp [hnd]
    ring
  let d : ℂ := (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)
  let R : ℝ → ℂ := fun ε ↦ δ ε * (δ ε + d + 2 * I * (J : ℂ))
  have hR : R =O[𝓝 0] (fun ε : ℝ ↦ ‖δ ε‖ + ε ^ 2) := by
    let M0 : ℂ := d + 2 * I * (J : ℂ)
    have hMpos : ‖M0‖ < ‖M0‖ + 1 := by linarith
    have hbd : ∀ᶠ ε : ℝ in 𝓝 0, ‖δ ε + M0‖ ≤ ‖M0‖ + 1 := by
      have hlim : Tendsto (fun ε : ℝ ↦ ‖δ ε + M0‖) (𝓝 0) (𝓝 ‖M0‖) := by
        simpa using (hδ0.add tendsto_const_nhds).norm
      exact (hlim.eventually (Iio_mem_nhds hMpos)).mono fun _ h ↦ le_of_lt h
    refine Asymptotics.isBigO_iff.mpr ⟨‖M0‖ + 1, ?_⟩
    filter_upwards [hbd] with ε hε
    calc
      ‖R ε‖ = ‖δ ε‖ * ‖δ ε + M0‖ := by
        simp only [R, M0, add_assoc]
        exact norm_mul _ _
      _ ≤ ‖δ ε‖ * (‖M0‖ + 1) := mul_le_mul_of_nonneg_left hε (norm_nonneg _)
      _ = (‖M0‖ + 1) * ‖δ ε‖ := mul_comm _ _
      _ ≤ (‖M0‖ + 1) * ‖‖δ ε‖ + ε ^ 2‖ := by
          gcongr
          rw [Real.norm_of_nonneg (by positivity)]
          linarith [sq_nonneg ε]
  have hd_nz : d ≠ 0 := fourMode_d_ne_zero hlam (2 * ω₀ - J)
  have hev_p : ∀ᶠ ε : ℝ in 𝓝 0,
      δ ε * (D₀ + R ε) + c * ((Real.sin ε ^ 2 : ℝ) : ℂ) + 0 = 0 := by
    have hlim_bath : Tendsto (fun ε : ℝ ↦ z ε + (lam : ℂ) - I * (ω₀ : ℂ)) (𝓝 0) (𝓝 d) := by
      have : Tendsto (fun ε : ℝ ↦ z ε + (lam : ℂ) - I * (ω₀ : ℂ)) (𝓝 0)
          (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ) + (lam : ℂ) - I * (ω₀ : ℂ))) :=
        (htend.add tendsto_const_nhds).sub tendsto_const_nhds
      convert this using 2
      simp only [d]
      push_cast
      ring
    have hbath_nz : ∀ᶠ ε : ℝ in 𝓝 0, z ε + (lam : ℂ) - I * (ω₀ : ℂ) ≠ 0 :=
      hlim_bath.eventually_ne hd_nz
    filter_upwards [heig, hbath_nz] with ε hdet hb
    rw [det_fourModeMatrix_sub_scalar_poly, mul_eq_zero] at hdet
    have hp := hdet.resolve_left hb
    have hz_eq : z ε = -I * ((ω₀ - J : ℝ) : ℂ) + δ ε := by simp [δ]
    rw [hz_eq, fourModeChar_shifted_antisym] at hp
    simp only [D₀, R, d, c, add_zero]
    linear_combination hp
  have hδ_shift := solve_shifted_branch_isBigO hD hδ0 hR sin_sq_sub_sq_isBigO
    (Asymptotics.isBigO_zero _ _) hev_p
  rw [hshift] at hδ_shift
  have hz_shift :
      (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
        darkEigenShift ω₀ J g lam * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    refine hδ_shift.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
    simp only [δ]
    ring
  exact ⟨hz_shift, decay_rate_isBigO_of_eigenShift hz_shift⟩

private lemma twoLevel_shifted_det_identity (ω₀ J : ℝ) {d : ℂ} (η : ℂ) (hd : d ≠ 0)
    (c2 s2 s22 : ℂ) (hsum : c2 + s2 = 1) (δ : ℂ) :
    let z : ℂ := -I * ((ω₀ - J : ℝ) : ℂ) + δ
    let M : Matrix (Fin 2) (Fin 2) ℂ :=
      qubitBlockMatrix ω₀ J - (η / d) •
        Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 2 * c2 else I * s22)
          else (if j = 0 then -I * s22 else 2 * s2)
    d * (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M).det =
      δ * (d * (δ + 2 * I * (J : ℂ)) + 2 * η) + 4 * I * η * (J : ℂ) * s2 +
        (η ^ 2 / d) * (4 * c2 * s2 - s22 ^ 2) := by
  dsimp only
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply,
    Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, smul_eq_mul, mul_one, mul_zero,
    qubitBlockMatrix_apply, Complex.ofReal_add, Complex.ofReal_sub]
  have hc2 : c2 = 1 - s2 := eq_sub_of_add_eq hsum
  rw [hc2]
  field_simp [hd]
  ring_nf
  rw [I_sq]
  ring

private noncomputable def selfEnergyTrigMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 then
      (if j = 0 then 2 * ((Real.cos φ ^ 2 : ℝ) : ℂ) else I * ((Real.sin (2 * φ) : ℝ) : ℂ))
    else
      (if j = 0 then -I * ((Real.sin (2 * φ) : ℝ) : ℂ) else 2 * ((Real.sin φ ^ 2 : ℝ) : ℂ))

private lemma fourModeSelfEnergy_eq_smul_trigMat (ω₀ g lam φ : ℝ) (z : ℂ) :
    fourModeSelfEnergy ω₀ g lam φ z =
      ((g : ℂ) ^ 2 / (z + (lam : ℂ) - I * (ω₀ : ℂ))) • selfEnergyTrigMat φ := by
  rw [fourModeSelfEnergy_def]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [selfEnergyTrigMat, Complex.ofReal_mul, Complex.ofReal_ofNat]

/-- Exact shifted quadratic identity for the on-shell `2 × 2` effective matrix
`M_eff(z₀, π + ε)`: multiplying by `d = λ - i(2ω₀ - J)` yields the same linear-in-`sin² ε`
identity as the exact 4-mode determinant, with only `(δ + d)` replaced by `d`. -/
theorem effectiveTwoLevel_det_shifted (ω₀ J g lam ε : ℝ) (δ : ℂ)
    (hd : (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ) ≠ 0) :
    let z : ℂ := -I * ((ω₀ - J : ℝ) : ℂ) + δ
    let d : ℂ := (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)
    d * (z • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        effectiveTwoLevelMatrix ω₀ J g lam (Real.pi + ε) (-I * ((ω₀ - J : ℝ) : ℂ))).det =
      δ * (d * (δ + 2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2) +
        4 * I * (g : ℂ) ^ 2 * (J : ℂ) * ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
  dsimp only
  have hcos : ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ) = 1 - ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast cos_pi_add_sq ε
  have hsin : ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) = ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast sin_pi_add_sq ε
  have htrig : ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ) ^ 2 =
      4 * ((Real.sin ε ^ 2 : ℝ) : ℂ) * (1 - ((Real.sin ε ^ 2 : ℝ) : ℂ)) := by
    exact_mod_cast sin_two_pi_add_sq ε
  have hid := twoLevel_shifted_det_identity ω₀ J ((g : ℂ) ^ 2) hd
    ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ) ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ)
    ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ)
    (by exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi + ε)) δ
  have hmat :
      effectiveTwoLevelMatrix ω₀ J g lam (Real.pi + ε) (-I * ((ω₀ - J : ℝ) : ℂ)) =
        qubitBlockMatrix ω₀ J -
          ((g : ℂ) ^ 2 / ((lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ))) •
            selfEnergyTrigMat (Real.pi + ε) := by
    rw [effectiveTwoLevelMatrix_def, fourModeSelfEnergy_eq_smul_trigMat]
    congr 2
    push_cast
    ring
  rw [hmat, show selfEnergyTrigMat (Real.pi + ε) = Matrix.of fun i j ↦
      if i = 0 then
        (if j = 0 then 2 * ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ)
         else I * ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ))
      else
        (if j = 0 then -I * ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ)
         else 2 * ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ)) from rfl, hid, hcos, hsin, htrig]
  ring

private lemma solve_twoLevel_general {ω₀ J : ℝ} {d η : ℂ} (hd : d ≠ 0)
    (hD_nz : d * (2 * I * (J : ℂ)) + 2 * η ≠ 0)
    {c2 s2 s22 : ℝ → ℂ} (hsum : ∀ ε, c2 ε + s2 ε = 1)
    (hs2 : (fun ε : ℝ ↦ s2 ε - ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0] (fun ε ↦ ε ^ 4))
    (hE : (fun ε : ℝ ↦ (η ^ 2 / d) * (4 * c2 ε * s2 ε - s22 ε ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 4))
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (qubitBlockMatrix ω₀ J - (η / d) • Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 2 * c2 ε else I * s22 ε)
          else (if j = 0 then -I * s22 ε else 2 * s2 ε))).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
        (-(4 * I * η * (J : ℂ)) / (d * (2 * I * (J : ℂ)) + 2 * η)) *
          ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
  let δ : ℝ → ℂ := fun ε ↦ z ε + I * ((ω₀ - J : ℝ) : ℂ)
  have hδ0 : Tendsto δ (𝓝 0) (𝓝 0) := by
    have : Tendsto (fun ε : ℝ ↦ z ε + I * ((ω₀ - J : ℝ) : ℂ)) (𝓝 0)
        (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ) + I * ((ω₀ - J : ℝ) : ℂ))) :=
      htend.add tendsto_const_nhds
    simpa [δ] using this
  let D₀ : ℂ := d * (2 * I * (J : ℂ)) + 2 * η
  let c : ℂ := 4 * I * η * (J : ℂ)
  let R : ℝ → ℂ := fun ε ↦ d * δ ε
  let E : ℝ → ℂ := fun ε ↦ (η ^ 2 / d) * (4 * c2 ε * s2 ε - s22 ε ^ 2)
  have hR : R =O[𝓝 0] (fun ε : ℝ ↦ ‖δ ε‖ + ε ^ 2) := by
    refine Asymptotics.isBigO_iff.mpr ⟨‖d‖, ?_⟩
    filter_upwards with ε
    calc
      ‖R ε‖ = ‖d‖ * ‖δ ε‖ := norm_mul _ _
      _ ≤ ‖d‖ * ‖‖δ ε‖ + ε ^ 2‖ := by
          gcongr
          rw [Real.norm_of_nonneg (by positivity)]
          linarith [sq_nonneg ε]
  have hev_p : ∀ᶠ ε : ℝ in 𝓝 0, δ ε * (D₀ + R ε) + c * s2 ε + E ε = 0 := by
    filter_upwards [heig] with ε hdet
    have hmul := congrArg (d * ·) hdet
    rw [mul_zero] at hmul
    have hz_eq : z ε = -I * ((ω₀ - J : ℝ) : ℂ) + δ ε := by simp [δ]
    rw [hz_eq, twoLevel_shifted_det_identity ω₀ J η hd (c2 ε) (s2 ε) (s22 ε) (hsum ε) (δ ε)]
      at hmul
    simpa only [D₀, R, c, E] using by linear_combination hmul
  have hδ_shift := solve_shifted_branch_isBigO hD_nz hδ0 hR hs2 hE hev_p
  refine hδ_shift.congr' (Eventually.of_forall fun ε ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  simp only [δ, c]
  ring

private lemma solve_twoLevel_piAdd_of_coeff {ω₀ J : ℝ} {d η : ℂ} (hd : d ≠ 0)
    (hD_nz : d * (2 * I * (J : ℂ)) + 2 * η ≠ 0)
    {z : ℝ → ℂ} {M : ℝ → Matrix (Fin 2) (Fin 2) ℂ}
    (hM : ∀ ε : ℝ, M ε = qubitBlockMatrix ω₀ J - (η / d) • selfEnergyTrigMat (Real.pi + ε))
    (heig : ∀ᶠ ε : ℝ in 𝓝 0, (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) - M ε).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
        (-(4 * I * η * (J : ℂ)) / (d * (2 * I * (J : ℂ)) + 2 * η)) *
          ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
  have hE :
      (fun ε : ℝ ↦ (η ^ 2 / d) *
        (4 * ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ) * ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) -
          ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ) ^ 2)) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    have h0 : ∀ ε : ℝ,
        4 * ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ) * ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) -
          ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ) ^ 2 = 0 := by
      intro ε
      have hcos : ((Real.cos (Real.pi + ε) ^ 2 : ℝ) : ℂ) = 1 - ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast cos_pi_add_sq ε
      have hsin : ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) = ((Real.sin ε ^ 2 : ℝ) : ℂ) := by
        exact_mod_cast sin_pi_add_sq ε
      have htrig : ((Real.sin (2 * (Real.pi + ε)) : ℝ) : ℂ) ^ 2 =
          4 * ((Real.sin ε ^ 2 : ℝ) : ℂ) * (1 - ((Real.sin ε ^ 2 : ℝ) : ℂ)) := by
        exact_mod_cast sin_two_pi_add_sq ε
      rw [hcos, hsin, htrig]
      ring
    simp only [h0, mul_zero]
    exact Asymptotics.isBigO_zero _ _
  have hs2 :
      (fun ε : ℝ ↦ ((Real.sin (Real.pi + ε) ^ 2 : ℝ) : ℂ) - ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0]
        (fun ε ↦ ε ^ 4) := by
    simpa [sin_pi_add_sq] using sin_sq_sub_sq_isBigO
  refine solve_twoLevel_general hd hD_nz
    (fun ε ↦ by exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi + ε)) hs2 hE ?_ htend
  filter_upwards [heig] with ε hdet
  simpa [hM ε, selfEnergyTrigMat] using hdet

/-- Exact `O(ε⁴)` asymptotic expansion of the dark eigenvalue branch of the on-shell `2 × 2`
effective matrix `effectiveTwoLevelMatrix` (`Manuscript.tex`, Eqs. `eq:sigmaOnShell`,
`eq:gammadark_correct`). -/
theorem effectiveTwoLevel_darkBranch_asymptotics (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnd : (g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 +
      I * (J : ℂ) * (lam : ℂ) ≠ 0)
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        effectiveTwoLevelMatrix ω₀ J g lam (Real.pi + ε) (-I * ((ω₀ - J : ℝ) : ℂ))).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
        darkEigenShift ω₀ J g lam * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ -(z ε).re - darkDecayPrefactor ω₀ J g lam * ε ^ 2) =O[𝓝 0]
        (fun ε ↦ ε ^ 4) := by
  let d : ℂ := (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)
  have hd_nz : d ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [d, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.zero_re] at hre
    linarith
  have hD_eq : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 =
      2 * ((g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 + I * (J : ℂ) * (lam : ℂ)) := by
    simp only [d]
    push_cast
    linear_combination (-2 * (2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2)) * I_sq
  have hD_nz : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 ≠ 0 := by
    rw [hD_eq]; exact mul_ne_zero (by norm_num) hnd
  have hM : ∀ ε : ℝ,
      effectiveTwoLevelMatrix ω₀ J g lam (Real.pi + ε) (-I * ((ω₀ - J : ℝ) : ℂ)) =
        qubitBlockMatrix ω₀ J - ((g : ℂ) ^ 2 / d) • selfEnergyTrigMat (Real.pi + ε) := by
    intro ε
    rw [effectiveTwoLevelMatrix_def, fourModeSelfEnergy_eq_smul_trigMat]
    congr 2
    rw [div_eq_mul_inv, div_eq_mul_inv]
    congr 1
    simp only [d]
    push_cast
    ring
  have hgen := solve_twoLevel_piAdd_of_coeff hd_nz hD_nz hM heig htend
  have hshift :
      -(4 * I * (g : ℂ) ^ 2 * (J : ℂ)) / (d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2) =
        darkEigenShift ω₀ J g lam := by
    rw [hD_eq, darkEigenShift_def]
    field_simp [hnd]
    ring
  rw [hshift] at hgen
  exact ⟨hgen, decay_rate_isBigO_of_eigenShift hgen⟩

/-- Repaired quartic Taylor polynomial `2 × 2` effective matrix `M_eff^(4)(ε)` around `φ₀ = 0, π`
(`Manuscript.tex` Eq. `eq:MeffOnShell`, lines 771–785, with the repaired `+` sign in front of
`g² / (-λ + i(2ω₀ - J))`). -/
@[expose] noncomputable def effectiveTwoLevelPoly (ω₀ J g lam ε : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  qubitBlockMatrix ω₀ J +
    ((g : ℂ) ^ 2 / (-(lam : ℂ) + I * ((2 * ω₀ - J : ℝ) : ℂ))) •
      Matrix.of fun i j ↦
        if i = 0 then
          (if j = 0 then ((2 * (1 - ε ^ 2 + ε ^ 4 / 3) : ℝ) : ℂ)
           else I * ((2 * ε - 4 / 3 * ε ^ 3 : ℝ) : ℂ))
        else
          (if j = 0 then -I * ((2 * ε - 4 / 3 * ε ^ 3 : ℝ) : ℂ)
           else ((2 * (ε ^ 2 - ε ^ 4 / 3) : ℝ) : ℂ))

theorem effectiveTwoLevelPoly_def (ω₀ J g lam ε : ℝ) :
    effectiveTwoLevelPoly ω₀ J g lam ε =
      qubitBlockMatrix ω₀ J +
        ((g : ℂ) ^ 2 / (-(lam : ℂ) + I * ((2 * ω₀ - J : ℝ) : ℂ))) •
          Matrix.of fun i j ↦
            if i = 0 then
              (if j = 0 then ((2 * (1 - ε ^ 2 + ε ^ 4 / 3) : ℝ) : ℂ)
               else I * ((2 * ε - 4 / 3 * ε ^ 3 : ℝ) : ℂ))
            else
              (if j = 0 then -I * ((2 * ε - 4 / 3 * ε ^ 3 : ℝ) : ℂ)
               else ((2 * (ε ^ 2 - ε ^ 4 / 3) : ℝ) : ℂ)) := rfl

/-- Exact `O(ε⁴)` asymptotic expansion of the dark eigenvalue branch of the repaired quartic
Taylor matrix `effectiveTwoLevelPoly` (`Manuscript.tex`, Eqs. `eq:MeffOnShell` and
`eq:gammadark_correct`). -/
theorem effectiveTwoLevelPoly_darkBranch_asymptotics (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnd : (g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 +
      I * (J : ℂ) * (lam : ℂ) ≠ 0)
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) - effectiveTwoLevelPoly ω₀ J g lam ε).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ z ε - (-I * ((ω₀ - J : ℝ) : ℂ) +
        darkEigenShift ω₀ J g lam * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ -(z ε).re - darkDecayPrefactor ω₀ J g lam * ε ^ 2) =O[𝓝 0]
        (fun ε ↦ ε ^ 4) := by
  let d : ℂ := (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)
  have hd_nz : d ≠ 0 := fourMode_d_ne_zero hlam (2 * ω₀ - J)
  have hD_eq : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 =
      2 * ((g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 + I * (J : ℂ) * (lam : ℂ)) := by
    simp only [d]
    push_cast
    linear_combination (-2 * (2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2)) * I_sq
  have hD_nz : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 ≠ 0 := by
    rw [hD_eq]; exact mul_ne_zero (by norm_num) hnd
  let c2 : ℝ → ℂ := fun ε ↦ ((1 - ε ^ 2 + ε ^ 4 / 3 : ℝ) : ℂ)
  let s2 : ℝ → ℂ := fun ε ↦ ((ε ^ 2 - ε ^ 4 / 3 : ℝ) : ℂ)
  let s22 : ℝ → ℂ := fun ε ↦ ((2 * ε - 4 / 3 * ε ^ 3 : ℝ) : ℂ)
  have hsum : ∀ ε, c2 ε + s2 ε = 1 := fun ε ↦ by simp only [c2, s2]; push_cast; ring
  have hs2 : (fun ε : ℝ ↦ s2 ε - ((ε ^ 2 : ℝ) : ℂ)) =O[𝓝 0] (fun ε ↦ ε ^ 4) := by
    refine Asymptotics.isBigO_iff.mpr ⟨(1 / 3 : ℝ), ?_⟩
    filter_upwards with ε
    have h1 : s2 ε - ((ε ^ 2 : ℝ) : ℂ) = ((-(ε ^ 4 / 3) : ℝ) : ℂ) := by
      simp only [s2]; push_cast; ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs, div_eq_mul_inv, mul_comm, one_div]
  have hE : (fun ε : ℝ ↦ (((g : ℂ) ^ 2) ^ 2 / d) * (4 * c2 ε * s2 ε - s22 ε ^ 2)) =O[𝓝 0]
      (fun ε ↦ ε ^ 4) := by
    have hev1 : ∀ᶠ ε : ℝ in 𝓝 0, |ε| ≤ 1 := by
      refine Metric.eventually_nhds_iff.mpr ⟨1, by norm_num, fun {ε} hε ↦ ?_⟩
      rw [Real.dist_eq, sub_zero] at hε
      exact le_of_lt hε
    refine Asymptotics.isBigO_iff.mpr ⟨‖((g : ℂ) ^ 2) ^ 2 / d‖ * (8 / 9 + 4 / 9), ?_⟩
    filter_upwards [hev1] with ε hε
    have hε2 : ε ^ 2 ≤ 1 := by have habs := abs_le.mp hε; nlinarith
    have hε4 : ε ^ 4 ≤ 1 := by nlinarith [sq_nonneg ε]
    have hε4_nn : 0 ≤ ε ^ 4 := by positivity
    have h64 : |ε ^ 6| ≤ |ε ^ 4| := by
      rw [show ε ^ 6 = ε ^ 4 * ε ^ 2 by ring, abs_mul, abs_of_nonneg (sq_nonneg ε)]
      exact mul_le_of_le_one_right (abs_nonneg _) hε2
    have h84 : |ε ^ 8| ≤ |ε ^ 4| := by
      rw [show ε ^ 8 = ε ^ 4 * ε ^ 4 by ring, abs_mul, abs_of_nonneg hε4_nn]
      exact mul_le_of_le_one_right hε4_nn hε4
    have hpoly : 4 * c2 ε * s2 ε - s22 ε ^ 2 =
        ((8 / 9 : ℝ) : ℂ) * ((ε ^ 6 : ℝ) : ℂ) - ((4 / 9 : ℝ) : ℂ) * ((ε ^ 8 : ℝ) : ℂ) := by
      simp only [c2, s2, s22]; push_cast; ring
    have hns : ‖((8 / 9 : ℝ) : ℂ) * ((ε ^ 6 : ℝ) : ℂ) -
        ((4 / 9 : ℝ) : ℂ) * ((ε ^ 8 : ℝ) : ℂ)‖ ≤ (8 / 9 + 4 / 9) * ‖ε ^ 4‖ := by
      have h1 : ‖((8 / 9 : ℝ) : ℂ) * ((ε ^ 6 : ℝ) : ℂ)‖ = 8 / 9 * |ε ^ 6| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
      have h2 : ‖((4 / 9 : ℝ) : ℂ) * ((ε ^ 8 : ℝ) : ℂ)‖ = 4 / 9 * |ε ^ 8| := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos (by norm_num)]
      have hle := norm_sub_le (((8 / 9 : ℝ) : ℂ) * ((ε ^ 6 : ℝ) : ℂ))
        (((4 / 9 : ℝ) : ℂ) * ((ε ^ 8 : ℝ) : ℂ))
      rw [h1, h2] at hle; rw [Real.norm_eq_abs]; linarith
    rw [hpoly, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left hns (norm_nonneg _)
  have heig' : ∀ᶠ ε : ℝ in 𝓝 0,
      (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (qubitBlockMatrix ω₀ J - ((g : ℂ) ^ 2 / d) • Matrix.of fun i j ↦
          if i = 0 then (if j = 0 then 2 * c2 ε else I * s22 ε)
          else (if j = 0 then -I * s22 ε else 2 * s2 ε))).det = 0 := by
    filter_upwards [heig] with ε hdet
    convert hdet using 3
    rw [effectiveTwoLevelPoly_def]
    have hd_neg : -(lam : ℂ) + I * ((2 * ω₀ - J : ℝ) : ℂ) = -d := by simp only [d]; ring
    rw [hd_neg, div_neg, neg_smul, ← sub_eq_add_neg]
    congr 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [c2, s2, s22, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hgen := solve_twoLevel_general hd_nz hD_nz hsum hs2 hE heig' htend
  have hshift :
      -(4 * I * (g : ℂ) ^ 2 * (J : ℂ)) / (d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2) =
        darkEigenShift ω₀ J g lam := by
    rw [hD_eq, darkEigenShift_def]
    field_simp [hnd]
    ring
  rw [hshift] at hgen
  exact ⟨hgen, decay_rate_isBigO_of_eigenShift hgen⟩

/-- Exact `O(ε⁴)` asymptotic decay rate of the sign-flipped matrix from `Manuscript.tex`
Eq. `(eq:MeffOnShell)` (`A(φ) + Σ(z₀, φ)`): its minus-sign error flips the decay rate negative
(exponential growth) for every `g ≠ 0, J ≠ 0, λ > 0`. -/
theorem eq_MeffOnShell_sign_asymptotics (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnd : -(g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 +
      I * (J : ℂ) * (lam : ℂ) ≠ 0)
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        (qubitBlockMatrix ω₀ J +
          fourModeSelfEnergy ω₀ g lam (Real.pi + ε) (-I * ((ω₀ - J : ℝ) : ℂ)))).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ -(z ε).re -
        (-(2 * g ^ 2 * J ^ 2 * lam /
          (J ^ 2 * lam ^ 2 + (g ^ 2 - 2 * J * ω₀ + J ^ 2) ^ 2))) * ε ^ 2) =O[𝓝 0]
      (fun ε ↦ ε ^ 4) := by
  let d : ℂ := (lam : ℂ) - I * ((2 * ω₀ - J : ℝ) : ℂ)
  have hd_nz : d ≠ 0 := by
    intro h
    have hre := congrArg Complex.re h
    simp only [d, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, Complex.zero_re] at hre
    linarith
  let η : ℂ := -(g : ℂ) ^ 2
  have hD_eq : d * (2 * I * (J : ℂ)) + 2 * η =
      2 * (-(g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 + I * (J : ℂ) * (lam : ℂ)) := by
    simp only [d, η]
    push_cast
    linear_combination (-2 * (2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2)) * I_sq
  have hD_nz : d * (2 * I * (J : ℂ)) + 2 * η ≠ 0 := by
    rw [hD_eq]; exact mul_ne_zero (by norm_num) hnd
  have hM : ∀ ε : ℝ,
      qubitBlockMatrix ω₀ J +
          fourModeSelfEnergy ω₀ g lam (Real.pi + ε) (-I * ((ω₀ - J : ℝ) : ℂ)) =
        qubitBlockMatrix ω₀ J - (η / d) • selfEnergyTrigMat (Real.pi + ε) := by
    intro ε
    rw [fourModeSelfEnergy_eq_smul_trigMat]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    have hcoeff :
        ((g : ℂ) ^ 2 / (-I * ((ω₀ - J : ℝ) : ℂ) + (lam : ℂ) - I * (ω₀ : ℂ))) = -(η / d) := by
      simp only [η, d]
      push_cast
      rw [neg_div, neg_neg, div_eq_mul_inv, div_eq_mul_inv]
      congr 1
      ring
    rw [hcoeff]
    ring
  have hgen := solve_twoLevel_piAdd_of_coeff hd_nz hD_nz hM heig htend
  have hre_coeff :
      -(-(4 * I * η * (J : ℂ)) / (d * (2 * I * (J : ℂ)) + 2 * η)).re =
        -(2 * g ^ 2 * J ^ 2 * lam / (J ^ 2 * lam ^ 2 + (g ^ 2 - 2 * J * ω₀ + J ^ 2) ^ 2)) := by
    have hD_ab : d * (2 * I * (J : ℂ)) + 2 * η =
        2 * (((-(g ^ 2 - 2 * J * ω₀ + J ^ 2) : ℝ) : ℂ) + ((J * lam : ℝ) : ℂ) * I) := by
      rw [hD_eq]
      have ha : (((-(g ^ 2 - 2 * J * ω₀ + J ^ 2) : ℝ) : ℂ)) =
          -(g : ℂ) ^ 2 + 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 := by push_cast; ring
      have hb : ((J * lam : ℝ) : ℂ) = (J : ℂ) * (lam : ℂ) := by push_cast; rfl
      rw [ha, hb]
      ring
    have hc_ab : -(4 * I * η * (J : ℂ)) = 2 * (((2 * g ^ 2 * J : ℝ) : ℂ) * I) := by
      simp only [η]; push_cast; ring
    rw [hD_ab, hc_ab, mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_imag_div_re]
    ring
  exact neg_re_isBigO_of_shift hre_coeff hgen

/-- Concrete counterexample showing Eq. `(eq:MeffOnShell)`'s minus sign (`ω₀ = 1, J = 1, g = 1,`
`λ = 1`) produces a strictly negative decay prefactor `-2 < 0` (exponential growth), whereas the
repaired sign gives `darkDecayPrefactor 1 1 1 1 = 2 / 5 > 0`. -/
theorem eq_MeffOnShell_sign_counterexample :
    -(2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) /
      ((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + ((1 : ℝ) ^ 2 - 2 * 1 * 1 + (1 : ℝ) ^ 2) ^ 2)) = -2 ∧
      -(2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) /
        ((1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 + ((1 : ℝ) ^ 2 - 2 * 1 * 1 + (1 : ℝ) ^ 2) ^ 2)) < 0 ∧
      darkDecayPrefactor 1 1 1 1 = 2 / 5 := by
  rw [darkDecayPrefactor_def]
  norm_num

/-- Symmetric dark-node `O(ε⁴)` asymptotic expansion around `z₀^S = -i(ω₀ + J)` at
`φ = π / 2 + ε` (`Manuscript.tex`, line 242 and line 254): replacing `φ = π + ε` by
`φ = π / 2 + ε` exchanges `cos²` and `sin²` and sends `J ↦ -J`, yielding quadratic decay rate
`darkDecayPrefactor ω₀ (-J) g lam * ε² + O(ε⁴)`. -/
theorem fourMode_symDarkBranch_asymptotics (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnd : (g : ℂ) ^ 2 - 2 * (J : ℂ) * (ω₀ : ℂ) - (J : ℂ) ^ 2 -
      I * (J : ℂ) * (lam : ℂ) ≠ 0)
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (fourModeMatrix ω₀ J g lam (Real.pi / 2 + ε) -
        z ε • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ + J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ z ε - (-I * ((ω₀ + J : ℝ) : ℂ) +
        darkEigenShift ω₀ (-J) g lam * ((ε ^ 2 : ℝ) : ℂ))) =O[𝓝 0] (fun ε ↦ ε ^ 4) ∧
      (fun ε : ℝ ↦ -(z ε).re - darkDecayPrefactor ω₀ (-J) g lam * ε ^ 2) =O[𝓝 0]
        (fun ε ↦ ε ^ 4) := by
  have heig' : ∀ᶠ ε : ℝ in 𝓝 0,
      (fourModeMatrix ω₀ (-J) g lam (Real.pi + ε) -
        z ε • (1 : Matrix (Fin 4) (Fin 4) ℂ)).det = 0 := by
    filter_upwards [heig] with ε hdet
    rw [det_fourModeMatrix_sub_scalar_poly] at hdet ⊢
    have hcos : Real.cos (Real.pi / 2 + ε) ^ 2 = Real.sin (Real.pi + ε) ^ 2 := by
      rw [Real.cos_add, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_sub,
        neg_sq, sin_pi_add_sq]
    have hsin : Real.sin (Real.pi / 2 + ε) ^ 2 = Real.cos (Real.pi + ε) ^ 2 := by
      rw [Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, one_mul, zero_mul, add_zero,
        cos_pi_add_sq, Real.cos_sq']
    rw [hcos, hsin] at hdet
    convert hdet using 3 <;> push_cast <;> ring
  have htend' : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - (-J) : ℝ) : ℂ))) := by
    simpa [sub_neg_eq_add] using htend
  have hnd' : (g : ℂ) ^ 2 + 2 * ((-J : ℝ) : ℂ) * (ω₀ : ℂ) - ((-J : ℝ) : ℂ) ^ 2 +
      I * ((-J : ℝ) : ℂ) * (lam : ℂ) ≠ 0 := by
    convert hnd using 1
    push_cast
    ring
  have hres := fourMode_darkBranch_asymptotics ω₀ (-J) g hlam hnd' heig' htend'
  simpa [sub_neg_eq_add] using hres

/-! ### 4. Static Schur (`z = 0`) comparison, scaling limits, and optimal exchange peak -/

/-- Asymptotic dark-branch decay rate of the static (`z = 0`) Schur complement
`A(φ) - Σ(0, φ)` (`Manuscript.tex`, lines 734–737 and 803–810), proving that freezing `z = 0`
misses the on-shell shift in `(g² + 2 J ω₀ - J²)²` and produces `staticDarkDecayPrefactor`. -/
theorem staticSchur_darkBranch_asymptotics (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hnd : (g : ℂ) ^ 2 + (J : ℂ) * (ω₀ : ℂ) + I * (J : ℂ) * (lam : ℂ) ≠ 0)
    {z : ℝ → ℂ}
    (heig : ∀ᶠ ε : ℝ in 𝓝 0,
      (z ε • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        effectiveTwoLevelMatrix ω₀ J g lam (Real.pi + ε) 0).det = 0)
    (htend : Tendsto z (𝓝 0) (𝓝 (-I * ((ω₀ - J : ℝ) : ℂ)))) :
    (fun ε : ℝ ↦ -(z ε).re - staticDarkDecayPrefactor ω₀ J g lam * ε ^ 2) =O[𝓝 0]
      (fun ε ↦ ε ^ 4) := by
  let d : ℂ := (lam : ℂ) - I * (ω₀ : ℂ)
  have hd_nz : d ≠ 0 := fourMode_d_ne_zero hlam ω₀
  have hD_eq : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 =
      2 * ((g : ℂ) ^ 2 + (J : ℂ) * (ω₀ : ℂ) + I * (J : ℂ) * (lam : ℂ)) := by
    simp only [d]
    linear_combination (-2 * (J : ℂ) * (ω₀ : ℂ)) * I_sq
  have hD_nz : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 ≠ 0 := by
    rw [hD_eq]; exact mul_ne_zero (by norm_num) hnd
  have hM : ∀ ε : ℝ,
      effectiveTwoLevelMatrix ω₀ J g lam (Real.pi + ε) 0 =
        qubitBlockMatrix ω₀ J - ((g : ℂ) ^ 2 / d) • selfEnergyTrigMat (Real.pi + ε) := by
    intro ε
    rw [effectiveTwoLevelMatrix_def, fourModeSelfEnergy_eq_smul_trigMat]
    simp only [d, zero_add]
  have hgen := solve_twoLevel_piAdd_of_coeff hd_nz hD_nz hM heig htend
  have hre_coeff :
      -(-(4 * I * (g : ℂ) ^ 2 * (J : ℂ)) / (d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2)).re =
        staticDarkDecayPrefactor ω₀ J g lam := by
    have hD_ab : d * (2 * I * (J : ℂ)) + 2 * (g : ℂ) ^ 2 =
        2 * (((g ^ 2 + J * ω₀ : ℝ) : ℂ) + ((J * lam : ℝ) : ℂ) * I) := by
      rw [hD_eq]
      have ha : ((g ^ 2 + J * ω₀ : ℝ) : ℂ) = (g : ℂ) ^ 2 + (J : ℂ) * (ω₀ : ℂ) := by
        push_cast; rfl
      have hb : ((J * lam : ℝ) : ℂ) = (J : ℂ) * (lam : ℂ) := by push_cast; rfl
      rw [ha, hb]
      ring
    have hc_ab : -(4 * I * (g : ℂ) ^ 2 * (J : ℂ)) = 2 * (((-2 * g ^ 2 * J : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [hD_ab, hc_ab, mul_div_mul_left _ _ (two_ne_zero : (2 : ℂ) ≠ 0), neg_imag_div_re,
      staticDarkDecayPrefactor_def]
    ring
  exact neg_re_isBigO_of_shift hre_coeff hgen

/-- Strict mismatch between the static (`z = 0`) Schur prefactor and the exact on-shell
dark decay prefactor `Λ₀` whenever `g ≠ 0`, `J ≠ 0`, `λ > 0`, and
`(g² + J ω₀)² ≠ (g² + 2 J ω₀ - J²)²`. -/
theorem staticDarkDecayPrefactor_ne_darkDecayPrefactor {ω₀ J g lam : ℝ}
    (hg : g ≠ 0) (hJ : J ≠ 0) (hlam : 0 < lam)
    (hdiff : (g ^ 2 + J * ω₀) ^ 2 ≠ (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2) :
    staticDarkDecayPrefactor ω₀ J g lam ≠ darkDecayPrefactor ω₀ J g lam := by
  rw [staticDarkDecayPrefactor_def, darkDecayPrefactor_def]
  have hnum : 2 * g ^ 2 * J ^ 2 * lam ≠ 0 := by positivity
  have hd1 : J ^ 2 * lam ^ 2 + (g ^ 2 + J * ω₀) ^ 2 ≠ 0 := by positivity
  have hd2 : J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 ≠ 0 := by positivity
  intro h
  rw [div_eq_div_iff hd1 hd2] at h
  have heq : J ^ 2 * lam ^ 2 + (g ^ 2 + J * ω₀) ^ 2 =
      J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 :=
    mul_left_cancel₀ hnum h.symm
  exact hdiff (by linarith)

/-- Strong-coupling scaling limit (`Manuscript.tex` lines 269 and 826):
`Λ₀(g) / (2 J² λ / g²) → 1` as `g → ∞` for fixed `J ≠ 0, λ > 0`. -/
theorem darkDecayPrefactor_tendsto_strongCoupling (ω₀ J : ℝ) (hJ : J ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun g : ℝ ↦ darkDecayPrefactor ω₀ J g lam / (2 * J ^ 2 * lam / g ^ 2))
      atTop (𝓝 1) := by
  have hev : ∀ᶠ g : ℝ in atTop,
      darkDecayPrefactor ω₀ J g lam / (2 * J ^ 2 * lam / g ^ 2) =
        1 / ((J ^ 2 * lam ^ 2) / g ^ 4 + (1 + (2 * J * ω₀ - J ^ 2) / g ^ 2) ^ 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with g hg
    rw [darkDecayPrefactor_def]
    have hg0 : g ≠ 0 := hg.ne'
    have hlam0 : lam ≠ 0 := hlam.ne'
    have hd : J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 ≠ 0 := by positivity
    have hd' : J ^ 2 * lam ^ 2 / g ^ 4 + (1 + (2 * J * ω₀ - J ^ 2) / g ^ 2) ^ 2 ≠ 0 := by
      have h1 : J ^ 2 * lam ^ 2 / g ^ 4 > 0 := by positivity
      have h2 : (1 + (2 * J * ω₀ - J ^ 2) / g ^ 2) ^ 2 ≥ 0 := sq_nonneg _
      linarith
    field_simp [hg0, hJ, hlam0, hd, hd']
    ring
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hg2 : Tendsto (fun g : ℝ ↦ g ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hg4 : Tendsto (fun g : ℝ ↦ g ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
  have hterm1 : Tendsto (fun g : ℝ ↦ (J ^ 2 * lam ^ 2) / g ^ 4) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg4
  have hterm2 : Tendsto (fun g : ℝ ↦ (1 + (2 * J * ω₀ - J ^ 2) / g ^ 2) ^ 2) atTop (𝓝 1) := by
    have h0 : Tendsto (fun g : ℝ ↦ (2 * J * ω₀ - J ^ 2) / g ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hg2
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h0).pow 2
  have hdiv := (tendsto_const_nhds (x := (1 : ℝ))).div (hterm1.add hterm2) (by norm_num)
  simpa [Pi.div_def, one_div] using hdiv

/-- Weak-exchange scaling limit (`Manuscript.tex` lines 269 and 826):
`Λ₀(J) / (2 J² λ / g²) → 1` as `J → 0, J ≠ 0` for fixed `g ≠ 0, λ > 0`. -/
theorem darkDecayPrefactor_tendsto_weakExchange (ω₀ g : ℝ) (hg : g ≠ 0) {lam : ℝ}
    (hlam : 0 < lam) :
    Tendsto (fun J : ℝ ↦ darkDecayPrefactor ω₀ J g lam / (2 * J ^ 2 * lam / g ^ 2))
      (𝓝[≠] 0) (𝓝 1) := by
  have hev : ∀ᶠ J : ℝ in 𝓝[≠] 0,
      darkDecayPrefactor ω₀ J g lam / (2 * J ^ 2 * lam / g ^ 2) =
        g ^ 4 / (J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin] with J hJ
    have hJ0 : J ≠ 0 := hJ
    rw [darkDecayPrefactor_def]
    have hd : J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 ≠ 0 := by positivity
    field_simp [hg, hJ0, hlam.ne', hd]
  refine Tendsto.congr' (hev.mono fun _ h ↦ h.symm) ?_
  have hcont : ContinuousAt
      (fun J : ℝ ↦ g ^ 4 / (J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2)) 0 := by
    refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
    simp [hg]
  convert hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := ({(0 : ℝ)}ᶜ))) using 2
  have hg4 : g ^ 4 ≠ 0 := pow_ne_zero 4 hg
  rw [show (0 : ℝ) ^ 2 * lam ^ 2 + (g ^ 2 + 2 * 0 * ω₀ - 0 ^ 2) ^ 2 = g ^ 4 by ring,
    div_self hg4]

/-- Upper bound `Λ₀ ≤ 2 g² / λ` for all exchange couplings `J : ℝ` when `λ > 0`
(`Manuscript.tex`, Fig. 3(a) inset, line 243). -/
theorem darkDecayPrefactor_le_peak (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    darkDecayPrefactor ω₀ J g lam ≤ 2 * g ^ 2 / lam := by
  by_cases hden : J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 = 0
  · rw [darkDecayPrefactor_def, hden, div_zero]; positivity
  · have hden_pos : 0 < J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 :=
      lt_of_le_of_ne (by positivity) (Ne.symm hden)
    rw [darkDecayPrefactor_def, div_le_div_iff₀ hden_pos hlam]
    nlinarith [sq_nonneg (g * (g ^ 2 + 2 * J * ω₀ - J ^ 2))]

/-- Characterization of the optimal exchange coupling achieving `Λ₀ = 2 g² / λ`
(`Manuscript.tex`, Fig. 3(a) inset, line 243): for `g ≠ 0` and `λ > 0`, equality holds iff
`J² - 2 J ω₀ - g² = 0`. -/
theorem darkDecayPrefactor_eq_peak_iff (ω₀ J : ℝ) {g lam : ℝ} (hg : g ≠ 0) (hlam : 0 < lam) :
    darkDecayPrefactor ω₀ J g lam = 2 * g ^ 2 / lam ↔ J ^ 2 - 2 * J * ω₀ - g ^ 2 = 0 := by
  by_cases hJ : J = 0
  · subst hJ
    rw [darkDecayPrefactor_def]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
      zero_div, add_zero, sub_zero]
    exact ⟨fun h ↦ absurd h (ne_of_lt (by positivity)),
      fun h ↦ absurd (by linarith : g ^ 2 = 0) (pow_ne_zero 2 hg)⟩
  · have hden_nz : J ^ 2 * lam ^ 2 + (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 ≠ 0 := by positivity
    rw [darkDecayPrefactor_def, div_eq_div_iff hden_nz hlam.ne']
    refine ⟨fun h ↦ ?_, fun h ↦ by rw [show g ^ 2 + 2 * J * ω₀ - J ^ 2 = 0 by linarith]; ring⟩
    have hsq : 2 * g ^ 2 * (g ^ 2 + 2 * J * ω₀ - J ^ 2) ^ 2 = 0 := by linarith
    have hq := sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (by positivity))
    linarith

/-- The positive optimal exchange coupling `J_opt = ω₀ + √(ω₀² + g²)` achieves the exact
peak `Λ₀(J_opt) = 2 g² / λ` with vanishing derivative `dΛ₀/dJ|_{J = J_opt} = 0`
(`Manuscript.tex`, Fig. 3(a) inset, line 243). -/
theorem darkDecayPrefactor_peak_achieved (ω₀ g : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    let J_opt : ℝ := ω₀ + Real.sqrt (ω₀ ^ 2 + g ^ 2)
    darkDecayPrefactor ω₀ J_opt g lam = 2 * g ^ 2 / lam ∧
      HasDerivAt (fun J : ℝ ↦ darkDecayPrefactor ω₀ J g lam) 0 J_opt := by
  intro J_opt
  have hquad : J_opt ^ 2 - 2 * J_opt * ω₀ - g ^ 2 = 0 := by
    have hsq : Real.sqrt (ω₀ ^ 2 + g ^ 2) ^ 2 = ω₀ ^ 2 + g ^ 2 := Real.sq_sqrt (by positivity)
    linarith [show J_opt ^ 2 - 2 * J_opt * ω₀ - g ^ 2 =
      Real.sqrt (ω₀ ^ 2 + g ^ 2) ^ 2 - (ω₀ ^ 2 + g ^ 2) by simp only [J_opt]; ring]
  by_cases hg : g = 0
  · subst hg
    refine ⟨by simp [darkDecayPrefactor_def], ?_⟩
    rw [show (fun J : ℝ ↦ darkDecayPrefactor ω₀ J 0 lam) = fun _ ↦ 0 by
      ext J; simp [darkDecayPrefactor_def]]
    exact hasDerivAt_const J_opt 0
  · refine ⟨(darkDecayPrefactor_eq_peak_iff ω₀ J_opt hg hlam).mpr hquad, ?_⟩
    have hJ_pos : 0 < J_opt := by
      have hle : |ω₀| < Real.sqrt (ω₀ ^ 2 + g ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith [sq_pos_iff.mpr hg])
      linarith [neg_abs_le ω₀]
    let num : ℝ → ℝ := fun J ↦ 2 * g ^ 2 * J ^ 2 * lam
    let q : ℝ → ℝ := fun J ↦ g ^ 2 + 2 * J * ω₀ - J ^ 2
    let den : ℝ → ℝ := fun J ↦ J ^ 2 * lam ^ 2 + q J ^ 2
    have hsq : HasDerivAt (fun J : ℝ ↦ J ^ 2) (2 * J_opt) J_opt := by
      simpa using hasDerivAt_pow 2 J_opt
    have hnum_deriv : HasDerivAt num (4 * g ^ 2 * J_opt * lam) J_opt := by
      convert ((hsq.const_mul (2 * g ^ 2)).mul_const lam) using 1; ring
    have hq_deriv : HasDerivAt q (2 * ω₀ - 2 * J_opt) J_opt := by
      have h1 : HasDerivAt (fun J : ℝ ↦ g ^ 2 + 2 * J * ω₀) (2 * ω₀) J_opt := by
        simpa using (((hasDerivAt_id J_opt).const_mul 2).mul_const ω₀).const_add (g ^ 2)
      exact h1.sub hsq
    have hden_deriv : HasDerivAt den (2 * J_opt * lam ^ 2 + 2 * q J_opt * (2 * ω₀ - 2 * J_opt))
        J_opt := by
      have h1 := hsq.mul_const (lam ^ 2)
      have h2 : HasDerivAt (fun J : ℝ ↦ q J ^ 2) (2 * q J_opt * (2 * ω₀ - 2 * J_opt)) J_opt := by
        convert hq_deriv.pow 2 using 1; ring
      exact h1.add h2
    have hden_nz : den J_opt ≠ 0 := by
      have : 0 < J_opt ^ 2 * lam ^ 2 := mul_pos (sq_pos_of_pos hJ_pos) (sq_pos_of_pos hlam)
      positivity
    have hq0 : q J_opt = 0 := by simp only [q]; linarith
    have hdiv := hnum_deriv.div hden_deriv hden_nz
    have hval0 : (4 * g ^ 2 * J_opt * lam * den J_opt -
        num J_opt * (2 * J_opt * lam ^ 2 + 2 * q J_opt * (2 * ω₀ - 2 * J_opt))) /
        den J_opt ^ 2 = 0 := by
      simp only [num, den, hq0]
      field_simp [hden_nz]
      ring
    rw [hval0] at hdiv
    have hfun : (fun J : ℝ ↦ darkDecayPrefactor ω₀ J g lam) = num / den := by
      ext J
      simp [darkDecayPrefactor_def, num, den, q]
    rw [hfun]
    exact hdiv

end

end Papers.arxiv_2508_07046
