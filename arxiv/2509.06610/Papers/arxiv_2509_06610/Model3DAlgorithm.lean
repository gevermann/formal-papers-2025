module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Montanaro, Lukas Netterdon, Manuel Torrilhon, and Hossein Gorji,
"Fisher entropic Fokker--Planck model of monatomic rarefied gases",
arXiv:2509.06610v1 (staged 2025-09-08 preprint), https://arxiv.org/abs/2509.06610v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2509_06610.EntropyFisher
public import Papers.arxiv_2509_06610.LinearSystem
public import Papers.arxiv_2509_06610.Notation

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.MixedMoments

/-!
# 3D 10-Basis FE-FP Model, Split-Step Integration, and Algorithm 1

Sections 6.1–6.5 (`\label{sec:num}`) and Appendix C (`\label{appendix:c}`) of
Montanaro–Netterdon–Torrilhon–Gorji (`arXiv:2509.06610`, staged 2025-09-08 preprint).
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **3D 10-basis system (Sec. 6.1–6.2)**: `basis3D`, `linearIndependent_option_elim_one_basis3D`,
  `gramMatrix_basis3D_posDef`, `polyLap_basis3D`, `coupledMatrix_basis3D_singular_at_stdGaussian3D`,
  `mixGaussian3D`, `coupledMatrix_basis3D_invertible_witness`, `inv_coupledMatrix_basis3D`,
  `submatrix_inv_basis3D_shermanMorrison`.
- **3D FE-FP drift & momentum conservation (Sec. 6.1)**: `fefpDriftHO3D`, `fefpDrift3D`,
  `momentumC0`, `integral_fefpDrift3D_eq_zero`.
- **Split-step integration & Algorithm 1 (Sec. 6.3–6.5)**: `halfStepVelocity`, `cellMean`,
  `cellEnergyScaleFactor`, `energyScaleFactor`, `cellFinalVelocityUpdate`, `finalVelocityUpdate`,
  `positionUpdate`, `finalVelocityUpdate_conserves_momentum`,
  `finalVelocityUpdate_conserves_energy`, `halfStepVelocity_eulerMaruyama_drift_limit`,
  `halfStepVelocity_eulerMaruyama_noise_limit`, `ParticleState`, `algTimeStep`,
  `algTimeStep_conserves_cell_momentum_and_energy`.
- **Source discrepancy counterexamples (Sec. 6.1, 6.4, App. C)**:
  `source_A_HO_cubic_coeff_counterexample`, `source_momentumC0_counterexample`,
  `source_appendixC_B_not_symm_counterexample`, `source_appendixC_Q_counterexample`,
  `source_appendixC_b_sign_counterexample`, `source_ou_noise_factor_counterexample`,
  `source_energyScaleFactor_fails_conservation_counterexample`.

## Source correspondence (`main.tex`)

- `\label{subsec:model-3d}` (`713–734`), `\label{eq:A-3d}` (`715–721`), `727`: `basis3D`,
  `fefpDriftHO3D`, `fefpDrift3D`, `momentumC0`, `integral_fefpDrift3D_eq_zero`.
- `\label{subsec:computation-system}` (`735–759`): `inv_coupledMatrix_basis3D`,
  `submatrix_inv_basis3D_shermanMorrison`.
- `\label{subsection:time-integration}` (`768–816`), `\label{eq:velocity-update-1}` (`771`),
  `\label{eq:velocity-update-2}` (`775`), `779`, `\label{eq:position-update}` (`812`):
  `halfStepVelocity`, `energyScaleFactor`, `finalVelocityUpdate`, `positionUpdate`,
  `finalVelocityUpdate_conserves_momentum`, `finalVelocityUpdate_conserves_energy`,
  `halfStepVelocity_eulerMaruyama_drift_limit`, `halfStepVelocity_eulerMaruyama_noise_limit`.
- `\label{subsection:final-algorithm}` (`818–848`), `\label{alg:fefp}` (`822–848`):
  `ParticleState`, `algTimeStep`, `algTimeStep_conserves_cell_momentum_and_energy`.
- `\label{appendix:c}` (`1024–1151`): `polyLap_basis3D`,
  `source_appendixC_B_not_symm_counterexample`, `source_appendixC_Q_counterexample`,
  `source_appendixC_b_sign_counterexample`.
-/

public section

namespace Papers.arxiv_2509_06610

open MeasureTheory Real Filter
open scoped Matrix RealInnerProductSpace Topology

/-! ### 1. 3D 10-element polynomial basis, Laplacians, Gram positivity, and coupled system -/

section Basis3D

/-- The 10-element 3D FE-FP velocity polynomial basis (`Sec. 6.1`, `App. C`):
`v₀², v₀v₁, v₀v₂, v₁², v₁v₂, v₂², v₀‖v‖², v₁‖v‖², v₂‖v‖², ‖v‖⁴`. -/
noncomputable def basis3D : Fin 10 → MvPolynomial (Fin 3) ℝ :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 2,
    MvPolynomial.X 1 ^ 2, MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 2 ^ 2,
    MvPolynomial.X 0 * radialEvenPoly 1, MvPolynomial.X 1 * radialEvenPoly 1,
    MvPolynomial.X 2 * radialEvenPoly 1, radialEvenPoly 2]
theorem basis3D_def : basis3D =
    ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1,
      MvPolynomial.X 0 * MvPolynomial.X 2, MvPolynomial.X 1 ^ 2,
      MvPolynomial.X 1 * MvPolynomial.X 2, MvPolynomial.X 2 ^ 2,
      MvPolynomial.X 0 * radialEvenPoly 1, MvPolynomial.X 1 * radialEvenPoly 1,
      MvPolynomial.X 2 * radialEvenPoly 1, radialEvenPoly 2] := by rfl
@[simp, grind =] theorem basis3D_0 : basis3D 0 = MvPolynomial.X 0 ^ 2 := by rfl
@[simp, grind =] theorem basis3D_1 : basis3D 1 = MvPolynomial.X 0 * MvPolynomial.X 1 := by rfl
@[simp, grind =] theorem basis3D_2 : basis3D 2 = MvPolynomial.X 0 * MvPolynomial.X 2 := by rfl
@[simp, grind =] theorem basis3D_3 : basis3D 3 = MvPolynomial.X 1 ^ 2 := by rfl
@[simp, grind =] theorem basis3D_4 : basis3D 4 = MvPolynomial.X 1 * MvPolynomial.X 2 := by rfl
@[simp, grind =] theorem basis3D_5 : basis3D 5 = MvPolynomial.X 2 ^ 2 := by rfl
@[simp, grind =] theorem basis3D_6 : basis3D 6 = MvPolynomial.X 0 * radialEvenPoly 1 := by rfl
@[simp, grind =] theorem basis3D_7 : basis3D 7 = MvPolynomial.X 1 * radialEvenPoly 1 := by rfl
@[simp, grind =] theorem basis3D_8 : basis3D 8 = MvPolynomial.X 2 * radialEvenPoly 1 := by rfl
@[simp, grind =] theorem basis3D_9 : basis3D 9 = radialEvenPoly 2 := by rfl

private lemma sum_fin10 {M : Type*} [AddCommMonoid M] (g : Fin 10 → M) :
    ∑ i : Fin 10, g i = g 0 + g 1 + g 2 + g 3 + g 4 + g 5 + g 6 + g 7 + g 8 + g 9 := by
  have h : (Finset.univ : Finset (Fin 10)).val =
      ↑([0, 1, 2, 3, 4, 5, 6, 7, 8, 9] : List (Fin 10)) := by decide
  rw [Finset.sum, h]; simp [add_assoc]

/-- Linear independence of `{1} ∪ {basis3D α | α : Fin 10}` over `ℝ`. -/
theorem linearIndependent_option_elim_one_basis3D :
    LinearIndependent ℝ (Option.elim' (1 : MvPolynomial (Fin 3) ℝ) basis3D) := by
  rw [Fintype.linearIndependent_iff]; intro w hw
  rw [Fintype.sum_option, sum_fin10] at hw
  have hev : ∀ x : Fin 3 → ℝ,
      w none + w (some 0) * x 0 ^ 2 + w (some 1) * (x 0 * x 1) + w (some 2) * (x 0 * x 2) +
        w (some 3) * x 1 ^ 2 + w (some 4) * (x 1 * x 2) + w (some 5) * x 2 ^ 2 +
        w (some 6) * (x 0 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) +
        w (some 7) * (x 1 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) +
        w (some 8) * (x 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) +
        w (some 9) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 = 0 := fun x ↦ by
    have h0 := congrArg (MvPolynomial.eval x) hw
    simp only [Option.elim'_none, Option.elim'_some, basis3D_0, basis3D_1, basis3D_2, basis3D_3,
      basis3D_4, basis3D_5, basis3D_6, basis3D_7, basis3D_8, basis3D_9, radialEvenPoly_def,
      Fin.sum_univ_three, pow_one, map_add, map_mul, map_pow, map_zero,
      MvPolynomial.smul_eq_C_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, mul_one] at h0
    linarith
  have h000 := hev ![0, 0, 0]
  have h100 := hev ![1, 0, 0]; have hm100 := hev ![-1, 0, 0]; have h200 := hev ![2, 0, 0]
  have h010 := hev ![0, 1, 0]; have h0m10 := hev ![0, -1, 0]
  have h001 := hev ![0, 0, 1]; have h00m1 := hev ![0, 0, -1]
  have h110 := hev ![1, 1, 0]; have h101 := hev ![1, 0, 1]; have h011 := hev ![0, 1, 1]
  norm_num at h000 h100 hm100 h200 h010 h0m10 h001 h00m1 h110 h101 h011
  have hwN : w none = 0 := by linarith
  have hw6 : w (some 6) = 0 := by linarith
  have hw9 : w (some 9) = 0 := by linarith
  have hw0 : w (some 0) = 0 := by linarith
  have hw7 : w (some 7) = 0 := by linarith
  have hw3 : w (some 3) = 0 := by linarith
  have hw8 : w (some 8) = 0 := by linarith
  have hw5 : w (some 5) = 0 := by linarith
  have hw1 : w (some 1) = 0 := by linarith
  have hw2 : w (some 2) = 0 := by linarith
  have hw4 : w (some 4) = 0 := by linarith
  rintro (_ | i); · exact hwN
  · fin_cases i <;> assumption

private lemma polyLap_X_sq (i : Fin 3) : polyLap (MvPolynomial.X i ^ 2) = 2 := by
  rw [polyLap_def]
  simp_rw [show ∀ j : Fin 3, MvPolynomial.pderiv j (MvPolynomial.pderiv j
      (MvPolynomial.X i ^ 2 : MvPolynomial (Fin 3) ℝ)) = if j = i then 2 else 0 from fun j ↦ by
    rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
    by_cases hj : j = i
    · subst hj; have h2C : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := rfl; simp [h2C]
    · simp [hj]]
  simp

private lemma polyLap_X_mul_X_of_ne {i j : Fin 3} (hij : i ≠ j) :
    polyLap (MvPolynomial.X i * MvPolynomial.X j) = 0 := by
  rw [polyLap_def]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [Ne.symm hij]
    · simp [hki, hkj]

private lemma pderiv_radialEvenPoly_one (j : Fin 3) :
    MvPolynomial.pderiv j (radialEvenPoly 1) = 2 * MvPolynomial.X j := by
  rw [radialEvenPoly_def, pow_one, map_sum, Finset.sum_eq_single j]
  · rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_self]; simp
  · intro k _ hkj; rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

private lemma polyLap_X_mul_radialEvenPoly_one (i : Fin 3) :
    polyLap (MvPolynomial.X i * radialEvenPoly 1) = 10 * MvPolynomial.X i := by
  rw [polyLap_def]
  have hterm : ∀ j : Fin 3, MvPolynomial.pderiv j (MvPolynomial.pderiv j
      (MvPolynomial.X i * radialEvenPoly 1)) =
      if j = i then 6 * MvPolynomial.X i else 2 * MvPolynomial.X i := fun j ↦ by
    have h2C : (2 : MvPolynomial (Fin 3) ℝ) = MvPolynomial.C 2 := rfl
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, pderiv_radialEvenPoly_one]
    by_cases hji : j = i
    · subst hji
      simp only [Pi.single_eq_same, ↓reduceIte, one_mul, map_add, pderiv_radialEvenPoly_one,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_self, h2C, MvPolynomial.pderiv_C]
      rw [← h2C]; ring
    · simp only [Pi.single_eq_of_ne (Ne.symm hji), hji, ↓reduceIte, zero_mul, zero_add,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same, h2C,
        MvPolynomial.pderiv_C]
      ring
  simp_rw [hterm]; fin_cases i <;> simp [Fin.sum_univ_three] <;> ring

/-- Exact formal Laplacian formulas for all 10 elements of `basis3D`:
`2, 0, 0, 2, 0, 2, 10 X₀, 10 X₁, 10 X₂, 20 ‖v‖²`. -/
theorem polyLap_basis3D (α : Fin 10) :
    polyLap (basis3D α) =
      (![2, 0, 0, 2, 0, 2, 10 * MvPolynomial.X 0, 10 * MvPolynomial.X 1,
        10 * MvPolynomial.X 2, 20 * radialEvenPoly 1] : Fin 10 → MvPolynomial (Fin 3) ℝ) α := by
  fin_cases α
  · exact polyLap_X_sq 0
  · exact polyLap_X_mul_X_of_ne (by decide)
  · exact polyLap_X_mul_X_of_ne (by decide)
  · exact polyLap_X_sq 1
  · exact polyLap_X_mul_X_of_ne (by decide)
  · exact polyLap_X_sq 2
  · exact polyLap_X_mul_radialEvenPoly_one 0
  · exact polyLap_X_mul_radialEvenPoly_one 1
  · exact polyLap_X_mul_radialEvenPoly_one 2
  · change polyLap (radialEvenPoly 2) = 20 * radialEvenPoly 1
    rw [polyLap_radialEvenPoly_succ 1, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    norm_num; left; exact map_ofNat MvPolynomial.C 20

/-- Positive definiteness of the `10 × 10` Gram matrix `gramMatrix basis3D U f` for any
nonnegative velocity density with positive integral and integrable Gram entries. -/
theorem gramMatrix_basis3D_posDef {U : EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf_nonneg : ∀ v, 0 ≤ f v) (hf_pos : 0 < ∫ v, f v)
    (hR_int : ∀ α β : Fin 10, Integrable
      (fun v ↦ ⟪polyGrad (basis3D α) (v - U), polyGrad (basis3D β) (v - U)⟫ * f v)) :
    (gramMatrix basis3D U f).PosDef :=
  gramMatrix_posDef
    ((show Option.elim' (1 : MvPolynomial (Fin 3) ℝ) basis3D =
        fun x ↦ Option.elim x (1 : MvPolynomial (Fin 3) ℝ) basis3D from
      funext fun x ↦ by cases x <;> rfl) ▸ linearIndependent_option_elim_one_basis3D)
    hf_nonneg hf_pos hR_int

/-- Explicit polynomial gradient of `radialEvenPoly 2 = ‖v‖⁴`: `∇(‖v‖⁴) = 4 ‖v‖² v`. -/
theorem polyGrad_radialEvenPoly_two (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (radialEvenPoly 2) v = (4 * ‖v‖ ^ 2) • v := by
  ext j; rw [radialEvenPoly_def, polyGrad_apply, MvPolynomial.pderiv_pow, map_sum]
  simp_rw [show ∀ k : Fin 3, MvPolynomial.pderiv j (MvPolynomial.X k ^ 2) =
      if k = j then (2 : MvPolynomial (Fin 3) ℝ) * MvPolynomial.X j else 0 from fun k ↦ by
      rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
      by_cases hk : k = j <;> [(subst hk; simp); simp [hk]]]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, map_mul, map_natCast, map_ofNat,
    map_sum, map_pow, MvPolynomial.eval_X, PiLp.smul_apply, smul_eq_mul]
  rw [← EuclideanSpace.real_norm_sq_eq]; ring

private lemma polyGrad_X_sq_apply (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (MvPolynomial.X i ^ 2) v = (2 * v i) • EuclideanSpace.single i 1 := by
  ext j; rw [polyGrad_apply, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X]
  by_cases hj : j = i <;> [(subst hj; simp); simp [hj]]

private lemma polyGrad_X_mul_X (i j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (MvPolynomial.X i * MvPolynomial.X j) v =
      v j • EuclideanSpace.single i 1 + v i • EuclideanSpace.single j 1 := by
  ext k; rw [polyGrad_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, map_add, map_mul,
    MvPolynomial.eval_X]
  by_cases hki : k = i <;> by_cases hkj : k = j <;> simp [hki, hkj, Pi.single_apply, eq_comm]

private lemma polyGrad_X_mul_radialEvenPoly_one (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (MvPolynomial.X i * radialEvenPoly 1) v =
      ‖v‖ ^ 2 • EuclideanSpace.single i 1 + (2 * v i) • v := by
  ext k; rw [polyGrad_apply, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X,
    pderiv_radialEvenPoly_one]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, map_add, map_mul,
    map_ofNat, MvPolynomial.eval_X, eval_radialEvenPoly]
  by_cases hki : k = i <;> simp [hki] <;> ring

private lemma polyGrad_radialEvenPoly_one (v : EuclideanSpace ℝ (Fin 3)) :
    polyGrad (radialEvenPoly 1) v = (2 : ℝ) • v := by
  ext k; rw [polyGrad_apply, pderiv_radialEvenPoly_one]; simp

private lemma stdGaussian_eq_withDensity_stdGaussian3D :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      volume.withDensity fun v ↦ ((stdGaussian3D v).toNNReal : ENNReal) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 3)]
  refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  conv_lhs =>
    rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) =
        stdGaussian3D v by simp [stdGaussian3D_def, neg_div],
      ← Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v)]
  exact ENNReal.ofReal_coe_nnreal

private lemma integrable_eval_mul_stdGaussian3D (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (v : Fin 3 → ℝ) P * stdGaussian3D v) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, add_mul] using hp.fun_add hq
  | monomial s a =>
    have hprod : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ ∏ i : Fin 3, v i ^ s i)
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (ProbabilityTheory.IsGaussian.integrable_prod_clm
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
        (Finset.univ : Finset (Σ i : Fin 3, Fin (s i)))
        (fun p ↦ EuclideanSpace.proj p.1) (fun _ ↦ 0)).congr
        (ae_of_all _ fun v ↦ by simp [Fintype.prod_sigma])
    have hmon : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        MvPolynomial.eval (v : Fin 3 → ℝ) (MvPolynomial.monomial s a))
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
      (hprod.const_mul a).congr (ae_of_all _ fun v ↦ by
        simp [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)])
    rw [stdGaussian_eq_withDensity_stdGaussian3D, integrable_withDensity_iff_integrable_coe_smul
      isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal] at hmon
    refine hmon.congr (ae_of_all _ fun v ↦ ?_); dsimp only
    rw [Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]

private lemma integral_mul_mul_mul_stdGaussian3D (i j k l : Fin 3) :
    ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l * stdGaussian3D v =
      (if i = j then 1 else 0) * (if k = l then 1 else 0) +
      (if i = k then 1 else 0) * (if j = l then 1 else 0) +
      (if i = l then 1 else 0) * (if j = k then 1 else 0) := by
  have hint_eq : ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l * stdGaussian3D v =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * v k * v l
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    rw [stdGaussian_eq_withDensity_stdGaussian3D,
      integral_withDensity_eq_integral_smul
        isVelocityProbDensity_stdGaussian3D.measurable.real_toNNReal]
    congr 1; funext v; rw [NNReal.smul_def,
      Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.nonneg v), smul_eq_mul, mul_comm]
  have hmean : ∫ x : EuclideanSpace ℝ (Fin 3),
      x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) = 0 := by
    ext m; change (EuclideanSpace.proj (𝕜 := ℝ) m) (∫ x : EuclideanSpace ℝ (Fin 3),
      id x ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) = 0
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) m).integral_comp_comm
      ProbabilityTheory.IsGaussian.integrable_id]
    exact ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj m)
  have hcov : ∀ a b : Fin 3, ProbabilityTheory.covarianceBilinDual
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
      (EuclideanSpace.proj a) (EuclideanSpace.proj b) = if a = b then 1 else 0 := fun a b ↦ by
    have hproj : ∀ m : Fin 3, (fun v : EuclideanSpace ℝ (Fin 3) ↦ v m) =
        fun v ↦ ⟪EuclideanSpace.single m (1 : ℝ), v⟫ := fun m ↦
      funext fun v ↦ by rw [EuclideanSpace.inner_single_left, map_one, one_mul]
    rw [ProbabilityTheory.covarianceBilinDual_eq_covariance
      ProbabilityTheory.IsGaussian.memLp_two_id, EuclideanSpace.coe_proj, EuclideanSpace.coe_proj,
      hproj a, hproj b, ← ProbabilityTheory.covarianceBilin_apply_eq_cov
        ProbabilityTheory.IsGaussian.memLp_two_id, ProbabilityTheory.covarianceBilin_stdGaussian,
      innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply,
      eq_comm]
  have h4 := ProbabilityTheory.IsGaussian.integral_mul_mul_mul_sub_dual
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)))
    (EuclideanSpace.proj i) (EuclideanSpace.proj j)
    (EuclideanSpace.proj k) (EuclideanSpace.proj l)
  simp only [id_eq, hmean, sub_zero, EuclideanSpace.coe_proj, hcov] at h4; rw [hint_eq, h4]

private lemma integral_odd_real_eq_zero (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hg : ∀ v, g (-v) = -g v) : ∫ v : EuclideanSpace ℝ (Fin 3), g v = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hneg : ∫ v, g v = -(∫ v, g v) := by
    conv_lhs => rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) g]
    exact (integral_congr_ae (ae_of_all _ fun v ↦ hg v)).trans (integral_neg g)
  linarith

private lemma integral_norm_sq_stdGaussian3D :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * stdGaussian3D v = 3 := by
  have hsp := scalarPressure_stdGaussian3D
  rw [scalarPressure_def, meanVel_stdGaussian3D] at hsp; simp only [sub_zero] at hsp; linarith

private lemma integral_norm_pow_four_stdGaussian3D :
    ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 4 * stdGaussian3D v = 15 := by
  have hint_ij : ∀ i j : Fin 3,
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        v i * v i * v j * v j * stdGaussian3D v) := fun i j ↦
    (integrable_eval_mul_stdGaussian3D (MvPolynomial.X i ^ 2 * MvPolynomial.X j ^ 2)).congr
      (ae_of_all _ fun v ↦ by simp only [map_mul, map_pow, MvPolynomial.eval_X]; ring)
  have hexp : (fun v : EuclideanSpace ℝ (Fin 3) ↦ ‖v‖ ^ 4 * stdGaussian3D v) =
      fun v ↦ ∑ i : Fin 3, ∑ j : Fin 3, v i * v i * v j * v j * stdGaussian3D v := by
    funext v
    have h4 : ‖v‖ ^ 4 = (∑ i : Fin 3, v i ^ 2) * (∑ j : Fin 3, v j ^ 2) := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, EuclideanSpace.real_norm_sq_eq, sq]
    rw [h4, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, integral_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
  have hinner : ∀ i : Fin 3,
      ∫ v : EuclideanSpace ℝ (Fin 3), ∑ j : Fin 3, v i * v i * v j * v j * stdGaussian3D v =
        5 := fun i ↦ by
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_ij i j]
    simp_rw [integral_mul_mul_mul_stdGaussian3D]
    fin_cases i <;> simp [Fin.sum_univ_three] <;> norm_num
  simp_rw [hinner]; norm_num

private lemma gramMatrix_basis3D_int_of_eval_int {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ P : MvPolynomial (Fin 3) ℝ,
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (v : Fin 3 → ℝ) P * f v))
    (α β : Fin 10) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      ⟪polyGrad (basis3D α) (v - 0), polyGrad (basis3D β) (v - 0)⟫ * f v) := by
  refine (hf (∑ i : Fin 3,
    MvPolynomial.pderiv i (basis3D α) * MvPolynomial.pderiv i (basis3D β))).congr
    (ae_of_all _ fun v ↦ ?_)
  simp only [sub_zero, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, polyGrad_apply,
    map_sum, map_mul, mul_comm]

/-- Positive definiteness of the `10 × 10` Gram matrix `gramMatrix basis3D 0 stdGaussian3D`. -/
theorem gramMatrix_basis3D_stdGaussian3D_posDef :
    (gramMatrix basis3D 0 stdGaussian3D).PosDef :=
  gramMatrix_basis3D_posDef isVelocityProbDensity_stdGaussian3D.nonneg
    (by rw [isVelocityProbDensity_stdGaussian3D.integral_eq_one]; norm_num)
    (gramMatrix_basis3D_int_of_eval_int integrable_eval_mul_stdGaussian3D)

private lemma gram_row_sum_diag {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hR_int : ∀ α β : Fin 10, Integrable
      (fun v ↦ ⟪polyGrad (basis3D α) (v - 0), polyGrad (basis3D β) (v - 0)⟫ * f v))
    (β : Fin 10) :
    gramMatrix basis3D 0 f β 0 + gramMatrix basis3D 0 f β 3 + gramMatrix basis3D 0 f β 5 =
      ∫ v : EuclideanSpace ℝ (Fin 3), ⟪polyGrad (basis3D β) v, (2 : ℝ) • v⟫ * f v := by
  have h0 : Integrable (fun v ↦ ⟪polyGrad (basis3D β) v, polyGrad (basis3D 0) v⟫ * f v) := by
    simpa using hR_int β 0
  have h3 : Integrable (fun v ↦ ⟪polyGrad (basis3D β) v, polyGrad (basis3D 3) v⟫ * f v) := by
    simpa using hR_int β 3
  have h5 : Integrable (fun v ↦ ⟪polyGrad (basis3D β) v, polyGrad (basis3D 5) v⟫ * f v) := by
    simpa using hR_int β 5
  simp only [gramMatrix_apply, sub_zero]
  rw [← integral_add h0 h3, ← integral_add (h0.fun_add h3) h5]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  have hsum : polyGrad (basis3D 0) v + polyGrad (basis3D 3) v + polyGrad (basis3D 5) v =
      (2 : ℝ) • v := by
    rw [← polyGrad_add, ← polyGrad_add, ← polyGrad_radialEvenPoly_one]
    congr 1; simp [radialEvenPoly_def, Fin.sum_univ_three, add_assoc]
  rw [← add_mul, ← add_mul, ← inner_add_right, ← inner_add_right, hsum]

private lemma inner_polyGrad_basis3D_two_smul_eq (β : Fin 10) (v : EuclideanSpace ℝ (Fin 3)) :
    ⟪polyGrad (basis3D β) v, (2 : ℝ) • v⟫ =
      match β with
      | ⟨0, _⟩ => 4 * v 0 ^ 2 | ⟨1, _⟩ => 4 * (v 0 * v 1) | ⟨2, _⟩ => 4 * (v 0 * v 2)
      | ⟨3, _⟩ => 4 * v 1 ^ 2 | ⟨4, _⟩ => 4 * (v 1 * v 2) | ⟨5, _⟩ => 4 * v 2 ^ 2
      | ⟨6, _⟩ => 6 * v 0 * ‖v‖ ^ 2 | ⟨7, _⟩ => 6 * v 1 * ‖v‖ ^ 2
      | ⟨8, _⟩ => 6 * v 2 * ‖v‖ ^ 2 | ⟨9, _⟩ => 8 * ‖v‖ ^ 4 := by
  fin_cases β <;>
    simp [polyGrad_X_sq_apply, polyGrad_X_mul_X, polyGrad_X_mul_radialEvenPoly_one,
      polyGrad_radialEvenPoly_two, inner_add_left, inner_smul_left, inner_smul_right,
      EuclideanSpace.inner_single_left] <;> ring

private lemma isotropic_basis3D_gram_solve {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsVelocityProbDensity f) (hf_even : ∀ v, f (-v) = f v)
    (hf_int : ∀ P : MvPolynomial (Fin 3) ℝ,
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ MvPolynomial.eval (v : Fin 3 → ℝ) P * f v))
    {σ : ℝ} (hσ : σ ≠ 0)
    (hpt : ∀ i j : Fin 3,
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * f v = if i = j then σ else 0) :
    let R := gramMatrix basis3D 0 f
    let Q := laplacianVec basis3D 0 f
    let R_bar : Matrix {α : Fin 10 // α ≠ 9} {α : Fin 10 // α ≠ 9} ℝ :=
      R.submatrix Subtype.val Subtype.val
    let Q_bar : {α : Fin 10 // α ≠ 9} → ℝ := fun α ↦ Q α.1
    let u : {α : Fin 10 // α ≠ 9} → ℝ :=
      fun α ↦ if α.1 = 0 ∨ α.1 = 3 ∨ α.1 = 5 then (2 * σ)⁻¹ else 0
    R.PosDef ∧ R_bar *ᵥ u = Q_bar ∧ R_bar⁻¹ *ᵥ Q_bar = u ∧
      (fun α : {α : Fin 10 // α ≠ 9} ↦ R α.1 9) ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar) =
        (4 / σ) * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 4 * f v ∧
      Q 9 = 20 * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * f v := by
  intro R Q R_bar Q_bar u
  have hR_int := gramMatrix_basis3D_int_of_eval_int hf_int
  have hR_pos : R.PosDef := gramMatrix_basis3D_posDef hf.nonneg
    (by rw [hf.integral_eq_one]; norm_num) hR_int
  have hsum_u : ∀ β : Fin 10,
      (∑ α : {α : Fin 10 // α ≠ 9}, R β α.1 * u α) = (2 * σ)⁻¹ * (R β 0 + R β 3 + R β 5) := by
    intro β
    have hsplit : ∑ α : {α : Fin 10 // α ≠ 9}, R β α.1 * u α =
        ∑ α : Fin 10, if α = 9 then 0 else
          R β α * (if α = 0 ∨ α = 3 ∨ α = 5 then (2 * σ)⁻¹ else 0) := by
      rw [← Fintype.sum_equiv (basisSplitEquiv (9 : Fin 10))
        (fun x ↦ if basisSplitEquiv (9 : Fin 10) x = 9 then 0 else
          R β (basisSplitEquiv (9 : Fin 10) x) *
            (if basisSplitEquiv (9 : Fin 10) x = 0 ∨ basisSplitEquiv (9 : Fin 10) x = 3 ∨
              basisSplitEquiv (9 : Fin 10) x = 5 then (2 * σ)⁻¹ else 0))
        _ (fun _ ↦ rfl), Fintype.sum_sum_type]
      simp only [basisSplitEquiv_inl, basisSplitEquiv_inr, ↓reduceIte, Fintype.sum_unique, add_zero]
      exact Finset.sum_congr rfl fun α _ ↦ by simp [u, α.2]
    rw [hsplit, sum_fin10]; simp; ring
  have hRbar_u : R_bar *ᵥ u = Q_bar := by
    ext ⟨β, hβ⟩
    change ∑ α : {α : Fin 10 // α ≠ 9}, R β α.1 * u α = Q β
    rw [hsum_u β, gram_row_sum_diag hR_int β]
    simp_rw [inner_polyGrad_basis3D_two_smul_eq β]
    have hdiag : ∀ i : Fin 3,
        (2 * σ)⁻¹ * ∫ v : EuclideanSpace ℝ (Fin 3), 4 * v i ^ 2 * f v = 2 := fun i ↦ by
      rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦ 4 * v i ^ 2 * f v) =
          fun v ↦ 4 * (v i * v i * f v) from funext fun _ ↦ by ring,
        integral_const_mul, hpt i i]; simp only [↓reduceIte]; field_simp [hσ]; ring
    have hoff : ∀ i j : Fin 3, i ≠ j →
        (2 * σ)⁻¹ * ∫ v : EuclideanSpace ℝ (Fin 3), 4 * (v i * v j) * f v = 0 := fun i j hij ↦ by
      rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦ 4 * (v i * v j) * f v) =
          fun v ↦ 4 * (v i * v j * f v) from funext fun _ ↦ by ring,
        integral_const_mul, hpt i j]; simp [hij]
    have hQ2 : ∀ (k : Fin 10), polyLap (basis3D k) = 2 → Q k = 2 := fun k hk ↦ by
      rw [show Q k = _ from laplacianVec_apply basis3D 0 f k, hk]
      simp [integral_const_mul, hf.integral_eq_one]
    have hQ0 : ∀ (k : Fin 10), polyLap (basis3D k) = 0 → Q k = 0 := fun k hk ↦ by
      rw [show Q k = _ from laplacianVec_apply basis3D 0 f k, hk]; simp
    have hQodd : ∀ (k : Fin 10) (i : Fin 3), polyLap (basis3D k) = 10 * MvPolynomial.X i →
        Q k = 0 := fun k i hk ↦ by
      rw [show Q k = _ from laplacianVec_apply basis3D 0 f k, hk]
      exact integral_odd_real_eq_zero _ fun v ↦ by simp [hf_even]
    fin_cases β <;> dsimp only
    · exact (hdiag 0).trans (hQ2 0 (polyLap_basis3D 0)).symm
    · exact (hoff 0 1 (by decide)).trans (hQ0 1 (polyLap_basis3D 1)).symm
    · exact (hoff 0 2 (by decide)).trans (hQ0 2 (polyLap_basis3D 2)).symm
    · exact (hdiag 1).trans (hQ2 3 (polyLap_basis3D 3)).symm
    · exact (hoff 1 2 (by decide)).trans (hQ0 4 (polyLap_basis3D 4)).symm
    · exact (hdiag 2).trans (hQ2 5 (polyLap_basis3D 5)).symm
    · rw [integral_odd_real_eq_zero _ (fun v ↦ by simp [hf_even]), mul_zero]
      exact (hQodd 6 0 (polyLap_basis3D 6)).symm
    · rw [integral_odd_real_eq_zero _ (fun v ↦ by simp [hf_even]), mul_zero]
      exact (hQodd 7 1 (polyLap_basis3D 7)).symm
    · rw [integral_odd_real_eq_zero _ (fun v ↦ by simp [hf_even]), mul_zero]
      exact (hQodd 8 2 (polyLap_basis3D 8)).symm
    · exact absurd rfl hβ
  have hdetBar : IsUnit R_bar.det :=
    (Matrix.isUnit_iff_isUnit_det R_bar).mp (hR_pos.submatrix Subtype.val_injective).isUnit
  have hu_eq : R_bar⁻¹ *ᵥ Q_bar = u := by
    rw [← hRbar_u, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul R_bar hdetBar, Matrix.one_mulVec]
  have hr_u : (fun α : {α : Fin 10 // α ≠ 9} ↦ R α.1 9) ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar) =
      (4 / σ) * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 4 * f v := by
    rw [hu_eq, dotProduct]
    have hsym : ∀ α : {α : Fin 10 // α ≠ 9}, R α.1 9 * u α = R 9 α.1 * u α := fun α ↦ by
      change gramMatrix basis3D 0 f α.1 9 * u α = gramMatrix basis3D 0 f 9 α.1 * u α
      rw [(gramMatrix_isSymm basis3D 0 f).apply α.1 9]
    simp_rw [hsym]; rw [hsum_u 9, gram_row_sum_diag hR_int 9]
    simp_rw [inner_polyGrad_basis3D_two_smul_eq 9]
    rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦ 8 * ‖v‖ ^ 4 * f v) =
        fun v ↦ 8 * (‖v‖ ^ 4 * f v) from funext fun _ ↦ by ring,
      integral_const_mul]
    field_simp [hσ]; ring
  have hQ9 : Q 9 = 20 * ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * f v := by
    have hlap9 : polyLap (basis3D 9) = 20 * radialEvenPoly 1 := polyLap_basis3D 9
    simp only [Q, laplacianVec_apply, hlap9, sub_zero, map_mul, map_ofNat, eval_radialEvenPoly,
      mul_one, mul_assoc, integral_const_mul]
  exact ⟨hR_pos, hRbar_u, hu_eq, hr_u, hQ9⟩

/-- **Singularity of the 3D 10-basis coupled system at Maxwellian equilibrium**: on
`stdGaussian3D` (`ρ = 1, θ = 1`), the `10 × 10` Gram matrix `R` is positive definite, yet
`coupledMatrix R Q 9` has zero determinant (`¬ IsUnit`) with an explicit nonzero null vector. -/
theorem coupledMatrix_basis3D_singular_at_stdGaussian3D :
    let R := gramMatrix basis3D 0 stdGaussian3D
    let Q := laplacianVec basis3D 0 stdGaussian3D
    let L := coupledMatrix R Q 9
    R.PosDef ∧ L.det = 0 ∧ ¬ IsUnit L ∧
      ∃ w : {α : Fin 10 // α ≠ 9} ⊕ Unit → ℝ, w ≠ 0 ∧ L *ᵥ w = 0 := by
  intro R Q L
  obtain ⟨hR_pos, hRbar_u, hu_eq, hr_u, hQ9⟩ := isotropic_basis3D_gram_solve
    isVelocityProbDensity_stdGaussian3D (fun v ↦ by simp [stdGaussian3D_def])
    integrable_eval_mul_stdGaussian3D one_ne_zero
    (fun i j ↦ by
      simpa [pressureTensor_def, meanVel_stdGaussian3D] using pressureTensor_stdGaussian3D i j)
  rw [integral_norm_pow_four_stdGaussian3D] at hr_u
  rw [integral_norm_sq_stdGaussian3D] at hQ9
  have heq60 : (fun α : {α : Fin 10 // α ≠ 9} ↦ R α.1 9) ⬝ᵥ
      ((R.submatrix Subtype.val Subtype.val)⁻¹ *ᵥ fun α : {α : Fin 10 // α ≠ 9} ↦ Q α.1) = Q 9 := by
    rw [hr_u, show Q 9 = 20 * 3 from hQ9]; norm_num
  have hnotUnit : ¬ IsUnit L := by
    rw [show L = coupledMatrix R Q 9 from rfl, isUnit_coupledMatrix_iff hR_pos Q 9]
    exact not_not.mpr (congrArg abs heq60)
  have hdet0 : L.det = 0 := by
    by_contra hd; exact hnotUnit ((Matrix.isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr hd))
  let R_bar : Matrix {α : Fin 10 // α ≠ 9} {α : Fin 10 // α ≠ 9} ℝ :=
    R.submatrix Subtype.val Subtype.val
  let Q_bar : {α : Fin 10 // α ≠ 9} → ℝ := fun α ↦ Q α.1
  let u : {α : Fin 10 // α ≠ 9} → ℝ :=
    fun α ↦ if α.1 = 0 ∨ α.1 = 3 ∨ α.1 = 5 then (2 * (1 : ℝ))⁻¹ else 0
  have hschur0 : Matrix.schurComplementScalar R_bar Q_bar (coupledScalar R Q 9) = 0 := by
    rw [show R_bar = R.submatrix Subtype.val Subtype.val from rfl,
      show Q_bar = fun α : {α : Fin 10 // α ≠ 9} ↦ Q α.1 from rfl,
      schurComplementScalar_coupledMatrix_of_posDef hR_pos Q 9, heq60, sub_self, mul_zero]
  let w : {α : Fin 10 // α ≠ 9} ⊕ Unit → ℝ := Sum.elim (-u) (fun _ ↦ 1)
  have hLw : L *ᵥ w = 0 := by
    rw [show L = coupledMatrix R Q 9 from rfl, coupledMatrix_def]
    change Matrix.blockBorder R_bar Q_bar (coupledScalar R Q 9) *ᵥ Sum.elim (-u) (fun _ ↦ 1) = 0
    rw [Matrix.blockBorder_mulVec, Matrix.mulVec_neg, hRbar_u, one_smul, neg_add_cancel, one_mul,
      dotProduct_neg, ← show R_bar⁻¹ *ᵥ Q_bar = u from hu_eq, add_comm, ← sub_eq_add_neg,
      ← Matrix.schurComplementScalar_def, hschur0]
    ext (α | _) <;> rfl
  exact ⟨hR_pos, hdet0, hnotUnit, ⟨w, fun h0 ↦ by simpa [w] using congrFun h0 (Sum.inr ()), hLw⟩⟩

/-- Symmetric isotropic two-Gaussian mixture `(1/2) M_{1,0,1} + (1/2) M_{1,0,4}` with
non-Gaussian kurtosis, serving as an explicit invertible non-equilibrium witness for the
3D 10-basis coupled system. -/
noncomputable def mixGaussian3D (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * maxwellBoltzmann3D 1 0 1 v + (1 / 2 : ℝ) * maxwellBoltzmann3D 1 0 4 v
theorem mixGaussian3D_def (v : EuclideanSpace ℝ (Fin 3)) :
    mixGaussian3D v =
      (1 / 2 : ℝ) * maxwellBoltzmann3D 1 0 1 v + (1 / 2 : ℝ) * maxwellBoltzmann3D 1 0 4 v := by rfl

private lemma maxwellBoltzmann3D_four_smul_two (z : EuclideanSpace ℝ (Fin 3)) :
    maxwellBoltzmann3D 1 0 4 ((2 : ℝ) • z) = (1 / 8 : ℝ) * stdGaussian3D z := by
  rw [maxwellBoltzmann3D_apply, stdGaussian3D_def, sub_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow, one_mul]
  have hpow : (2 * Real.pi * 4) ^ (-(3 : ℝ) / 2) =
      (1 / 8 : ℝ) * (2 * Real.pi) ^ (-(3 / 2 : ℝ)) := by
    rw [show 2 * Real.pi * 4 = 4 * (2 * Real.pi) by ring,
      Real.mul_rpow (by positivity) (by positivity),
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast (2 : ℝ) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((2 : ℕ) : ℝ) * (-(3 : ℝ) / 2) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]; norm_num [neg_div]
  rw [hpow, show -((2 : ℝ) ^ 2 * ‖z‖ ^ 2) / (2 * 4) = -(‖z‖ ^ 2) / 2 by ring]; ring

private lemma integrable_eval_mul_maxwell4 (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (v : Fin 3 → ℝ) P * maxwellBoltzmann3D 1 0 4 v) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => simpa only [map_add, add_mul] using hp.fun_add hq
  | monomial s a =>
    refine (integrable_comp_smul_iff volume _ (by norm_num : (2 : ℝ) ≠ 0)).mp ?_
    have hpow : ∀ z : EuclideanSpace ℝ (Fin 3),
        MvPolynomial.eval (((2 : ℝ) • z : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ)
            (MvPolynomial.monomial s a) * maxwellBoltzmann3D 1 0 4 ((2 : ℝ) • z) =
          ((2 : ℝ) ^ (∑ i : Fin 3, s i) * (1 / 8 : ℝ)) *
            (MvPolynomial.eval (z : Fin 3 → ℝ) (MvPolynomial.monomial s a) * stdGaussian3D z) := by
      intro z; rw [maxwellBoltzmann3D_four_smul_two]
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
      simp only [PiLp.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]; ring
    simp_rw [hpow]; exact (integrable_eval_mul_stdGaussian3D _).const_mul _

private lemma integral_mul_maxwell4_eq (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ v : EuclideanSpace ℝ (Fin 3), g v * maxwellBoltzmann3D 1 0 4 v =
      ∫ z : EuclideanSpace ℝ (Fin 3), g ((2 : ℝ) • z) * stdGaussian3D z := by
  have h := Measure.integral_comp_smul_of_nonneg volume
    (fun v : EuclideanSpace ℝ (Fin 3) ↦ g v * maxwellBoltzmann3D 1 0 4 v) (2 : ℝ)
    (hR := by norm_num)
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, maxwellBoltzmann3D_four_smul_two] at h
  rw [show (fun z : EuclideanSpace ℝ (Fin 3) ↦ g ((2 : ℝ) • z) * ((1 / 8 : ℝ) * stdGaussian3D z)) =
      fun z ↦ (1 / 8 : ℝ) * (g ((2 : ℝ) • z) * stdGaussian3D z) from funext fun _ ↦ by ring,
    integral_const_mul] at h; linarith

private lemma integrable_eval_mul_mixGaussian3D (P : MvPolynomial (Fin 3) ℝ) :
    Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      MvPolynomial.eval (v : Fin 3 → ℝ) P * mixGaussian3D v) := by
  have h1 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (MvPolynomial.eval (v : Fin 3 → ℝ) P * maxwellBoltzmann3D 1 0 1 v)) :=
    ((integrable_eval_mul_stdGaussian3D P).congr (ae_of_all _ fun v ↦ by
      rw [maxwellBoltzmann3D_def, ← stdGaussian3D_eq_globalMaxwellian])).const_mul _
  have h4 : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (MvPolynomial.eval (v : Fin 3 → ℝ) P * maxwellBoltzmann3D 1 0 4 v)) :=
    (integrable_eval_mul_maxwell4 P).const_mul _
  exact (h1.fun_add h4).congr (ae_of_all _ fun v ↦ by dsimp only; rw [mixGaussian3D_def]; ring)

/-- `mixGaussian3D` is a velocity probability density. -/
theorem isVelocityProbDensity_mixGaussian3D : IsVelocityProbDensity mixGaussian3D := by
  rw [isVelocityProbDensity_iff]
  refine ⟨(((contDiff_maxwellBoltzmann3D 1 0 one_pos (m := 0)).continuous.const_mul _).add
      ((contDiff_maxwellBoltzmann3D 1 0 (by norm_num) (m := 0)).continuous.const_mul _)).measurable,
    fun v ↦ by
      rw [mixGaussian3D_def]
      exact add_nonneg
        (mul_nonneg (by norm_num) (maxwellBoltzmann3D_nonneg zero_le_one one_pos _ _))
        (mul_nonneg (by norm_num) (maxwellBoltzmann3D_nonneg zero_le_one (by norm_num) _ _)), ?_⟩
  simp_rw [mixGaussian3D_def]
  rw [integral_add ((integrable_maxwellBoltzmann3D 1 0 one_pos).const_mul _)
      ((integrable_maxwellBoltzmann3D 1 0 (by norm_num)).const_mul _),
    integral_const_mul, integral_const_mul, ← gasDensity_def, ← gasDensity_def,
    gasDensity_maxwellBoltzmann3D 1 0 one_pos, gasDensity_maxwellBoltzmann3D 1 0 (by norm_num)]
  norm_num

/-- **Invertibility witness for the 3D 10-basis coupled system**: on the non-Maxwellian density
`mixGaussian3D`, `R = gramMatrix basis3D 0 mixGaussian3D` is positive definite and
`coupledMatrix R Q 9` is invertible (`IsUnit (coupledMatrix R Q 9).det`, with
`|r ⬝ᵥ (R_bar⁻¹ *ᵥ Q_bar)| = 204 ≠ 150 = |Q 9|`). -/
theorem coupledMatrix_basis3D_invertible_witness :
    let R := gramMatrix basis3D 0 mixGaussian3D
    let Q := laplacianVec basis3D 0 mixGaussian3D
    IsVelocityProbDensity mixGaussian3D ∧ R.PosDef ∧ IsUnit (coupledMatrix R Q 9).det := by
  intro R Q
  have hmix_split : ∀ (P : MvPolynomial (Fin 3) ℝ),
      ∫ v : EuclideanSpace ℝ (Fin 3), MvPolynomial.eval (v : Fin 3 → ℝ) P * mixGaussian3D v =
        (1 / 2 : ℝ) * (∫ v : EuclideanSpace ℝ (Fin 3),
            MvPolynomial.eval (v : Fin 3 → ℝ) P * stdGaussian3D v) +
          (1 / 2 : ℝ) * (∫ v : EuclideanSpace ℝ (Fin 3),
            MvPolynomial.eval (v : Fin 3 → ℝ) P * maxwellBoltzmann3D 1 0 4 v) := fun P ↦ by
    have h1 := (integrable_eval_mul_stdGaussian3D P).const_mul (1 / 2 : ℝ)
    have h4 := (integrable_eval_mul_maxwell4 P).const_mul (1 / 2 : ℝ)
    rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦
          MvPolynomial.eval (v : Fin 3 → ℝ) P * mixGaussian3D v) =
        fun v : EuclideanSpace ℝ (Fin 3) ↦
          (1 / 2 : ℝ) * (MvPolynomial.eval (v : Fin 3 → ℝ) P * stdGaussian3D v) +
            (1 / 2 : ℝ) * (MvPolynomial.eval (v : Fin 3 → ℝ) P * maxwellBoltzmann3D 1 0 4 v) from
        funext fun v ↦ by
          rw [mixGaussian3D_def, maxwellBoltzmann3D_def, ← stdGaussian3D_eq_globalMaxwellian]; ring,
      integral_add h1 h4, integral_const_mul, integral_const_mul]
  have hpt_mix : ∀ i j : Fin 3,
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * mixGaussian3D v =
        if i = j then 5 / 2 else 0 := fun i j ↦ by
    have hsp := hmix_split (MvPolynomial.X i * MvPolynomial.X j)
    simp only [map_mul, MvPolynomial.eval_X] at hsp
    have hpt1 : ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * stdGaussian3D v =
        if i = j then 1 else 0 := by
      simpa [pressureTensor_def, meanVel_stdGaussian3D] using pressureTensor_stdGaussian3D i j
    have hpt4 : ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j * maxwellBoltzmann3D 1 0 4 v =
        4 * (if i = j then 1 else 0) := by
      rw [integral_mul_maxwell4_eq (fun v ↦ v i * v j),
        show (fun z : EuclideanSpace ℝ (Fin 3) ↦
              ((2 : ℝ) • z) i * ((2 : ℝ) • z) j * stdGaussian3D z) =
            fun z ↦ 4 * (z i * z j * stdGaussian3D z) from funext fun _ ↦ by
              simp [PiLp.smul_apply]; ring,
        integral_const_mul, hpt1]
    rw [hsp, hpt1, hpt4]; split_ifs <;> norm_num
  have hnorm2_mix : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * mixGaussian3D v = 15 / 2 := by
    have hsp := hmix_split (radialEvenPoly 1); simp only [eval_radialEvenPoly, mul_one] at hsp
    have h4 : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 2 * maxwellBoltzmann3D 1 0 4 v = 12 := by
      rw [integral_mul_maxwell4_eq (fun v ↦ ‖v‖ ^ 2),
        show (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖(2 : ℝ) • z‖ ^ 2 * stdGaussian3D z) =
            fun z ↦ 4 * (‖z‖ ^ 2 * stdGaussian3D z) from funext fun z ↦ by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring,
        integral_const_mul, integral_norm_sq_stdGaussian3D]; norm_num
    rw [hsp, integral_norm_sq_stdGaussian3D, h4]; norm_num
  have hnorm4_mix : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 4 * mixGaussian3D v = 255 / 2 := by
    have hsp := hmix_split (radialEvenPoly 2); simp only [eval_radialEvenPoly] at hsp
    have h4 : ∫ v : EuclideanSpace ℝ (Fin 3), ‖v‖ ^ 4 * maxwellBoltzmann3D 1 0 4 v = 240 := by
      rw [integral_mul_maxwell4_eq (fun v ↦ ‖v‖ ^ 4),
        show (fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖(2 : ℝ) • z‖ ^ 4 * stdGaussian3D z) =
            fun z ↦ 16 * (‖z‖ ^ 4 * stdGaussian3D z) from funext fun z ↦ by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; ring,
        integral_const_mul, integral_norm_pow_four_stdGaussian3D]; norm_num
    rw [hsp, integral_norm_pow_four_stdGaussian3D, h4]; norm_num
  obtain ⟨hR_pos, _, _, hr_val, hQ9⟩ := isotropic_basis3D_gram_solve
    isVelocityProbDensity_mixGaussian3D
    (fun v ↦ by simp [mixGaussian3D_def, maxwellBoltzmann3D_apply])
    integrable_eval_mul_mixGaussian3D (by norm_num : (5 / 2 : ℝ) ≠ 0) hpt_mix
  rw [hnorm4_mix] at hr_val; rw [hnorm2_mix] at hQ9
  have hunit : IsUnit (coupledMatrix R Q 9) := by
    rw [isUnit_coupledMatrix_iff hR_pos Q 9, show Q 9 = 20 * (15 / 2) from hQ9, hr_val]; norm_num
  exact ⟨isVelocityProbDensity_mixGaussian3D, hR_pos, (Matrix.isUnit_iff_isUnit_det _).mp hunit⟩

/-- Section 6.2 instantiation of `inv_coupledMatrix_repaired` for the 3D 10-basis system
(`φ = 9`). -/
theorem inv_coupledMatrix_basis3D {U : EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : (gramMatrix basis3D U f).PosDef)
    (hv : Matrix.schurComplementScalar
      ((gramMatrix basis3D U f).submatrix (Subtype.val : {α : Fin 10 // α ≠ 9} → Fin 10)
        Subtype.val)
      (fun α : {α : Fin 10 // α ≠ 9} ↦ laplacianVec basis3D U f α.1)
      (coupledScalar (gramMatrix basis3D U f) (laplacianVec basis3D U f) 9) ≠ 0) :
    let R := gramMatrix basis3D U f
    let Q := laplacianVec basis3D U f
    let R_bar := R.submatrix (Subtype.val : {α : Fin 10 // α ≠ 9} → Fin 10) Subtype.val
    let Q_bar : {α : Fin 10 // α ≠ 9} → ℝ := fun α ↦ Q α.1
    let v := Matrix.schurComplementScalar R_bar Q_bar (coupledScalar R Q 9)
    (coupledMatrix R Q 9)⁻¹ =
      Matrix.blockBorder (R_bar⁻¹ + v⁻¹ • Matrix.vecMulVec (R_bar⁻¹ *ᵥ Q_bar) (R_bar⁻¹ *ᵥ Q_bar))
        (-(v⁻¹ • (R_bar⁻¹ *ᵥ Q_bar))) v⁻¹ :=
  inv_coupledMatrix_repaired (gramMatrix_isSymm basis3D U f) (laplacianVec basis3D U f) 9
    ((Matrix.isUnit_iff_isUnit_det _).mp (hR.submatrix Subtype.val_injective).isUnit) hv

/-- Section 6.2 instantiation of the Sherman–Morrison `9 × 9` submatrix inverse formula from
the `10 × 10` Gram inverse (`φ = 9`). -/
theorem submatrix_inv_basis3D_shermanMorrison {U : EuclideanSpace ℝ (Fin 3)}
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hR : (gramMatrix basis3D U f).PosDef) :
    let R := gramMatrix basis3D U f
    (R.submatrix (Subtype.val : {α : Fin 10 // α ≠ 9} → Fin 10) Subtype.val)⁻¹ =
      (R⁻¹).submatrix (Subtype.val : {α : Fin 10 // α ≠ 9} → Fin 10) Subtype.val -
        (R⁻¹ 9 9)⁻¹ • Matrix.vecMulVec (fun α : {α : Fin 10 // α ≠ 9} ↦ R⁻¹ α.1 9)
          (fun α : {α : Fin 10 // α ≠ 9} ↦ R⁻¹ α.1 9) :=
  submatrix_inv_shermanMorrison (gramMatrix_isSymm basis3D U f)
    ((Matrix.isUnit_iff_isUnit_det _).mp hR.isUnit) 9
    ((Matrix.isUnit_iff_isUnit_det _).mp (hR.submatrix Subtype.val_injective).isUnit)

end Basis3D

/-! ### 2. 3D FE-FP drift, repaired `momentumC0`, and momentum conservation -/

section Drift3D

/-- High-order 3D FE-FP drift `A^{HO}(v')` with the repaired cubic coefficient `4 c^{(3)}`
matching `∇(‖v'‖⁴)_i = 4 v'_i ‖v'‖²`. -/
noncomputable def fefpDriftHO3D (c0 : EuclideanSpace ℝ (Fin 3)) (c1 : Matrix (Fin 3) (Fin 3) ℝ)
    (c2 : EuclideanSpace ℝ (Fin 3)) (c3 : ℝ) (v' : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    c0 i + (∑ j : Fin 3, (c1 i j + c1 j i) * v' j) +
      2 * (∑ j : Fin 3, c2 j * v' j) * v' i + c2 i * ‖v'‖ ^ 2 + 4 * c3 * v' i * ‖v'‖ ^ 2
theorem fefpDriftHO3D_def (c0 : EuclideanSpace ℝ (Fin 3)) (c1 : Matrix (Fin 3) (Fin 3) ℝ)
    (c2 : EuclideanSpace ℝ (Fin 3)) (c3 : ℝ) (v' : EuclideanSpace ℝ (Fin 3)) :
    fefpDriftHO3D c0 c1 c2 c3 v' = WithLp.toLp 2 fun i : Fin 3 ↦
      c0 i + (∑ j : Fin 3, (c1 i j + c1 j i) * v' j) +
        2 * (∑ j : Fin 3, c2 j * v' j) * v' i + c2 i * ‖v'‖ ^ 2 + 4 * c3 * v' i * ‖v'‖ ^ 2 := by
  rfl
@[simp, grind =] theorem fefpDriftHO3D_apply (c0 : EuclideanSpace ℝ (Fin 3))
    (c1 : Matrix (Fin 3) (Fin 3) ℝ) (c2 : EuclideanSpace ℝ (Fin 3)) (c3 : ℝ)
    (v' : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fefpDriftHO3D c0 c1 c2 c3 v' i =
      c0 i + (∑ j : Fin 3, (c1 i j + c1 j i) * v' j) +
        2 * (∑ j : Fin 3, c2 j * v' j) * v' i + c2 i * ‖v'‖ ^ 2 + 4 * c3 * v' i * ‖v'‖ ^ 2 := by
  rfl

/-- Full 3D FE-FP drift `A(v) = -(1/τ)(v - U) + A^{HO}(v - U) - c^{(4)} ‖v - U‖⁴ (v - U)`. -/
noncomputable def fefpDrift3D (τ : ℝ) (U c0 : EuclideanSpace ℝ (Fin 3))
    (c1 : Matrix (Fin 3) (Fin 3) ℝ) (c2 : EuclideanSpace ℝ (Fin 3)) (c3 c4 : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(1 / τ) • (v - U) + fefpDriftHO3D c0 c1 c2 c3 (v - U) - c4 • (‖v - U‖ ^ 4 • (v - U))
theorem fefpDrift3D_def (τ : ℝ) (U c0 : EuclideanSpace ℝ (Fin 3)) (c1 : Matrix (Fin 3) (Fin 3) ℝ)
    (c2 : EuclideanSpace ℝ (Fin 3)) (c3 c4 : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fefpDrift3D τ U c0 c1 c2 c3 c4 v =
      -(1 / τ) • (v - U) + fefpDriftHO3D c0 c1 c2 c3 (v - U) - c4 • (‖v - U‖ ^ 4 • (v - U)) := by
  rfl
@[simp, grind =] theorem fefpDrift3D_apply (τ : ℝ) (U c0 : EuclideanSpace ℝ (Fin 3))
    (c1 : Matrix (Fin 3) (Fin 3) ℝ) (c2 : EuclideanSpace ℝ (Fin 3)) (c3 c4 : ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fefpDrift3D τ U c0 c1 c2 c3 c4 v i =
      -(1 / τ) * (v - U) i + fefpDriftHO3D c0 c1 c2 c3 (v - U) i -
        c4 * (‖v - U‖ ^ 4 * (v - U) i) := by
  simp [fefpDrift3D_def, mul_assoc]

/-- Repaired zero-momentum drift offset `c^{(0)}` ensuring `∫ v, A(v) f(v) = 0`. -/
noncomputable def momentumC0 (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (c2 : EuclideanSpace ℝ (Fin 3)) (c3 c4 : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    -3 * thetaParam f * c2 i - (2 / gasDensity f) * ∑ j : Fin 3, pressureTensor f i j * c2 j -
      (8 * heatFlux f i / gasDensity f) * c3 +
      (centralMoment (Pi.single i 1) 4 f / gasDensity f) * c4
theorem momentumC0_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (c2 : EuclideanSpace ℝ (Fin 3))
    (c3 c4 : ℝ) :
    momentumC0 f c2 c3 c4 = WithLp.toLp 2 fun i : Fin 3 ↦
      -3 * thetaParam f * c2 i - (2 / gasDensity f) * ∑ j : Fin 3, pressureTensor f i j * c2 j -
        (8 * heatFlux f i / gasDensity f) * c3 +
        (centralMoment (Pi.single i 1) 4 f / gasDensity f) * c4 := by rfl
@[simp, grind =] theorem momentumC0_apply (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (c2 : EuclideanSpace ℝ (Fin 3)) (c3 c4 : ℝ) (i : Fin 3) :
    momentumC0 f c2 c3 c4 i =
      -3 * thetaParam f * c2 i - (2 / gasDensity f) * ∑ j : Fin 3, pressureTensor f i j * c2 j -
        (8 * heatFlux f i / gasDensity f) * c3 +
        (centralMoment (Pi.single i 1) 4 f / gasDensity f) * c4 := by rfl

/-- **Momentum conservation for the 3D FE-FP drift**: setting `c0 = momentumC0 f c2 c3 c4` yields
`∫ v, fefpDrift3D τ (meanVel f) c0 c1 c2 c3 c4 v i * f v = 0` for all `i : Fin 3`. -/
theorem integral_fefpDrift3D_eq_zero (τ : ℝ) (c1 : Matrix (Fin 3) (Fin 3) ℝ)
    (c2 : EuclideanSpace ℝ (Fin 3)) (c3 c4 : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : gasDensity f ≠ 0) (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v))
    (hf2 : ∀ i j : Fin 3, Integrable (fun v ↦ (v - meanVel f) i * (v - meanVel f) j * f v))
    (hf3 : ∀ i : Fin 3, Integrable (fun v ↦ (v - meanVel f) i * ‖v - meanVel f‖ ^ 2 * f v))
    (hf5 : ∀ i : Fin 3, Integrable (fun v ↦ (v - meanVel f) i * ‖v - meanVel f‖ ^ 4 * f v))
    (i : Fin 3) :
    ∫ v, fefpDrift3D τ (meanVel f) (momentumC0 f c2 c3 c4) c1 c2 c3 c4 v i * f v = 0 := by
  have hfluct_vec : Integrable (fun v ↦ f v • fluctVel (meanVel f) v) :=
    (hfv.sub (hf.smul_const (meanVel f))).congr
      (ae_of_all _ fun v ↦ by simp [fluctVel_def, smul_sub])
  have hfluct_int : ∀ j : Fin 3, Integrable (fun v ↦ (v - meanVel f) j * f v) := fun j ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hfluct_vec).congr
      (ae_of_all _ fun v ↦ by simp [fluctVel_def, mul_comm])
  have hfluct0 : ∀ j : Fin 3, ∫ v, (v - meanVel f) j * f v = 0 := fun j ↦ by
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hfluct_vec
    rw [integral_fluctVel_smul_eq_zero hρ hf hfv, map_zero] at hproj
    simpa [fluctVel_def, mul_comm] using hproj
  have hnorm2_int : Integrable (fun v ↦ ‖v - meanVel f‖ ^ 2 * f v) := by
    have heq : (fun v ↦ ‖v - meanVel f‖ ^ 2 * f v) =
        fun v ↦ ∑ j : Fin 3, (v - meanVel f) j * (v - meanVel f) j * f v := funext fun v ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    exact heq ▸ integrable_finsetSum Finset.univ fun j _ ↦ hf2 j j
  have htheta : ∫ v, ‖v - meanVel f‖ ^ 2 * f v = 3 * gasDensity f * thetaParam f := by
    rw [thetaParam_def]; field_simp [hρ]
  have hq : ∫ v, (v - meanVel f) i * ‖v - meanVel f‖ ^ 2 * f v = 2 * heatFlux f i := by
    rw [heatFlux_def]; ring
  have hΔ : ∫ v, (v - meanVel f) i * ‖v - meanVel f‖ ^ 4 * f v =
      centralMoment (Pi.single i 1) 4 f := by
    rw [centralMoment_def]; congr 1; funext v
    have hprod : ∏ j : Fin 3, (v - meanVel f) j ^ (Pi.single i (1 : ℕ) j) = (v - meanVel f) i := by
      rw [Finset.prod_eq_single i]; · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod]
  let t1 := fun v ↦ -(1 / τ) * ((v - meanVel f) i * f v)
  let t2 := fun v ↦ momentumC0 f c2 c3 c4 i * f v
  let t3 := fun v ↦ ∑ j : Fin 3, (c1 i j + c1 j i) * ((v - meanVel f) j * f v)
  let t4 := fun v ↦ ∑ j : Fin 3, (2 * c2 j) * ((v - meanVel f) i * (v - meanVel f) j * f v)
  let t5 := fun v ↦ c2 i * (‖v - meanVel f‖ ^ 2 * f v)
  let t6 := fun v ↦ (4 * c3) * ((v - meanVel f) i * ‖v - meanVel f‖ ^ 2 * f v)
  let t7 := fun v ↦ (-c4) * ((v - meanVel f) i * ‖v - meanVel f‖ ^ 4 * f v)
  have ht1 : Integrable t1 := (hfluct_int i).const_mul _
  have ht2 : Integrable t2 := hf.const_mul _
  have ht3 : Integrable t3 := integrable_finsetSum _ fun j _ ↦ (hfluct_int j).const_mul _
  have ht4 : Integrable t4 := integrable_finsetSum _ fun j _ ↦ (hf2 i j).const_mul _
  have ht5 : Integrable t5 := hnorm2_int.const_mul _
  have ht6 : Integrable t6 := (hf3 i).const_mul _
  have ht7 : Integrable t7 := (hf5 i).const_mul _
  have heq : (fun v ↦ fefpDrift3D τ (meanVel f) (momentumC0 f c2 c3 c4) c1 c2 c3 c4 v i * f v) =
      fun v ↦ (((((t1 v + t2 v) + t3 v) + t4 v) + t5 v) + t6 v) + t7 v := funext fun v ↦ by
    have hs3 : (∑ j : Fin 3, (c1 i j + c1 j i) * (v - meanVel f) j) * f v = t3 v := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hs4 : 2 * (∑ j : Fin 3, c2 j * (v - meanVel f) j) * (v - meanVel f) i * f v = t4 v := by
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp only [fefpDrift3D_apply, fefpDriftHO3D_apply]; linear_combination hs3 + hs4
  rw [heq,
    integral_add (((((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5).fun_add ht6) ht7,
    integral_add ((((ht1.fun_add ht2).fun_add ht3).fun_add ht4).fun_add ht5) ht6,
    integral_add (((ht1.fun_add ht2).fun_add ht3).fun_add ht4) ht5,
    integral_add ((ht1.fun_add ht2).fun_add ht3) ht4,
    integral_add (ht1.fun_add ht2) ht3, integral_add ht1 ht2]
  have hi4 : ∫ v, t4 v = 2 * ∑ j : Fin 3, pressureTensor f i j * c2 j := by
    simp only [t4, integral_finsetSum _ fun j _ ↦ (hf2 i j).const_mul _, integral_const_mul,
      ← pressureTensor_def, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [show ∫ v, t1 v = 0 by simp only [t1, integral_const_mul, hfluct0 i, mul_zero],
    show ∫ v, t2 v = momentumC0 f c2 c3 c4 i * gasDensity f by
      simp only [t2, integral_const_mul, gasDensity_def],
    show ∫ v, t3 v = 0 by
      simp only [t3, integral_finsetSum _ fun j _ ↦ (hfluct_int j).const_mul _, integral_const_mul,
        hfluct0, mul_zero, Finset.sum_const_zero],
    hi4, show ∫ v, t5 v = 3 * gasDensity f * thetaParam f * c2 i by
      simp only [t5, integral_const_mul, htheta]; ring,
    show ∫ v, t6 v = 8 * heatFlux f i * c3 by simp only [t6, integral_const_mul, hq]; ring,
    show ∫ v, t7 v = -c4 * centralMoment (Pi.single i 1) 4 f by
      simp only [t7, integral_const_mul, hΔ],
    momentumC0_apply]
  field_simp [hρ]; ring

end Drift3D

/-! ### 3. Section 6.1 and Appendix C errata counterexamples -/

section ErrataSec6AndAppC

/-- **Erratum counterexample (`main.tex:720`)**: the exact gradient of `‖v'‖⁴` has coefficient `4`,
not `3` (witnessed at `v = e₀` where `4 ≠ 3`). -/
theorem source_A_HO_cubic_coeff_counterexample :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    polyGrad (radialEvenPoly 2) e0 0 = 4 ∧ 3 * e0 0 * ‖e0‖ ^ 2 = 3 ∧
      polyGrad (radialEvenPoly 2) e0 0 ≠ 3 * e0 0 * ‖e0‖ ^ 2 := by
  intro e0
  have hnorm : ‖e0‖ = 1 := by simp [e0]
  have he0 : e0 0 = 1 := by simp [e0]
  have hg : polyGrad (radialEvenPoly 2) e0 0 = 4 := by
    rw [polyGrad_radialEvenPoly_two, PiLp.smul_apply, smul_eq_mul, hnorm, he0]; norm_num
  have hlit : 3 * e0 0 * ‖e0‖ ^ 2 = 3 := by rw [he0, hnorm]; norm_num
  exact ⟨hg, hlit, by rw [hg, hlit]; norm_num⟩

/-- **Erratum counterexample (`main.tex:727`)**: for `ρ = 2, θ = 1, Π_{ij} = 2 δ_{ij}, q₀ = 1,
c^{(2)} = e₀, c^{(3)} = 1, c^{(4)} = 0`, the literal formula in `main.tex:727` evaluates to `-16`,
whereas zero-mean drift requires `-9` (or `-8` even with the source's `3 c^{(3)}`). Moreover, on
the genuine Maxwellian `f = maxwellBoltzmann3D 2 0 1` (`ρ = 2, θ = 1, Π = 2 I, q = 0`), the
literal formula gives `-7 ≠ -5 = momentumC0 f e₀ 0 0 0`. -/
theorem source_momentumC0_counterexample :
    let ρ : ℝ := 2
    let θ : ℝ := 1
    let P : Matrix (Fin 3) (Fin 3) ℝ := (2 : ℝ) • 1
    let q0 : ℝ := 1
    let c2 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let c3 : ℝ := 1
    let c0_lit : ℝ := -3 * θ * c2 0 - ∑ j : Fin 3, (2 * P 0 j * c2 j + 6 * (q0 / ρ) * c3)
    let c0_rep : ℝ :=
      -3 * θ * c2 0 - (2 / ρ) * (∑ j : Fin 3, P 0 j * c2 j) - (8 * q0 / ρ) * c3
    let c0_cubic3 : ℝ :=
      -3 * θ * c2 0 - (2 / ρ) * (∑ j : Fin 3, P 0 j * c2 j) - (6 * q0 / ρ) * c3
    let f2 := maxwellBoltzmann3D 2 0 1
    c0_lit = -16 ∧ c0_rep = -9 ∧ c0_cubic3 = -8 ∧ c0_lit ≠ c0_rep ∧ c0_lit ≠ c0_cubic3 ∧
      momentumC0 f2 c2 0 0 0 = -5 ∧
      (-3 * thetaParam f2 * c2 0 - ∑ j : Fin 3, 2 * pressureTensor f2 0 j * c2 j) = -7 ∧
      momentumC0 f2 c2 0 0 0 ≠
        (-3 * thetaParam f2 * c2 0 - ∑ j : Fin 3, 2 * pressureTensor f2 0 j * c2 j) := by
  intro ρ θ P q0 c2 c3 c0_lit c0_rep c0_cubic3 f2
  have hc2 : c2 0 = 1 ∧ c2 1 = 0 ∧ c2 2 = 0 := by simp [c2]
  have hlit : c0_lit = -16 := by
    simp only [c0_lit, ρ, θ, P, q0, c3, Fin.sum_univ_three, hc2.1, hc2.2.1, hc2.2.2,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; norm_num
  have hrep : c0_rep = -9 := by
    simp only [c0_rep, ρ, θ, P, q0, c3, Fin.sum_univ_three, hc2.1, hc2.2.1, hc2.2.2,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; norm_num
  have hcub : c0_cubic3 = -8 := by
    simp only [c0_cubic3, ρ, θ, P, q0, c3, Fin.sum_univ_three, hc2.1, hc2.2.1, hc2.2.2,
      Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; norm_num
  have hrho : gasDensity f2 = 2 := gasDensity_maxwellBoltzmann3D 2 0 one_pos
  have hth : thetaParam f2 = 1 := thetaParam_maxwellBoltzmann3D (by norm_num) one_pos 0
  have hpt : ∀ j : Fin 3, pressureTensor f2 0 j = if 0 = j then 2 else 0 := fun j ↦ by
    simpa using pressureTensor_maxwellBoltzmann3D (by norm_num : (2 : ℝ) ≠ 0) one_pos 0 0 j
  have hf2_rep : momentumC0 f2 c2 0 0 0 = -5 := by
    simp only [momentumC0_apply, hrho, hth, Fin.sum_univ_three, hpt, hc2.1, hc2.2.1, hc2.2.2]
    norm_num
  have hf2_lit :
      (-3 * thetaParam f2 * c2 0 - ∑ j : Fin 3, 2 * pressureTensor f2 0 j * c2 j) = -7 := by
    simp only [hth, Fin.sum_univ_three, hpt, hc2.1, hc2.2.1, hc2.2.2]; norm_num
  refine ⟨hlit, hrep, hcub, by linarith, by linarith, hf2_rep, hf2_lit, by linarith⟩

/-- **Erratum counterexample (`main.tex:1037–1038`)**: literal Appendix C matrix `B` has
`B_{0,1} = 2 m̃_{12}^{(0)}` and `B_{1,0} = m̃_{12}^{(0)}`, breaking symmetry whenever
`m̃_{12}^{(0)} ≠ 0`. Witnessed both universally and on an explicit sheared Gaussian mixture with
`m̃_{12}^{(0)} = 1`. -/
theorem source_appendixC_B_not_symm_counterexample :
    (∀ m12 : ℝ, m12 ≠ 0 → 2 * m12 ≠ m12) ∧
      ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ,
        IsVelocityProbDensity f ∧ pressureTensor f 0 1 = 1 ∧
          2 * pressureTensor f 0 1 ≠ pressureTensor f 0 1 ∧
          (gramMatrix basis3D 0 f).IsSymm := by
  refine ⟨fun m12 hm h ↦ hm (by linarith), ?_⟩
  let u : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1 + EuclideanSpace.single 1 1
  let f : EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun v ↦ (1 / 2 : ℝ) * maxwellBoltzmann3D 1 u 1 v + (1 / 2 : ℝ) * maxwellBoltzmann3D 1 (-u) 1 v
  have hf_prob : IsVelocityProbDensity f := by
    rw [isVelocityProbDensity_iff]
    refine ⟨(((contDiff_maxwellBoltzmann3D 1 u one_pos (m := 0)).continuous.const_mul _).add
        ((contDiff_maxwellBoltzmann3D 1 (-u) one_pos (m := 0)).continuous.const_mul _)).measurable,
      fun v ↦ add_nonneg
        (mul_nonneg (by norm_num) (maxwellBoltzmann3D_nonneg zero_le_one one_pos _ _))
        (mul_nonneg (by norm_num) (maxwellBoltzmann3D_nonneg zero_le_one one_pos _ _)), ?_⟩
    simp only [f]
    rw [integral_add ((integrable_maxwellBoltzmann3D 1 u one_pos).const_mul _)
        ((integrable_maxwellBoltzmann3D 1 (-u) one_pos).const_mul _),
      integral_const_mul, integral_const_mul, ← gasDensity_def, ← gasDensity_def,
      gasDensity_maxwellBoltzmann3D 1 u one_pos, gasDensity_maxwellBoltzmann3D 1 (-u) one_pos]
    norm_num
  have hf_even : ∀ v : EuclideanSpace ℝ (Fin 3), f (-v) = f v := fun v ↦ by
    have h1 : ‖-v - u‖ = ‖v - (-u)‖ := by rw [← norm_neg (-v - u)]; congr 1; abel
    have h2 : ‖-v - (-u)‖ = ‖v - u‖ := by rw [← norm_neg (-v - (-u))]; congr 1; abel
    simp only [f, maxwellBoltzmann3D_apply, h1, h2]; ring
  have hmean : meanVel f = 0 := by
    rw [meanVel_def, gasDensity_def, hf_prob.integral_eq_one, inv_one, one_smul]
    let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
    have hneg : ∫ v, f v • v = -(∫ v, f v • v) := by
      conv_lhs =>
        rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) (fun v ↦ f v • v)]
      exact (integral_congr_ae (ae_of_all _ fun v ↦ by simp [e, hf_even v])).trans (integral_neg _)
    have h2 : (2 : ℝ) • ∫ v, f v • v = 0 := by
      rw [two_smul]; calc (∫ v, f v • v) + (∫ v, f v • v) =
          (∫ v, f v • v) + -(∫ v, f v • v) := by rw [← hneg]
        _ = 0 := add_neg_cancel _
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hshift_int : ∀ (a : EuclideanSpace ℝ (Fin 3)),
      Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 * v 1 * maxwellBoltzmann3D 1 a 1 v) ∧
      ∫ v : EuclideanSpace ℝ (Fin 3), v 0 * v 1 * maxwellBoltzmann3D 1 a 1 v = a 0 * a 1 := by
    intro a
    have hmb : ∀ w : EuclideanSpace ℝ (Fin 3), maxwellBoltzmann3D 1 a 1 (w + a) = stdGaussian3D w :=
      fun w ↦ by
        rw [maxwellBoltzmann3D_apply, stdGaussian3D_def, add_sub_cancel_right]; norm_num [neg_div]
    have i01 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0 * w 1 * stdGaussian3D w) :=
      (integrable_eval_mul_stdGaussian3D (MvPolynomial.X 0 * MvPolynomial.X 1)).congr
        (ae_of_all _ fun _ ↦ by simp)
    have i0 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 0 * stdGaussian3D w) :=
      (integrable_eval_mul_stdGaussian3D (MvPolynomial.X 0)).congr (ae_of_all _ fun _ ↦ by simp)
    have i1 : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦ w 1 * stdGaussian3D w) :=
      (integrable_eval_mul_stdGaussian3D (MvPolynomial.X 1)).congr (ae_of_all _ fun _ ↦ by simp)
    have iC : Integrable stdGaussian3D := isVelocityProbDensity_stdGaussian3D.integrable
    have hexp : (fun w : EuclideanSpace ℝ (Fin 3) ↦
          (w + a) 0 * (w + a) 1 * maxwellBoltzmann3D 1 a 1 (w + a)) =
        fun w : EuclideanSpace ℝ (Fin 3) ↦
          (w 0 * w 1 * stdGaussian3D w + a 1 * (w 0 * stdGaussian3D w)) +
            (a 0 * (w 1 * stdGaussian3D w) + (a 0 * a 1) * stdGaussian3D w) := funext fun w ↦ by
      rw [hmb w]; simp only [PiLp.add_apply]; ring
    have hint_w : Integrable (fun w : EuclideanSpace ℝ (Fin 3) ↦
        (w + a) 0 * (w + a) 1 * maxwellBoltzmann3D 1 a 1 (w + a)) :=
      hexp ▸ (i01.fun_add (i0.const_mul _)).fun_add ((i1.const_mul _).fun_add (iC.const_mul _))
    refine ⟨((measurePreserving_add_right volume a).integrable_comp_emb
      (MeasurableEquiv.addRight a).measurableEmbedding).mp hint_w, ?_⟩
    rw [← (measurePreserving_add_right volume a).integral_comp' (f := MeasurableEquiv.addRight a)
      (fun v ↦ v 0 * v 1 * maxwellBoltzmann3D 1 a 1 v)]
    change ∫ w : EuclideanSpace ℝ (Fin 3),
      (w + a) 0 * (w + a) 1 * maxwellBoltzmann3D 1 a 1 (w + a) = a 0 * a 1
    have hpt01 : ∫ w : EuclideanSpace ℝ (Fin 3), w 0 * w 1 * stdGaussian3D w = 0 := by
      simpa [pressureTensor_def, meanVel_stdGaussian3D] using pressureTensor_stdGaussian3D 0 1
    have ho0 : ∫ w : EuclideanSpace ℝ (Fin 3), w 0 * stdGaussian3D w = 0 :=
      integral_odd_real_eq_zero _ fun w ↦ by simp [stdGaussian3D_def]
    have ho1 : ∫ w : EuclideanSpace ℝ (Fin 3), w 1 * stdGaussian3D w = 0 :=
      integral_odd_real_eq_zero _ fun w ↦ by simp [stdGaussian3D_def]
    rw [hexp,
      integral_add (i01.fun_add (i0.const_mul _)) ((i1.const_mul _).fun_add (iC.const_mul _)),
      integral_add i01 (i0.const_mul _), integral_add (i1.const_mul _) (iC.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul,
      isVelocityProbDensity_stdGaussian3D.integral_eq_one, hpt01, ho0, ho1]; ring
  have hpt_f : pressureTensor f 0 1 = 1 := by
    rw [pressureTensor_def, hmean]; simp only [sub_zero, f]
    rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 * v 1 *
          ((1 / 2 : ℝ) * maxwellBoltzmann3D 1 u 1 v +
            (1 / 2 : ℝ) * maxwellBoltzmann3D 1 (-u) 1 v)) =
        fun v ↦ (1 / 2 : ℝ) * (v 0 * v 1 * maxwellBoltzmann3D 1 u 1 v) +
          (1 / 2 : ℝ) * (v 0 * v 1 * maxwellBoltzmann3D 1 (-u) 1 v) from funext fun _ ↦ by ring,
      integral_add ((hshift_int u).1.const_mul _) ((hshift_int (-u)).1.const_mul _),
      integral_const_mul, integral_const_mul, (hshift_int u).2, (hshift_int (-u)).2]
    simp [u]; norm_num
  exact ⟨f, hf_prob, hpt_f, by rw [hpt_f]; norm_num, gramMatrix_isSymm basis3D 0 f⟩

/-- **Erratum counterexample (`main.tex:1121, 1128, 1132`)**: exact `polyLap (basis3D 6)` has
coefficient `10 ≠ 8`, exact `polyLap (basis3D 9)` has coefficient `20 ≠ 5`, and on
`stdGaussian3D` (`ρ = 1, m̃^{(2)} = 3`) `laplacianVec basis3D 0 stdGaussian3D 9 = 60 ≠ 15`
(while `laplacianVec ... 6 = 0`). -/
theorem source_appendixC_Q_counterexample :
    polyLap (basis3D 6) = 10 * MvPolynomial.X 0 ∧
      polyLap (basis3D 9) = 20 * radialEvenPoly 1 ∧
      laplacianVec basis3D 0 stdGaussian3D 6 = 0 ∧
      laplacianVec basis3D 0 stdGaussian3D 9 = 60 ∧
      5 * centralMoment 0 2 stdGaussian3D = 15 ∧
      laplacianVec basis3D 0 stdGaussian3D 9 ≠ 5 * centralMoment 0 2 stdGaussian3D := by
  have h6 : polyLap (basis3D 6) = 10 * MvPolynomial.X 0 := polyLap_basis3D 6
  have h9 : polyLap (basis3D 9) = 20 * radialEvenPoly 1 := polyLap_basis3D 9
  have hQ6 : laplacianVec basis3D 0 stdGaussian3D 6 = 0 := by
    simp only [laplacianVec_apply, h6, sub_zero, map_mul, map_ofNat, MvPolynomial.eval_X]
    exact integral_odd_real_eq_zero _ fun v ↦ by simp [stdGaussian3D_def]
  have hQ9 : laplacianVec basis3D 0 stdGaussian3D 9 = 60 := by
    simp only [laplacianVec_apply, h9, sub_zero, map_mul, map_ofNat, eval_radialEvenPoly,
      mul_one, mul_assoc, integral_const_mul, integral_norm_sq_stdGaussian3D]; norm_num
  have hm2 : centralMoment 0 2 stdGaussian3D = 3 := by
    simp only [centralMoment_def, meanVel_stdGaussian3D, sub_zero, Pi.zero_apply, pow_zero,
      Finset.prod_const_one, one_mul, integral_norm_sq_stdGaussian3D]
  exact ⟨h6, h9, hQ6, hQ9, by rw [hm2]; norm_num, by rw [hQ9, hm2]; norm_num⟩

/-- **Erratum counterexample (`main.tex:1139, 1142, 1144`)**: on isotropic `stdGaussian3D`,
`m̃_{11}^{(4)} = m̃_{22}^{(4)} = m̃_{33}^{(4)} > 0`, so printing `+ c^{(4)} m̃_{11}^{(4)}` in row 1
versus `- c^{(4)} m̃_{22}^{(4)}` and `- c^{(4)} m̃_{33}^{(4)}` in rows 4 and 6 gives opposite signs
for any `c^{(4)} ≠ 0`. -/
theorem source_appendixC_b_sign_counterexample {c4 : ℝ} (hc4 : c4 ≠ 0) :
    let m0 := centralMoment (Pi.single 0 2) 4 stdGaussian3D
    let m1 := centralMoment (Pi.single 1 2) 4 stdGaussian3D
    let m2 := centralMoment (Pi.single 2 2) 4 stdGaussian3D
    0 < m0 ∧ m0 = m1 ∧ m0 = m2 ∧ c4 * m0 ≠ -(c4 * m1) := by
  intro m0 m1 m2
  have hform : ∀ i : Fin 3, centralMoment (Pi.single i 2) 4 stdGaussian3D =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v := fun i ↦ by
    rw [centralMoment_def, meanVel_stdGaussian3D]; simp only [sub_zero]
    congr 1; funext v
    have hprod : ∏ j : Fin 3, v j ^ (Pi.single i (2 : ℕ) j) = v i ^ 2 := by
      rw [Finset.prod_eq_single i]; · simp
      · intro j _ hji; simp [hji]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hprod]
  have hsym : ∀ i : Fin 3, centralMoment (Pi.single 0 2) 4 stdGaussian3D =
      centralMoment (Pi.single i 2) 4 stdGaussian3D := fun i ↦ by
    rw [hform 0, hform i]
    let e : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.swap (0 : Fin 3) i)
    rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv)
      (fun v ↦ v i ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hev : e v i = v 0 := by simp [e]
    simp only [LinearIsometryEquiv.coe_toMeasurableEquiv, hev, e.norm_map, stdGaussian3D_def]
  have hpos : 0 < m0 := by
    rw [show m0 = ∫ v : EuclideanSpace ℝ (Fin 3), v 0 ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v from hform 0]
    have hint : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦
        v 0 ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v) :=
      (integrable_eval_mul_stdGaussian3D (MvPolynomial.X 0 ^ 2 * radialEvenPoly 2)).congr
        (ae_of_all _ fun v ↦ by
          simp only [map_mul, map_pow, MvPolynomial.eval_X, eval_radialEvenPoly])
    have hcont : Continuous (fun v : EuclideanSpace ℝ (Fin 3) ↦
        v 0 ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v) := by
      have hstd : Continuous stdGaussian3D := by
        rw [show stdGaussian3D = fun v ↦
            (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖v‖ ^ 2) / 2) from
          funext stdGaussian3D_def]; fun_prop
      exact (((EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.pow 2).mul (continuous_norm.pow 4)).mul
        hstd
    have hnn : 0 ≤ fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v :=
      fun v ↦ mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (norm_nonneg _) 4))
        (isVelocityProbDensity_stdGaussian3D.nonneg v)
    have hne : (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0 ^ 2 * ‖v‖ ^ 4 * stdGaussian3D v)
        (EuclideanSpace.single 0 1) ≠ 0 := by
      dsimp only
      have h1 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
        simp [EuclideanSpace.single, PiLp.norm_single]
      have h2 : (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) 0 = 1 := by simp
      rw [h1, h2, stdGaussian3D_def]; positivity
    exact integral_pos_of_integrable_nonneg_ne_zero hcont hint hnn hne
  have hm01 : m0 = m1 := hsym 1
  have hm02 : m0 = m2 := hsym 2
  refine ⟨hpos, hm01, hm02, fun heq ↦ ?_⟩
  rw [← hm01] at heq; exact mul_ne_zero hc4 hpos.ne' (by linarith)

end ErrataSec6AndAppC

/-! ### 4. Split-step integration, conservation, Euler–Maruyama limits, and Algorithm 1 -/

section TimeIntegrationAndAlgorithm

/-- Split-step half-step velocity update (repaired Eq. (42)) with OU diffusion variance
`D τ (1 - exp(-2 Δt / τ))` matching `dM = A dt + √(2 D) dW`. -/
noncomputable def halfStepVelocity (dt τ D : ℝ) (U v A ξ : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  (Real.exp (-(dt / τ)) + dt / τ) • (v - U) + dt • A +
    √(D * τ * (1 - Real.exp (-2 * (dt / τ)))) • ξ
theorem halfStepVelocity_def (dt τ D : ℝ) (U v A ξ : EuclideanSpace ℝ (Fin 3)) :
    halfStepVelocity dt τ D U v A ξ =
      (Real.exp (-(dt / τ)) + dt / τ) • (v - U) + dt • A +
        √(D * τ * (1 - Real.exp (-2 * (dt / τ)))) • ξ := by rfl
@[simp, grind =] theorem halfStepVelocity_apply (dt τ D : ℝ) (U v A ξ : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) :
    halfStepVelocity dt τ D U v A ξ i =
      (Real.exp (-(dt / τ)) + dt / τ) * (v i - U i) + dt * A i +
        √(D * τ * (1 - Real.exp (-2 * (dt / τ)))) * ξ i := by simp [halfStepVelocity_def]

/-- Empirical mean of velocities over a finite index set `C : Finset (Fin N)`. -/
noncomputable def cellMean {N : ℕ} (C : Finset (Fin N)) (M : Fin N → EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := (C.card : ℝ)⁻¹ • ∑ i ∈ C, M i
theorem cellMean_def {N : ℕ} (C : Finset (Fin N)) (M : Fin N → EuclideanSpace ℝ (Fin 3)) :
    cellMean C M = (C.card : ℝ)⁻¹ • ∑ i ∈ C, M i := by rfl
/-- Agreement between `cellMean (mcCellParticles X S) M` and `mcCondExpectation X M S id`. -/
theorem cellMean_mcCellParticles {N : ℕ} (X M : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    cellMean (mcCellParticles X S) M = mcCondExpectation X M S id := by
  rw [cellMean_def, mcCondExpectation_def]; rfl

/-- Repaired cell-wise energy scaling factor (Eq. (44)):
`√((∑_{i ∈ C} ‖M_i - U_C‖²) / (∑_{i ∈ C} ‖Mhalf_i - Uhalf_C‖²))`. -/
noncomputable def cellEnergyScaleFactor {N : ℕ} (C : Finset (Fin N))
    (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  √((∑ i ∈ C, ‖M i - cellMean C M‖ ^ 2) / (∑ i ∈ C, ‖Mhalf i - cellMean C Mhalf‖ ^ 2))
theorem cellEnergyScaleFactor_def {N : ℕ} (C : Finset (Fin N))
    (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) :
    cellEnergyScaleFactor C M Mhalf =
      √((∑ i ∈ C, ‖M i - cellMean C M‖ ^ 2) / (∑ i ∈ C, ‖Mhalf i - cellMean C Mhalf‖ ^ 2)) := by
  rfl

/-- Repaired single-cell energy scaling factor (Eq. (44)) over all `N` cell particles. -/
noncomputable def energyScaleFactor {N : ℕ} (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  cellEnergyScaleFactor Finset.univ M Mhalf
theorem energyScaleFactor_def {N : ℕ} (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) :
    energyScaleFactor M Mhalf =
      √((∑ i : Fin N, ‖M i - cellMean Finset.univ M‖ ^ 2) /
        (∑ i : Fin N, ‖Mhalf i - cellMean Finset.univ Mhalf‖ ^ 2)) := by rfl

/-- Repaired cell-wise final velocity update (Eq. (43)):
`M_{n+1}(i) = ε_C • (Mhalf i - Uhalf_C) + U_C`. -/
noncomputable def cellFinalVelocityUpdate {N : ℕ} (C : Finset (Fin N))
    (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) : EuclideanSpace ℝ (Fin 3) :=
  cellEnergyScaleFactor C M Mhalf • (Mhalf i - cellMean C Mhalf) + cellMean C M
theorem cellFinalVelocityUpdate_def {N : ℕ} (C : Finset (Fin N))
    (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    cellFinalVelocityUpdate C M Mhalf i =
      cellEnergyScaleFactor C M Mhalf • (Mhalf i - cellMean C Mhalf) + cellMean C M := by rfl

/-- Repaired single-cell final velocity update (Eq. (43)) over all `N` cell particles. -/
noncomputable def finalVelocityUpdate {N : ℕ} (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) : EuclideanSpace ℝ (Fin 3) := cellFinalVelocityUpdate Finset.univ M Mhalf i
theorem finalVelocityUpdate_def {N : ℕ} (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) (i : Fin N) :
    finalVelocityUpdate M Mhalf i =
      energyScaleFactor M Mhalf • (Mhalf i - cellMean Finset.univ Mhalf) +
        cellMean Finset.univ M := by rfl

/-- Particle position update (Eq. (45)): `X_{n+1} = X_n + Δt • M`. -/
def positionUpdate (dt : ℝ) (X M : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  X + dt • M
theorem positionUpdate_def (dt : ℝ) (X M : EuclideanSpace ℝ (Fin 3)) :
    positionUpdate dt X M = X + dt • M := by rfl
@[simp, grind =] theorem positionUpdate_apply (dt : ℝ) (X M : EuclideanSpace ℝ (Fin 3))
    (i : Fin 3) : positionUpdate dt X M i = X i + dt * M i := by simp [positionUpdate_def]

private lemma sum_sub_cellMean_eq_zero {N : ℕ} {C : Finset (Fin N)} (hC : C.Nonempty)
    (V : Fin N → EuclideanSpace ℝ (Fin 3)) : ∑ i ∈ C, (V i - cellMean C V) = 0 := by
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hC)
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, cellMean_def,
    smul_smul, mul_inv_cancel₀ hcard, one_smul, sub_self]

private lemma sum_norm_sq_eq_sum_fluct_add_card_mul_mean {N : ℕ} {C : Finset (Fin N)}
    (hC : C.Nonempty) (V : Fin N → EuclideanSpace ℝ (Fin 3)) :
    ∑ i ∈ C, ‖V i‖ ^ 2 = ∑ i ∈ C, ‖V i - cellMean C V‖ ^ 2 + (C.card : ℝ) * ‖cellMean C V‖ ^ 2 := by
  set W := cellMean C V
  have hpt : ∀ i : Fin N, ‖V i‖ ^ 2 =
      ‖V i - W‖ ^ 2 + 2 * ⟪V i - W, W⟫ + ‖W‖ ^ 2 := fun i ↦ by
    have hadd : V i = (V i - W) + W := (sub_add_cancel (V i) W).symm
    conv_lhs => rw [hadd]
    exact norm_add_sq_real (V i - W) W
  simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, ← sum_inner,
    show ∑ i ∈ C, (V i - W) = 0 from sum_sub_cellMean_eq_zero hC V,
    inner_zero_left, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]

/-- **Exact cell-wise momentum conservation** for `cellFinalVelocityUpdate` on any nonempty cell. -/
theorem cellFinalVelocityUpdate_conserves_momentum {N : ℕ} {C : Finset (Fin N)} (hC : C.Nonempty)
    (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) :
    cellMean C (cellFinalVelocityUpdate C M Mhalf) = cellMean C M := by
  have hcard : (C.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hC)
  rw [cellMean_def]; simp_rw [cellFinalVelocityUpdate_def]
  rw [Finset.sum_add_distrib, ← Finset.smul_sum, sum_sub_cellMean_eq_zero hC Mhalf, smul_zero,
    zero_add, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard,
    one_smul]

/-- **Exact cell-wise kinetic energy conservation** for `cellFinalVelocityUpdate` on any nonempty
cell with nonzero half-step velocity variance. -/
theorem cellFinalVelocityUpdate_conserves_energy {N : ℕ} {C : Finset (Fin N)} (hC : C.Nonempty)
    {M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hvar : 0 < ∑ i ∈ C, ‖Mhalf i - cellMean C Mhalf‖ ^ 2) :
    (C.card : ℝ)⁻¹ * ∑ i ∈ C, ‖cellFinalVelocityUpdate C M Mhalf i‖ ^ 2 =
      (C.card : ℝ)⁻¹ * ∑ i ∈ C, ‖M i‖ ^ 2 := by
  congr 1
  rw [sum_norm_sq_eq_sum_fluct_add_card_mul_mean hC (cellFinalVelocityUpdate C M Mhalf),
    sum_norm_sq_eq_sum_fluct_add_card_mul_mean hC M,
    cellFinalVelocityUpdate_conserves_momentum hC M Mhalf]
  congr 1
  have hsub : ∀ i : Fin N, cellFinalVelocityUpdate C M Mhalf i - cellMean C M =
      cellEnergyScaleFactor C M Mhalf • (Mhalf i - cellMean C Mhalf) := fun i ↦ by
    simp [cellFinalVelocityUpdate_def]
  simp_rw [hsub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  have hnn : 0 ≤ (∑ i ∈ C, ‖M i - cellMean C M‖ ^ 2) /
      (∑ i ∈ C, ‖Mhalf i - cellMean C Mhalf‖ ^ 2) :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hvar.le
  rw [cellEnergyScaleFactor_def, Real.sq_sqrt hnn, div_mul_cancel₀ _ hvar.ne']

/-- **Exact momentum conservation** for `finalVelocityUpdate` (`N > 0`):
`(1 / N) • ∑ i, M_{n+1}(i) = U`. -/
theorem finalVelocityUpdate_conserves_momentum {N : ℕ} (hN : 0 < N)
    (M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)) :
    (1 / (N : ℝ)) • ∑ i : Fin N, finalVelocityUpdate M Mhalf i =
      (1 / (N : ℝ)) • ∑ i : Fin N, M i := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  simpa [cellMean_def, one_div, finalVelocityUpdate] using
    cellFinalVelocityUpdate_conserves_momentum hne M Mhalf

/-- **Exact kinetic energy conservation** for `finalVelocityUpdate` (`N > 0`, nonzero variance):
`(1 / N) * ∑ i, ‖M_{n+1}(i)‖² = (1 / N) * ∑ i, ‖M(i)‖²`. -/
theorem finalVelocityUpdate_conserves_energy {N : ℕ} (hN : 0 < N)
    {M Mhalf : Fin N → EuclideanSpace ℝ (Fin 3)}
    (hvar : 0 < ∑ i : Fin N, ‖Mhalf i - cellMean Finset.univ Mhalf‖ ^ 2) :
    (1 / (N : ℝ)) * ∑ i : Fin N, ‖finalVelocityUpdate M Mhalf i‖ ^ 2 =
      (1 / (N : ℝ)) * ∑ i : Fin N, ‖M i‖ ^ 2 := by
  have hne : (Finset.univ : Finset (Fin N)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hN)
  simpa [one_div, finalVelocityUpdate] using
    cellFinalVelocityUpdate_conserves_energy hne (M := M) hvar

/-- **Euler–Maruyama drift limit** (`main.tex:781`): `(e^{-s} + s - 1) / s → 0` as `s → 0`,
so the split-step drift factor satisfies `e^{-s} + s = 1 + o(s)`. -/
theorem halfStepVelocity_eulerMaruyama_drift_limit :
    Tendsto (fun s : ℝ ↦ (Real.exp (-s) + s - 1) / s) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) + s) 0 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).neg.exp
    simpa using h1.fun_add (hasDerivAt_id (0 : ℝ))
  refine (hasDerivAt_iff_tendsto_slope.mp hd).congr' (Eventually.of_forall fun s ↦ ?_)
  simp [slope_def_field]

/-- **Euler–Maruyama noise limit** (`main.tex:781`): with the repaired OU variance
`D τ (1 - e^{-2 Δt / τ})`, the normalized noise amplitude tends to `√(2 D)` as `Δt → 0⁺`. -/
theorem halfStepVelocity_eulerMaruyama_noise_limit {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) :
    Tendsto (fun dt : ℝ ↦ √(D * τ * (1 - Real.exp (-2 * (dt / τ)))) / √dt)
      (𝓝[>] (0 : ℝ)) (𝓝 (√(2 * D))) := by
  set h : ℝ → ℝ := fun dt ↦ D * τ * (1 - Real.exp (-2 * (dt / τ)))
  have hd : HasDerivAt h (2 * D) 0 := by
    have hlin : HasDerivAt (fun dt : ℝ ↦ -2 * (dt / τ)) (-2 * (1 / τ)) 0 :=
      ((hasDerivAt_id (0 : ℝ)).div_const τ).const_mul (-2 : ℝ)
    have hexp : HasDerivAt (fun dt : ℝ ↦ Real.exp (-2 * (dt / τ))) (-2 * (1 / τ)) 0 := by
      simpa using hlin.exp
    have hsub : HasDerivAt (fun dt : ℝ ↦ 1 - Real.exp (-2 * (dt / τ))) (2 / τ) 0 := by
      convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hexp using 1; ring
    convert hsub.const_mul (D * τ) using 1; field_simp [hτ.ne']
  have hslope : Tendsto (fun dt : ℝ ↦ h dt / dt) (𝓝[>] (0 : ℝ)) (𝓝 (2 * D)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ ({0}ᶜ : Set ℝ) := fun x (hx : 0 < x) ↦ hx.ne'
    refine ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono 0 hsub)).congr' (Eventually.of_forall fun dt ↦ ?_)
    simp [h, slope_def_field]
  refine ((Real.continuous_sqrt.tendsto (2 * D)).comp hslope).congr'
    (eventually_nhdsWithin_of_forall fun dt (hdt : 0 < dt) ↦ ?_)
  have hh_nn : 0 ≤ h dt := mul_nonneg (mul_nonneg hD.le hτ.le)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by have : 0 < dt / τ := div_pos hdt hτ; linarith)))
  exact Real.sqrt_div hh_nn dt

/-- **Erratum counterexample (`main.tex:771`)**: the literal source OU noise factor
`√(D (τ/2) (1 - e^{-2 Δt / τ})) / √Δt` converges to `√D ≠ √(2 D)` as `Δt → 0⁺`, missing a factor
of `√2` relative to the Langevin SDE `dM = A dt + √(2 D) dW`. -/
theorem source_ou_noise_factor_counterexample {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) :
    Tendsto (fun dt : ℝ ↦ √(D * (τ / 2) * (1 - Real.exp (-2 * (dt / τ)))) / √dt)
      (𝓝[>] (0 : ℝ)) (𝓝 (√D)) ∧ √D ≠ √(2 * D) := by
  have hlim := halfStepVelocity_eulerMaruyama_noise_limit (half_pos hD) hτ
  have heq : (fun dt : ℝ ↦ √(D / 2 * τ * (1 - Real.exp (-2 * (dt / τ)))) / √dt) =
      fun dt ↦ √(D * (τ / 2) * (1 - Real.exp (-2 * (dt / τ)))) / √dt := funext fun dt ↦ by
    congr 2; ring
  rw [heq, show 2 * (D / 2) = D by ring] at hlim
  exact ⟨hlim, ne_of_lt (Real.sqrt_lt_sqrt hD.le (by linarith))⟩

/-- **Erratum counterexample (`main.tex:779`)**: on the 2-particle cell `M = ![e₀, -e₀]`,
`Mhalf = ![2 e₀, -2 e₀]`, the literal Eq. (44) factor `ε_src = (∑ ‖Mhalf‖²) / (∑ ‖M‖²) = 4`
yields updated energy per particle `64 ≠ 1`, violating energy conservation (whereas repaired
`energyScaleFactor M Mhalf = 1 / 2` conserves energy `1`). -/
theorem source_energyScaleFactor_fails_conservation_counterexample :
    let e0 : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let M : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![e0, -e0]
    let Mhalf : Fin 2 → EuclideanSpace ℝ (Fin 3) := ![(2 : ℝ) • e0, -((2 : ℝ) • e0)]
    let ε_src : ℝ := ((1 / 2 : ℝ) * ∑ i : Fin 2, ‖Mhalf i‖ ^ 2) /
      ((1 / 2 : ℝ) * ∑ i : Fin 2, ‖M i‖ ^ 2)
    let M_src : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i ↦ ε_src • Mhalf i + cellMean Finset.univ M
    ε_src = 4 ∧ (1 / 2 : ℝ) * ∑ i : Fin 2, ‖M i‖ ^ 2 = 1 ∧
      (1 / 2 : ℝ) * ∑ i : Fin 2, ‖M_src i‖ ^ 2 = 64 ∧
      (1 / 2 : ℝ) * ∑ i : Fin 2, ‖M_src i‖ ^ 2 ≠ (1 / 2 : ℝ) * ∑ i : Fin 2, ‖M i‖ ^ 2 ∧
      energyScaleFactor M Mhalf = 1 / 2 ∧
      (1 / 2 : ℝ) * ∑ i : Fin 2, ‖finalVelocityUpdate M Mhalf i‖ ^ 2 = 1 := by
  intro e0 M Mhalf ε_src M_src
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hU : cellMean Finset.univ M = 0 := by simp [cellMean_def, M, Fin.sum_univ_two]
  have hUh : cellMean Finset.univ Mhalf = 0 := by simp [cellMean_def, Mhalf, Fin.sum_univ_two]
  have hE0 : (1 / 2 : ℝ) * ∑ i : Fin 2, ‖M i‖ ^ 2 = 1 := by
    simp [M, Fin.sum_univ_two, he0_norm]; norm_num
  have hEh : (1 / 2 : ℝ) * ∑ i : Fin 2, ‖Mhalf i‖ ^ 2 = 4 := by
    simp [Mhalf, Fin.sum_univ_two, norm_smul, he0_norm]; norm_num
  have hε : ε_src = 4 := by dsimp only [ε_src]; rw [hEh, hE0]; norm_num
  have hEsrc : (1 / 2 : ℝ) * ∑ i : Fin 2, ‖M_src i‖ ^ 2 = 64 := by
    simp [M_src, hε, hU, Mhalf, Fin.sum_univ_two, norm_smul, he0_norm]; norm_num
  have hε_rep : energyScaleFactor M Mhalf = 1 / 2 := by
    rw [energyScaleFactor_def, hU, hUh]
    simp only [sub_zero, M, Mhalf, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), he0_norm]
    norm_num; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  have hErep : (1 / 2 : ℝ) * ∑ i : Fin 2, ‖finalVelocityUpdate M Mhalf i‖ ^ 2 = 1 := by
    have hcons := finalVelocityUpdate_conserves_energy (by norm_num : 0 < 2) (M := M)
      (Mhalf := Mhalf) (by rw [hUh]; simp [Mhalf, Fin.sum_univ_two, norm_smul, he0_norm])
    rw [Nat.cast_ofNat, hE0] at hcons; exact hcons
  exact ⟨hε, hE0, hEsrc, by rw [hEsrc, hE0]; norm_num, hε_rep, hErep⟩

/-- Particle ensemble state `(X, M)` for `N` particles in `ℝ³` (Algorithm 1, `main.tex:821–848`). -/
structure ParticleState (N : ℕ) where
  /-- Particle positions `X^{(j)} ∈ ℝ³`. -/
  pos : Fin N → EuclideanSpace ℝ (Fin 3)
  /-- Particle velocities `M^{(j)} ∈ ℝ³`. -/
  vel : Fin N → EuclideanSpace ℝ (Fin 3)

/-- One full time step of **Algorithm 1** (`\label{alg:fefp}`, `main.tex:822–848`):
position update + boundary map + cell assignment + split-step `halfStepVelocity` + repaired
cell-wise `cellFinalVelocityUpdate`. -/
noncomputable def algTimeStep {N Nc : ℕ} (dt : ℝ)
    (bc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (cellOf : EuclideanSpace ℝ (Fin 3) → Fin Nc) (τCell DCell : Fin Nc → ℝ)
    (driftCell : Fin Nc → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : Fin N → EuclideanSpace ℝ (Fin 3)) (state : ParticleState N) : ParticleState N :=
  let pos' : Fin N → EuclideanSpace ℝ (Fin 3) :=
    fun j ↦ bc (positionUpdate dt (state.pos j) (state.vel j))
  let cellSet : Fin Nc → Finset (Fin N) := fun c ↦ mcCellParticles pos' (cellOf ⁻¹' {c})
  let vHalf : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦
    let c := cellOf (pos' j)
    halfStepVelocity dt (τCell c) (DCell c) (cellMean (cellSet c) state.vel)
      (state.vel j) (driftCell c (state.vel j)) (ξ j)
  ⟨pos', fun j ↦ cellFinalVelocityUpdate (cellSet (cellOf (pos' j))) state.vel vHalf j⟩

theorem algTimeStep_def {N Nc : ℕ} (dt : ℝ)
    (bc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (cellOf : EuclideanSpace ℝ (Fin 3) → Fin Nc) (τCell DCell : Fin Nc → ℝ)
    (driftCell : Fin Nc → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : Fin N → EuclideanSpace ℝ (Fin 3)) (state : ParticleState N) :
    algTimeStep dt bc cellOf τCell DCell driftCell ξ state =
      let pos' : Fin N → EuclideanSpace ℝ (Fin 3) :=
        fun j ↦ bc (positionUpdate dt (state.pos j) (state.vel j))
      let cellSet : Fin Nc → Finset (Fin N) := fun c ↦ mcCellParticles pos' (cellOf ⁻¹' {c})
      let vHalf : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦
        let c := cellOf (pos' j)
        halfStepVelocity dt (τCell c) (DCell c) (cellMean (cellSet c) state.vel)
          (state.vel j) (driftCell c (state.vel j)) (ξ j)
      ⟨pos', fun j ↦ cellFinalVelocityUpdate (cellSet (cellOf (pos' j))) state.vel vHalf j⟩ := by
  rfl

/-- **Algorithm 1 cell-wise momentum and kinetic energy conservation**: on every nonempty cell `c`
with positive half-step velocity variance, `algTimeStep` preserves both the Monte Carlo cell mean
velocity and the Monte Carlo cell mean squared speed identically. -/
theorem algTimeStep_conserves_cell_momentum_and_energy {N Nc : ℕ} (dt : ℝ)
    (bc : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (cellOf : EuclideanSpace ℝ (Fin 3) → Fin Nc) (τCell DCell : Fin Nc → ℝ)
    (driftCell : Fin Nc → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : Fin N → EuclideanSpace ℝ (Fin 3)) (state : ParticleState N) (c : Fin Nc)
    (hC : (mcCellParticles (algTimeStep dt bc cellOf τCell DCell driftCell ξ state).pos
      (cellOf ⁻¹' {c})).Nonempty)
    (hvar : let pos' := (algTimeStep dt bc cellOf τCell DCell driftCell ξ state).pos
      let C := mcCellParticles pos' (cellOf ⁻¹' {c})
      let vHalf : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦
        let cj := cellOf (pos' j)
        halfStepVelocity dt (τCell cj) (DCell cj)
          (cellMean (mcCellParticles pos' (cellOf ⁻¹' {cj})) state.vel)
          (state.vel j) (driftCell cj (state.vel j)) (ξ j)
      0 < ∑ j ∈ C, ‖vHalf j - cellMean C vHalf‖ ^ 2) :
    let next := algTimeStep dt bc cellOf τCell DCell driftCell ξ state
    mcCondExpectation next.pos next.vel (cellOf ⁻¹' {c}) id =
        mcCondExpectation next.pos state.vel (cellOf ⁻¹' {c}) id ∧
      mcCondExpectation next.pos next.vel (cellOf ⁻¹' {c}) (fun v ↦ ‖v‖ ^ 2) =
        mcCondExpectation next.pos state.vel (cellOf ⁻¹' {c}) (fun v ↦ ‖v‖ ^ 2) := by
  intro next
  set pos' := next.pos
  set C := mcCellParticles pos' (cellOf ⁻¹' {c})
  let vHalf : Fin N → EuclideanSpace ℝ (Fin 3) := fun j ↦
    let cj := cellOf (pos' j)
    halfStepVelocity dt (τCell cj) (DCell cj)
      (cellMean (mcCellParticles pos' (cellOf ⁻¹' {cj})) state.vel)
      (state.vel j) (driftCell cj (state.vel j)) (ξ j)
  have hvel_eq : ∀ j ∈ C, next.vel j = cellFinalVelocityUpdate C state.vel vHalf j := by
    intro j hj
    have hcj : cellOf (pos' j) = c := by
      simpa [C, mem_mcCellParticles, Set.mem_preimage, Set.mem_singleton_iff] using hj
    change cellFinalVelocityUpdate
      (mcCellParticles pos' (cellOf ⁻¹' {cellOf (pos' j)})) state.vel vHalf j = _
    rw [hcj]
  refine ⟨?_, ?_⟩
  · rw [← cellMean_mcCellParticles, ← cellMean_mcCellParticles]
    change (C.card : ℝ)⁻¹ • ∑ j ∈ C, next.vel j = cellMean C state.vel
    rw [Finset.sum_congr rfl hvel_eq, ← cellMean_def]
    exact cellFinalVelocityUpdate_conserves_momentum hC state.vel vHalf
  · simp only [mcCondExpectation_def, smul_eq_mul]
    change (C.card : ℝ)⁻¹ * ∑ j ∈ C, ‖next.vel j‖ ^ 2 = (C.card : ℝ)⁻¹ * ∑ j ∈ C, ‖state.vel j‖ ^ 2
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [hvel_eq j hj]]
    exact cellFinalVelocityUpdate_conserves_energy hC hvar

end TimeIntegrationAndAlgorithm

end Papers.arxiv_2509_06610
