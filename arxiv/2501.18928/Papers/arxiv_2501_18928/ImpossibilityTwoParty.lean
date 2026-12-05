module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex B. Grilo, Ramis Movassagh, "Quantum
   function secret sharing", arXiv:2501.18928, https://arxiv.org/abs/2501.18928. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Negligible.Basic
public import Papers.arxiv_2501_18928.CayleyHaar
public import Papers.arxiv_2501_18928.Defs
public import Papers.arxiv_2501_18928.ProductTVD

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Matrix.Normed
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Haar.OfBasis

/-!
# Impossibility Beyond One-Party Secret Sharing (`arXiv:2501.18928`, Section 5)

This module formalizes Section 5 of Alex B. Grilo and Ramis Movassagh,
*"Quantum function secret sharing"* (`arXiv:2501.18928`):

* `cayleyPredictGate` / `cayleyPredictCircuit`: the correlation map
  `g_B(U, θ₁, θ₂) = B f((θ₂ / θ₁) f⁻¹(B† U))` of Lemma 4.
* `lemma4_maxCorr_same` (**Lemma 4**, first part, `lem:maxCorr`, `main.tex:780-796`):
  `g_B(B(θ₁), θ₁, θ₂) = B(θ₂)` whenever `∀ k, IsUnit (1 + H_k).det` and `θ₁ ≠ 0`.
* `lemma4_maxCorr_pointwise_counterexample`: Case-1 counterexample showing that the literal
  pointwise second claim (`g_C(B(θ₁), θ₁, θ₂) ≠ B(θ₂)` for all seeds when `B ≠ C`) fails at
  `B = 1`, `C = (-i) • 1`, `θ₁ = 1/2`, `θ₂ = 1`, `h = ((-3 + √17)/2) • 1`.
* `lemma4_maxCorr_ne_ae` (**Lemma 4**, repaired Haar-a.e. second part): for `θ₁, θ₂ > 0` with
  `θ₁ ≠ θ₂` and `B ≠ C`, `g_C(B(θ₁), θ₁, θ₂) ≠ B(θ₂)` holds almost surely under
  `ArchCircuit.haarMeasure A` (proved algebraically via
  `volume_mvPolynomial_complex_zeroLocus_eq_zero`).
* `lemma5_tvd_joint_eq_one` (**Lemma 5**, `lem:tvd`, `main.tex:800-814`):
  `statDist (B.jointCayleyLaw θs) (C.jointCayleyLaw θs) = 1` for `k ≥ 2` distinct positive nodes
  and `B ≠ C`.
* `corollary3_impossibility_two_party` (**Corollary 3**, `cor:impossibility-2qfss`,
  `main.tex:816-822`): `cayleyQFSSScheme` is not 2-party statistically secure (explicit adversary
  achieving constant advantage `1 / 2`).
-/

public section

open scoped NNReal ENNReal BigOperators Matrix
open MeasureTheory

namespace Papers.arxiv_2501_18928

section Predictor

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-gate correlation predictor `g_B(U, θ₁, θ₂) = B f((θ₂ / θ₁) f⁻¹(B† U))`
(`arXiv:2501.18928`, Lemma 4, `main.tex:785`). -/
noncomputable def cayleyPredictGate (B U : Matrix.unitaryGroup ι ℂ) (θ₁ θ₂ : ℝ) :
    Matrix.unitaryGroup ι ℂ :=
  B * cayleyPullback (θ₂ / θ₁) (B⁻¹ * U)

theorem cayleyPredictGate_eq (B U : Matrix.unitaryGroup ι ℂ) (θ₁ θ₂ : ℝ) :
    cayleyPredictGate B U θ₁ θ₂ = B * cayleyPullback (θ₂ / θ₁) (B⁻¹ * U) := by
  rfl

/-- Borel measurability of `U ↦ cayleyPredictGate B U θ₁ θ₂`. -/
theorem measurable_cayleyPredictGate (B : Matrix.unitaryGroup ι ℂ) (θ₁ θ₂ : ℝ) :
    Measurable (fun U : Matrix.unitaryGroup ι ℂ ↦ cayleyPredictGate B U θ₁ θ₂) :=
  (continuous_const_mul B).measurable.comp
    ((measurable_cayleyPullback (θ₂ / θ₁)).comp (continuous_const_mul B⁻¹).measurable)

/-- Circuit-level correlation predictor `g_B(U, θ₁, θ₂)` applied gatewise (`main.tex:785`). -/
noncomputable def cayleyPredictCircuit {n m : ℕ} {A : CircuitArchitecture n m}
    (B U : ArchCircuit A) (θ₁ θ₂ : ℝ) : ArchCircuit A :=
  fun k ↦ cayleyPredictGate (B k) (U k) θ₁ θ₂

theorem cayleyPredictCircuit_apply {n m : ℕ} {A : CircuitArchitecture n m}
    (B U : ArchCircuit A) (θ₁ θ₂ : ℝ) (k : Fin m) :
    cayleyPredictCircuit B U θ₁ θ₂ k = cayleyPredictGate (B k) (U k) θ₁ θ₂ := by
  rfl

/-- Borel measurability of `U ↦ cayleyPredictCircuit B U θ₁ θ₂`. -/
theorem measurable_cayleyPredictCircuit {n m : ℕ} {A : CircuitArchitecture n m}
    (B : ArchCircuit A) (θ₁ θ₂ : ℝ) :
    Measurable (fun U : ArchCircuit A ↦ cayleyPredictCircuit B U θ₁ θ₂) :=
  measurable_pi_iff.mpr fun k ↦
    (measurable_cayleyPredictGate (B k) θ₁ θ₂).comp (measurable_pi_apply k)

end Predictor

/-! ### Lemma 4 (`lem:maxCorr`, `main.tex:780-796`) -/

section Lemma4

/-- Single-gate self-prediction: `g_B(B(θ₁), θ₁, θ₂) = B(θ₂)` whenever `det(1 + H)` is a unit
and `θ₁ ≠ 0`. -/
theorem cayleyPredictGate_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B H : Matrix.unitaryGroup ι ℂ) (hdet : IsUnit (1 + (H : Matrix ι ι ℂ)).det)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    cayleyPredictGate B (cayleyGatePath B H θ₁) θ₁ θ₂ = cayleyGatePath B H θ₂ := by
  rw [cayleyPredictGate_eq, cayleyGatePath_eq, cayleyGatePath_eq, inv_mul_cancel_left]
  congr 1
  apply Subtype.ext
  have hh1 : ((θ₁ : ℂ) • invCayley (H : Matrix ι ι ℂ)).IsHermitian :=
    isHermitian_smul_real (isHermitian_invCayley H hdet) θ₁
  have hunit1 : IsUnit (1 + (cayleyPullback θ₁ H : Matrix ι ι ℂ)).det := by
    rw [cayleyPullback_of_isUnit θ₁ H hdet]
    exact isUnit_det_one_add_cayley hh1
  rw [cayleyPullback_of_isUnit (θ₂ / θ₁) (cayleyPullback θ₁ H) hunit1,
    cayleyPullback_of_isUnit θ₁ H hdet, cayleyPullback_of_isUnit θ₂ H hdet,
    invCayley_cayley hh1, smul_smul]
  have hratio : ((θ₂ / θ₁ : ℝ) : ℂ) * (θ₁ : ℂ) = (θ₂ : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hθ₁]
  rw [hratio]

/-- **Lemma 4 (`lem:maxCorr`, `main.tex:780-796`, Part 1)**:
for any circuit `B`, seed `H` with `∀ k, IsUnit (1 + H_k).det`, and `θ₁ ≠ 0`,
`cayleyPredictCircuit B (B.cayleyPath H θ₁) θ₁ θ₂ = B.cayleyPath H θ₂`. -/
theorem lemma4_maxCorr_same {n m : ℕ} {A : CircuitArchitecture n m}
    (B H : ArchCircuit A) (hdet : ∀ k, IsUnit (1 + (H k).val).det)
    {θ₁ θ₂ : ℝ} (hθ₁ : θ₁ ≠ 0) :
    cayleyPredictCircuit B (B.cayleyPath H θ₁) θ₁ θ₂ = B.cayleyPath H θ₂ := by
  funext k
  rw [cayleyPredictCircuit_apply, ArchCircuit.cayleyPath_apply, ArchCircuit.cayleyPath_apply]
  exact cayleyPredictGate_self (B k) (H k) (hdet k) hθ₁

/-- **Case-1 counterexample to the literal pointwise second claim of Lemma 4 (`main.tex:780-796`)**:
on a 1-qubit, 1-gate circuit with `B = 1`, `C = (-i) • 1` (`B ≠ C`), `θ₁ = 1/2`, `θ₂ = 1`, and
seed `H = f(((-3 + √17) / 2) • 1)`, both `1 + H` and `1 + C† B(θ₁)` are invertible, yet
`cayleyPredictCircuit C (B.cayleyPath H (1 / 2)) (1 / 2) 1 = B.cayleyPath H 1`. -/
theorem lemma4_maxCorr_pointwise_counterexample :
    ∃ (A : CircuitArchitecture 1 1) (B C H : ArchCircuit A),
      B ≠ C ∧
      (∀ k, IsUnit (1 + (H k).val).det) ∧
      (∀ k, IsUnit (1 + ((C k)⁻¹ * (B.cayleyPath H (1 / 2) k)).val).det) ∧
      cayleyPredictCircuit C (B.cayleyPath H (1 / 2)) (1 / 2) 1 = B.cayleyPath H 1 := by
  let A : CircuitArchitecture 1 1 := fun _ ↦
    { arity := 1
      wires := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩ }
  let negI : Matrix.unitaryGroup (Fin 1 → Bool) ℂ :=
    ⟨(-Complex.I) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ), by
      rw [Matrix.mem_unitaryGroup_iff]
      have hstar : star ((-Complex.I) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) =
          Complex.I • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
        rw [star_smul, star_one]; simp
      rw [hstar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
      have hc : (-Complex.I) * Complex.I = (1 : ℂ) := by
        have hI := Complex.I_mul_I
        linear_combination -hI
      rw [hc, one_smul]⟩
  let t : ℝ := (-3 + Real.sqrt 17) / 2
  have ht_sq : t ^ 2 + 3 * t - 2 = 0 := by
    dsimp [t]
    have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    nlinarith
  have hsqrt_gt : 4 < Real.sqrt 17 := by
    have h4 : (4 : ℝ) = Real.sqrt 16 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 17 < 5 := by
    have h5 : (5 : ℝ) = Real.sqrt 25 := by
      rw [show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h5]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have ht_lo : 1 / 2 < t := by dsimp [t]; linarith
  have ht_hi : t < 1 := by dsimp [t]; linarith
  have hscalar_herm : ∀ r : ℝ, ((r : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 →
    Bool) ℂ)).IsHermitian :=
    fun r ↦ by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Complex.star_def, Complex.conj_ofReal]
  have hcayley_scalar : ∀ r : ℝ,
      Matrix.cayley ((r : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)) =
        ((1 + Complex.I * (r : ℂ)) / (1 - Complex.I * (r : ℂ))) •
          (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    intro r
    have hden_ne : (1 : ℂ) - Complex.I * (r : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp at hre
    have hinv : (1 - Complex.I • ((r : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)))⁻¹ =
        (1 - Complex.I * (r : ℂ))⁻¹ • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.mul_smul, sub_mul, one_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · field_simp [hden_ne]
      · simp
    rw [Matrix.cayley_def, hinv, Matrix.mul_smul, add_mul, one_mul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.one_mul]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
    split_ifs
    · field_simp [hden_ne]
    · simp
  let B : ArchCircuit A := fun _ ↦ 1
  let C : ArchCircuit A := fun _ ↦ negI
  let H : ArchCircuit A := fun _ ↦ cayleyUnitary (hscalar_herm t)
  have hBC : B ≠ C := by
    intro h
    have h0 := congrArg (fun X : ArchCircuit A ↦ (X 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ)
      (fun _ ↦ false) (fun _ ↦ false)) h
    simp only [B, C, negI, OneMemClass.coe_one, Matrix.one_apply_eq, Matrix.smul_apply,
      smul_eq_mul, mul_one] at h0
    have him := congrArg Complex.im h0
    simp at him
  have hdetH : ∀ k : Fin 1, IsUnit (1 + (H k).val).det := fun k ↦ by
    simpa [H, coe_cayleyUnitary] using isUnit_det_one_add_cayley (hscalar_herm t)
  have hnegI_inv : (negI⁻¹ : Matrix.unitaryGroup (Fin 1 → Bool) ℂ).val =
      Complex.I • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    change star negI.val = _
    simp [negI, star_smul, star_one]
  -- Compute `u₁ := (C 0)⁻¹ * (B.cayleyPath H (1/2) 0)` as a scalar multiple of `1`.
  have hBhalf : (B.cayleyPath H (1 / 2) 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      ((1 + Complex.I * ((t / 2 : ℝ) : ℂ)) / (1 - Complex.I * ((t / 2 : ℝ) : ℂ))) •
        (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [ArchCircuit.cayleyPath_apply, cayleyGatePath_eq]
    have h1 : (B 0 * cayleyPullback (1 / 2) (H 0) : Matrix.unitaryGroup _ ℂ) =
        cayleyPullback (1 / 2) (H 0) := by
      simp [B]
    rw [h1, cayleyPullback_of_isUnit (1 / 2) (H 0) (hdetH 0)]
    simp only [H, coe_cayleyUnitary, invCayley_cayley (hscalar_herm t), smul_smul]
    have hsc : ((1 / 2 : ℝ) : ℂ) * (t : ℂ) = ((t / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hsc, hcayley_scalar (t / 2)]
  have hB1 : (B.cayleyPath H 1 0 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) =
      ((1 + Complex.I * (t : ℂ)) / (1 - Complex.I * (t : ℂ))) •
        (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [ArchCircuit.cayleyPath_apply, cayleyGatePath_one]
    have h1 : (B 0 * H 0 : Matrix.unitaryGroup _ ℂ) = H 0 := by simp [B]
    rw [h1]
    simpa [H, coe_cayleyUnitary] using hcayley_scalar t
  let α : ℂ := Complex.I * ((1 + Complex.I * ((t / 2 : ℝ) : ℂ)) /
    (1 - Complex.I * ((t / 2 : ℝ) : ℂ)))
  have hCB : ((C 0)⁻¹ * (B.cayleyPath H (1 / 2) 0) : Matrix.unitaryGroup _ ℂ).val =
      α • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [Submonoid.coe_mul]
    change (negI⁻¹ : Matrix.unitaryGroup _ ℂ).val * (B.cayleyPath H (1 / 2) 0).val = _
    rw [hnegI_inv, hBhalf, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  have h1α_ne : 1 + α ≠ 0 := by
    have hden_ne : (1 : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    intro h0
    have hmul := congrArg (· * (1 - Complex.I * ((t / 2 : ℝ) : ℂ))) h0
    dsimp [α] at hmul
    field_simp [hden_ne] at hmul
    have hre := congrArg Complex.re hmul
    simp at hre
    linarith
  have hdetCB : ∀ k : Fin 1, IsUnit (1 + ((C k)⁻¹ * (B.cayleyPath H (1 / 2) k)).val).det := by
    intro k
    fin_cases k
    change IsUnit (1 + ((C 0)⁻¹ * (B.cayleyPath H (1 / 2) 0)).val).det
    have hsum1 : (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) + α • 1 = (1 + α) • 1 := by
      ext a b; simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> ring
    rw [hCB, hsum1, Matrix.det_smul, Matrix.det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ h1α_ne)
  refine ⟨A, B, C, H, hBC, hdetH, hdetCB, ?_⟩
  funext k
  fin_cases k
  apply Subtype.ext
  change (cayleyPredictCircuit C (B.cayleyPath H (1 / 2)) (1 / 2) 1 0).val =
    (B.cayleyPath H 1 0).val
  rw [cayleyPredictCircuit_apply, cayleyPredictGate_eq, Submonoid.coe_mul]
  rw [cayleyPullback_of_isUnit (1 / (1 / 2)) _ (hdetCB 0)]
  -- Compute `invCayley (α • 1) = (((2 + t) / (2 - t) : ℝ) : ℂ) • 1`.
  have hinv_α : invCayley (((C 0)⁻¹ * (B.cayleyPath H (1 / 2) 0)).val) =
      (((2 + t) / (2 - t) : ℝ) : ℂ) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
    rw [hCB, invCayley_eq]
    have hinv1 : (1 + α • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ))⁻¹ =
        (1 + α)⁻¹ • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      apply Matrix.inv_eq_right_inv
      rw [Matrix.mul_smul, add_mul, one_mul, Matrix.smul_mul, Matrix.one_mul]
      ext a b
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs
      · field_simp [h1α_ne]
      · simp
    rw [hinv1, Matrix.mul_smul, sub_mul, one_mul, Matrix.smul_mul, Matrix.one_mul]
    have hsub1 : Complex.I • ((1 + α)⁻¹ • ((1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) - α • 1)) =
        (Complex.I * (1 + α)⁻¹ * (1 - α)) • (1 : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [hsub1]
    congr 1
    have hden1 : (2 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hden2 : (2 : ℂ) - (t : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this; linarith
    have h1pI : (1 : ℂ) + Complex.I ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hα_eq : α = (2 * Complex.I - (t : ℂ)) / (2 - Complex.I * (t : ℂ)) := by
      dsimp [α]
      have hden0 : (1 : ℂ) - Complex.I * ((t / 2 : ℝ) : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      field_simp [hden0, hden1]
      linear_combination (t : ℂ) * hI
    have h1p : (1 : ℂ) + α = ((1 + Complex.I) * (2 - (t : ℂ))) / (2 - Complex.I * (t : ℂ)) := by
      rw [hα_eq]; field_simp [hden1]; ring
    have h1m : (1 : ℂ) - α = ((1 - Complex.I) * (2 + (t : ℂ))) / (2 - Complex.I * (t : ℂ)) := by
      rw [hα_eq]; field_simp [hden1]; ring
    rw [h1p, h1m]
    push_cast
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [hden1, hden2, h1pI]
    linear_combination -(2 + (t : ℂ)) * hI
  rw [hinv_α, smul_smul]
  have hr_eq : (((1 : ℝ) / (1 / 2) : ℝ) : ℂ) * (((2 + t) / (2 - t) : ℝ) : ℂ) =
      (((1 + t) / (1 - t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    have h2t : (2 : ℝ) - t ≠ 0 := by linarith
    have h1t : (1 : ℝ) - t ≠ 0 := by linarith
    field_simp
    nlinarith [ht_sq]
  rw [hr_eq, hcayley_scalar ((1 + t) / (1 - t)), hB1]
  change (negI : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ) * _ = _
  simp only [negI, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]
  congr 1
  have h1t_ne : (1 : ℂ) - (t : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hden_b : (1 : ℂ) - Complex.I * (t : ℂ) ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this
  have hden_c : (1 - (t : ℂ)) - Complex.I * (1 + (t : ℂ)) ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [Complex.mul_re] at hre
    linarith
  have hfrac : (1 + Complex.I * (((1 + t) / (1 - t) : ℝ) : ℂ)) /
      (1 - Complex.I * (((1 + t) / (1 - t) : ℝ) : ℂ)) =
      ((1 - (t : ℂ)) + Complex.I * (1 + (t : ℂ))) /
      ((1 - (t : ℂ)) - Complex.I * (1 + (t : ℂ))) := by
    have hcast : (((1 + t) / (1 - t) : ℝ) : ℂ) = (1 + (t : ℂ)) / (1 - (t : ℂ)) := by
      push_cast; rfl
    rw [hcast]
    field_simp [h1t_ne, hden_c]
  rw [hfrac, div_mul_eq_mul_div, div_eq_div_iff hden_c hden_b]
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (-(1 - (t : ℂ)) + Complex.I * (t : ℂ) * (1 + (t : ℂ))) * hI

private theorem continuous_mvPolynomial_eval_complex {d : ℕ} (P : MvPolynomial (Fin d) ℂ) :
    Continuous (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using continuous_const
  | add p q hp hq =>
    have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) (p + q)) =
        fun x ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) p +
          MvPolynomial.eval (fun k ↦ (x k : ℂ)) q := by
      ext x; exact map_add _ _ _
    rw [heq]; exact hp.add hq
  | mul_X p i hp =>
    have heq : (fun x : Fin d → ℝ ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval (fun k ↦ (x k : ℂ)) p * (x i : ℂ) := by
      ext x; simp
    rw [heq]; exact hp.mul (Complex.continuous_ofReal.comp (continuous_apply i))

private theorem measurableSet_eq_unitaryGroup {α ι : Type*} [MeasurableSpace α]
    [Fintype ι] [DecidableEq ι] {f g : α → Matrix.unitaryGroup ι ℂ}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  have heq : {x | f x = g x} = ⋂ i : ι, ⋂ j : ι, {x | (f x).val i j = (g x).val i j} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro h i j; rw [h]
    · intro h; apply Subtype.ext; ext i j; exact h i j
  rw [heq]
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun j ↦ ?_
  have hentry : ∀ {h : α → Matrix.unitaryGroup ι ℂ}, Measurable h →
      Measurable (fun x ↦ (h x).val i j) := fun hh ↦
    ((continuous_apply j).comp ((continuous_apply i).comp
      (continuous_subtype_val :
        Continuous fun U : Matrix.unitaryGroup ι ℂ ↦ U.val))).measurable.comp hh
  exact measurableSet_eq_fun (hentry hf) (hentry hg)

private theorem measurableSet_eq_archCircuit {α : Type*} [MeasurableSpace α]
    {n m : ℕ} {A : CircuitArchitecture n m} {f g : α → ArchCircuit A}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {x | f x = g x} := by
  have heq : {x | f x = g x} = ⋂ k : Fin m, {x | f x k = g x k} := by
    ext x; simp [funext_iff]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_eq_unitaryGroup ((measurable_pi_apply k).comp hf)
      ((measurable_pi_apply k).comp hg)

open scoped Matrix.Norms.L2Operator in
/-- Helper: entrywise complex multivariate polynomial evaluation of a matrix whose entries are
affine functions of the real basis coordinates `b.repr h`. -/
private theorem measure_hermitian_poly_zero_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis (Fin (Module.finrank ℝ (hermitianSubmodule ι))) ℝ (hermitianSubmodule ι))
    (P : MvPolynomial (Fin (Module.finrank ℝ (hermitianSubmodule ι))) ℂ)
    (hP_ne : ∃ h₀ : hermitianSubmodule ι, MvPolynomial.eval (fun k ↦ (b.repr h₀ k : ℂ)) P ≠ 0) :
    let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
    b.addHaar {h : hermitianSubmodule ι | MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) P = 0} =
      0 := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  let d := Module.finrank ℝ (hermitianSubmodule ι)
  let e : hermitianSubmodule ι ≃L[ℝ] (Fin d → ℝ) := b.equivFun.toContinuousLinearEquiv
  have hmap_basis : b.map e.toLinearEquiv = Pi.basisFun ℝ (Fin d) := by
    ext i j
    rw [Module.Basis.map_apply]
    change b.repr (b i) j = Pi.basisFun ℝ (Fin d) i j
    rw [b.repr_self, Finsupp.single_apply, Pi.basisFun_apply, Pi.single_apply]
    simp [eq_comm]
  have hvol : b.addHaar.map e = (volume : Measure (Fin d → ℝ)) := by
    rw [b.map_addHaar e, hmap_basis, Module.Basis.addHaar_basisFun]
  have hmp : MeasurePreserving e b.addHaar (volume : Measure (Fin d → ℝ)) :=
    ⟨e.continuous.measurable, hvol⟩
  let Z : Set (Fin d → ℝ) := {x | MvPolynomial.eval (fun k ↦ (x k : ℂ)) P = 0}
  have hZ_meas : MeasurableSet Z :=
    (isClosed_eq (continuous_mvPolynomial_eval_complex P) continuous_const).measurableSet
  have hpre : {h : hermitianSubmodule ι | MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) P = 0} =
      e ⁻¹' Z := by
    ext h; rfl
  rw [hpre, hmp.measure_preimage hZ_meas.nullMeasurableSet]
  obtain ⟨h₀, hh₀⟩ := hP_ne
  exact volume_mvPolynomial_complex_zeroLocus_eq_zero P ⟨b.repr h₀, hh₀⟩

open scoped Matrix.Norms.L2Operator in
/-- Single-gate Haar-a.e. non-coincidence (`Lemma 4`, repaired): for `B₀ ≠ C₀` and `θ₁, θ₂ > 0`
with `θ₁ ≠ θ₂`, the coincidence locus `{H | cayleyPredictGate C₀ (cayleyGatePath B₀ H θ₁) θ₁ θ₂ =
cayleyGatePath B₀ H θ₂}` has Haar measure `0`. -/
theorem haarUnitary_cayleyPredictGate_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {B₀ C₀ : Matrix.unitaryGroup ι ℂ} (hBC : B₀ ≠ C₀)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hne : θ₁ ≠ θ₂) :
    haarUnitary ι
      {H : Matrix.unitaryGroup ι ℂ |
        cayleyPredictGate C₀ (cayleyGatePath B₀ H θ₁) θ₁ θ₂ = cayleyGatePath B₀ H θ₂} = 0 := by
  let _ := Matrix.l2OpNormedAlgebraReal (n := ι) (𝕜 := ℂ)
  let D : Matrix ι ι ℂ := (C₀⁻¹ * B₀ : Matrix.unitaryGroup ι ℂ)
  let Dinv : Matrix ι ι ℂ := (B₀⁻¹ * C₀ : Matrix.unitaryGroup ι ℂ)
  have hDDinv : Dinv * D = 1 := by
    have : (B₀⁻¹ * C₀) * (C₀⁻¹ * B₀) = (1 : Matrix.unitaryGroup ι ℂ) := by group
    exact congrArg Subtype.val this
  have hD_ne : D ≠ 1 := by
    intro h1
    apply hBC
    have hmul : C₀⁻¹ * B₀ = 1 := Subtype.ext h1
    have : B₀ = C₀ * (C₀⁻¹ * B₀) := by group
    rw [this, hmul, mul_one]
  have hD_det_ne : D.det ≠ 0 := by
    have hunit := Matrix.isUnit_det_of_left_inverse hDDinv
    exact hunit.ne_zero
  let b := Module.finBasis ℝ (hermitianSubmodule ι)
  let μH : Measure (hermitianSubmodule ι) := b.addHaar
  let d := Module.finrank ℝ (hermitianSubmodule ι)
  obtain ⟨c, hc0, hctop, hsmul⟩ := toyama_measure_eq_smul_haarUnitary (μH := μH) (ι := ι)
  have hhaar : haarUnitary ι = c⁻¹ • ((μH.withDensity toyamaDensity).map cayleySub) := by
    rw [hsmul, smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul]
  -- Build the matrix of degree-1 polynomials `Hpoly : Matrix ι ι (MvPolynomial (Fin d) ℂ)`.
  let Hpoly : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    Matrix.of fun i j ↦ ∑ k : Fin d, MvPolynomial.C ((b k).val i j) * MvPolynomial.X k
  have hHpoly_eval : ∀ (h : hermitianSubmodule ι) (i j : ι),
      MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) (Hpoly i j) = h.val i j := by
    intro h i j
    simp only [Hpoly, Matrix.of_apply, map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hsum : h = ∑ k : Fin d, b.repr h k • b k := (b.sum_repr h).symm
    have hval := congrArg (fun x : hermitianSubmodule ι ↦ x.val i j) hsum
    rw [hval, Submodule.coe_sum]
    simp only [Submodule.coe_smul_of_tower, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul,
      mul_comm]
  let evalMat : hermitianSubmodule ι → Matrix ι ι (MvPolynomial (Fin d) ℂ) → Matrix ι ι ℂ :=
    fun h M ↦ M.map (MvPolynomial.eval fun k ↦ (b.repr h k : ℂ))
  have heval_C : ∀ (h : hermitianSubmodule ι) (M : Matrix ι ι ℂ),
      evalMat h (M.map MvPolynomial.C) = M := fun h M ↦ by
    ext i j; simp [evalMat]
  have heval_H : ∀ h : hermitianSubmodule ι, evalMat h Hpoly = h.val := fun h ↦ by
    ext i j; exact hHpoly_eval h i j
  have heval_mul : ∀ (h : hermitianSubmodule ι) (M N : Matrix ι ι (MvPolynomial (Fin d) ℂ)),
      evalMat h (M * N) = evalMat h M * evalMat h N := fun h M N ↦ by
    ext i j; simp [evalMat, Matrix.mul_apply, map_sum, map_mul]
  have heval_add : ∀ (h : hermitianSubmodule ι) (M N : Matrix ι ι (MvPolynomial (Fin d) ℂ)),
      evalMat h (M + N) = evalMat h M + evalMat h N := fun h M N ↦ by
    ext i j; simp [evalMat]
  have heval_sub : ∀ (h : hermitianSubmodule ι) (M N : Matrix ι ι (MvPolynomial (Fin d) ℂ)),
      evalMat h (M - N) = evalMat h M - evalMat h N := fun h M N ↦ by
    ext i j; simp [evalMat]
  have heval_smul : ∀ (h : hermitianSubmodule ι) (a : ℂ) (M : Matrix ι ι (MvPolynomial (Fin d) ℂ)),
      evalMat h (MvPolynomial.C (σ := Fin d) a • M) = a • evalMat h M := fun h a M ↦ by
    ext i j
    dsimp only [evalMat]
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, smul_eq_mul, map_mul, MvPolynomial.eval_C]
  -- 1. Singular locus `Q_sing(h) = det ((1 - I θ₁ h) + D (1 + I θ₁ h))` is a nonzero polynomial.
  let Ipoly : Matrix ι ι (MvPolynomial (Fin d) ℂ) := (1 : Matrix ι ι ℂ).map MvPolynomial.C
  let Dpoly : Matrix ι ι (MvPolynomial (Fin d) ℂ) := D.map MvPolynomial.C
  let DinvPoly : Matrix ι ι (MvPolynomial (Fin d) ℂ) := Dinv.map MvPolynomial.C
  let M1m : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    Ipoly - MvPolynomial.C (σ := Fin d) (Complex.I * (θ₁ : ℂ)) • Hpoly
  let M1p : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    Ipoly + MvPolynomial.C (σ := Fin d) (Complex.I * (θ₁ : ℂ)) • Hpoly
  let Qsing : MvPolynomial (Fin d) ℂ := (M1m + Dpoly * M1p).det
  have hQsing_eval : ∀ h : hermitianSubmodule ι,
      MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) Qsing =
        ((1 - Complex.I • ((θ₁ : ℂ) • h.val)) + D * (1 + Complex.I • ((θ₁ : ℂ) • h.val))).det := by
    intro h
    dsimp only [Qsing]
    rw [RingHom.map_det]
    congr 1
    change evalMat h (M1m + Dpoly * M1p) = _
    dsimp only [M1m, M1p, Ipoly, Dpoly]
    simp only [heval_add, heval_mul, heval_sub, heval_smul, heval_C, heval_H, smul_smul]
  have hQsing_ne : ∃ h₀ : hermitianSubmodule ι,
      MvPolynomial.eval (fun k ↦ (b.repr h₀ k : ℂ)) Qsing ≠ 0 := by
    -- Evaluate at `h = t • 1` as a univariate polynomial in `t : ℂ`, nonvanishing at `z = -I / θ₁`.
    let q : Polynomial ℂ :=
      (Matrix.scalar ι (1 - Polynomial.C (Complex.I * (θ₁ : ℂ)) * Polynomial.X) +
        D.map Polynomial.C *
          Matrix.scalar ι (1 + Polynomial.C (Complex.I * (θ₁ : ℂ)) * Polynomial.X)).det
    have hq_eval : ∀ z : ℂ, q.eval z =
        ((1 - Complex.I * (θ₁ : ℂ) * z) • (1 : Matrix ι ι ℂ) +
          (1 + Complex.I * (θ₁ : ℂ) * z) • D).det := by
      intro z
      change Polynomial.evalRingHom z _ = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      simp [Matrix.mul_apply, Matrix.scalar_apply, Matrix.diagonal_apply, Finset.sum_ite_eq']
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij]; ring
    have hq_ne : q ≠ 0 := by
      intro h0
      have hz := hq_eval (-(Complex.I / (θ₁ : ℂ)))
      rw [h0, Polynomial.eval_zero] at hz
      have hθ₁c : (θ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hθ₁.ne'
      have hc1 : 1 - Complex.I * (θ₁ : ℂ) * -(Complex.I / (θ₁ : ℂ)) = 0 := by
        field_simp [hθ₁c]; rw [Complex.I_sq]; ring
      have hc2 : 1 + Complex.I * (θ₁ : ℂ) * -(Complex.I / (θ₁ : ℂ)) = 2 := by
        field_simp [hθ₁c]; rw [Complex.I_sq]; ring
      rw [hc1, hc2, zero_smul, zero_add, Matrix.det_smul] at hz
      have hne0 : (2 : ℂ) ^ Fintype.card ι * D.det ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ two_ne_zero) hD_det_ne
      exact hne0 hz.symm
    -- Pick a real `t` that is not a root of `q`.
    have hex_t : ∃ t : ℝ, q.eval (t : ℂ) ≠ 0 := by
      by_contra hall
      push Not at hall
      have hinf : Set.Infinite {z : ℂ | q.IsRoot z} :=
        Set.Infinite.mono (fun z hz ↦ by
          obtain ⟨t, rfl⟩ := hz; exact hall t)
          (Set.infinite_range_of_injective Complex.ofReal_injective)
      exact hinf (Polynomial.finite_setOfPred_isRoot hq_ne)
    obtain ⟨t, ht⟩ := hex_t
    let h0 : hermitianSubmodule ι :=
      ⟨(t : ℂ) • (1 : Matrix ι ι ℂ), by
        rw [mem_hermitianSubmodule, Matrix.IsHermitian, Matrix.conjTranspose_smul,
          Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]⟩
    refine ⟨h0, fun hQ0 ↦ ?_⟩
    have hval := hQsing_eval h0
    rw [hQ0] at hval
    have hmat_eq : (1 - Complex.I • ((θ₁ : ℂ) • h0.val)) + D * (1 +
      Complex.I • ((θ₁ : ℂ) • h0.val)) =
        (1 - Complex.I * (θ₁ : ℂ) * (t : ℂ)) • (1 : Matrix ι ι ℂ) +
          (1 + Complex.I * (θ₁ : ℂ) * (t : ℂ)) • D := by
      change (1 - Complex.I • ((θ₁ : ℂ) • ((t : ℂ) • (1 : Matrix ι ι ℂ)))) +
        D * (1 + Complex.I • ((θ₁ : ℂ) • ((t : ℂ) • (1 : Matrix ι ι ℂ)))) = _
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
        Matrix.mul_one]
      ext i j; simp; ring
    rw [hmat_eq, ← hq_eval t] at hval
    exact ht hval.symm
  -- 2. Cleared-denominator polynomial matrix `Pmat` for the coincidence equation.
  let r : ℂ := ((θ₂ / θ₁ : ℝ) : ℂ)
  let M2m : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    Ipoly - MvPolynomial.C (σ := Fin d) (Complex.I * (θ₂ : ℂ)) • Hpoly
  let M2p : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    Ipoly + MvPolynomial.C (σ := Fin d) (Complex.I * (θ₂ : ℂ)) • Hpoly
  let Npoly : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    MvPolynomial.C (σ := Fin d) (1 - r) • M1m +
      MvPolynomial.C (σ := Fin d) (1 + r) • (Dpoly * M1p)
  let Mpoly : Matrix ι ι (MvPolynomial (Fin d) ℂ) :=
    MvPolynomial.C (σ := Fin d) (1 + r) • M1m +
      MvPolynomial.C (σ := Fin d) (1 - r) • (Dpoly * M1p)
  let Pmat : Matrix ι ι (MvPolynomial (Fin d) ℂ) := M2m * DinvPoly * Npoly - M2p * Mpoly
  have hPmat_eval : ∀ h : hermitianSubmodule ι,
      evalMat h Pmat =
        (1 - Complex.I • ((θ₂ : ℂ) • h.val)) * Dinv *
          ((1 - r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
            (1 + r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)))) -
        (1 + Complex.I • ((θ₂ : ℂ) • h.val)) *
          ((1 + r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
            (1 - r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)))) := by
    intro h
    dsimp only [Pmat, Npoly, Mpoly, M1m, M1p, M2m, M2p, Ipoly, Dpoly, DinvPoly]
    simp only [heval_sub, heval_mul, heval_add, heval_smul, heval_C, heval_H, smul_smul]
  have hr_ne1 : (1 : ℂ) - r ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [r, Complex.sub_re, Complex.one_re, Complex.ofReal_re, Complex.zero_re,
      sub_eq_zero] at hre
    exact hne (by have := (eq_div_iff hθ₁.ne').mp hre; linarith)
  have hr_sq_ne : (1 : ℂ) - r ^ 2 ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp only [r, Complex.sub_re, Complex.one_re, ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.zero_re, sub_eq_zero] at hre
    have hr_pos : 0 < θ₂ / θ₁ := div_pos hθ₂ hθ₁
    have hr1 : θ₂ / θ₁ = 1 := by nlinarith
    exact hne ((div_eq_one_iff_eq hθ₁.ne').mp hr1).symm
  have hPmat_ne : ∃ i j : ι, ∃ h₀ : hermitianSubmodule ι,
      MvPolynomial.eval (fun k ↦ (b.repr h₀ k : ℂ)) (Pmat i j) ≠ 0 := by
    by_cases hDsq : Dinv = D
    · -- Test at `h = 1`: `evalMat 1 Pmat = (2 * (1 - r²) * θ₁ * I) • (1 - D) ≠ 0`.
      let h1 : hermitianSubmodule ι :=
        ⟨(1 : Matrix ι ι ℂ), by
          rw [mem_hermitianSubmodule, Matrix.IsHermitian, Matrix.conjTranspose_one]⟩
      have hval1 : evalMat h1 Pmat =
          (2 * (1 - r ^ 2) * (θ₁ : ℂ) * Complex.I) • ((1 : Matrix ι ι ℂ) - D) := by
        rw [hPmat_eval h1, hDsq]
        have hθ₂_eq : (θ₂ : ℂ) = r * (θ₁ : ℂ) := by
          dsimp [r]; rw [← Complex.ofReal_mul, div_mul_cancel₀ _ hθ₁.ne']
        have h1val : h1.val = (1 : Matrix ι ι ℂ) := rfl
        rw [h1val, hθ₂_eq]
        have hDD : D * D = 1 := by rwa [hDsq] at hDDinv
        have h1s : ∀ (c : ℂ), (1 : Matrix ι ι ℂ) + c • (1 : Matrix ι ι ℂ) = (1 + c) • 1 := by
          intro c; ext i j; simp; ring
        have h1m : ∀ (c : ℂ), (1 : Matrix ι ι ℂ) - c • (1 : Matrix ι ι ℂ) = (1 - c) • 1 := by
          intro c; ext i j; simp; ring
        simp only [smul_smul, h1s, h1m, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
          Matrix.one_mul, Matrix.mul_add, hDD]
        ext i j; simp; ring
      have hcoeff_ne : 2 * (1 - r ^ 2) * (θ₁ : ℂ) * Complex.I ≠ 0 :=
        mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hr_sq_ne)
          (Complex.ofReal_ne_zero.mpr hθ₁.ne')) Complex.I_ne_zero
      have hsub_ne : (1 : Matrix ι ι ℂ) - D ≠ 0 := sub_ne_zero.mpr hD_ne.symm
      have hex_ij : ∃ i j, ((1 : Matrix ι ι ℂ) - D) i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hsub_ne (Matrix.ext h)
      obtain ⟨i, j, hij⟩ := hex_ij
      refine ⟨i, j, h1, fun h0 ↦ ?_⟩
      have he := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hval1
      change MvPolynomial.eval (fun k ↦ (b.repr h1 k : ℂ)) (Pmat i j) = _ at he
      rw [h0, Matrix.smul_apply, smul_eq_mul] at he
      exact mul_ne_zero hcoeff_ne hij he.symm
    · -- Test at `h = 0`: `evalMat 0 Pmat = (1 - r) • (Dinv - D) ≠ 0`.
      have hval0 : evalMat 0 Pmat = (1 - r) • (Dinv - D) := by
        rw [hPmat_eval 0]
        change (1 - Complex.I • ((θ₂ : ℂ) • (0 : Matrix ι ι ℂ))) * Dinv * _ - _ = _
        simp only [smul_zero, sub_zero, one_mul, mul_one, mul_add, Matrix.mul_smul,
          ← Matrix.mul_assoc, hDDinv]
        ext i j; simp; ring
      have hsub_ne : Dinv - D ≠ 0 := sub_ne_zero.mpr hDsq
      have hex_ij : ∃ i j, (Dinv - D) i j ≠ 0 := by
        by_contra h
        push Not at h
        exact hsub_ne (Matrix.ext h)
      obtain ⟨i, j, hij⟩ := hex_ij
      refine ⟨i, j, 0, fun h0 ↦ ?_⟩
      have he := congrArg (fun M : Matrix ι ι ℂ ↦ M i j) hval0
      change MvPolynomial.eval (fun k ↦ (b.repr 0 k : ℂ)) (Pmat i j) = _ at he
      rw [h0, Matrix.smul_apply, smul_eq_mul] at he
      exact mul_ne_zero hr_ne1 hij he.symm
  obtain ⟨i₀, j₀, hPij_ne⟩ := hPmat_ne
  -- 3. Show that every `h` whose image `cayleySub h` satisfies the coincidence lies in
  --    `{Qsing = 0} ∪ {Pmat i₀ j₀ = 0}`.
  let E : Set (Matrix.unitaryGroup ι ℂ) :=
    {H | cayleyPredictGate C₀ (cayleyGatePath B₀ H θ₁) θ₁ θ₂ = cayleyGatePath B₀ H θ₂}
  let Z1 : Set (hermitianSubmodule ι) :=
    {h | MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) Qsing = 0}
  let Z2 : Set (hermitianSubmodule ι) :=
    {h | MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) (Pmat i₀ j₀) = 0}
  have hpre_sub : cayleySub ⁻¹' E ⊆ Z1 ∪ Z2 := by
    intro h hh
    by_cases hsing : h ∈ Z1
    · exact Or.inl hsing
    · right
      change MvPolynomial.eval (fun k ↦ (b.repr h k : ℂ)) (Pmat i₀ j₀) = 0
      suffices hPzero : evalMat h Pmat = 0 by
        have := congrArg (fun M : Matrix ι ι ℂ ↦ M i₀ j₀) hPzero
        simpa [evalMat] using this
      have hherm : h.val.IsHermitian := mem_hermitianSubmodule.mp h.2
      have hdet_h : IsUnit (1 + (cayleySub h : Matrix ι ι ℂ)).det := by
        rw [coe_cayleySub]; exact isUnit_det_one_add_cayley hherm
      have hdet1m : IsUnit (1 - Complex.I • ((θ₁ : ℂ) • h.val)).det :=
        (isHermitian_smul_real hherm θ₁).isUnit_det_one_sub_I_smul
      have hdet2m : IsUnit (1 - Complex.I • ((θ₂ : ℂ) • h.val)).det :=
        (isHermitian_smul_real hherm θ₂).isUnit_det_one_sub_I_smul
      have hU1_eq : ((C₀⁻¹ * cayleyGatePath B₀ (cayleySub h) θ₁ : Matrix.unitaryGroup ι ℂ) :
            Matrix ι ι ℂ) = D * Matrix.cayley ((θ₁ : ℂ) • h.val) := by
        rw [cayleyGatePath_eq, ← mul_assoc, Submonoid.coe_mul,
          cayleyPullback_of_isUnit θ₁ (cayleySub h) hdet_h, coe_cayleySub,
          invCayley_cayley hherm]
      have h1U1_eq : 1 + D * Matrix.cayley ((θ₁ : ℂ) • h.val) =
          ((1 - Complex.I • ((θ₁ : ℂ) • h.val)) + D * (1 + Complex.I • ((θ₁ : ℂ) • h.val))) *
            (1 - Complex.I • ((θ₁ : ℂ) • h.val))⁻¹ := by
        rw [add_mul, Matrix.mul_nonsing_inv _ hdet1m, Matrix.mul_assoc, Matrix.cayley_def]
      have hdetU1 : IsUnit (1 + ((C₀⁻¹ * cayleyGatePath B₀ (cayleySub h) θ₁ :
            Matrix.unitaryGroup ι ℂ) : Matrix ι ι ℂ)).det := by
        rw [hU1_eq, h1U1_eq, Matrix.det_mul]
        have h1 : IsUnit ((1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
            D * (1 + Complex.I • ((θ₁ : ℂ) • h.val))).det := by
          rw [← hQsing_eval h]
          exact isUnit_iff_ne_zero.mpr hsing
        have h2 : IsUnit (1 - Complex.I • ((θ₁ : ℂ) • h.val))⁻¹.det := by
          rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
          exact isUnit_iff_ne_zero.mpr (inv_ne_zero hdet1m.ne_zero)
        exact h1.mul h2
      -- Translate `hh` into `Matrix.cayley (r • invCayley U₁) = D * Matrix.cayley (θ₂ • h)`.
      have hcoinc : cayleyPullback (θ₂ / θ₁) (C₀⁻¹ * cayleyGatePath B₀ (cayleySub h) θ₁) =
          (C₀⁻¹ * B₀) * cayleyPullback θ₂ (cayleySub h) := by
        change cayleyPredictGate C₀ (cayleyGatePath B₀ (cayleySub h) θ₁) θ₁ θ₂ =
          cayleyGatePath B₀ (cayleySub h) θ₂ at hh
        rw [cayleyPredictGate_eq] at hh
        conv_rhs at hh => rw [cayleyGatePath_eq]
        have hmul := congrArg (C₀⁻¹ * ·) hh
        simpa [mul_assoc] using hmul
      have hcoinc_mat := congrArg Subtype.val hcoinc
      rw [cayleyPullback_of_isUnit (θ₂ / θ₁) _ hdetU1, hU1_eq, Submonoid.coe_mul,
        cayleyPullback_of_isUnit θ₂ (cayleySub h) hdet_h, coe_cayleySub,
        invCayley_cayley hherm] at hcoinc_mat
      let U₁ : Matrix ι ι ℂ := D * Matrix.cayley ((θ₁ : ℂ) • h.val)
      have hdetU1' : IsUnit (1 + U₁).det := by rwa [hU1_eq] at hdetU1
      have hhU1 : (r • invCayley U₁).IsHermitian := by
        have hU1_mem : U₁ = (C₀⁻¹ * cayleyGatePath B₀ (cayleySub h) θ₁ : Matrix.unitaryGroup ι ℂ) :=
          hU1_eq.symm
        rw [hU1_mem]
        exact isHermitian_smul_real (isHermitian_invCayley _ hdetU1) (θ₂ / θ₁)
      have hdet_r : IsUnit (1 - Complex.I • (r • invCayley U₁)).det :=
        hhU1.isUnit_det_one_sub_I_smul
      -- Multiply `cayley (r • invCayley U₁) = D * cayley (θ₂ • h)` on the right by
      -- `(1 - I • (r • invCayley U₁)) * (1 + U₁) * (1 - I • (θ₁ • h))`.
      have hmul_r : 1 + Complex.I • (r • invCayley U₁) =
          D * Matrix.cayley ((θ₂ : ℂ) • h.val) * (1 - Complex.I • (r • invCayley U₁)) := by
        rw [← hcoinc_mat, Matrix.cayley_def, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet_r, Matrix.mul_one]
      have hIr : Complex.I • (r • invCayley U₁) =
          (-r) • ((1 - U₁) * (1 + U₁)⁻¹) := by
        rw [invCayley_eq, smul_smul, smul_smul]
        congr 1
        have hI := Complex.I_mul_I
        linear_combination r * hI
      have hplus_U1 : (1 + Complex.I • (r • invCayley U₁)) * (1 + U₁) =
          (1 - r) • (1 : Matrix ι ι ℂ) + (1 + r) • U₁ := by
        rw [hIr, add_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdetU1', Matrix.mul_one]
        ext i j; simp; ring
      have hminus_U1 : (1 - Complex.I • (r • invCayley U₁)) * (1 + U₁) =
          (1 + r) • (1 : Matrix ι ι ℂ) + (1 - r) • U₁ := by
        rw [hIr, sub_mul, one_mul, Matrix.smul_mul, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdetU1', Matrix.mul_one]
        ext i j; simp; ring
      have hU1_clear : U₁ * (1 - Complex.I • ((θ₁ : ℂ) • h.val)) =
          D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)) := by
        dsimp only [U₁]
        rw [Matrix.cayley_def, Matrix.mul_assoc, Matrix.mul_assoc,
          Matrix.nonsing_inv_mul _ hdet1m, Matrix.mul_one]
      have hN_eq : ((1 - r) • (1 : Matrix ι ι ℂ) + (1 + r) • U₁) *
            (1 - Complex.I • ((θ₁ : ℂ) • h.val)) =
          (1 - r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
            (1 + r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val))) := by
        rw [add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hU1_clear]
      have hM_eq : ((1 + r) • (1 : Matrix ι ι ℂ) + (1 - r) • U₁) *
            (1 - Complex.I • ((θ₁ : ℂ) • h.val)) =
          (1 + r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
            (1 - r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val))) := by
        rw [add_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, hU1_clear]
      have hstep1 := congrArg (fun X ↦ X * (1 + U₁) * (1 - Complex.I • ((θ₁ : ℂ) • h.val))) hmul_r
      simp only [Matrix.mul_assoc] at hstep1
      rw [← Matrix.mul_assoc (1 + Complex.I • (r • invCayley U₁)), hplus_U1, hN_eq] at hstep1
      have hstep2 : (1 - r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
            (1 + r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val))) =
          D * Matrix.cayley ((θ₂ : ℂ) • h.val) *
            ((1 + r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
              (1 - r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)))) := by
        rw [hstep1, ← hM_eq, ← hminus_U1]
        simp only [Matrix.mul_assoc]
      have hcomm2 : (1 - Complex.I • ((θ₂ : ℂ) • h.val)) *
            Matrix.cayley ((θ₂ : ℂ) • h.val) = 1 + Complex.I • ((θ₂ : ℂ) • h.val) := by
        have hc : (1 - Complex.I • ((θ₂ : ℂ) • h.val)) * (1 + Complex.I • ((θ₂ : ℂ) • h.val)) =
            (1 + Complex.I • ((θ₂ : ℂ) • h.val)) * (1 - Complex.I • ((θ₂ : ℂ) • h.val)) := by
          simp only [sub_mul, add_mul, mul_sub, mul_add, one_mul, mul_one, Matrix.smul_mul,
            Matrix.mul_smul]
          ext i j; simp; ring
        rw [Matrix.cayley_def, ← Matrix.mul_assoc, hc, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hdet2m, Matrix.mul_one]
      have hstep3 := congrArg (fun X ↦ (1 - Complex.I • ((θ₂ : ℂ) • h.val)) * Dinv * X) hstep2
      rw [hPmat_eval h, sub_eq_zero]
      rw [hstep3]
      calc (1 - Complex.I • ((θ₂ : ℂ) • h.val)) * Dinv *
            (D * Matrix.cayley ((θ₂ : ℂ) • h.val) *
              ((1 + r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
                (1 - r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)))))
          = (1 - Complex.I • ((θ₂ : ℂ) • h.val)) * (Dinv * D) *
              Matrix.cayley ((θ₂ : ℂ) • h.val) *
              ((1 + r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
                (1 - r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)))) := by
            simp only [Matrix.mul_assoc]
        _ = (1 + Complex.I • ((θ₂ : ℂ) • h.val)) *
              ((1 + r) • (1 - Complex.I • ((θ₁ : ℂ) • h.val)) +
                (1 - r) • (D * (1 + Complex.I • ((θ₁ : ℂ) • h.val)))) := by
            rw [hDDinv, Matrix.mul_one, hcomm2]
  -- 4. Push forward nullity through Toyama's measure.
  have hE_meas : MeasurableSet E := by
    have hm1 : Measurable (fun H : Matrix.unitaryGroup ι ℂ ↦
        cayleyPredictGate C₀ (cayleyGatePath B₀ H θ₁) θ₁ θ₂) :=
      (measurable_cayleyPredictGate C₀ θ₁ θ₂).comp (measurable_cayleyGatePath B₀ θ₁)
    have hm2 : Measurable (fun H : Matrix.unitaryGroup ι ℂ ↦ cayleyGatePath B₀ H θ₂) :=
      measurable_cayleyGatePath B₀ θ₂
    exact measurableSet_eq_unitaryGroup hm1 hm2
  have hZ1_zero : μH Z1 = 0 := measure_hermitian_poly_zero_eq_zero b Qsing hQsing_ne
  have hZ2_zero : μH Z2 = 0 := measure_hermitian_poly_zero_eq_zero b (Pmat i₀ j₀) hPij_ne
  have hpre_zero : μH (cayleySub ⁻¹' E) = 0 :=
    measure_mono_null hpre_sub (measure_union_null hZ1_zero hZ2_zero)
  have hwd_zero : (μH.withDensity toyamaDensity) (cayleySub ⁻¹' E) = 0 := by
    rw [withDensity_apply _ (continuous_cayleySub.measurable hE_meas),
      Measure.restrict_eq_zero.mpr hpre_zero, lintegral_zero_measure]
  rw [hhaar, smul_apply, Measure.map_apply continuous_cayleySub.measurable hE_meas, hwd_zero,
    smul_zero]

/-- **Lemma 4 (`lem:maxCorr`, `main.tex:780-796`, Part 2, Haar-a.e. repair)**:
for `B ≠ C` and `θ₁, θ₂ > 0` with `θ₁ ≠ θ₂`, the event
`{H | cayleyPredictCircuit C (B.cayleyPath H θ₁) θ₁ θ₂ = B.cayleyPath H θ₂}` has
`ArchCircuit.haarMeasure A` measure `0`. -/
theorem lemma4_maxCorr_ne_ae {n m : ℕ} {A : CircuitArchitecture n m}
    {B C : ArchCircuit A} (hBC : B ≠ C)
    {θ₁ θ₂ : ℝ} (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hne : θ₁ ≠ θ₂) :
    (ArchCircuit.haarMeasure A)
      {H : ArchCircuit A |
        cayleyPredictCircuit C (B.cayleyPath H θ₁) θ₁ θ₂ = B.cayleyPath H θ₂} = 0 := by
  have hex : ∃ k : Fin m, B k ≠ C k := by
    by_contra h
    push Not at h
    exact hBC (funext h)
  obtain ⟨k₀, hk₀⟩ := hex
  have hmp : MeasurePreserving (fun H : ArchCircuit A ↦ H k₀)
      (ArchCircuit.haarMeasure A) (haarUnitary (Fin (A k₀).arity → Bool)) := by
    rw [ArchCircuit.haarMeasure_eq_pi]
    exact measurePreserving_eval (fun k ↦ haarUnitary (Fin (A k).arity → Bool)) k₀
  let Ek : Set (Matrix.unitaryGroup (Fin (A k₀).arity → Bool) ℂ) :=
    {U | cayleyPredictGate (C k₀) (cayleyGatePath (B k₀) U θ₁) θ₁ θ₂ =
      cayleyGatePath (B k₀) U θ₂}
  have hsub : {H : ArchCircuit A |
      cayleyPredictCircuit C (B.cayleyPath H θ₁) θ₁ θ₂ = B.cayleyPath H θ₂} ⊆
      (fun H : ArchCircuit A ↦ H k₀) ⁻¹' Ek := by
    intro H hH
    have hk := congrFun hH k₀
    simpa [Ek, cayleyPredictCircuit_apply, ArchCircuit.cayleyPath_apply] using hk
  have hEk_meas : MeasurableSet Ek := by
    have hm1 : Measurable (fun U : Matrix.unitaryGroup (Fin (A k₀).arity → Bool) ℂ ↦
        cayleyPredictGate (C k₀) (cayleyGatePath (B k₀) U θ₁) θ₁ θ₂) :=
      (measurable_cayleyPredictGate (C k₀) θ₁ θ₂).comp (measurable_cayleyGatePath (B k₀) θ₁)
    have hm2 : Measurable (fun U : Matrix.unitaryGroup (Fin (A k₀).arity → Bool) ℂ ↦
        cayleyGatePath (B k₀) U θ₂) :=
      measurable_cayleyGatePath (B k₀) θ₂
    exact measurableSet_eq_unitaryGroup hm1 hm2
  refine measure_mono_null hsub ?_
  rw [hmp.measure_preimage hEk_meas.nullMeasurableSet]
  exact haarUnitary_cayleyPredictGate_eq_zero hk₀ hθ₁ hθ₂ hne

end Lemma4

/-! ### Lemma 5 (`lem:tvd`, `main.tex:800-814`) and Corollary 3 (`cor:impossibility-2qfss`) -/

section Lemma5AndCorollary3

/-- If probability measures `μ, ν` assign measures `1` and `0` to a common measurable event `A`,
then `statDist μ ν = 1`. -/
theorem statDist_eq_one_of_measure_one_zero {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) (hμ : μ A = 1) (hν : ν A = 0) :
    statDist μ ν = 1 := by
  have hge : 1 ≤ statDist μ ν := by
    have h := abs_measureReal_sub_le_statDist μ ν hA
    rw [Measure.real, Measure.real, hμ, hν, ENNReal.toReal_one, ENNReal.toReal_zero, sub_zero,
      abs_one] at h
    exact h
  have hle : statDist μ ν ≤ 1 := by
    rw [statDist_eq_tvDist_div_two]
    have htv : MeasureTheory.tvDist μ ν ≤ 2 := by
      rw [MeasureTheory.tvDist_eq_iSup_finPartition_abs]
      refine ciSup_le fun P ↦ ?_
      calc ∑ p ∈ P.parts, |μ.real (p : Set α) - ν.real (p : Set α)|
          ≤ ∑ p ∈ P.parts, (μ.real (p : Set α) + ν.real (p : Set α)) :=
            Finset.sum_le_sum fun p _ ↦ by
              rw [abs_le]; constructor <;> linarith [measureReal_nonneg (μ := μ) (s := (p : Set α)),
                measureReal_nonneg (μ := ν) (s := (p : Set α))]
        _ = ∑ p ∈ P.parts, μ.real (p : Set α) + ∑ p ∈ P.parts, ν.real (p : Set α) :=
            Finset.sum_add_distrib
        _ ≤ μ.real Set.univ + ν.real Set.univ := by
            have hpart : ∀ (ξ : Measure α) [IsFiniteMeasure ξ],
                ∑ p ∈ P.parts, ξ.real (p : Set α) ≤ ξ.real Set.univ := fun ξ _ ↦ by
              have hdisj : (P.parts : Set (Subtype (MeasurableSet (α := α)))).PairwiseDisjoint
                  (fun p ↦ (p : Set α)) := fun p hp q hq hpq ↦
                Set.disjoint_iff_inter_eq_empty.mpr
                  (congrArg Subtype.val (P.disjoint hp hq hpq).eq_bot)
              rw [← measureReal_biUnion_finset hdisj (fun p _ ↦ p.2)]
              exact measureReal_mono (Set.subset_univ _)
            exact add_le_add (hpart μ) (hpart ν)
        _ = 2 := by simp; norm_num
    linarith
  linarith

/-- Helper: the Haar-null bad-determinant event `{H | ∃ k, ¬ IsUnit (1 + H_k).det}` has
`ArchCircuit.haarMeasure A` measure `0`. -/
private theorem haarMeasure_exists_not_isUnit_det_eq_zero {n m : ℕ} {A : CircuitArchitecture n m} :
    (ArchCircuit.haarMeasure A) {H : ArchCircuit A | ∃ k : Fin m, ¬ IsUnit (1 + (H k).val).det} =
      0 := by
  have hEq : {H : ArchCircuit A | ∃ k : Fin m, ¬ IsUnit (1 + (H k).val).det} =
      ⋃ k : Fin m, {H : ArchCircuit A | ¬ IsUnit (1 + (H k).val).det} := by
    ext H; simp
  rw [hEq, measure_iUnion_null_iff]
  intro k
  have hmp : MeasurePreserving (fun H : ArchCircuit A ↦ H k)
      (ArchCircuit.haarMeasure A) (haarUnitary (Fin (A k).arity → Bool)) := by
    rw [ArchCircuit.haarMeasure_eq_pi]
    exact measurePreserving_eval (fun j ↦ haarUnitary (Fin (A j).arity → Bool)) k
  let Sk : Set (Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ) :=
    {U | ¬ IsUnit (1 + U.val).det}
  have hSk_meas : MeasurableSet Sk := by
    have hcont : Continuous (fun U : Matrix.unitaryGroup (Fin (A k).arity → Bool) ℂ ↦
        (1 + U.val).det) :=
      (continuous_const.add continuous_subtype_val).matrix_det
    simpa [Sk, isUnit_iff_ne_zero] using (isClosed_eq hcont continuous_const).measurableSet
  have hpre : {H : ArchCircuit A | ¬ IsUnit (1 + (H k).val).det} =
      (fun H : ArchCircuit A ↦ H k) ⁻¹' Sk := rfl
  rw [hpre, hmp.measure_preimage hSk_meas.nullMeasurableSet]
  exact haarUnitary_det_one_add_eq_zero

/-- **Lemma 5 (`lem:tvd`, `main.tex:800-814`)**:
for any `k ≥ 2` evaluation nodes `θs : Fin k → ℝ` containing two distinct positive values
`θs i ≠ θs j`, and any two distinct circuits `B ≠ C` of the same architecture `A`, the joint
Cayley-path distributions satisfy `statDist (B.jointCayleyLaw θs) (C.jointCayleyLaw θs) = 1`. -/
theorem lemma5_tvd_joint_eq_one {n m k : ℕ} {A : CircuitArchitecture n m}
    {B C : ArchCircuit A} (hBC : B ≠ C)
    (θs : Fin k → ℝ) (i j : Fin k) (hθi : 0 < θs i) (hθj : 0 < θs j) (hne : θs i ≠ θs j) :
    statDist (B.jointCayleyLaw θs) (C.jointCayleyLaw θs) = 1 := by
  have hmeas_B : Measurable (fun H : ArchCircuit A ↦ fun t : Fin k ↦ B.cayleyPath H (θs t)) :=
    measurable_pi_iff.mpr fun t ↦ ArchCircuit.measurable_cayleyPath B (θs t)
  have hmeas_C : Measurable (fun H : ArchCircuit A ↦ fun t : Fin k ↦ C.cayleyPath H (θs t)) :=
    measurable_pi_iff.mpr fun t ↦ ArchCircuit.measurable_cayleyPath C (θs t)
  have _ : IsProbabilityMeasure (B.jointCayleyLaw θs) := by
    rw [ArchCircuit.jointCayleyLaw_eq_map]
    exact ⟨by rw [Measure.map_apply hmeas_B MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure (C.jointCayleyLaw θs) := by
    rw [ArchCircuit.jointCayleyLaw_eq_map]
    exact ⟨by rw [Measure.map_apply hmeas_C MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let GraphB : Set (Fin k → ArchCircuit A) :=
    {X | cayleyPredictCircuit B (X i) (θs i) (θs j) = X j}
  have hGraph_meas : MeasurableSet GraphB := by
    have hm1 : Measurable (fun X : Fin k → ArchCircuit A ↦
        cayleyPredictCircuit B (X i) (θs i) (θs j)) :=
      (measurable_cayleyPredictCircuit B (θs i) (θs j)).comp (measurable_pi_apply i)
    exact measurableSet_eq_archCircuit hm1 (measurable_pi_apply j)
  have hB_one : (B.jointCayleyLaw θs) GraphB = 1 := by
    have hcompl_zero : (B.jointCayleyLaw θs) GraphBᶜ = 0 := by
      rw [ArchCircuit.jointCayleyLaw_eq_map, Measure.map_apply hmeas_B hGraph_meas.compl]
      refine measure_mono_null ?_ haarMeasure_exists_not_isUnit_det_eq_zero
      intro H hH
      by_contra hnot
      simp only [Set.mem_ofPred_eq, not_exists, not_not] at hnot
      exact hH (lemma4_maxCorr_same B H hnot hθi.ne')
    have hadd := prob_compl_eq_one_sub (μ := B.jointCayleyLaw θs) hGraph_meas
    rw [hcompl_zero] at hadd
    have hle : (B.jointCayleyLaw θs) GraphB ≤ 1 := prob_le_one
    have hge : 1 ≤ (B.jointCayleyLaw θs) GraphB := tsub_eq_zero_iff_le.mp hadd.symm
    exact le_antisymm hle hge
  have hC_zero : (C.jointCayleyLaw θs) GraphB = 0 := by
    rw [ArchCircuit.jointCayleyLaw_eq_map, Measure.map_apply hmeas_C hGraph_meas]
    exact lemma4_maxCorr_ne_ae hBC.symm hθi hθj hne
  exact statDist_eq_one_of_measure_one_zero (B.jointCayleyLaw θs) (C.jointCayleyLaw θs)
    hGraph_meas hB_one hC_zero

/-- **Corollary 3 (`cor:impossibility-2qfss`, `main.tex:816-822`)**:
for any architecture family with `m lam ≥ 1`, `p lam ≥ 2`, and step size `0 < Δ lam < 1 / 2`
(so the first two Cayley nodes `1 - Δ` and `1 - 2Δ` are distinct and positive), the Cayley-path
QFSS scheme is **not** 2-party statistically secure: an explicit 2-party adversary achieves
distinguishing advantage `1 / 2` for every security parameter `λ`. -/
theorem corollary3_impossibility_two_party
    (n m p k : ℕ → ℕ) (hk : ∀ lam, k lam ≤ p lam)
    (A : ∀ lam, CircuitArchitecture (n lam) (m lam))
    (hm : ∀ lam, 0 < m lam)
    (hp : ∀ lam, 2 ≤ p lam)
    (Δ : ℕ → ℝ) (hΔ_pos : ∀ lam, 0 < Δ lam) (hΔ_half : ∀ lam, 2 * Δ lam < 1)
    (ℓ : ℕ → ℕ) :
    ¬ (cayleyQFSSScheme n m p k hk A Δ ℓ).StatisticallySecure 2 := by
  intro hsec
  rw [QFSSScheme.statisticallySecure_iff] at hsec
  let S := cayleyQFSSScheme n m p k hk A Δ ℓ
  -- Corrupt the first two parties `0` and `1`.
  let i0 : ∀ lam, Fin (p lam) := fun lam ↦ ⟨0, Nat.lt_of_lt_of_le (by norm_num) (hp lam)⟩
  let i1 : ∀ lam, Fin (p lam) := fun lam ↦ ⟨1, Nat.lt_of_lt_of_le (by norm_num) (hp lam)⟩
  let T : ∀ lam, Finset (Fin (S.parties lam)) := fun lam ↦ {i0 lam, i1 lam}
  have hT_card : ∀ lam, (T lam).card ≤ 2 := fun lam ↦ by
    have hne : i0 lam ≠ i1 lam := fun h ↦ by
      have := congrArg Fin.val h; norm_num [i0, i1] at this
    change ({i0 lam, i1 lam} : Finset (Fin (p lam))).card ≤ 2
    rw [Finset.card_pair hne]
  -- Two distinct challenge circuits `c0 = 1` and `c1` with `-1` in gate `0`.
  let negOne : ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Matrix.unitaryGroup ι ℂ :=
    fun ι _ _ ↦ ⟨-(1 : Matrix ι ι ℂ), by
      rw [Matrix.mem_unitaryGroup_iff, star_neg, star_one, neg_mul, mul_neg, neg_neg,
        Matrix.one_mul]⟩
  let c0 : ∀ lam, ArchCircuit (A lam) := fun _ _ ↦ 1
  let c1 : ∀ lam, ArchCircuit (A lam) := fun lam j ↦
    if j.1 = 0 then negOne (Fin (A lam j).arity → Bool) else 1
  have hc0_ne_c1 : ∀ lam, c0 lam ≠ c1 lam := fun lam h ↦ by
    let g0 : Fin (m lam) := ⟨0, hm lam⟩
    have h0 := congrArg (fun X : ArchCircuit (A lam) ↦
      (X g0).val (fun _ ↦ false) (fun _ ↦ false)) h
    simp only [c0, c1, g0, ↓reduceIte, negOne, OneMemClass.coe_one, Matrix.neg_apply,
      Matrix.one_apply_eq] at h0
    norm_num at h0
  -- Explicit 2-party distinguisher testing `g_{c0}(v(0), θ₀, θ₁) = v(1)`.
  let i0T : ∀ lam, T lam := fun lam ↦ ⟨i0 lam, Finset.mem_insert_self _ _⟩
  let i1T : ∀ lam, T lam :=
    fun lam ↦ ⟨i1 lam, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  let adv : ∀ lam, S.Adversary lam (T lam) := fun lam ↦ by
    classical
    let θ₀ : ℝ := cayleyNode (Δ lam) 0
    let θ₁ : ℝ := cayleyNode (Δ lam) 1
    let Graph : Set (∀ i : T lam, ArchCircuit (A lam)) :=
      {v | cayleyPredictCircuit (c0 lam) (v (i0T lam)) θ₀ θ₁ = v (i1T lam)}
    have hGraph_meas : MeasurableSet Graph := by
      have hm1 : Measurable (fun v : ∀ i : T lam, ArchCircuit (A lam) ↦
          cayleyPredictCircuit (c0 lam) (v (i0T lam)) θ₀ θ₁) :=
        (measurable_cayleyPredictCircuit (c0 lam) θ₀ θ₁).comp (measurable_pi_apply (i0T lam))
      exact measurableSet_eq_archCircuit hm1 (measurable_pi_apply (i1T lam))
    exact
      { c0 := c0 lam
        c1 := c1 lam
        acceptProb := Graph.indicator (1 : (T lam → ArchCircuit (A lam)) → ℝ)
        measurable_acceptProb := measurable_const.indicator hGraph_meas
        acceptProb_mem_Icc := fun v ↦ by
          let v' : T lam → ArchCircuit (A lam) := v
          change Graph.indicator (1 : (T lam → ArchCircuit (A lam)) → ℝ) v' ∈ Set.Icc (0 : ℝ) 1
          by_cases hv : v' ∈ Graph
          · rw [Set.indicator_of_mem hv]; norm_num
          · rw [Set.indicator_of_notMem hv]; norm_num }
  have hadv_half : ∀ lam, S.indQFSSAdvantage lam (T lam) (adv lam) = (1 / 2 : ℝ≥0) := by
    intro lam
    let θ₀ : ℝ := cayleyNode (Δ lam) 0
    let θ₁ : ℝ := cayleyNode (Δ lam) 1
    have hθ₀_pos : 0 < θ₀ := by
      dsimp [θ₀]; rw [cayleyNode_eq]; norm_num; linarith [hΔ_pos lam, hΔ_half lam]
    have hθ₁_pos : 0 < θ₁ := by
      dsimp [θ₁]; rw [cayleyNode_eq]; norm_num; linarith [hΔ_half lam]
    have hθ_ne : θ₀ ≠ θ₁ := by
      dsimp [θ₀, θ₁]; rw [cayleyNode_eq, cayleyNode_eq]; norm_num; linarith [hΔ_pos lam]
    let Graph : Set (∀ i : T lam, ArchCircuit (A lam)) :=
      {v | cayleyPredictCircuit (c0 lam) (v (i0T lam)) θ₀ θ₁ = v (i1T lam)}
    have hGraph_meas : MeasurableSet Graph := by
      have hm1 : Measurable (fun v : ∀ i : T lam, ArchCircuit (A lam) ↦
          cayleyPredictCircuit (c0 lam) (v (i0T lam)) θ₀ θ₁) :=
        (measurable_cayleyPredictCircuit (c0 lam) θ₀ θ₁).comp (measurable_pi_apply (i0T lam))
      exact measurableSet_eq_archCircuit hm1 (measurable_pi_apply (i1T lam))
    let fview : ArchCircuit (A lam) → ArchCircuit (A lam) → (T lam → ArchCircuit (A lam)) :=
      fun C H i ↦ C.cayleyPath H (cayleyNode (Δ lam) i.1.1)
    have hmeas_view : ∀ C : ArchCircuit (A lam), Measurable (fview C) := fun C ↦
      measurable_pi_iff.mpr fun i ↦
        ArchCircuit.measurable_cayleyPath C (cayleyNode (Δ lam) i.1.1)
    have hview_map : ∀ C : ArchCircuit (A lam),
        (S.shareView lam (T lam) C : Measure (T lam → ArchCircuit (A lam))) =
          (ArchCircuit.haarMeasure (A lam)).map (fview C) := by
      intro C
      have hsv : (S.shareView lam (T lam) C : Measure (T lam → ArchCircuit (A lam))) =
          (cayleyGen (A lam) (p lam) (Δ lam) C).map
            (fun q : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) ↦
              fun i : T lam ↦ q.2 i.1) := by
        exact QFSSScheme.shareView_eq_map S lam (T lam) (C : S.Circ lam)
      rw [hsv, cayleyGen_eq_map]
      have hmeas1 : Measurable (fun H : ArchCircuit (A lam) ↦
          (H, fun i : Fin (p lam) ↦ C.cayleyPath H (cayleyNode (Δ lam) i.1))) :=
        measurable_id.prodMk (measurable_pi_iff.mpr fun i ↦
          ArchCircuit.measurable_cayleyPath C (cayleyNode (Δ lam) i.1))
      have hmeas2 : Measurable (fun q : ArchCircuit (A lam) × (Fin (p lam) → ArchCircuit (A lam)) ↦
          fun i : T lam ↦ q.2 i.1) :=
        measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i.1).comp measurable_snd
      rw [Measure.map_map hmeas2 hmeas1]
      rfl
    let μ0 : Measure (T lam → ArchCircuit (A lam)) := (ArchCircuit.haarMeasure (A lam)).map
      (fview (c0 lam))
    let μ1 : Measure (T lam → ArchCircuit (A lam)) := (ArchCircuit.haarMeasure (A lam)).map
      (fview (c1 lam))
    have hprob0 : IsProbabilityMeasure μ0 :=
      ⟨by rw [Measure.map_apply (hmeas_view (c0 lam)) MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have hint0 : ∫ v, (adv lam).acceptProb v ∂(S.shareView lam (T lam) (c0 lam)) = 1 := by
      change ∫ v : T lam → ArchCircuit (A lam),
        Graph.indicator (1 : (T lam → ArchCircuit (A lam)) → ℝ) v
        ∂(S.shareView lam (T lam) (c0 lam)) = 1
      rw [hview_map (c0 lam)]
      change ∫ v : T lam → ArchCircuit (A lam),
        Graph.indicator (1 : (T lam → ArchCircuit (A lam)) → ℝ) v ∂μ0 = 1
      rw [integral_indicator_one hGraph_meas, Measure.real]
      have hcompl0 : μ0 Graphᶜ = 0 := by
        rw [Measure.map_apply (hmeas_view (c0 lam)) hGraph_meas.compl]
        refine measure_mono_null ?_ haarMeasure_exists_not_isUnit_det_eq_zero
        intro H hH
        by_contra hnot
        simp only [Set.mem_ofPred_eq, not_exists, not_not] at hnot
        exact hH (lemma4_maxCorr_same (c0 lam) H hnot hθ₀_pos.ne')
      have hadd := prob_compl_eq_one_sub (μ := μ0) hGraph_meas
      rw [hcompl0] at hadd
      have h1 : μ0 Graph = 1 :=
        le_antisymm prob_le_one (tsub_eq_zero_iff_le.mp hadd.symm)
      rw [h1, ENNReal.toReal_one]
    have hint1 : ∫ v, (adv lam).acceptProb v ∂(S.shareView lam (T lam) (c1 lam)) = 0 := by
      change ∫ v : T lam → ArchCircuit (A lam),
        Graph.indicator (1 : (T lam → ArchCircuit (A lam)) → ℝ) v
        ∂(S.shareView lam (T lam) (c1 lam)) = 0
      rw [hview_map (c1 lam)]
      change ∫ v : T lam → ArchCircuit (A lam),
        Graph.indicator (1 : (T lam → ArchCircuit (A lam)) → ℝ) v ∂μ1 = 0
      rw [integral_indicator_one hGraph_meas, Measure.real,
        Measure.map_apply (hmeas_view (c1 lam)) hGraph_meas]
      have h0 : (ArchCircuit.haarMeasure (A lam)) ((fview (c1 lam)) ⁻¹' Graph) = 0 :=
        lemma4_maxCorr_ne_ae (hc0_ne_c1 lam).symm hθ₀_pos hθ₁_pos hθ_ne
      rw [h0, ENNReal.toReal_zero]
    apply NNReal.coe_injective
    rw [QFSSScheme.coe_indQFSSAdvantage, QFSSScheme.indQFSSWinProb_eq]
    change |(1 / 2 : ℝ) * (∫ v, (adv lam).acceptProb v ∂(S.shareView lam (T lam) (c0 lam))) +
        (1 / 2 : ℝ) * (1 - ∫ v, (adv lam).acceptProb v ∂(S.shareView lam (T lam) (c1 lam))) -
        1 / 2| = (1 / 2 : ℝ)
    rw [hint0, hint1]
    norm_num
  have hnegl := hsec T hT_card adv
  have hconst : (fun lam ↦ S.indQFSSAdvantage lam (T lam) (adv lam)) = fun _ ↦ (1 / 2 : ℝ≥0) :=
    funext hadv_half
  rw [hconst] at hnegl
  exact Cslib.Crypto.not_negligible_const (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hnegl

end Lemma5AndCorollary3

end Papers.arxiv_2501_18928
