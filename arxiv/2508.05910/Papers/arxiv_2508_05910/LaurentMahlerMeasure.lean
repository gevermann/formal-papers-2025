module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne Aitken, Kimberly Ayers, and Hanson Smith,
"General Boyd--Lawton Theorems with Multivariable Limits", arXiv:2508.05910 (v1),
https://arxiv.org/abs/2508.05910v1. Original paper copyright (c) 2025 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2508_05910.LaurentPowerSubst

/-!
# Logarithmic, Generalized, and Multiple Higher Mahler Measures of Laurent Polynomials

This file formalizes the logarithmic, Gon--Oyanagi generalized, and Kurokawa--Lalín--Ochiai
multiple higher Mahler measures on multivariate and univariate Laurent polynomials, their pullback
identities under matrix and cocharacter power substitutions (including Equation
`\label{Eq. IdsUsed}`), their bridges to `MvPolynomial` and `Polynomial` Mahler measures via
`laurentToMvPolynomial`, and their Haar integrability on $\mathbb{T}^n$ from Sections 1 and 4 of
Aitken, Ayers, and Smith (*General Boyd--Lawton Theorems with Multivariable Limits*,
`arXiv:2508.05910v1`).

## Main declarations

* `torusCochar_toCircle`, `integral_haarProb_circle_eq_unitAddCircle`,
  `integral_haarProb_eq_unitAddTorus`: integral and cocharacter bridges between `Circle` /
  `Fin n → Circle` (`TauCeti.haarProb`) and `UnitAddCircle` / `UnitAddTorus (Fin n)` (`volume`).
* `laurentLogMahlerMeasure`, `univariateLaurentLogMahlerMeasure`, `laurentGenLogIntegrand`,
  `laurentSupLogIntegrand`, `laurentGenLogMahlerMeasure`, `univariateLaurentGenLogMahlerMeasure`,
  `laurentProdLogIntegrand`, `laurentProdLogMahlerMeasure`, `univariateLaurentProdLogMahlerMeasure`:
  logarithmic, generalized, and multiple higher Mahler measures on Laurent polynomials.
* `laurentGenLogIntegrand_laurentMatrixSubst`, `laurentSupLogIntegrand_laurentMatrixSubst`,
  `laurentProdLogIntegrand_laurentMatrixSubst`: pointwise pullback identities under $q_A$.
* `ae_eq_laurentSupLogIntegrand`, `laurentGenLogMahlerMeasure_eq_integral_sup'_log`,
  `integrable_log_norm_laurentEvalTorus`, `integrable_laurentGenLogIntegrand`,
  `integrable_laurentSupLogIntegrand`, `integrable_laurentProdLogIntegrand`: almost-everywhere
  agreement and Haar integrability on $\mathbb{T}^n$.

## Source correspondence

* Section 1 (lines 327--423): `laurentLogMahlerMeasure`, `univariateLaurentLogMahlerMeasure`,
  `laurentGenLogIntegrand`, `laurentSupLogIntegrand`, `laurentGenLogMahlerMeasure`,
  `univariateLaurentGenLogMahlerMeasure`, `laurentProdLogIntegrand`,
  `laurentProdLogMahlerMeasure`, `univariateLaurentProdLogMahlerMeasure`.
* Section 4.2--4.3, including Equation `\label{Eq. IdsUsed}` (lines 1054--1058, 1081--1145):
  `laurentGenLogIntegrand_laurentMatrixSubst`, `laurentSupLogIntegrand_laurentMatrixSubst`,
  `laurentProdLogIntegrand_laurentMatrixSubst`, `integrable_log_norm_laurentEvalTorus`,
  `integrable_laurentGenLogIntegrand`, `integrable_laurentSupLogIntegrand`,
  `integrable_laurentProdLogIntegrand`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2508_05910

open MeasureTheory
open scoped BigOperators ENNReal NNReal

/-! ### Bridges between Multiplicative Tori (`haarProb`) and Additive Tori (`volume`) -/

/-- `torusCochar r` composed with `AddCircle.toCircle` agrees with `unitAddCircleCurve r` composed
with `TauCeti.unitAddTorusEquivPiCircle`. -/
theorem torusCochar_toCircle {n : ℕ} (r : Fin n → ℤ) (θ : UnitAddCircle) :
    torusCochar r (AddCircle.toCircle θ) =
      (TauCeti.unitAddTorusEquivPiCircle (MvPolynomial.unitAddCircleCurve r θ)).toMul := by
  funext i
  rw [torusCochar_apply, TauCeti.toMul_unitAddTorusEquivPiCircle_apply,
    MvPolynomial.unitAddCircleCurve_apply, AddCircle.toCircle_zsmul]

private noncomputable def unitAddCircleMeasurableEquiv : UnitAddCircle ≃ᵐ Circle :=
  (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toMeasurableEquiv

private lemma coe_unitAddCircleMeasurableEquiv :
    ⇑unitAddCircleMeasurableEquiv = (AddCircle.toCircle : UnitAddCircle → Circle) := by
  funext θ
  exact AddCircle.homeomorphCircle_apply one_ne_zero θ

/-- Integrating on `Circle` against `TauCeti.haarProb Circle` equals integrating `f ∘ toCircle` on
`UnitAddCircle` against `volume`. -/
theorem integral_haarProb_circle_eq_unitAddCircle {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : Circle → E) :
    ∫ z : Circle, f z ∂TauCeti.haarProb Circle =
      ∫ θ : UnitAddCircle, f (AddCircle.toCircle θ) := by
  rw [← measurePreserving_toCircle.map_eq, ← coe_unitAddCircleMeasurableEquiv,
    unitAddCircleMeasurableEquiv.measurableEmbedding.integral_map]

private noncomputable def unitAddTorusMeasurableEquiv (n : ℕ) :
    UnitAddTorus (Fin n) ≃ᵐ (Fin n → Circle) :=
  (Homeomorph.piCongrRight fun _ : Fin n ↦
    AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).toMeasurableEquiv

private lemma coe_unitAddTorusMeasurableEquiv (n : ℕ) :
    ⇑(unitAddTorusMeasurableEquiv n) =
      fun θ : UnitAddTorus (Fin n) ↦ (TauCeti.unitAddTorusEquivPiCircle θ).toMul := by
  funext θ i
  change AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero (θ i) = _
  rw [AddCircle.homeomorphCircle_apply, TauCeti.toMul_unitAddTorusEquivPiCircle_apply]

/-- Integrating on `Fin n → Circle` against `TauCeti.haarProb` equals integrating on
`UnitAddTorus (Fin n)` via `TauCeti.unitAddTorusEquivPiCircle`. -/
theorem integral_haarProb_eq_unitAddTorus {n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : (Fin n → Circle) → E) :
    ∫ z, f z ∂TauCeti.haarProb (Fin n → Circle) =
      ∫ θ : UnitAddTorus (Fin n), f (TauCeti.unitAddTorusEquivPiCircle θ).toMul := by
  have hmp := measurePreserving_unitAddTorusToPiCircle n
  rw [← hmp.map_eq, ← coe_unitAddTorusMeasurableEquiv n,
    (unitAddTorusMeasurableEquiv n).measurableEmbedding.integral_map]
  simp_rw [coe_unitAddTorusMeasurableEquiv]

/-! ### Mahler Measures of Laurent Polynomials and Power-Substitution Pullbacks -/

/-- The $n$-variable logarithmic Mahler measure $m_n(P) = \int_{\mathbb{T}^n} \log \lvert P \rvert
\, d\tau_n$ of a multivariate Laurent polynomial `P : AddMonoidAlgebra ℂ (Fin n → ℤ)`. -/
noncomputable def laurentLogMahlerMeasure {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) : ℝ :=
  ∫ z, Real.log ‖laurentEvalTorus P z‖ ∂TauCeti.haarProb (Fin n → Circle)

/-- Defining formula for `laurentLogMahlerMeasure`. -/
theorem laurentLogMahlerMeasure_def {n : ℕ} (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentLogMahlerMeasure P =
      ∫ z, Real.log ‖laurentEvalTorus P z‖ ∂TauCeti.haarProb (Fin n → Circle) := rfl

/-- Single-variable logarithmic Mahler measure $m_1(P) = \int_{\mathbb{T}} \log \lvert P \rvert \,
d\tau$ of a univariate Laurent polynomial `P : LaurentPolynomial ℂ`. -/
noncomputable def univariateLaurentLogMahlerMeasure (P : LaurentPolynomial ℂ) : ℝ :=
  ∫ z : Circle, Real.log ‖univariateLaurentEval P z‖ ∂TauCeti.haarProb Circle

/-- Defining formula for `univariateLaurentLogMahlerMeasure`. -/
theorem univariateLaurentLogMahlerMeasure_def (P : LaurentPolynomial ℂ) :
    univariateLaurentLogMahlerMeasure P =
      ∫ z : Circle, Real.log ‖univariateLaurentEval P z‖ ∂TauCeti.haarProb Circle := rfl

/-- Integrand $g_{\max}(z) = \log \max_j \lvert P_j(z) \rvert$ of the Gon--Oyanagi generalized
Mahler measure on `Fin n → Circle`. -/
noncomputable def laurentGenLogIntegrand {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) : ℝ :=
  Real.log ((Finset.univ.sup fun j ↦ ‖laurentEvalTorus (P j) z‖₊ : ℝ≥0) : ℝ)

/-- Defining formula for `laurentGenLogIntegrand`. -/
theorem laurentGenLogIntegrand_def {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) :
    laurentGenLogIntegrand P z =
      Real.log ((Finset.univ.sup fun j ↦ ‖laurentEvalTorus (P j) z‖₊ : ℝ≥0) : ℝ) := rfl

/-- Pointwise maximum of logarithms $\max_j \log \lvert P_j(z) \rvert$ on `Fin n → Circle` for a
nonempty finite index type `ι`. -/
noncomputable def laurentSupLogIntegrand {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ Real.log ‖laurentEvalTorus (P j) z‖

/-- Defining formula for `laurentSupLogIntegrand`. -/
theorem laurentSupLogIntegrand_def {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) :
    laurentSupLogIntegrand P z =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦ Real.log ‖laurentEvalTorus (P j) z‖ := rfl

/-- Generalized Mahler measure $m_{n, \max}(P_1, \dots, P_k) = \int_{\mathbb{T}^n} g_{\max} \,
d\tau_n$ of a finite family of multivariate Laurent polynomials. -/
noncomputable def laurentGenLogMahlerMeasure {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) : ℝ :=
  ∫ z, laurentGenLogIntegrand P z ∂TauCeti.haarProb (Fin n → Circle)

/-- Defining formula for `laurentGenLogMahlerMeasure`. -/
theorem laurentGenLogMahlerMeasure_def {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentGenLogMahlerMeasure P =
      ∫ z, laurentGenLogIntegrand P z ∂TauCeti.haarProb (Fin n → Circle) := rfl

/-- Single-variable generalized Mahler measure $m_{1, \max}(P_1, \dots, P_k)$ on `Circle`. -/
noncomputable def univariateLaurentGenLogMahlerMeasure {ι : Type*} [Fintype ι]
    (P : ι → LaurentPolynomial ℂ) : ℝ :=
  ∫ z : Circle,
    Real.log ((Finset.univ.sup fun j ↦ ‖univariateLaurentEval (P j) z‖₊ : ℝ≥0) : ℝ)
      ∂TauCeti.haarProb Circle

/-- Defining formula for `univariateLaurentGenLogMahlerMeasure`. -/
theorem univariateLaurentGenLogMahlerMeasure_def {ι : Type*} [Fintype ι]
    (P : ι → LaurentPolynomial ℂ) :
    univariateLaurentGenLogMahlerMeasure P =
      ∫ z : Circle,
        Real.log ((Finset.univ.sup fun j ↦ ‖univariateLaurentEval (P j) z‖₊ : ℝ≥0) : ℝ)
          ∂TauCeti.haarProb Circle := rfl

/-- Integrand $g_{\mathrm{prod}}(z) = \prod_j \log \lvert P_j(z) \rvert$ of the
Kurokawa--Lalín--Ochiai multiple higher Mahler measure on `Fin n → Circle`. -/
noncomputable def laurentProdLogIntegrand {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) : ℝ :=
  ∏ j : ι, Real.log ‖laurentEvalTorus (P j) z‖

/-- Defining formula for `laurentProdLogIntegrand`. -/
theorem laurentProdLogIntegrand_def {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) (z : Fin n → Circle) :
    laurentProdLogIntegrand P z = ∏ j : ι, Real.log ‖laurentEvalTorus (P j) z‖ := rfl

/-- Multiple higher Mahler measure $m_{n, \mathrm{prod}}(P_1, \dots, P_k) = \int_{\mathbb{T}^n}
g_{\mathrm{prod}} \, d\tau_n$ of a finite family of multivariate Laurent polynomials. -/
noncomputable def laurentProdLogMahlerMeasure {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) : ℝ :=
  ∫ z, laurentProdLogIntegrand P z ∂TauCeti.haarProb (Fin n → Circle)

/-- Defining formula for `laurentProdLogMahlerMeasure`. -/
theorem laurentProdLogMahlerMeasure_def {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentProdLogMahlerMeasure P =
      ∫ z, laurentProdLogIntegrand P z ∂TauCeti.haarProb (Fin n → Circle) := rfl

/-- Single-variable multiple higher Mahler measure $m_{1, \mathrm{prod}}(P_1, \dots, P_k)$ on
`Circle`. -/
noncomputable def univariateLaurentProdLogMahlerMeasure {ι : Type*} [Fintype ι]
    (P : ι → LaurentPolynomial ℂ) : ℝ :=
  ∫ z : Circle, (∏ j : ι, Real.log ‖univariateLaurentEval (P j) z‖) ∂TauCeti.haarProb Circle

/-- Defining formula for `univariateLaurentProdLogMahlerMeasure`. -/
theorem univariateLaurentProdLogMahlerMeasure_def {ι : Type*} [Fintype ι]
    (P : ι → LaurentPolynomial ℂ) :
    univariateLaurentProdLogMahlerMeasure P =
      ∫ z : Circle, (∏ j : ι, Real.log ‖univariateLaurentEval (P j) z‖) ∂TauCeti.haarProb Circle :=
  rfl

/-- Pullback identity for `laurentGenLogIntegrand`: composing with `torusHom A` agrees with
substituting `laurentMatrixSubst A` into each `P j`. -/
theorem laurentGenLogIntegrand_laurentMatrixSubst {ι : Type*} [Fintype ι] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentGenLogIntegrand (fun j ↦ laurentMatrixSubst A (P j)) =
      laurentGenLogIntegrand P ∘ torusHom A := by
  funext z
  simp [laurentGenLogIntegrand]

/-- Pullback identity for `laurentSupLogIntegrand`:
$\max_j \log \lvert P_j^{(A)} \rvert = (\max_j \log \lvert P_j \rvert) \circ q_A$. -/
theorem laurentSupLogIntegrand_laurentMatrixSubst {ι : Type*} [Fintype ι] [Nonempty ι] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentSupLogIntegrand (fun j ↦ laurentMatrixSubst A (P j)) =
      laurentSupLogIntegrand P ∘ torusHom A := by
  funext z
  simp [laurentSupLogIntegrand]

/-- Analogous pullback identity for `laurentProdLogIntegrand`:
$\prod_j \log \lvert P_j^{(A)} \rvert = (\prod_j \log \lvert P_j \rvert) \circ q_A$. -/
theorem laurentProdLogIntegrand_laurentMatrixSubst {ι : Type*} [Fintype ι] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentProdLogIntegrand (fun j ↦ laurentMatrixSubst A (P j)) =
      laurentProdLogIntegrand P ∘ torusHom A := by
  funext z
  simp [laurentProdLogIntegrand]

/-- Pullback identity $m_m(P^{(A)}) = \int_{\mathbb{T}^m} \log \lvert P(q_A(z)) \rvert \,
d\tau_m$. -/
@[simp, grind =]
theorem laurentLogMahlerMeasure_laurentMatrixSubst {n m : ℕ} (A : Matrix (Fin n) (Fin m) ℤ)
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentLogMahlerMeasure (laurentMatrixSubst A P) =
      ∫ z, Real.log ‖laurentEvalTorus P (torusHom A z)‖ ∂TauCeti.haarProb (Fin m → Circle) := by
  simp [laurentLogMahlerMeasure_def]

/-- Pullback identity $m_{m, \max}(P_1^{(A)}, \dots, P_k^{(A)}) = \int_{\mathbb{T}^m} g_{\max} \circ
q_A \, d\tau_m$. -/
theorem laurentGenLogMahlerMeasure_laurentMatrixSubst {ι : Type*} [Fintype ι] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentGenLogMahlerMeasure (fun j ↦ laurentMatrixSubst A (P j)) =
      ∫ z, laurentGenLogIntegrand P (torusHom A z) ∂TauCeti.haarProb (Fin m → Circle) := by
  simp [laurentGenLogMahlerMeasure_def, laurentGenLogIntegrand]

/-- Pullback identity $m_{m, \mathrm{prod}}(P_1^{(A)}, \dots, P_k^{(A)}) = \int_{\mathbb{T}^m}
g_{\mathrm{prod}} \circ q_A \, d\tau_m$. -/
theorem laurentProdLogMahlerMeasure_laurentMatrixSubst {ι : Type*} [Fintype ι] {n m : ℕ}
    (A : Matrix (Fin n) (Fin m) ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentProdLogMahlerMeasure (fun j ↦ laurentMatrixSubst A (P j)) =
      ∫ z, laurentProdLogIntegrand P (torusHom A z) ∂TauCeti.haarProb (Fin m → Circle) := by
  simp [laurentProdLogMahlerMeasure_def, laurentProdLogIntegrand]

/-- Pullback identity $m_1(P^{(\mathbf{r})}) = \int_{\mathbb{T}} \log \lvert P(q_{\mathbf{r}}(z))
\rvert \, d\tau$. -/
@[simp, grind =]
theorem univariateLaurentLogMahlerMeasure_laurentCocharSubst {n : ℕ} (r : Fin n → ℤ)
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    univariateLaurentLogMahlerMeasure (laurentCocharSubst r P) =
      ∫ z : Circle, Real.log ‖laurentEvalTorus P (torusCochar r z)‖ ∂TauCeti.haarProb Circle := by
  simp [univariateLaurentLogMahlerMeasure_def]

/-- Pullback identity $m_{1, \max}(P_1^{(\mathbf{r})}, \dots, P_k^{(\mathbf{r})}) =
\int_{\mathbb{T}} g_{\max} \circ q_{\mathbf{r}} \, d\tau$. -/
theorem univariateLaurentGenLogMahlerMeasure_laurentCocharSubst {ι : Type*} [Fintype ι] {n : ℕ}
    (r : Fin n → ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    univariateLaurentGenLogMahlerMeasure (fun j ↦ laurentCocharSubst r (P j)) =
      ∫ z : Circle, laurentGenLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle := by
  simp [univariateLaurentGenLogMahlerMeasure_def, laurentGenLogIntegrand]

/-- Pullback identity $m_{1, \mathrm{prod}}(P_1^{(\mathbf{r})}, \dots, P_k^{(\mathbf{r})}) =
\int_{\mathbb{T}} g_{\mathrm{prod}} \circ q_{\mathbf{r}} \, d\tau$. -/
theorem univariateLaurentProdLogMahlerMeasure_laurentCocharSubst {ι : Type*} [Fintype ι] {n : ℕ}
    (r : Fin n → ℤ) (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    univariateLaurentProdLogMahlerMeasure (fun j ↦ laurentCocharSubst r (P j)) =
      ∫ z : Circle, laurentProdLogIntegrand P (torusCochar r z) ∂TauCeti.haarProb Circle := by
  simp [univariateLaurentProdLogMahlerMeasure_def, laurentProdLogIntegrand]

/-! ### Bridges to `MvPolynomial` and `Polynomial` Mahler Measures and Integrability -/

/-- `laurentLogMahlerMeasure P` equals `(laurentToMvPolynomial P).logMahlerMeasure`. -/
theorem laurentLogMahlerMeasure_eq_logMahlerMeasure {n : ℕ}
    (P : AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentLogMahlerMeasure P = (laurentToMvPolynomial P).logMahlerMeasure := by
  rw [laurentLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    MvPolynomial.logMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]

/-- `laurentGenLogMahlerMeasure P` equals `MvPolynomial.genLogMahlerMeasure` on
`fun j ↦ laurentToMvPolynomial (P j)`. -/
theorem laurentGenLogMahlerMeasure_eq_genLogMahlerMeasure {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentGenLogMahlerMeasure P =
      MvPolynomial.genLogMahlerMeasure (fun j ↦ laurentToMvPolynomial (P j)) := by
  rw [laurentGenLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    MvPolynomial.genLogMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [laurentGenLogIntegrand]
  have hsup : (Finset.univ.sup (fun j : ι ↦
      ‖laurentEvalTorus (P j) (TauCeti.unitAddTorusEquivPiCircle θ).toMul‖₊) : ℝ≥0) =
        (Finset.univ.sup (fun j : ι ↦
          ‖MvPolynomial.toUnitAddTorus (Fin n) (laurentToMvPolynomial (P j)) θ‖₊) : ℝ≥0) := by
    refine Finset.sup_congr rfl fun j _ ↦ Subtype.ext ?_
    change ‖laurentEvalTorus (P j) _‖ = ‖MvPolynomial.toUnitAddTorus (Fin n) _ θ‖
    rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]
  rw [hsup]

/-- `laurentProdLogMahlerMeasure P` equals `MvPolynomial.prodLogMahlerMeasure` on
`fun j ↦ laurentToMvPolynomial (P j)`. -/
theorem laurentProdLogMahlerMeasure_eq_prodLogMahlerMeasure {ι : Type*} [Fintype ι] {n : ℕ}
    (P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)) :
    laurentProdLogMahlerMeasure P =
      MvPolynomial.prodLogMahlerMeasure (fun j ↦ laurentToMvPolynomial (P j)) := by
  rw [laurentProdLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    MvPolynomial.prodLogMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [laurentProdLogIntegrand]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]

/-- On `mvPolynomialToLaurent Q`, `laurentLogMahlerMeasure` agrees with `Q.logMahlerMeasure`. -/
@[simp, grind =]
theorem laurentLogMahlerMeasure_mvPolynomialToLaurent {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) :
    laurentLogMahlerMeasure (mvPolynomialToLaurent Q) = Q.logMahlerMeasure := by
  rw [laurentLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    MvPolynomial.logMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [laurentEvalTorus_mvPolynomialToLaurent, eval_unitAddTorusToPiCircle]

/-- On `mvPolynomialToLaurent ∘ Q`, `laurentGenLogMahlerMeasure` agrees with
`MvPolynomial.genLogMahlerMeasure Q`. -/
theorem laurentGenLogMahlerMeasure_mvPolynomialToLaurent {ι : Type*} [Fintype ι] {n : ℕ}
    (Q : ι → MvPolynomial (Fin n) ℂ) :
    laurentGenLogMahlerMeasure (fun j ↦ mvPolynomialToLaurent (Q j)) =
      MvPolynomial.genLogMahlerMeasure Q := by
  rw [laurentGenLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    MvPolynomial.genLogMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [laurentGenLogIntegrand, laurentEvalTorus_mvPolynomialToLaurent,
    eval_unitAddTorusToPiCircle]

/-- On `mvPolynomialToLaurent ∘ Q`, `laurentProdLogMahlerMeasure` agrees with
`MvPolynomial.prodLogMahlerMeasure Q`. -/
theorem laurentProdLogMahlerMeasure_mvPolynomialToLaurent {ι : Type*} [Fintype ι] {n : ℕ}
    (Q : ι → MvPolynomial (Fin n) ℂ) :
    laurentProdLogMahlerMeasure (fun j ↦ mvPolynomialToLaurent (Q j)) =
      MvPolynomial.prodLogMahlerMeasure Q := by
  rw [laurentProdLogMahlerMeasure_def, integral_haarProb_eq_unitAddTorus,
    MvPolynomial.prodLogMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [laurentProdLogIntegrand, laurentEvalTorus_mvPolynomialToLaurent,
    eval_unitAddTorusToPiCircle]

/-- On `p.toLaurent`, `univariateLaurentLogMahlerMeasure` agrees with `p.logMahlerMeasure`. -/
@[simp, grind =]
theorem univariateLaurentLogMahlerMeasure_toLaurent (p : Polynomial ℂ) :
    univariateLaurentLogMahlerMeasure p.toLaurent = p.logMahlerMeasure := by
  rw [univariateLaurentLogMahlerMeasure_def, integral_haarProb_circle_eq_unitAddCircle,
    Polynomial.logMahlerMeasure_eq_integral_fourier]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [univariateLaurentEval_toLaurent, fourier_one]

/-- On `fun j ↦ (p j).toLaurent`, `univariateLaurentGenLogMahlerMeasure` agrees with
`Polynomial.genLogMahlerMeasure p`. -/
theorem univariateLaurentGenLogMahlerMeasure_toLaurent {ι : Type*} [Fintype ι]
    (p : ι → Polynomial ℂ) :
    univariateLaurentGenLogMahlerMeasure (fun j ↦ (p j).toLaurent) =
      Polynomial.genLogMahlerMeasure p := by
  rw [univariateLaurentGenLogMahlerMeasure_def, integral_haarProb_circle_eq_unitAddCircle,
    Polynomial.genLogMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [univariateLaurentEval_toLaurent, fourier_one]

/-- On `fun j ↦ (p j).toLaurent`, `univariateLaurentProdLogMahlerMeasure` agrees with
`Polynomial.prodLogMahlerMeasure p`. -/
theorem univariateLaurentProdLogMahlerMeasure_toLaurent {ι : Type*} [Fintype ι]
    (p : ι → Polynomial ℂ) :
    univariateLaurentProdLogMahlerMeasure (fun j ↦ (p j).toLaurent) =
      Polynomial.prodLogMahlerMeasure p := by
  rw [univariateLaurentProdLogMahlerMeasure_def, integral_haarProb_circle_eq_unitAddCircle,
    Polynomial.prodLogMahlerMeasure_def]
  refine integral_congr_ae (.of_forall fun θ ↦ ?_)
  simp only [univariateLaurentEval_toLaurent, fourier_one]

/-- Almost-everywhere equality `laurentGenLogIntegrand P = laurentSupLogIntegrand P` on
`Fin n → Circle` whenever `[Nonempty ι]` and every `P j` is nonzero. -/
theorem ae_eq_laurentSupLogIntegrand {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    ∀ᵐ z ∂TauCeti.haarProb (Fin n → Circle),
      laurentGenLogIntegrand P z = laurentSupLogIntegrand P z := by
  have hmp := measurePreserving_unitAddTorusToPiCircle n
  rw [← hmp.map_eq, ← coe_unitAddTorusMeasurableEquiv n,
    (unitAddTorusMeasurableEquiv n).measurableEmbedding.ae_map_iff]
  filter_upwards [MvPolynomial.ae_eq_sup'_log_norm_toUnitAddTorus
    (fun j ↦ laurentToMvPolynomial_ne_zero (hP j))] with θ hθ
  rw [coe_unitAddTorusMeasurableEquiv]
  simp only [laurentGenLogIntegrand, laurentSupLogIntegrand]
  have hsup : (Finset.univ.sup (fun j : ι ↦
      ‖laurentEvalTorus (P j) (TauCeti.unitAddTorusEquivPiCircle θ).toMul‖₊) : ℝ≥0) =
        (Finset.univ.sup (fun j : ι ↦
          ‖MvPolynomial.toUnitAddTorus (Fin n) (laurentToMvPolynomial (P j)) θ‖₊) : ℝ≥0) := by
    refine Finset.sup_congr rfl fun j _ ↦ Subtype.ext ?_
    change ‖laurentEvalTorus (P j) _‖ = ‖MvPolynomial.toUnitAddTorus (Fin n) _ θ‖
    rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]
  have hsup' : (Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦
      Real.log ‖laurentEvalTorus (P j) (TauCeti.unitAddTorusEquivPiCircle θ).toMul‖) =
        Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦
          Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) (laurentToMvPolynomial (P j)) θ‖ := by
    refine Finset.sup'_congr Finset.univ_nonempty rfl fun j _ ↦ ?_
    rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]
  rw [hsup, hsup', hθ]

/-- For a nonempty family of nonzero Laurent polynomials, `laurentGenLogMahlerMeasure P` coincides
with the normalized Haar integral of `laurentSupLogIntegrand P`. -/
theorem laurentGenLogMahlerMeasure_eq_integral_sup'_log {ι : Type*} [Fintype ι] [Nonempty ι]
    {n : ℕ} {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    laurentGenLogMahlerMeasure P =
      ∫ z, laurentSupLogIntegrand P z ∂TauCeti.haarProb (Fin n → Circle) :=
  integral_congr_ae (ae_eq_laurentSupLogIntegrand hP)

/-- For any nonzero Laurent polynomial `P`, `z ↦ Real.log ‖laurentEvalTorus P z‖` is integrable
with respect to normalized Haar probability measure on `Fin n → Circle`. -/
theorem integrable_log_norm_laurentEvalTorus {n : ℕ} {P : AddMonoidAlgebra ℂ (Fin n → ℤ)}
    (hP : P ≠ 0) :
    Integrable (fun z ↦ Real.log ‖laurentEvalTorus P z‖) (TauCeti.haarProb (Fin n → Circle)) := by
  have hmp := measurePreserving_unitAddTorusToPiCircle n
  rw [← hmp.map_eq, ← coe_unitAddTorusMeasurableEquiv n,
    (unitAddTorusMeasurableEquiv n).measurableEmbedding.integrable_map_iff]
  have hfun : ((fun z ↦ Real.log ‖laurentEvalTorus P z‖) ∘ ⇑(unitAddTorusMeasurableEquiv n)) =
      fun θ : UnitAddTorus (Fin n) ↦
        Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) (laurentToMvPolynomial P) θ‖ := by
    funext θ
    rw [Function.comp_apply, coe_unitAddTorusMeasurableEquiv, ← norm_eval_laurentToMvPolynomial,
      eval_unitAddTorusToPiCircle]
  rw [hfun]
  exact MvPolynomial.integrable_log_norm_toUnitAddTorus (laurentToMvPolynomial_ne_zero hP)

private lemma continuous_finset_sup_nnreal {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {g : ι → X → ℝ≥0} (hg : ∀ j ∈ s, Continuous (g j)) :
    Continuous fun x : X ↦ s.sup fun j ↦ g j x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a t _ ih =>
    simp_rw [Finset.sup_cons]
    exact (hg a (Finset.mem_cons_self a t)).max (ih fun j hj ↦ hg j (Finset.mem_cons_of_mem hj))

/-- Whenever at least one `P j` is nonzero, `laurentGenLogIntegrand P` is Haar integrable on
`Fin n → Circle`. -/
theorem integrable_laurentGenLogIntegrand {ι : Type*} [Fintype ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∃ j₀, P j₀ ≠ 0) :
    Integrable (laurentGenLogIntegrand P) (TauCeti.haarProb (Fin n → Circle)) := by
  obtain ⟨j₀, hj₀⟩ := hP
  have hmp := measurePreserving_unitAddTorusToPiCircle n
  rw [← hmp.map_eq, ← coe_unitAddTorusMeasurableEquiv n,
    (unitAddTorusMeasurableEquiv n).measurableEmbedding.integrable_map_iff]
  let Q : ι → MvPolynomial (Fin n) ℂ := fun j ↦ laurentToMvPolynomial (P j)
  have hfun : (laurentGenLogIntegrand P ∘ ⇑(unitAddTorusMeasurableEquiv n)) =
      fun θ : UnitAddTorus (Fin n) ↦ Real.log ((Finset.univ.sup (fun j : ι ↦
        ‖MvPolynomial.toUnitAddTorus (Fin n) (Q j) θ‖₊) : ℝ≥0) : ℝ) := by
    funext θ
    rw [Function.comp_apply, coe_unitAddTorusMeasurableEquiv]
    simp only [laurentGenLogIntegrand]
    have hsup : (Finset.univ.sup (fun j : ι ↦
        ‖laurentEvalTorus (P j) (TauCeti.unitAddTorusEquivPiCircle θ).toMul‖₊) : ℝ≥0) =
          (Finset.univ.sup (fun j : ι ↦
            ‖MvPolynomial.toUnitAddTorus (Fin n) (Q j) θ‖₊) : ℝ≥0) := by
      refine Finset.sup_congr rfl fun j _ ↦ Subtype.ext ?_
      change ‖laurentEvalTorus (P j) _‖ = ‖MvPolynomial.toUnitAddTorus (Fin n) _ θ‖
      rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]
    rw [hsup]
  rw [hfun]
  have hcont : Continuous fun θ : UnitAddTorus (Fin n) ↦
      ((Finset.univ.sup fun j : ι ↦ ‖MvPolynomial.toUnitAddTorus (Fin n) (Q j) θ‖₊ : ℝ≥0) : ℝ) :=
    NNReal.continuous_coe.comp <| continuous_finset_sup_nnreal Finset.univ fun j _ ↦
      continuous_nnNorm.comp (MvPolynomial.toUnitAddTorus (Fin n) (Q j)).continuous
  have hmeas : Measurable fun θ : UnitAddTorus (Fin n) ↦ Real.log ((Finset.univ.sup (fun j : ι ↦
      ‖MvPolynomial.toUnitAddTorus (Fin n) (Q j) θ‖₊) : ℝ≥0) : ℝ) :=
    Real.measurable_log.comp hcont.measurable
  have hint := MvPolynomial.integrable_abs_log_sup_norm_toUnitAddTorus_pow
    (P := Q) ⟨j₀, laurentToMvPolynomial_ne_zero hj₀⟩ 1
  exact (integrable_norm_iff hmeas.aestronglyMeasurable).mp
    (by simpa only [pow_one, Real.norm_eq_abs] using hint)

/-- Whenever `[Nonempty ι]` and every `P j` is nonzero, `laurentSupLogIntegrand P` is Haar
integrable on `Fin n → Circle`. -/
theorem integrable_laurentSupLogIntegrand {ι : Type*} [Fintype ι] [Nonempty ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Integrable (laurentSupLogIntegrand P) (TauCeti.haarProb (Fin n → Circle)) :=
  (integrable_laurentGenLogIntegrand ⟨Classical.arbitrary ι, hP _⟩).congr
    (ae_eq_laurentSupLogIntegrand hP)

/-- Whenever all `P j` are nonzero, `laurentProdLogIntegrand P` is Haar integrable on
`Fin n → Circle`. -/
theorem integrable_laurentProdLogIntegrand {ι : Type*} [Fintype ι] {n : ℕ}
    {P : ι → AddMonoidAlgebra ℂ (Fin n → ℤ)} (hP : ∀ j, P j ≠ 0) :
    Integrable (laurentProdLogIntegrand P) (TauCeti.haarProb (Fin n → Circle)) := by
  have hmp := measurePreserving_unitAddTorusToPiCircle n
  rw [← hmp.map_eq, ← coe_unitAddTorusMeasurableEquiv n,
    (unitAddTorusMeasurableEquiv n).measurableEmbedding.integrable_map_iff]
  have hfun : (laurentProdLogIntegrand P ∘ ⇑(unitAddTorusMeasurableEquiv n)) =
      fun θ : UnitAddTorus (Fin n) ↦
        ∏ j : ι,
          Real.log ‖MvPolynomial.toUnitAddTorus (Fin n) (laurentToMvPolynomial (P j)) θ‖ := by
    funext θ
    rw [Function.comp_apply, coe_unitAddTorusMeasurableEquiv]
    simp only [laurentProdLogIntegrand]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← norm_eval_laurentToMvPolynomial, eval_unitAddTorusToPiCircle]
  rw [hfun]
  exact MvPolynomial.integrable_prod_log_norm_toUnitAddTorus
    fun j ↦ laurentToMvPolynomial_ne_zero (hP j)

end Papers.arxiv_2508_05910
