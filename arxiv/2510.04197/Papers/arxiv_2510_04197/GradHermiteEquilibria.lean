module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. M. Strässle, S. A. Hosseini, I. V.
   Karlin, "Consistent kinetic modeling of compressible flows with variable Prandtl numbers:
   Double-distribution quasi-equilibrium approach", arXiv:2510.04197 (v2),
   https://arxiv.org/abs/2510.04197v2, DOI: https://doi.org/10.1103/jgwb-6493. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Quadrature.GaussHermite
public import Papers.arxiv_2510_04197.GradHermite
public import Papers.arxiv_2510_04197.MaxwellianMoments

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Equilibrium Hermite Coefficients and Grad--Hermite Moment Exactness

Formalization of equilibrium moment tensors and explicit Hermite coefficients up to order 4
for `fEq` and order 2 for `gEq` (both energy splits), the source discrepancy on `a^{eq}_{αβγγ}`,
and discrete/continuous Grad--Hermite moment exactness (`arXiv:2510.04197v2`).

## Source correspondence

- `_main.tex` (`arXiv:2510.04197v2`):
  - Sec. 2.3.2 (lines 774--789), Table 1 (lines 932--1044), Appendix A (lines 1548--1678),
    Appendix C (lines 2457--2490), and Appendix D (lines 2608--2650).

## Source notes

- Appendix D (`_main.tex:2642-2647`): `a^{eq}_{αβγγ}` omits the density factor `ρ` in its second
  term; disproved at `d = 2, ρ = 2, R = 1, Tref = 1, T = 2, u = 0, α = β = 0` (`4 ≠ 8`) in
  `eq_hermiteCoeff_four_contract_paper_disproof` and repaired in `eq_hermiteCoeff_four_contract`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped Polynomial

namespace Papers.arxiv_2510_04197

/-! ### 1. Equilibrium moment tensors of `fEq` -/

/-- Order-`k` equilibrium velocity moment tensor of the Maxwell--Boltzmann equilibrium `fEq`. -/
def eqMomentTensor (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ) (k : ℕ)
    (idx : Fin k → Fin d) : ℝ :=
  ∫ v, (∏ j : Fin k, v (idx j)) * fEq d ρ u R T v
theorem eqMomentTensor_def (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ) (k : ℕ) :
    eqMomentTensor d ρ u R T k = fun idx ↦
      ∫ v, (∏ j : Fin k, v (idx j)) * fEq d ρ u R T v := funext fun _ ↦ eqMomentTensor.eq_1 ..
@[simp, grind =]
theorem eqMomentTensor_apply (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ) (k : ℕ)
    (idx : Fin k → Fin d) : eqMomentTensor d ρ u R T k idx =
      ∫ v, (∏ j : Fin k, v (idx j)) * fEq d ρ u R T v := eqMomentTensor.eq_1 ..

/-- Permutation symmetry of `eqMomentTensor` at arbitrary tensor order `k`. -/
theorem eqMomentTensor_symm (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R T : ℝ)
    {k : ℕ} (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin d) :
    eqMomentTensor d ρ u R T k (idx ∘ σ) = eqMomentTensor d ρ u R T k idx := by
  simp only [eqMomentTensor_apply]; congr 1; ext v; congr 1
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- `eqMomentTensor` is a symmetric moment family up to any truncation order `N`. -/
theorem isSymmetricMoments_eqMomentTensor (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R T : ℝ) (N : ℕ) : IsSymmetricMoments (eqMomentTensor d ρ u R T) N :=
  (IsSymmetricMoments_def _ N).mpr fun _ _ σ idx ↦ eqMomentTensor_symm d ρ u R T σ idx

theorem eqMomentTensor_zero (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (idx : Fin 0 → Fin d) : eqMomentTensor d ρ u R T 0 idx = ρ := by
  simpa [Fin.prod_univ_zero] using integral_fEq d ρ u hR hT
theorem eqMomentTensor_one (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α : Fin d) : eqMomentTensor d ρ u R T 1 ![α] = ρ * u α := by
  simpa [Fin.prod_univ_one] using integral_coord_mul_fEq d ρ u hR hT α
theorem eqMomentTensor_two (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β : Fin d) : eqMomentTensor d ρ u R T 2 ![α, β] =
      ρ * u α * u β + ρ * R * T * (if α = β then 1 else 0) := by
  simpa [Fin.prod_univ_two] using integral_coord2_mul_fEq d ρ u hR hT α β
theorem eqMomentTensor_three (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β γ : Fin d) : eqMomentTensor d ρ u R T 3 ![α, β, γ] =
      ρ * u α * u β * u γ + ρ * R * T * cyc3 u α β γ := by
  simpa [Fin.prod_univ_three] using integral_coord3_mul_fEq d ρ u hR hT α β γ
theorem eqMomentTensor_four (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α β γ δ : Fin d) : eqMomentTensor d ρ u R T 4 ![α, β, γ, δ] =
      ρ * u α * u β * u γ * u δ + ρ * R * T * cyc6 u α β γ δ +
        ρ * (R * T) ^ 2 * cyc3Delta α β γ δ := by
  simpa [Fin.prod_univ_four] using integral_coord4_mul_fEq d ρ u hR hT α β γ δ

private lemma sum_mul_coord_sq {d : ℕ} (c : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ∑ γ : Fin d, c * u γ * u γ = c * ‖u‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Contracted third-order equilibrium moment tensor of `fEq`. -/
theorem sum_eqMomentTensor_three_contract (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (α : Fin d) :
    ∑ β : Fin d, eqMomentTensor d ρ u R T 3 ![α, β, β] =
      ρ * u α * ‖u‖ ^ 2 + ρ * (R * T) * (u α * ((d : ℝ) + 2)) := by
  simp_rw [eqMomentTensor_three d ρ u hR hT, cyc3_apply]
  simp only [↓reduceIte, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Finset.mem_univ, sum_mul_coord_sq]; ring

/-- Contracted fourth-order equilibrium moment tensor of `fEq`. -/
theorem sum_eqMomentTensor_four_contract (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R T : ℝ} (hR : 0 < R) (hT : 0 < T) (α β : Fin d) :
    ∑ γ : Fin d, eqMomentTensor d ρ u R T 4 ![α, β, γ, γ] =
      ρ * u α * u β * ‖u‖ ^ 2 +
        ρ * (R * T) * (u α * u β * ((d : ℝ) + 4) + ‖u‖ ^ 2 * (if α = β then 1 else 0)) +
        ρ * (R * T) ^ 2 * ((if α = β then 1 else 0) * ((d : ℝ) + 2)) := by
  simp_rw [eqMomentTensor_four d ρ u hR hT, cyc6_apply, cyc3Delta_apply]
  simp only [↓reduceIte, mul_one, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_ite, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, sum_mul_coord_sq]
  by_cases h : α = β
  · simp only [h, ↓reduceIte, EuclideanSpace.real_norm_sq_eq]; simp_rw [sq]; ring
  · simp [h]; ring

/-! ### 2. Explicit equilibrium Hermite coefficients of `fEq` and source discrepancy -/

theorem eq_hermiteCoeff_zero (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (idx : Fin 0 → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 0 idx θref = ρ :=
  (hermiteCoeffFromMoments_zero _ _ _).trans (eqMomentTensor_zero d ρ u hR hT idx)
theorem eq_hermiteCoeff_one (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (α : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 1 ![α] θref = ρ * u α :=
  (hermiteCoeffFromMoments_one _ _ _).trans (eqMomentTensor_one d ρ u hR hT α)
theorem eq_hermiteCoeff_two (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R Tref T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hTref : Tref ≠ 0) (α β : Fin d) :
    hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 2 ![α, β] (R * Tref) =
      ρ * u α * u β + R * Tref * (T / Tref - 1) * ρ * (if α = β then 1 else 0) := by
  rw [hermiteCoeffFromMoments_two (isSymmetricMoments_eqMomentTensor d ρ u R T 2),
    eqMomentTensor_two d ρ u hR hT, hermiteCoeffFromMoments_zero, eqMomentTensor_zero d ρ u hR hT]
  field_simp [hTref]; ring
theorem eq_hermiteCoeff_three (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R Tref T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hTref : Tref ≠ 0) (α β γ : Fin d) :
    hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 3 ![α, β, γ] (R * Tref) =
      ρ * u α * u β * u γ + R * Tref * (T / Tref - 1) * (ρ * cyc3 u α β γ) := by
  rw [hermiteCoeffFromMoments_three (isSymmetricMoments_eqMomentTensor d ρ u R T 3),
    eqMomentTensor_three d ρ u hR hT, cyc3_apply]; simp_rw [eq_hermiteCoeff_one d ρ u hR hT]
  simp only [eq_comm (a := γ) (b := α)]; field_simp [hTref]; ring
theorem eq_hermiteCoeff_four (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R Tref T : ℝ}
    (hR : 0 < R) (hT : 0 < T) (hTref : Tref ≠ 0) (α β γ δ : Fin d) :
    hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 4 ![α, β, γ, δ] (R * Tref) =
      ρ * u α * u β * u γ * u δ + R * Tref * (T / Tref - 1) * (ρ * cyc6 u α β γ δ) +
        (R * Tref) ^ 2 * (T / Tref - 1) ^ 2 * (ρ * cyc3Delta α β γ δ) := by
  rw [hermiteCoeffFromMoments_four (isSymmetricMoments_eqMomentTensor d ρ u R T 4),
    eqMomentTensor_four d ρ u hR hT, eq_hermiteCoeff_zero d ρ u hR hT, cyc6_apply,
    cyc3Delta_apply]
  simp_rw [eq_hermiteCoeff_two d ρ u hR hT hTref]; field_simp [hTref]; ring
theorem eq_hermiteCoeff_three_contract (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R Tref T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTref : Tref ≠ 0) (α : Fin d) :
    ∑ β : Fin d, hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 3 ![α, β, β] (R * Tref) =
      ρ * u α * (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 2)) := by
  rw [sum_hermiteCoeffFromMoments_three_contract (isSymmetricMoments_eqMomentTensor d ρ u R T 3),
    sum_eqMomentTensor_three_contract d ρ u hR hT, eq_hermiteCoeff_one d ρ u hR hT]
  field_simp [hTref]; ring

/-- Verbatim formula printed in `_main.tex:2642-2647` for `a^{eq}_{αβγγ}`, omitting the density
factor `ρ` in the second term. -/
def paperAEqFourContract {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R Tref T : ℝ)
    (α β : Fin d) : ℝ :=
  ρ * u α * u β * (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 4)) +
    R * Tref * (T / Tref - 1) * (if α = β then 1 else 0) *
      (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 2))
theorem paperAEqFourContract_def {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R Tref T : ℝ) :
    paperAEqFourContract ρ u R Tref T = fun α β ↦
      ρ * u α * u β * (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 4)) +
        R * Tref * (T / Tref - 1) * (if α = β then 1 else 0) *
          (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 2)) :=
  funext fun _ ↦ funext fun _ ↦ paperAEqFourContract.eq_1 ..
@[simp, grind =]
theorem paperAEqFourContract_apply {d : ℕ} (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) (R Tref T : ℝ)
    (α β : Fin d) : paperAEqFourContract ρ u R Tref T α β =
      ρ * u α * u β * (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 4)) +
        R * Tref * (T / Tref - 1) * (if α = β then 1 else 0) *
          (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 2)) := paperAEqFourContract.eq_1 ..

/-- **Sharp repair of `a^{eq}_{αβγγ}` (`_main.tex:2642-2647`)**: restoring the missing `ρ` factor
in the second term yields the exact contracted fourth-order equilibrium Hermite coefficient. -/
theorem eq_hermiteCoeff_four_contract (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R Tref T : ℝ} (hR : 0 < R) (hT : 0 < T) (hTref : Tref ≠ 0) (α β : Fin d) :
    ∑ γ : Fin d,
        hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 4 ![α, β, γ, γ] (R * Tref) =
      ρ * u α * u β * (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 4)) +
        ρ * R * Tref * (T / Tref - 1) * (if α = β then 1 else 0) *
          (‖u‖ ^ 2 + R * Tref * (T / Tref - 1) * ((d : ℝ) + 2)) := by
  have htrace : (∑ γ : Fin d,
      hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 2 ![γ, γ] (R * Tref)) =
      ρ * ‖u‖ ^ 2 + (d : ℝ) * (R * Tref * (T / Tref - 1) * ρ) := by
    simp [eq_hermiteCoeff_two d ρ u hR hT hTref, Finset.sum_add_distrib, sum_mul_coord_sq]
  rw [sum_hermiteCoeffFromMoments_four_contract (isSymmetricMoments_eqMomentTensor d ρ u R T 4),
    sum_eqMomentTensor_four_contract d ρ u hR hT, htrace, eq_hermiteCoeff_two d ρ u hR hT hTref,
    eq_hermiteCoeff_zero d ρ u hR hT]
  by_cases h : α = β <;> simp [h] <;> field_simp [hTref] <;> ring

/-- **Source-discrepancy disproof (`_main.tex:2642-2647`)**: for genuine parameters
`d = 2, ρ = 2, R = 1, Tref = 1, T = 2, u = 0, α = β = 0`, `paperAEqFourContract` gives `4`,
whereas `∑ γ, a^{eq}_{00γγ}` equals `8`. -/
theorem eq_hermiteCoeff_four_contract_paper_disproof :
    let d : ℕ := 2; let ρ : ℝ := 2; let R : ℝ := 1; let Tref : ℝ := 1; let T : ℝ := 2
    let u : EuclideanSpace ℝ (Fin d) := 0
    paperAEqFourContract ρ u R Tref T 0 0 = 4 ∧
      (∑ γ : Fin d, hermiteCoeffFromMoments
        (eqMomentTensor d ρ u R T) 4 ![0, 0, γ, γ] (R * Tref)) = 8 ∧
      paperAEqFourContract ρ u R Tref T 0 0 ≠ ∑ γ : Fin d,
        hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) 4 ![0, 0, γ, γ] (R * Tref) := by
  intro d ρ R Tref T u
  have hp : paperAEqFourContract ρ u R Tref T 0 0 = 4 := by
    rw [paperAEqFourContract_apply]; norm_num [d, ρ, R, Tref, T, u]
  have ht : ∑ γ : Fin d, hermiteCoeffFromMoments
      (eqMomentTensor d ρ u R T) 4 ![0, 0, γ, γ] (R * Tref) = 8 := by
    rw [eq_hermiteCoeff_four_contract d ρ u one_pos (by norm_num) one_ne_zero 0 0]
    norm_num [d, ρ, R, Tref, T, u]
  exact ⟨hp, ht, by rw [hp, ht]; norm_num⟩

/-! ### 3. Moment tensors and equilibrium Hermite coefficients of `gEq` -/

/-- Order-`k` equilibrium moment tensor of `gEq` under energy split `split`. -/
def gEqMomentTensor (split : EnergySplit) (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (R Cᵥ T : ℝ) (k : ℕ) (idx : Fin k → Fin d) : ℝ :=
  ∫ v, (∏ j : Fin k, v (idx j)) * gEq split d ρ u R Cᵥ T v
theorem gEqMomentTensor_def (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) (k : ℕ) :
    gEqMomentTensor split d ρ u R Cᵥ T k = fun idx ↦
      ∫ v, (∏ j : Fin k, v (idx j)) * gEq split d ρ u R Cᵥ T v :=
  funext fun _ ↦ gEqMomentTensor.eq_1 ..
@[simp, grind =]
theorem gEqMomentTensor_apply (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) (k : ℕ) (idx : Fin k → Fin d) :
    gEqMomentTensor split d ρ u R Cᵥ T k idx =
      ∫ v, (∏ j : Fin k, v (idx j)) * gEq split d ρ u R Cᵥ T v := gEqMomentTensor.eq_1 ..

/-- Permutation symmetry of `gEqMomentTensor` at arbitrary tensor order `k`. -/
theorem gEqMomentTensor_symm (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) {k : ℕ} (σ : Equiv.Perm (Fin k))
    (idx : Fin k → Fin d) : gEqMomentTensor split d ρ u R Cᵥ T k (idx ∘ σ) =
      gEqMomentTensor split d ρ u R Cᵥ T k idx := by
  simp only [gEqMomentTensor_apply]; congr 1; ext v; congr 1
  exact Fintype.prod_equiv σ _ _ fun _ ↦ rfl

/-- `gEqMomentTensor` is a symmetric moment family up to any truncation order `N`. -/
theorem isSymmetricMoments_gEqMomentTensor (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) (R Cᵥ T : ℝ) (N : ℕ) :
    IsSymmetricMoments (gEqMomentTensor split d ρ u R Cᵥ T) N :=
  (IsSymmetricMoments_def _ N).mpr fun _ _ σ idx ↦ gEqMomentTensor_symm split d ρ u R Cᵥ T σ idx

theorem gEqMomentTensor_totalEnergy_zero (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (idx : Fin 0 → Fin d) :
    gEqMomentTensor .totalEnergy d ρ u R Cᵥ T 0 idx = totalEnergy ρ Cᵥ T u := by
  simpa using integral_gEq_totalEnergy d ρ u hR Cᵥ hT
theorem gEqMomentTensor_totalEnergy_one (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (α : Fin d) :
    gEqMomentTensor .totalEnergy d ρ u R Cᵥ T 1 ![α] =
      u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) := by
  simpa using integral_coord_mul_gEq_totalEnergy d ρ u hR Cᵥ hT α
theorem gEqMomentTensor_totalEnergy_two (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (α β : Fin d) :
    gEqMomentTensor .totalEnergy d ρ u R Cᵥ T 2 ![α, β] = ρ * R * T * u α * u β +
      (totalEnergy ρ Cᵥ T u + ρ * R * T) * (u α * u β + R * T * (if α = β then 1 else 0)) := by
  simpa [Fin.prod_univ_two, mul_assoc] using
    integral_coord2_mul_gEq_totalEnergy d ρ u hR Cᵥ hT α β

theorem gEqMomentTensor_internalNonTranslational_zero (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (idx : Fin 0 → Fin d) : gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T 0 idx =
      ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) := by
  simpa using integral_gEq_internalNonTranslational d ρ u hR Cᵥ hT
theorem gEqMomentTensor_internalNonTranslational_one (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) : gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T 1 ![α] =
      ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * u α := by
  simpa using integral_coord_mul_gEq_internalNonTranslational d ρ u hR Cᵥ hT α
theorem gEqMomentTensor_internalNonTranslational_two (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α β : Fin d) : gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T 2 ![α, β] =
      ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) *
        (u α * u β + R * T * (if α = β then 1 else 0)) := by
  simpa [Fin.prod_univ_two, mul_assoc] using
    integral_coord2_mul_gEq_internalNonTranslational d ρ u hR Cᵥ hT α β

theorem gEq_hermiteCoeff_totalEnergy_zero (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (idx : Fin 0 → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (gEqMomentTensor .totalEnergy d ρ u R Cᵥ T) 0 idx θref =
      totalEnergy ρ Cᵥ T u :=
  (hermiteCoeffFromMoments_zero _ _ _).trans (gEqMomentTensor_totalEnergy_zero d ρ u hR Cᵥ hT idx)
theorem gEq_hermiteCoeff_totalEnergy_one (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (α : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (gEqMomentTensor .totalEnergy d ρ u R Cᵥ T) 1 ![α] θref =
      u α * (totalEnergy ρ Cᵥ T u + ρ * R * T) :=
  (hermiteCoeffFromMoments_one _ _ _).trans (gEqMomentTensor_totalEnergy_one d ρ u hR Cᵥ hT α)
theorem gEq_hermiteCoeff_totalEnergy_two (d : ℕ) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R Tref : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T) (hTref : Tref ≠ 0) (α β : Fin d) :
    hermiteCoeffFromMoments (gEqMomentTensor .totalEnergy d ρ u R Cᵥ T) 2 ![α, β] (R * Tref) =
      (totalEnergy ρ Cᵥ T u + 2 * ρ * R * T) * u α * u β +
        (totalEnergy ρ Cᵥ T u * (R * Tref * (T / Tref - 1)) + ρ * (R * T) ^ 2) *
          (if α = β then 1 else 0) := by
  rw [hermiteCoeffFromMoments_two
      (isSymmetricMoments_gEqMomentTensor .totalEnergy d ρ u R Cᵥ T 2),
    gEqMomentTensor_totalEnergy_two d ρ u hR Cᵥ hT, hermiteCoeffFromMoments_zero,
    gEqMomentTensor_totalEnergy_zero d ρ u hR Cᵥ hT]; field_simp [hTref]; ring

theorem gEq_hermiteCoeff_internalNonTranslational_zero (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (idx : Fin 0 → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T)
        0 idx θref = ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) :=
  (hermiteCoeffFromMoments_zero _ _ _).trans
    (gEqMomentTensor_internalNonTranslational_zero d ρ u hR Cᵥ hT idx)
theorem gEq_hermiteCoeff_internalNonTranslational_one (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T)
        1 ![α] θref = ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * u α :=
  (hermiteCoeffFromMoments_one _ _ _).trans
    (gEqMomentTensor_internalNonTranslational_one d ρ u hR Cᵥ hT α)
theorem gEq_hermiteCoeff_internalNonTranslational_two (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R Tref : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (hTref : Tref ≠ 0) (α β : Fin d) :
    hermiteCoeffFromMoments (gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T)
        2 ![α, β] (R * Tref) = ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) *
      (u α * u β + R * Tref * (T / Tref - 1) * (if α = β then 1 else 0)) := by
  rw [hermiteCoeffFromMoments_two
      (isSymmetricMoments_gEqMomentTensor .internalNonTranslational d ρ u R Cᵥ T 2),
    gEqMomentTensor_internalNonTranslational_two d ρ u hR Cᵥ hT, hermiteCoeffFromMoments_zero,
    gEqMomentTensor_internalNonTranslational_zero d ρ u hR Cᵥ hT]; field_simp [hTref]; ring

/-- Unified order-0 equilibrium Hermite coefficient of `gEq` for either energy split. -/
theorem gEq_hermiteCoeff_zero (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (idx : Fin 0 → Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (gEqMomentTensor split d ρ u R Cᵥ T) 0 idx θref = match split with
      | .totalEnergy => totalEnergy ρ Cᵥ T u
      | .internalNonTranslational => ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) := by
  cases split <;> [exact gEq_hermiteCoeff_totalEnergy_zero d ρ u hR Cᵥ hT idx θref;
    exact gEq_hermiteCoeff_internalNonTranslational_zero d ρ u hR Cᵥ hT idx θref]

/-- Unified order-1 equilibrium Hermite coefficient of `gEq` for either energy split. -/
theorem gEq_hermiteCoeff_one (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (α : Fin d) (θref : ℝ) :
    hermiteCoeffFromMoments (gEqMomentTensor split d ρ u R Cᵥ T) 1 ![α] θref = match split with
      | .totalEnergy => u α * (totalEnergy ρ Cᵥ T u + ρ * R * T)
      | .internalNonTranslational => ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) * u α := by
  cases split <;> [exact gEq_hermiteCoeff_totalEnergy_one d ρ u hR Cᵥ hT α θref;
    exact gEq_hermiteCoeff_internalNonTranslational_one d ρ u hR Cᵥ hT α θref]

/-- Unified order-2 equilibrium Hermite coefficient of `gEq` for either energy split. -/
theorem gEq_hermiteCoeff_two (split : EnergySplit) (d : ℕ) (ρ : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) {R Tref : ℝ} (hR : 0 < R) (Cᵥ : ℝ) {T : ℝ} (hT : 0 < T)
    (hTref : Tref ≠ 0) (α β : Fin d) :
    hermiteCoeffFromMoments (gEqMomentTensor split d ρ u R Cᵥ T) 2 ![α, β] (R * Tref) =
      match split with
      | .totalEnergy => (totalEnergy ρ Cᵥ T u + 2 * ρ * R * T) * u α * u β +
          (totalEnergy ρ Cᵥ T u * (R * Tref * (T / Tref - 1)) + ρ * (R * T) ^ 2) *
            (if α = β then 1 else 0)
      | .internalNonTranslational => ρ * (Cᵥ * T - R * T * ((d : ℝ) / 2)) *
          (u α * u β + R * Tref * (T / Tref - 1) * (if α = β then 1 else 0)) := by
  cases split <;> [exact gEq_hermiteCoeff_totalEnergy_two d ρ u hR Cᵥ hT hTref α β;
    exact gEq_hermiteCoeff_internalNonTranslational_two d ρ u hR Cᵥ hT hTref α β]

/-! ### 4. 1D/multivariate Hermite expansion and Grad--Hermite moment exactness -/

private lemma exists_hermite1D_expansion : ∀ (K : ℕ) (p : ℝ[X]), p.natDegree ≤ K →
    ∃ c : ℕ → ℝ, p = ∑ k ∈ Finset.range (K + 1), Polynomial.C (c k) * TauCeti.hermiteℝ k
  | 0, p, hp => ⟨fun _ ↦ p.coeff 0, by
      simpa [show TauCeti.hermiteℝ 0 = 1 from
        Polynomial.funext fun _ ↦ by simp [TauCeti.eval_hermiteℝ]]
        using Polynomial.eq_C_of_natDegree_le_zero hp⟩
  | K + 1, p, hp => by
      let q := p - Polynomial.C (p.coeff (K + 1)) * TauCeti.hermiteℝ (K + 1)
      have h1 : (TauCeti.hermiteℝ (K + 1)).natDegree = K + 1 :=
        Quadrature.natDegree_hermiteℝ_eq _
      have hq : q.natDegree ≤ K := Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
        have hlc : (TauCeti.hermiteℝ (K + 1)).coeff (K + 1) = 1 := by
          simpa [Polynomial.leadingCoeff, h1] using
            (Quadrature.monic_hermiteℝ (K + 1)).leadingCoeff
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
        · simp [q, hlc]
        · simp [q, Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hn1),
            Polynomial.coeff_eq_zero_of_natDegree_lt (h1.trans_lt hn1)]
      obtain ⟨c, hc⟩ := exists_hermite1D_expansion K q hq
      refine ⟨fun k ↦ if k = K + 1 then p.coeff (K + 1) else c k, ?_⟩
      rw [Finset.sum_range_succ, (Finset.sum_congr rfl fun k hk ↦ by
        simp [(Finset.mem_range.mp hk).ne]).trans hc.symm]; simp [q]

/-- **1D Hermite polynomial expansion identity**: any polynomial `p : ℝ[X]` of degree `≤ K`
equals its finite Fourier--Hermite expansion in `TauCeti.hermiteℝ`. -/
theorem poly_eq_sum_hermiteℝ {K : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ K) :
    p = ∑ k ∈ Finset.range (K + 1), Polynomial.C ((k.factorial : ℝ)⁻¹ *
      ∫ x : ℝ, p.eval x * (TauCeti.hermiteℝ k).eval x ∂(gaussianReal 0 1)) *
      TauCeti.hermiteℝ k := by
  obtain ⟨c, hc⟩ := exists_hermite1D_expansion K p hp; conv_lhs => rw [hc]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero, show (∫ x : ℝ,
      gaussianPDFReal 0 1 x • (p.eval x * (TauCeti.hermiteℝ k).eval x)) =
      ∫ x : ℝ, (TauCeti.hermiteℝ k).eval x * gaussWeight1D x *
        ∑ n ∈ Finset.range (K + 1), c n * (TauCeti.hermiteℝ n).eval x from
      integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
        simp only [smul_eq_mul, ← gaussWeight1D_eq_gaussianPDFReal]; conv_lhs => rw [hc]
        simp only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C]; ring),
    hermite1D_coeff_of_sum (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) c]

private lemma eval_hermitePolyTensor_one {d n : ℕ} (idx : Fin n → Fin d) (y : Fin d → ℝ) :
    MvPolynomial.eval y (hermitePolyTensor n idx 1) =
      ∏ c : Fin d, (TauCeti.hermiteℝ (indexCount c idx)).eval (y c) := by
  have h1 := hermiteTensor_eq_prod_hermiteℝ idx one_pos (WithLp.toLp 2 y)
  rw [hermiteTensor_apply, Real.one_rpow, one_mul, Real.sqrt_one] at h1; simpa [div_one] using h1

private lemma hermitePolyTensor_one_eq_prod {d k : ℕ} (idx : Fin k → Fin d) :
    hermitePolyTensor k idx 1 = ∏ c : Fin d,
      (TauCeti.hermiteℝ (indexCount c idx)).eval₂ MvPolynomial.C (MvPolynomial.X c) :=
  MvPolynomial.funext fun y ↦ by
    rw [eval_hermitePolyTensor_one, map_prod]; refine Finset.prod_congr rfl fun c _ ↦ ?_
    induction TauCeti.hermiteℝ (indexCount c idx) using Polynomial.induction_on' with
    | add p q hp hq => simp [Polynomial.eval₂_add, Polynomial.eval_add, hp, hq]
    | monomial n r => simp [Polynomial.eval₂_monomial, Polynomial.eval_monomial]

private lemma prod_X_eq_prod_pow_indexCount {R : Type*} [CommSemiring R] {d m : ℕ}
    (mIdx : Fin m → Fin d) :
    (∏ j : Fin m, (MvPolynomial.X (mIdx j) : MvPolynomial (Fin d) R)) =
      ∏ c : Fin d, (MvPolynomial.X c : MvPolynomial (Fin d) R) ^ (indexCount c mIdx) := by
  rw [← Finset.prod_fiberwise Finset.univ mIdx (fun j ↦ (MvPolynomial.X (mIdx j) : _))]
  exact Finset.prod_congr rfl fun c _ ↦ by
    rw [Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2],
      Finset.prod_const, indexCount_def]

private lemma prod_X_pow_eq_monomial {R : Type*} [CommSemiring R] {d : ℕ} (k : Fin d → ℕ) :
    (∏ c : Fin d, (MvPolynomial.X c : MvPolynomial (Fin d) R) ^ k c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm k) 1 := by
  rw [MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod]
  refine (Finset.prod_subset (Finset.subset_univ _) fun c _ hc ↦ ?_).symm
  have h0 : k c = 0 := Finsupp.notMem_support_iff.mp hc; simp [h0]

private lemma card_fiber_indexCount {d n : ℕ} (k : Fin d → ℕ) (hk : ∑ c : Fin d, k c = n) :
    ((Finset.univ.filter fun idx : Fin n → Fin d ↦ (fun c ↦ indexCount c idx) = k).card : ℝ) =
      (n.factorial : ℝ) / ∏ c : Fin d, ((k c).factorial : ℝ) := by
  classical
  let P : MvPolynomial (Fin d) ℕ := (∑ c : Fin d, MvPolynomial.X c) ^ n
  let e₀ : Fin d →₀ ℕ := Finsupp.equivFunOnFinite.symm k
  have hcL : P.coeff e₀ =
      (Finset.univ.filter fun idx : Fin n → Fin d ↦ (fun c ↦ indexCount c idx) = k).card := by
    have hpow : P = ∏ _ : Fin n, ∑ c : Fin d, (MvPolynomial.X c : MvPolynomial (Fin d) ℕ) := by
      dsimp only [P]; symm; rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hpow, Fintype.prod_sum]
    simp_rw [prod_X_eq_prod_pow_indexCount, prod_X_pow_eq_monomial, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, e₀, Finsupp.equivFunOnFinite.symm.injective.eq_iff,
      Finset.sum_boole, Nat.cast_id]
  have hcR : P.coeff e₀ = Nat.multinomial Finset.univ k := by
    rw [show P = ∑ k' ∈ Finset.univ.piAntidiag n, MvPolynomial.monomial
        (Finsupp.equivFunOnFinite.symm k') (Nat.multinomial Finset.univ k') from by
          dsimp only [P]; rw [Finset.sum_pow_eq_sum_piAntidiag]
          exact Finset.sum_congr rfl fun k' _ ↦ by
            rw [prod_X_pow_eq_monomial, ← MvPolynomial.C_eq_natCast, MvPolynomial.C_mul_monomial,
              mul_one, Nat.cast_id], MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single k (fun k' _ hne ↦ ite_eq_right_iff.mpr fun h ↦
          absurd (Finsupp.equivFunOnFinite.symm.injective h) hne)
        (fun hm ↦ absurd (Finset.mem_piAntidiag.mpr ⟨hk, fun _ _ ↦ Finset.mem_univ _⟩) hm)]
    simp only [↓reduceIte]
  have hnat := Nat.multinomial_spec Finset.univ k; rw [hk, ← hcR, hcL, mul_comm] at hnat
  exact (eq_div_iff (Finset.prod_ne_zero_iff.mpr fun c _ ↦
    Nat.cast_ne_zero.mpr (k c).factorial_ne_zero)).mpr (by exact_mod_cast hnat)

/-- **Multivariate monomial Hermite expansion**: any monomial `∏ c, X c ^ e c` of total degree
`∑ c, e c ≤ N` equals its finite Hermite expansion in `hermitePolyTensor n idx 1`. -/
theorem monomial_eq_sum_hermitePolyTensor {d N : ℕ} (e : Fin d → ℕ) (he : ∑ c : Fin d, e c ≤ N) :
    (∏ c : Fin d, (MvPolynomial.X c : MvPolynomial (Fin d) ℝ) ^ (e c)) =
      ∑ n ∈ Finset.range (N + 1), MvPolynomial.C (n.factorial : ℝ)⁻¹ *
        ∑ idx : Fin n → Fin d, MvPolynomial.C (∫ y : Fin d → ℝ, (∏ c : Fin d, y c ^ (e c)) *
          MvPolynomial.eval y (hermitePolyTensor n idx 1)
          ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) * hermitePolyTensor n idx 1 := by
  classical
  let F (n : ℕ) (idx : Fin n → Fin d) : ℝ := ∫ y : Fin d → ℝ, (∏ c : Fin d, y c ^ e c) *
    MvPolynomial.eval y (hermitePolyTensor n idx 1) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)
  let c1D (c : Fin d) (k : ℕ) : ℝ := (k.factorial : ℝ)⁻¹ *
    ∫ x : ℝ, x ^ e c * (TauCeti.hermiteℝ k).eval x ∂(gaussianReal 0 1)
  let Hterm (k : Fin d → ℕ) : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (∏ c : Fin d, c1D c (k c)) *
      ∏ c : Fin d, (TauCeti.hermiteℝ (k c)).eval₂ MvPolynomial.C (MvPolynomial.X c)
  let Se : Finset (Fin d → ℕ) := Fintype.piFinset fun c : Fin d ↦ Finset.range (e c + 1)
  have h1D (c : Fin d) : (MvPolynomial.X c : MvPolynomial (Fin d) ℝ) ^ e c =
      ∑ k ∈ Finset.range (e c + 1), MvPolynomial.C (c1D c k) *
        (TauCeti.hermiteℝ k).eval₂ MvPolynomial.C (MvPolynomial.X c) := by
    simpa only [Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul,
      Polynomial.eval₂_C, Polynomial.eval_pow, Polynomial.eval_X, c1D] using
      congrArg (Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X c))
        (poly_eq_sum_hermiteℝ (Polynomial.natDegree_X_pow_le (e c)))
  have hint_prod (n : ℕ) (idx : Fin n → Fin d) :
      F n idx = ∏ c : Fin d, ((indexCount c idx).factorial : ℝ) * c1D c (indexCount c idx) := by
    simp_rw [F, show ∀ y : Fin d → ℝ, (∏ c : Fin d, y c ^ e c) *
        MvPolynomial.eval y (hermitePolyTensor n idx 1) =
        ∏ c : Fin d, y c ^ e c * (TauCeti.hermiteℝ (indexCount c idx)).eval (y c) from
      fun y ↦ by rw [eval_hermitePolyTensor_one, ← Finset.prod_mul_distrib],
      integral_fintype_prod_eq_prod
        (f := fun c (x : ℝ) ↦ x ^ e c * (TauCeti.hermiteℝ (indexCount c idx)).eval x)]
    exact Finset.prod_congr rfl fun c _ ↦ by
      simp only [c1D]; field_simp [Nat.cast_ne_zero.mpr (indexCount c idx).factorial_ne_zero]
  have hrhs_n (n : ℕ) : MvPolynomial.C (n.factorial : ℝ)⁻¹ *
        ∑ idx : Fin n → Fin d, MvPolynomial.C (F n idx) * hermitePolyTensor n idx 1 =
      ∑ k ∈ Se.filter (fun k ↦ ∑ c : Fin d, k c = n), Hterm k := by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to
      (g := fun idx : Fin n → Fin d ↦ fun c ↦ indexCount c idx) (t := Finset.univ.piAntidiag n)
      fun idx _ ↦ Finset.mem_piAntidiag.mpr ⟨sum_indexCount idx, fun _ _ ↦ Finset.mem_univ _⟩,
      Finset.sum_congr rfl fun k hk ↦ ?_]
    · refine (Finset.sum_subset_zero_on_sdiff (fun k hk ↦ Finset.mem_piAntidiag.mpr
          ⟨(Finset.mem_filter.mp hk).2, fun _ _ ↦ Finset.mem_univ _⟩) (fun k hk ↦ ?_)
        fun _ _ ↦ rfl).symm
      simp only [Se, Finset.mem_sdiff, Finset.mem_piAntidiag, Finset.mem_filter, not_and',
        Fintype.mem_piFinset, not_forall, Finset.mem_range, not_lt] at hk
      obtain ⟨c₀, hc₀⟩ := hk.2 hk.1.1
      have hlt : (Polynomial.X ^ e c₀ : ℝ[X]).degree < (k c₀ : WithBot ℕ) :=
        (Polynomial.degree_X_pow_le _).trans_lt (Nat.cast_lt.mpr (by omega))
      dsimp only [Hterm]; rw [Finset.prod_eq_zero (Finset.mem_univ c₀) (by
        simpa [c1D] using congrArg ((k c₀ |>.factorial : ℝ)⁻¹ * ·)
          (Quadrature.integral_poly_mul_hermiteℝ_gaussianReal_eq_zero hlt)), map_zero, zero_mul]
    · have hsum_f : (∑ idx ∈ Finset.univ.filter (fun idx : Fin n → Fin d ↦
          (fun c ↦ indexCount c idx) = k), MvPolynomial.C (n.factorial : ℝ)⁻¹ *
          (MvPolynomial.C (F n idx) * hermitePolyTensor n idx 1)) =
        ∑ _idx ∈ Finset.univ.filter (fun idx : Fin n → Fin d ↦ (fun c ↦ indexCount c idx) = k),
          MvPolynomial.C ((n.factorial : ℝ)⁻¹ * (∏ c : Fin d, ((k c).factorial : ℝ)) *
            ∏ c : Fin d, c1D c (k c)) *
          ∏ c : Fin d, (TauCeti.hermiteℝ (k c)).eval₂ MvPolynomial.C (MvPolynomial.X c) :=
        Finset.sum_congr rfl fun idx hidx ↦ by
          have hcnt : ∀ c, indexCount c idx = k c := congrFun (Finset.mem_filter.mp hidx).2
          rw [hint_prod n idx, hermitePolyTensor_one_eq_prod idx, Finset.prod_mul_distrib]
          simp only [hcnt, ← mul_assoc, ← MvPolynomial.C.map_mul]
      have hp0 : (∏ c : Fin d, ((k c).factorial : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun c _ ↦ Nat.cast_ne_zero.mpr (k c).factorial_ne_zero
      rw [hsum_f, Finset.sum_const, nsmul_eq_mul, ← MvPolynomial.C_eq_natCast, ← mul_assoc,
        ← MvPolynomial.C.map_mul, card_fiber_indexCount k (Finset.mem_piAntidiag.mp hk).1]
      congr 1; congr 1; field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero, hp0]
  rw [show (∏ c : Fin d, (MvPolynomial.X c : MvPolynomial (Fin d) ℝ) ^ e c) =
      ∑ k ∈ Se, Hterm k from by
    simp_rw [h1D, Finset.prod_univ_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
      dsimp only [Hterm]; rw [Finset.prod_mul_distrib, ← map_prod MvPolynomial.C]]
  dsimp only [F] at hrhs_n; simp_rw [hrhs_n]; symm
  refine Finset.sum_fiberwise_of_maps_to (fun k hk ↦ ?_) _
  rw [Fintype.mem_piFinset] at hk; exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    ((Finset.sum_le_sum fun c _ ↦ Nat.lt_succ_iff.mp (Finset.mem_range.mp (hk c))).trans he))

private lemma momentEval_scaleVars {d : ℕ} {s : ℝ} (hs : s ≠ 0)
    (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    momentEval M P = momentEval (fun k idx ↦ (s ^ k)⁻¹ * M k idx)
        (MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c) P) := by
  induction P using MvPolynomial.induction_on' with
  | add p q hp hq => rw [momentEval_add, map_add, momentEval_add, hp, hq]
  | monomial e r =>
    have hae : MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c)
        (MvPolynomial.monomial e r) = MvPolynomial.monomial e (r * s ^ (∑ c : Fin d, e c)) := by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod,
        ← Finset.prod_pow_eq_pow_sum]
      rw [Finset.prod_subset (Finset.subset_univ e.support) fun c _ hc ↦ by
          simp [Finsupp.notMem_support_iff.mp hc],
        MvPolynomial.monomial_eq, Finsupp.prod, ← mul_assoc, ← MvPolynomial.C.map_mul]
    rw [hae, momentEval_monomial, momentEval_monomial]; field_simp [pow_ne_zero (∑ c, e c) hs]

private lemma eval_aeval_scaleVars {d : ℕ} (s : ℝ) (y : Fin d → ℝ) (P : MvPolynomial (Fin d) ℝ) :
    MvPolynomial.eval y (MvPolynomial.aeval (fun c ↦ MvPolynomial.C s * MvPolynomial.X c) P) =
      MvPolynomial.eval (fun c ↦ s * y c) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, MvPolynomial.algebraMap_eq]

private lemma scaleVars_hermitePolyTensor {d : ℕ} {θref : ℝ} (hθref : 0 < θref)
    (k : ℕ) (idx : Fin k → Fin d) :
    MvPolynomial.aeval (fun c ↦ MvPolynomial.C (Real.sqrt θref) * MvPolynomial.X c)
        (hermitePolyTensor k idx θref) =
      MvPolynomial.C (Real.sqrt θref ^ k) * hermitePolyTensor k idx 1 := by
  refine MvPolynomial.funext fun y ↦ ?_
  have h1 := hermiteTensor_eq_prod_hermiteℝ idx hθref (WithLp.toLp 2 fun c ↦ Real.sqrt θref * y c)
  have h2 := hermiteTensor_eq_prod_hermiteℝ idx one_pos (WithLp.toLp 2 y)
  have hpow : θref ^ ((k : ℝ) / 2) = Real.sqrt θref ^ k := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hθref.le]; ring_nf
  have hdiv (c : Fin d) : (WithLp.toLp 2 fun c ↦ Real.sqrt θref * y c) c / Real.sqrt θref = y c :=
    mul_div_cancel_left₀ (y c) (Real.sqrt_pos.mpr hθref).ne'
  simp only [hermiteTensor_apply, hdiv, Real.one_rpow, one_mul, Real.sqrt_one, div_one] at h1 h2
  rw [eval_aeval_scaleVars, MvPolynomial.eval_mul, MvPolynomial.eval_C, h1, ← h2, hpow]

/-- **Hermite coefficient scaling lemma**: for `0 < θref` and `s = √θref`,
`hermiteCoeffFromMoments M n idx θref = s ^ n * hermiteCoeffFromMoments M_scaled n idx 1`. -/
theorem hermiteCoeffFromMoments_scale {d : ℕ} {θref : ℝ} (hθref : 0 < θref)
    (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (n : ℕ) (idx : Fin n → Fin d) :
    hermiteCoeffFromMoments M n idx θref = Real.sqrt θref ^ n *
      hermiteCoeffFromMoments (fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j) n idx 1 := by
  rw [hermiteCoeffFromMoments_def, momentEval_scaleVars (Real.sqrt_pos.mpr hθref).ne',
    scaleVars_hermitePolyTensor hθref, momentEval_C_mul, hermiteCoeffFromMoments_def]

/-- Scaled tensor-product Gauss--Hermite velocity nodes `v_{qIdx, c} = √θref * ξ_{c, qIdx c}`. -/
def scaledGaussHermiteVel {d : ℕ} (Q : Fin d → ℕ) (θref : ℝ)
    (idx : (c : Fin d) → Fin (Q c)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun c ↦ Real.sqrt θref * Quadrature.gaussHermiteNodes (Q c) (idx c))
theorem scaledGaussHermiteVel_def {d : ℕ} (Q : Fin d → ℕ) (θref : ℝ) :
    scaledGaussHermiteVel Q θref = fun idx ↦
      WithLp.toLp 2 (fun c ↦ Real.sqrt θref * Quadrature.gaussHermiteNodes (Q c) (idx c)) :=
  funext fun _ ↦ scaledGaussHermiteVel.eq_1 ..
@[simp, grind =]
theorem scaledGaussHermiteVel_apply {d : ℕ} (Q : Fin d → ℕ) (θref : ℝ)
    (idx : (c : Fin d) → Fin (Q c)) (c : Fin d) : scaledGaussHermiteVel Q θref idx c =
      Real.sqrt θref * Quadrature.gaussHermiteNodes (Q c) (idx c) := by
  rw [scaledGaussHermiteVel_def]

/-- Tensor-product Gauss--Hermite quadrature weight `∏ c, w_{c, idx c}`. -/
def tensorGHWeight {d : ℕ} (Q : Fin d → ℕ) (idx : (c : Fin d) → Fin (Q c)) : ℝ :=
  ∏ c : Fin d, Quadrature.gaussHermiteWeight (Q c) (idx c)
theorem tensorGHWeight_def {d : ℕ} (Q : Fin d → ℕ) :
    tensorGHWeight Q = fun idx ↦ ∏ c : Fin d, Quadrature.gaussHermiteWeight (Q c) (idx c) :=
  funext fun _ ↦ tensorGHWeight.eq_1 ..
@[simp, grind =]
theorem tensorGHWeight_apply {d : ℕ} (Q : Fin d → ℕ) (idx : (c : Fin d) → Fin (Q c)) :
    tensorGHWeight Q idx =
      ∏ c : Fin d, Quadrature.gaussHermiteWeight (Q c) (idx c) := tensorGHWeight.eq_1 ..

private def gradPolyUnit {d : ℕ} (N : ℕ) (M : (k : ℕ) → (Fin k → Fin d) → ℝ) :
    MvPolynomial (Fin d) ℝ :=
  ∑ n ∈ Finset.range (N + 1), MvPolynomial.C (n.factorial : ℝ)⁻¹ *
    ∑ idx : Fin n → Fin d, MvPolynomial.C (hermiteCoeffFromMoments M n idx 1) *
      hermitePolyTensor n idx 1

private lemma gradPolyUnit_degreeOf_le {d : ℕ} (N : ℕ) (M : (k : ℕ) → (Fin k → Fin d) → ℝ)
    (c : Fin d) : (gradPolyUnit N M).degreeOf c ≤ N := by
  refine (MvPolynomial.degreeOf_sum_le c _ _).trans (Finset.sup_le fun n hn ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le c _ _).trans ?_; rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_sum_le c _ _).trans (Finset.sup_le fun idx _ ↦ ?_)
  refine (MvPolynomial.degreeOf_mul_le c _ _).trans ?_; rw [MvPolynomial.degreeOf_C, zero_add]
  exact (hermitePolyTensor_degreeOf_le n idx 1 c).trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))

private lemma gradHermiteExpansion_eq_eval_gradPolyUnit {d : ℕ} (N : ℕ) {θref : ℝ}
    (hθref : 0 < θref) (M : (k : ℕ) → (Fin k → Fin d) → ℝ) (y : Fin d → ℝ) :
    gradHermiteExpansion N (fun n idx ↦ hermiteCoeffFromMoments M n idx θref) θref 1
        (WithLp.toLp 2 (fun c ↦ Real.sqrt θref * y c)) =
      MvPolynomial.eval y (gradPolyUnit N fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j) := by
  rw [gradHermiteExpansion_apply, one_mul, gradPolyUnit, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [gradHermiteTerm_apply, map_mul, MvPolynomial.eval_C, map_sum]
  have hterm (idx : Fin n → Fin d) : hermiteCoeffFromMoments M n idx θref *
        hermiteTensor n idx θref (WithLp.toLp 2 (fun c ↦ Real.sqrt θref * y c)) =
      θref ^ n * (hermiteCoeffFromMoments (fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j) n idx 1 *
        MvPolynomial.eval y (hermitePolyTensor n idx 1)) := by
    have hev := eval_aeval_scaleVars (Real.sqrt θref) y (hermitePolyTensor n idx θref)
    rw [scaleVars_hermitePolyTensor hθref, MvPolynomial.eval_mul, MvPolynomial.eval_C] at hev
    rw [hermiteCoeffFromMoments_scale hθref M n idx, hermiteTensor_apply, ← hev,
      mul_mul_mul_comm, ← mul_pow, Real.mul_self_sqrt hθref.le]
  simp_rw [hterm, ← Finset.mul_sum, map_mul, MvPolynomial.eval_C]
  field_simp [pow_ne_zero n hθref.ne']

private lemma integral_pi_exact_core {d N m : ℕ} (hm : m ≤ N)
    {M : (k : ℕ) → (Fin k → Fin d) → ℝ} (hM : IsSymmetricMoments M N) (mIdx : Fin m → Fin d) :
    (∫ y : Fin d → ℝ, MvPolynomial.eval y ((∏ j : Fin m, MvPolynomial.X (mIdx j)) *
      gradPolyUnit N M) ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1)) = M m mIdx := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 1
  let e : Fin d → ℕ := fun c ↦ indexCount c mIdx
  have hP₀ : (∏ j : Fin m, (MvPolynomial.X (mIdx j) : MvPolynomial (Fin d) ℝ)) =
      ∏ c : Fin d, MvPolynomial.X c ^ e c := prod_X_eq_prod_pow_indexCount mIdx
  let F (n : ℕ) (idx : Fin n → Fin d) : ℝ :=
    ∫ y : Fin d → ℝ, (∏ c : Fin d, y c ^ e c) * MvPolynomial.eval y (hermitePolyTensor n idx 1) ∂μ
  let g (n : ℕ) (idx : Fin n → Fin d) (y : Fin d → ℝ) : ℝ := (n.factorial : ℝ)⁻¹ *
    hermiteCoeffFromMoments M n idx 1 *
      ((∏ c : Fin d, y c ^ e c) * MvPolynomial.eval y (hermitePolyTensor n idx 1))
  have hint (n : ℕ) (idx : Fin n → Fin d) : Integrable (g n idx) μ := by
    simp_rw [g, eval_hermitePolyTensor_one, ← Finset.prod_mul_distrib]
    refine (Integrable.fintype_prod (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      (f := fun i x ↦ x ^ e i * (TauCeti.hermiteℝ (indexCount i idx)).eval x)
      fun i ↦ ?_).const_mul _
    have h := TauCeti.integrable_eval_of_forall_integrable_pow
      (fun r ↦ TauCeti.integrable_pow_gaussianReal 0 1 r)
      (Polynomial.X ^ e i * TauCeti.hermiteℝ (indexCount i idx))
    simpa only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X] using h
  have hsum (n : ℕ) : (∫ y : Fin d → ℝ, ∑ idx : Fin n → Fin d, g n idx y ∂μ) =
      ∑ idx : Fin n → Fin d, (n.factorial : ℝ)⁻¹ * F n idx * hermiteCoeffFromMoments M n idx 1 :=
    (integral_finsetSum _ fun idx _ ↦ hint n idx).trans (Finset.sum_congr rfl fun idx _ ↦ by
      dsimp only [g, F]; rw [integral_const_mul]; ring)
  rw [show (fun y : Fin d → ℝ ↦ MvPolynomial.eval y
        ((∏ j : Fin m, MvPolynomial.X (mIdx j)) * gradPolyUnit N M)) =
        fun y ↦ ∑ n ∈ Finset.range (N + 1), ∑ idx : Fin n → Fin d, g n idx y from by
        ext y; simp only [MvPolynomial.eval_mul, hP₀, map_prod, MvPolynomial.eval_pow,
          MvPolynomial.eval_X, gradPolyUnit, map_sum, MvPolynomial.eval_C, Finset.mul_sum, g]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring,
    integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun idx _ ↦ hint n idx,
    Finset.sum_congr rfl fun n _ ↦ hsum n,
    show (∑ n ∈ Finset.range (N + 1), ∑ idx : Fin n → Fin d,
        (n.factorial : ℝ)⁻¹ * F n idx * hermiteCoeffFromMoments M n idx 1) =
      momentEval M (∑ n ∈ Finset.range (N + 1), MvPolynomial.C (n.factorial : ℝ)⁻¹ *
        ∑ idx : Fin n → Fin d, MvPolynomial.C (F n idx) * hermitePolyTensor n idx 1) from by
      simp only [momentEval_sum, momentEval_C_mul, Finset.mul_sum, ← hermiteCoeffFromMoments_def,
        mul_assoc],
    ← monomial_eq_sum_hermitePolyTensor e ((sum_indexCount mIdx).le.trans hm), ← hP₀]
  exact momentEval_prod_X hm hM mIdx

private lemma integral_pi_gradPolyUnit_scaled {d N m : ℕ} (hm : m ≤ N) {θref : ℝ}
    (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ} (hM : IsSymmetricMoments M N)
    (mIdx : Fin m → Fin d) :
    Real.sqrt θref ^ m * ∫ y : Fin d → ℝ, MvPolynomial.eval y
        ((∏ j : Fin m, MvPolynomial.X (mIdx j)) *
          gradPolyUnit N fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j)
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = M m mIdx := by
  have hMs : IsSymmetricMoments (fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j) N :=
    (IsSymmetricMoments_def _ N).mpr fun k hk σ idx ↦ by
      simp only [(IsSymmetricMoments_def M N).mp hM k hk σ idx]
  rw [integral_pi_exact_core hm hMs mIdx]; field_simp [pow_ne_zero m (Real.sqrt_pos.mpr hθref).ne']

/-- **Continuous standard-Gaussian Grad--Hermite exactness**: for `m ≤ N`, `0 < θref`, and
`IsSymmetricMoments M N`, the order-`N` Grad--Hermite expansion recovers `M m mIdx` against
`Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)` at scaled velocity `v c = √θref * y c`. -/
theorem gradHermiteExpansion_integral_pi_exact {d N m : ℕ} (hm : m ≤ N) {θref : ℝ}
    (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ} (hM : IsSymmetricMoments M N)
    (mIdx : Fin m → Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ := fun n idx ↦ hermiteCoeffFromMoments M n idx θref
    ∫ y : Fin d → ℝ,
        (∏ j : Fin m, (Real.sqrt θref * y (mIdx j))) *
          gradHermiteExpansion N a θref 1 (WithLp.toLp 2 (fun c ↦ Real.sqrt θref * y c))
      ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) = M m mIdx := by
  intro a
  rw [show (fun y : Fin d → ℝ ↦ (∏ j : Fin m, (Real.sqrt θref * y (mIdx j))) *
        gradHermiteExpansion N a θref 1 (WithLp.toLp 2 (fun c ↦ Real.sqrt θref * y c))) =
      fun y ↦ Real.sqrt θref ^ m * MvPolynomial.eval y ((∏ j : Fin m, MvPolynomial.X (mIdx j)) *
        gradPolyUnit N fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j) from by
      ext y; rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        gradHermiteExpansion_eq_eval_gradPolyUnit N hθref M y, MvPolynomial.eval_mul, map_prod]
      simp only [MvPolynomial.eval_X]; ring, integral_const_mul]
  exact integral_pi_gradPolyUnit_scaled hm hθref hM mIdx

private lemma integral_mvPoly_mul_maxwellian {d : ℕ} {θref : ℝ} (hθref : 0 < θref)
    (P : MvPolynomial (Fin d) ℝ) :
    (∫ v : EuclideanSpace ℝ (Fin d),
        MvPolynomial.eval v.ofLp P * KineticTransport.maxwellian d 1 0 θref v) =
      ∫ y : Fin d → ℝ, MvPolynomial.eval (fun c ↦ Real.sqrt θref * y c) P
        ∂(Measure.pi fun _ : Fin d ↦ gaussianReal 0 1) := by
  let s := Real.sqrt θref; let wM := KineticTransport.maxwellian d 1 0 θref
  let w1d : ℝ → ℝ := fun x ↦ (Real.sqrt (2 * Real.pi * θref))⁻¹ * Real.exp (-x ^ 2 / (2 * θref))
  have hs : 0 < s := Real.sqrt_pos.mpr hθref
  have hmax (v : EuclideanSpace ℝ (Fin d)) : wM v = ∏ c : Fin d, w1d (v c) := by
    rw [show wM v = _ from KineticTransport.maxwellian_apply .., sub_zero, one_div,
      Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_neg_distrib, Finset.sum_div,
      show (Real.sqrt (2 * Real.pi * θref))⁻¹ ^ d = ((2 * Real.pi * θref) ^ ((d : ℝ) / 2))⁻¹ by
        rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 2; ring]
  have hsc (k : ℕ) (t : ℝ) :
      (s * t) ^ k * w1d (s * t) = (s ^ k * s⁻¹) * (gaussianPDFReal 0 1 t * t ^ k) := by
    dsimp only [w1d]; rw [Real.sqrt_mul (by positivity) θref, mul_inv,
      show -(s * t) ^ 2 / (2 * θref) = -(t ^ 2 / 2) by
        dsimp only [s]; rw [mul_pow, Real.sq_sqrt hθref.le]; field_simp [hθref.ne'],
      TauCeti.Probability.gaussianPDFReal_zero_one, mul_pow]; dsimp only [s]; ring
  have h1i (k : ℕ) : Integrable (fun x : ℝ ↦ x ^ k * w1d x) := by
    refine (MeasureTheory.integrable_comp_mul_left_iff _ hs.ne').mp ?_
    have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
      one_ne_zero).mp (TauCeti.integrable_pow_gaussianReal 0 1 k)
    exact (h.const_mul (s ^ k * s⁻¹)).congr (Filter.Eventually.of_forall fun t ↦ by
      simpa only [smul_eq_mul] using (hsc k t).symm)
  have h1e (k : ℕ) : (∫ x : ℝ, x ^ k * w1d x) = ∫ t : ℝ, (s * t) ^ k ∂(gaussianReal 0 1) := by
    have hm := congrArg (s * ·) (Measure.integral_comp_mul_left (fun x : ℝ ↦ x ^ k * w1d x) s)
    rw [abs_of_pos (inv_pos.mpr hs), smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hs.ne', one_mul] at hm
    rw [← hm, ← integral_const_mul, integral_gaussianReal_eq_integral_smul one_ne_zero]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t ↦ by
      simp only [smul_eq_mul, hsc]; rw [mul_pow]; field_simp [hs.ne'])
  have hmono (e : Fin d → ℕ) (v : EuclideanSpace ℝ (Fin d)) :
      (∏ c : Fin d, v c ^ e c) * wM v = ∏ c : Fin d,
        (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v c ^ e c *
          w1d ((MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm v c) := by
    rw [hmax v, ← Finset.prod_mul_distrib]; rfl
  have hvp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  change ∫ v, MvPolynomial.eval v.ofLp P * wM v = _
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ MvPolynomial.eval v.ofLp P * wM v) =
      fun v ↦ ∑ e ∈ P.support, P.coeff e * ((∏ c : Fin d, v c ^ e c) * wM v) from funext fun v ↦
      by rw [MvPolynomial.eval_eq', Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
    show (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun c ↦ s * y c) P) =
      fun y ↦ ∑ e ∈ P.support, P.coeff e * ∏ c : Fin d, (s * y c) ^ e c from
      funext fun y ↦ MvPolynomial.eval_eq' _ P,
    integral_finsetSum P.support fun e _ ↦ (((hvp.integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm.measurableEmbedding).mpr
      (Integrable.fintype_prod fun c ↦ h1i (e c))).congr (Filter.Eventually.of_forall
      fun v ↦ (hmono e v).symm)).const_mul _,
    integral_finsetSum P.support fun e _ ↦ by
      simp_rw [mul_pow]; exact (Integrable.fintype_prod fun c ↦
        (TauCeti.integrable_pow_gaussianReal 0 1 (e c)).const_mul _).const_mul _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [integral_const_mul, integral_const_mul, funext (hmono e),
    hvp.integral_comp' (fun y : Fin d → ℝ ↦ ∏ c : Fin d, y c ^ e c * w1d (y c)),
    integral_fintype_prod_volume_eq_prod (f := fun c (x : ℝ) ↦ x ^ e c * w1d x),
    integral_fintype_prod_eq_prod (f := fun c (t : ℝ) ↦ (s * t) ^ e c)]
  exact congrArg (P.coeff e * ·) (Finset.prod_congr rfl fun c _ ↦ h1e (e c))

/-- **Continuous Maxwellian Grad--Hermite exactness (`_main.tex:2457-2490`)**: integrating the
order-`N` Grad--Hermite expansion weighted by `KineticTransport.maxwellian d 1 0 θref` over
`EuclideanSpace ℝ (Fin d)` recovers every moment `M m mIdx` with `m ≤ N`. -/
theorem gradHermiteExpansion_integral_maxwellian_exact {d N m : ℕ} (hm : m ≤ N) {θref : ℝ}
    (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ} (hM : IsSymmetricMoments M N)
    (mIdx : Fin m → Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ := fun n idx ↦ hermiteCoeffFromMoments M n idx θref
    ∫ v : EuclideanSpace ℝ (Fin d), (∏ j : Fin m, v (mIdx j)) *
        gradHermiteExpansion N a θref (KineticTransport.maxwellian d 1 0 θref v) v =
      M m mIdx := by
  intro a
  let P_θ : MvPolynomial (Fin d) ℝ := (∏ j : Fin m, MvPolynomial.X (mIdx j)) *
    ∑ n ∈ Finset.range (N + 1), MvPolynomial.C ((n.factorial : ℝ) * θref ^ n)⁻¹ *
      ∑ idx : Fin n → Fin d, MvPolynomial.C (a n idx) * hermitePolyTensor n idx θref
  have hP (v : EuclideanSpace ℝ (Fin d)) : MvPolynomial.eval v.ofLp P_θ =
      (∏ j : Fin m, v (mIdx j)) * gradHermiteExpansion N a θref 1 v := by
    simp only [P_θ, gradHermiteExpansion_apply, gradHermiteTerm_apply, hermiteTensor_apply,
      one_mul, map_mul, map_prod, map_sum, MvPolynomial.eval_X, MvPolynomial.eval_C]
  rw [show (fun v : EuclideanSpace ℝ (Fin d) ↦ (∏ j : Fin m, v (mIdx j)) *
        gradHermiteExpansion N a θref (KineticTransport.maxwellian d 1 0 θref v) v) =
      fun v ↦ MvPolynomial.eval v.ofLp P_θ * KineticTransport.maxwellian d 1 0 θref v from
        funext fun v ↦ by
          rw [hP v]; simp only [gradHermiteExpansion_apply, one_mul]; ring,
    integral_mvPoly_mul_maxwellian hθref P_θ,
    show (fun y : Fin d → ℝ ↦ MvPolynomial.eval (fun c ↦ Real.sqrt θref * y c) P_θ) =
      fun y ↦ (∏ j : Fin m, (Real.sqrt θref * y (mIdx j))) *
        gradHermiteExpansion N a θref 1 (WithLp.toLp 2 (fun c ↦ Real.sqrt θref * y c)) from
          funext fun y ↦ hP (WithLp.toLp 2 fun c ↦ Real.sqrt θref * y c)]
  exact gradHermiteExpansion_integral_pi_exact hm hθref hM mIdx

/-- **Discrete Grad--Hermite moment exactness theorem (`_main.tex:2457-2520`)**: for `m ≤ N`,
quadrature orders `1 ≤ Q c` satisfying `m + N ≤ 2 * Q c - 1`, `0 < θref`, and symmetric moments
`M` up to order `N`, the discrete Grad--Hermite expansion recovers `M m mIdx` exactly. -/
theorem gradHermiteExpansion_moment_exact {d : ℕ} (Q : Fin d → ℕ) {N m : ℕ} (hm : m ≤ N)
    (hQ : ∀ c : Fin d, 1 ≤ Q c) (hdeg : ∀ c : Fin d, m + N ≤ 2 * Q c - 1)
    {θref : ℝ} (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M N) (mIdx : Fin m → Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ := fun n idx ↦ hermiteCoeffFromMoments M n idx θref
    ∑ qIdx : (c : Fin d) → Fin (Q c),
        (∏ j : Fin m, (scaledGaussHermiteVel Q θref qIdx) (mIdx j)) *
          gradHermiteExpansion N a θref (tensorGHWeight Q qIdx)
            (scaledGaussHermiteVel Q θref qIdx) = M m mIdx := by
  intro a
  let M_scaled : (k : ℕ) → (Fin k → Fin d) → ℝ := fun k j ↦ (Real.sqrt θref ^ k)⁻¹ * M k j
  let P₀ : MvPolynomial (Fin d) ℝ := ∏ j : Fin m, MvPolynomial.X (mIdx j)
  let P : MvPolynomial (Fin d) ℝ :=
    MvPolynomial.C (Real.sqrt θref ^ m) * (P₀ * gradPolyUnit N M_scaled)
  have hP₀_deg (c : Fin d) : P₀.degreeOf c ≤ m := by
    refine (MvPolynomial.degreeOf_prod_le c Finset.univ _).trans ?_
    simp only [MvPolynomial.degreeOf_X, Finset.sum_boole, Nat.cast_id]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hP_deg (c : Fin d) : P.degreeOf c ≤ 2 * Q c - 1 := by
    refine (MvPolynomial.degreeOf_mul_le c _ _).trans ?_; rw [MvPolynomial.degreeOf_C, zero_add]
    exact (MvPolynomial.degreeOf_mul_le c _ _).trans
      ((Nat.add_le_add (hP₀_deg c) (gradPolyUnit_degreeOf_le N M_scaled c)).trans (hdeg c))
  have hsum :
      (∑ qIdx : (c : Fin d) → Fin (Q c),
          (∏ j : Fin m, (scaledGaussHermiteVel Q θref qIdx) (mIdx j)) *
            gradHermiteExpansion N a θref (tensorGHWeight Q qIdx)
              (scaledGaussHermiteVel Q θref qIdx)) =
        Quadrature.tensorGaussHermiteEval Q (fun y ↦ MvPolynomial.eval y P) := by
    rw [Quadrature.tensorGaussHermiteEval_apply]; refine Finset.sum_congr rfl fun qIdx _ ↦ ?_
    simp only [smul_eq_mul, tensorGHWeight_apply, gradHermiteExpansion_apply, P, map_mul,
      MvPolynomial.eval_C]
    have hgrad := gradHermiteExpansion_eq_eval_gradPolyUnit N hθref M
      (fun c ↦ Quadrature.gaussHermiteNodes (Q c) (qIdx c))
    rw [gradHermiteExpansion_apply, one_mul, show WithLp.toLp 2 (fun c ↦ Real.sqrt θref *
      Quadrature.gaussHermiteNodes (Q c) (qIdx c)) = scaledGaussHermiteVel Q θref qIdx from rfl]
      at hgrad
    rw [← hgrad, show MvPolynomial.eval (fun c ↦ Quadrature.gaussHermiteNodes (Q c) (qIdx c)) P₀ =
        ∏ j : Fin m, Quadrature.gaussHermiteNodes (Q (mIdx j)) (qIdx (mIdx j)) by simp [P₀]]
    simp only [scaledGaussHermiteVel_apply, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]; ring
  rw [hsum, Quadrature.tensorGaussHermiteEval_mvPolynomial_eq_integral_of_le hQ hP_deg,
    show (fun y : Fin d → ℝ ↦ MvPolynomial.eval y P) =
      fun y ↦ Real.sqrt θref ^ m * MvPolynomial.eval y (P₀ * gradPolyUnit N M_scaled) from
    funext fun y ↦ by simp [P], integral_const_mul]
  exact integral_pi_gradPolyUnit_scaled hm hθref hM mIdx

/-- Discrete Grad--Hermite exactness under `∀ c, 2 * N ≤ 2 * Q c - 1`. -/
theorem gradHermiteExpansion_moment_exact_of_two_mul_le {d : ℕ} (Q : Fin d → ℕ) {N m : ℕ}
    (hm : m ≤ N) (hQ : ∀ c : Fin d, 1 ≤ Q c) (hdeg : ∀ c : Fin d, 2 * N ≤ 2 * Q c - 1)
    {θref : ℝ} (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M N) (mIdx : Fin m → Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ := fun n idx ↦ hermiteCoeffFromMoments M n idx θref
    ∑ qIdx : (c : Fin d) → Fin (Q c),
        (∏ j : Fin m, (scaledGaussHermiteVel Q θref qIdx) (mIdx j)) *
          gradHermiteExpansion N a θref (tensorGHWeight Q qIdx)
            (scaledGaussHermiteVel Q θref qIdx) = M m mIdx :=
  gradHermiteExpansion_moment_exact Q hm hQ
    (fun c ↦ (by have := hdeg c; omega : m + N ≤ 2 * Q c - 1)) hθref hM mIdx

private lemma sum_norm_sq_mul {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) (c w : ℝ) :
    c * ‖v‖ ^ 2 * w = ∑ γ : Fin d, (c * (v γ * v γ)) * w := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [sq]

/-- Contracted third-order discrete Grad--Hermite moment exactness. -/
theorem gradHermiteExpansion_three_contract_exact {d : ℕ} (Q : Fin d → ℕ) {N : ℕ}
    (hN : 3 ≤ N) (hQ : ∀ c : Fin d, 1 ≤ Q c) (hdeg : ∀ c : Fin d, 3 + N ≤ 2 * Q c - 1)
    {θref : ℝ} (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M N) (α : Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ := fun n idx ↦ hermiteCoeffFromMoments M n idx θref
    ∑ qIdx : (c : Fin d) → Fin (Q c),
        (scaledGaussHermiteVel Q θref qIdx α) * ‖scaledGaussHermiteVel Q θref qIdx‖ ^ 2 *
          gradHermiteExpansion N a θref (tensorGHWeight Q qIdx)
            (scaledGaussHermiteVel Q θref qIdx) = ∑ β : Fin d, M 3 ![α, β, β] := by
  intro a; simp_rw [sum_norm_sq_mul]
  simp_rw [show ∀ (qIdx : (c : Fin d) → Fin (Q c)) (β : Fin d),
      scaledGaussHermiteVel Q θref qIdx α *
        (scaledGaussHermiteVel Q θref qIdx β * scaledGaussHermiteVel Q θref qIdx β) =
      ∏ j : Fin 3, scaledGaussHermiteVel Q θref qIdx (![α, β, β] j) from
    fun _ _ ↦ by simp [Fin.prod_univ_three, mul_assoc]]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun β _ ↦ gradHermiteExpansion_moment_exact Q hN hQ hdeg hθref hM _

/-- Contracted fourth-order discrete Grad--Hermite moment exactness. -/
theorem gradHermiteExpansion_four_contract_exact {d : ℕ} (Q : Fin d → ℕ) {N : ℕ}
    (hN : 4 ≤ N) (hQ : ∀ c : Fin d, 1 ≤ Q c) (hdeg : ∀ c : Fin d, 4 + N ≤ 2 * Q c - 1)
    {θref : ℝ} (hθref : 0 < θref) {M : (k : ℕ) → (Fin k → Fin d) → ℝ}
    (hM : IsSymmetricMoments M N) (α β : Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ := fun n idx ↦ hermiteCoeffFromMoments M n idx θref
    ∑ qIdx : (c : Fin d) → Fin (Q c),
        (scaledGaussHermiteVel Q θref qIdx α) * (scaledGaussHermiteVel Q θref qIdx β) *
          ‖scaledGaussHermiteVel Q θref qIdx‖ ^ 2 *
          gradHermiteExpansion N a θref (tensorGHWeight Q qIdx)
            (scaledGaussHermiteVel Q θref qIdx) = ∑ γ : Fin d, M 4 ![α, β, γ, γ] := by
  intro a; simp_rw [sum_norm_sq_mul]
  simp_rw [show ∀ (qIdx : (c : Fin d) → Fin (Q c)) (γ : Fin d),
      scaledGaussHermiteVel Q θref qIdx α * scaledGaussHermiteVel Q θref qIdx β *
        (scaledGaussHermiteVel Q θref qIdx γ * scaledGaussHermiteVel Q θref qIdx γ) =
      ∏ j : Fin 4, scaledGaussHermiteVel Q θref qIdx (![α, β, γ, γ] j) from
    fun _ _ ↦ by simp [Fin.prod_univ_four, mul_assoc]]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ ↦ gradHermiteExpansion_moment_exact Q hN hQ hdeg hθref hM _

/-- Specialization of discrete Grad--Hermite moment exactness to `fEq`. -/
theorem eq_gradHermiteExpansion_moment_exact {d : ℕ} (Q : Fin d → ℕ) {N m : ℕ} (hm : m ≤ N)
    (hQ : ∀ c : Fin d, 1 ≤ Q c) (hdeg : ∀ c : Fin d, m + N ≤ 2 * Q c - 1)
    (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d)) {R Tref T : ℝ} (hR : 0 < R) (hTref : 0 < Tref)
    (mIdx : Fin m → Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ :=
      fun n idx ↦ hermiteCoeffFromMoments (eqMomentTensor d ρ u R T) n idx (R * Tref)
    ∑ qIdx : (c : Fin d) → Fin (Q c),
        (∏ j : Fin m, (scaledGaussHermiteVel Q (R * Tref) qIdx) (mIdx j)) *
          gradHermiteExpansion N a (R * Tref) (tensorGHWeight Q qIdx)
            (scaledGaussHermiteVel Q (R * Tref) qIdx) =
      eqMomentTensor d ρ u R T m mIdx :=
  gradHermiteExpansion_moment_exact Q hm hQ hdeg (mul_pos hR hTref)
    (isSymmetricMoments_eqMomentTensor d ρ u R T N) mIdx

/-- Specialization of discrete Grad--Hermite moment exactness to `gEq` under either split. -/
theorem gEq_gradHermiteExpansion_moment_exact (split : EnergySplit) {d : ℕ} (Q : Fin d → ℕ)
    {N m : ℕ} (hm : m ≤ N) (hQ : ∀ c : Fin d, 1 ≤ Q c)
    (hdeg : ∀ c : Fin d, m + N ≤ 2 * Q c - 1) (ρ : ℝ) (u : EuclideanSpace ℝ (Fin d))
    {R Tref : ℝ} (hR : 0 < R) (Cᵥ T : ℝ) (hTref : 0 < Tref) (mIdx : Fin m → Fin d) :
    let a : (n : ℕ) → (Fin n → Fin d) → ℝ :=
      fun n idx ↦ hermiteCoeffFromMoments (gEqMomentTensor split d ρ u R Cᵥ T) n idx (R * Tref)
    ∑ qIdx : (c : Fin d) → Fin (Q c),
        (∏ j : Fin m, (scaledGaussHermiteVel Q (R * Tref) qIdx) (mIdx j)) *
          gradHermiteExpansion N a (R * Tref) (tensorGHWeight Q qIdx)
            (scaledGaussHermiteVel Q (R * Tref) qIdx) =
      gEqMomentTensor split d ρ u R Cᵥ T m mIdx :=
  gradHermiteExpansion_moment_exact Q hm hQ hdeg (mul_pos hR hTref)
    (isSymmetricMoments_gEqMomentTensor split d ρ u R Cᵥ T N) mIdx

end Papers.arxiv_2510_04197
