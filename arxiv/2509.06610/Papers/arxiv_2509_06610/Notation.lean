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

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Preliminaries, Velocity Moments, and Fokker–Planck Operators

Section 2 (`\label{sec:pre}`, `\label{subsec:notation}`, `\label{subsec:review-fp}`) and
Monte Carlo moment notation (`\label{subsection:stochastic-moments}`) of
Montanaro–Netterdon–Torrilhon–Gorji (`arXiv:2509.06610`, staged 2025-09-08 preprint).

## Main declarations

- **Multi-indices & monomials**: `multiIndexSet`, `evenCeilDegree`, `stabExponent`, `monomial3`,
  `augmentedIndex`, `radialEvenPoly`.
- **Distributions, moments & macroscopic fields**: `IsVelocityProbDensity`, `velPairing`,
  `velMoment`, `gasDensity`, `meanVel`, `fluctVel`, `centralMomentAt`, `centralMoment`,
  `thetaParam`, `gasTemp`, `scalarPressure`, `pressureTensor`, `stressTensor`, `heatFlux`,
  `gasViscosity`, `mcCellParticles`, `mcCondExpectation`.
- **Operators & witnesses**: `coordPartial`, `vecDiv`, `vecLaplacian`, `fpOperator`,
  `linearFpDrift`, `linearFpDiff`, `cubicFpDrift`, `IsWeaklyConsistent`, `stdGaussian3D`.

## Source correspondence (`main.tex`)

- `\label{subsec:notation}` (`120–165`), `subsec:general-formulation` (`294`),
  `subsec:linear-system` (`381`): `multiIndexSet`, `evenCeilDegree`, `stabExponent`, `monomial3`,
  `monomial3_eval`, `augmentedIndex`, `card_augmentedIndex`, `radialEvenPoly`,
  `eval_radialEvenPoly`, `IsVelocityProbDensity`, `velPairing`, `velMoment`, `centralMomentAt`,
  `centralMoment`, `mcCellParticles`, `mcCondExpectation` (Eq. (3)).
- `\label{subsec:review-fp}` (`166–219`), `\label{subsection:stochastic-moments}` (`760–766`):
  `gasDensity`, `meanVel`, `fluctVel`, `thetaParam`, `gasTemp`, `scalarPressure`,
  `scalarPressure_eq_gasDensity_mul_thetaParam`, `pressureTensor`, `stressTensor`,
  `trace_stressTensor_eq_zero`, `heatFlux`, `gasViscosity`.
- `\label{eq:fp}` (`180`), `\label{subsec:linear-fp}` (`184–198`), `\label{subsec:nonlinear-fp}`
  (`199–213`): `coordPartial`, `vecDiv`, `vecLaplacian`, `fpOperator`, `linearFpDrift`,
  `linearFpDiff`, `cubicFpDrift`, `IsWeaklyConsistent`.
-/

public section

namespace Papers.arxiv_2509_06610

open MeasureTheory Real

/-! ### 1. Multi-index sets, augmented indices, and velocity monomials -/

section MultiIndices

/-- Bounded multi-index set $I_r^n = \{\alpha \in \mathbb{N}^n \mid \sum_i \alpha_i \le r\}$. -/
def multiIndexSet (n r : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset fun _ : Fin n ↦ Finset.range (r + 1)).filter fun α ↦ ∑ i, α i ≤ r
theorem multiIndexSet_def (n r : ℕ) : multiIndexSet n r =
    (Fintype.piFinset fun _ : Fin n ↦ Finset.range (r + 1)).filter fun α ↦ ∑ i, α i ≤ r := by rfl
@[simp, grind =] theorem mem_multiIndexSet (n r : ℕ) (α : Fin n → ℕ) :
    α ∈ multiIndexSet n r ↔ ∑ i, α i ≤ r := by
  simp only [multiIndexSet_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  exact fun hα i ↦ Nat.lt_succ_of_le
    ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hα)
/-- The zero multi-index belongs to `multiIndexSet n r`. -/
theorem zero_mem_multiIndexSet (n r : ℕ) : (0 : Fin n → ℕ) ∈ multiIndexSet n r := by simp
/-- Monotonicity of `multiIndexSet n r` in `r`. -/
theorem multiIndexSet_mono {n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    multiIndexSet n r₁ ⊆ multiIndexSet n r₂ :=
  fun _ hα ↦ (mem_multiIndexSet n r₂ _).mpr (((mem_multiIndexSet n r₁ _).mp hα).trans hr)

/-- Smallest even integer strictly larger than `r`: $2k = r + 2 - (r \bmod 2)$. -/
def evenCeilDegree (r : ℕ) : ℕ := r + 2 - r % 2
theorem evenCeilDegree_def (r : ℕ) : evenCeilDegree r = r + 2 - r % 2 := by rfl
/-- `evenCeilDegree r` is even. -/
theorem even_evenCeilDegree (r : ℕ) : Even (evenCeilDegree r) := by
  rw [evenCeilDegree_def, Nat.even_iff]; omega
/-- `evenCeilDegree r` is strictly greater than `r`. -/
theorem lt_evenCeilDegree (r : ℕ) : r < evenCeilDegree r := by rw [evenCeilDegree_def]; omega
/-- `evenCeilDegree r` is at most `r + 2`. -/
theorem evenCeilDegree_le (r : ℕ) : evenCeilDegree r ≤ r + 2 := by rw [evenCeilDegree_def]; omega

/-- Stabilization exponent $d = 2k + 2 = \mathrm{evenCeilDegree}(r) + 2$. -/
def stabExponent (r : ℕ) : ℕ := evenCeilDegree r + 2
theorem stabExponent_def (r : ℕ) : stabExponent r = evenCeilDegree r + 2 := by rfl
/-- `stabExponent r` is even. -/
theorem even_stabExponent (r : ℕ) : Even (stabExponent r) := (even_evenCeilDegree r).add even_two
/-- `stabExponent r` is strictly greater than `evenCeilDegree r`. -/
theorem evenCeilDegree_lt_stabExponent (r : ℕ) : evenCeilDegree r < stabExponent r := by
  rw [stabExponent_def]; omega

/-- Three-variable velocity monomial `v^α` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def monomial3 (α : Fin 3 → ℕ) : MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1
theorem monomial3_def (α : Fin 3 → ℕ) :
    monomial3 α = MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm α) 1 := by rfl
/-- Evaluating `monomial3 α` at `v : Fin 3 → ℝ` yields `∏ i, v i ^ α i`. -/
@[simp, grind =] theorem monomial3_eval (v : Fin 3 → ℝ) (α : Fin 3 → ℕ) :
    MvPolynomial.eval v (monomial3 α) = ∏ i : Fin 3, v i ^ α i := by
  rw [monomial3_def, MvPolynomial.eval_monomial, one_mul,
    Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
/-- Total degree of `monomial3 α` equals `∑ i, α i`. -/
theorem totalDegree_monomial3 (α : Fin 3 → ℕ) : (monomial3 α).totalDegree = ∑ i : Fin 3, α i := by
  rw [monomial3_def, MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : ℝ) ≠ 0),
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]

/-- Augmented index type `\hat{I}_{2k}^3 = I_r^3 ⊕ Unit`, with `Sum.inr ()` for `‖v'‖^{2k}`. -/
abbrev augmentedIndex (r : ℕ) := multiIndexSet 3 r ⊕ Unit
/-- The cardinality of `augmentedIndex r` equals `(multiIndexSet 3 r).card + 1`. -/
theorem card_augmentedIndex (r : ℕ) :
    Fintype.card (augmentedIndex r) = (multiIndexSet 3 r).card + 1 := by simp

/-- Even radial velocity polynomial `(X₀² + X₁² + X₂²) ^ k` in `MvPolynomial (Fin 3) ℝ`. -/
noncomputable def radialEvenPoly (k : ℕ) : MvPolynomial (Fin 3) ℝ :=
  (∑ i : Fin 3, MvPolynomial.X i ^ 2) ^ k
theorem radialEvenPoly_def (k : ℕ) :
    radialEvenPoly k = (∑ i : Fin 3, MvPolynomial.X i ^ 2) ^ k := by rfl
theorem eval_radialEvenPoly_fun (v : Fin 3 → ℝ) (k : ℕ) :
    MvPolynomial.eval v (radialEvenPoly k) = (∑ i : Fin 3, v i ^ 2) ^ k := by
  simp [radialEvenPoly_def]
/-- Evaluating `radialEvenPoly k` at `v : EuclideanSpace ℝ (Fin 3)` yields `‖v‖ ^ (2 * k)`. -/
@[simp, grind =] theorem eval_radialEvenPoly (v : EuclideanSpace ℝ (Fin 3)) (k : ℕ) :
    MvPolynomial.eval (v : Fin 3 → ℝ) (radialEvenPoly k) = ‖v‖ ^ (2 * k) := by
  rw [eval_radialEvenPoly_fun, ← EuclideanSpace.real_norm_sq_eq, pow_mul]

end MultiIndices

/-! ### 2. Velocity distributions, moments, and macroscopic gas quantities -/

section MomentsAndMacroscopic

/-- Predicate characterizing a velocity probability density `fHat ∈ Δ(ℝ³)`. -/
def IsVelocityProbDensity (fHat : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  Measurable fHat ∧ (∀ v, 0 ≤ fHat v) ∧ ∫ v, fHat v = 1
@[simp, grind =] theorem isVelocityProbDensity_iff (fHat : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsVelocityProbDensity fHat ↔ Measurable fHat ∧ (∀ v, 0 ≤ fHat v) ∧ ∫ v, fHat v = 1 :=
  Iff.rfl
/-- A velocity probability density is measurable. -/
theorem IsVelocityProbDensity.measurable {fHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsVelocityProbDensity fHat) : Measurable fHat := hf.1
/-- A velocity probability density is everywhere nonnegative. -/
theorem IsVelocityProbDensity.nonneg {fHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsVelocityProbDensity fHat) (v : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ fHat v := hf.2.1 v
/-- A velocity probability density integrates to `1` over `ℝ³`. -/
theorem IsVelocityProbDensity.integral_eq_one {fHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsVelocityProbDensity fHat) : ∫ v, fHat v = 1 := hf.2.2
/-- A velocity probability density is integrable over `ℝ³`. -/
theorem IsVelocityProbDensity.integrable {fHat : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsVelocityProbDensity fHat) : Integrable fHat := by
  by_contra hnot; have h0 : ∫ v, fHat v = 0 := integral_undef hnot; linarith [hf.2.2]

/-- Velocity-space `L²(ℝ³)` pairing `⟨p, q⟩ = ∫ v, p v * q v`. -/
noncomputable def velPairing (p q : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := ∫ v, p v * q v
theorem velPairing_def (p q : EuclideanSpace ℝ (Fin 3) → ℝ) : velPairing p q = ∫ v, p v * q v := by
  rfl
/-- Symmetry of `velPairing`. -/
theorem velPairing_comm (p q : EuclideanSpace ℝ (Fin 3) → ℝ) : velPairing p q = velPairing q p := by
  simp only [velPairing_def, mul_comm]

/-- Raw velocity moment `m_α^{(p)}(f) = ∫ v, (∏ i, v_i^{α_i}) * ‖v‖^p * f v`. -/
noncomputable def velMoment (α : Fin 3 → ℕ) (p : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (∏ i : Fin 3, v i ^ α i) * ‖v‖ ^ p * f v
theorem velMoment_def (α : Fin 3 → ℕ) (p : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    velMoment α p f = ∫ v, (∏ i : Fin 3, v i ^ α i) * ‖v‖ ^ p * f v := by rfl

/-- Gas mass density `ρ = ∫ v, f v`. -/
noncomputable def gasDensity (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := ∫ v, f v
theorem gasDensity_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) : gasDensity f = ∫ v, f v := by rfl
/-- Scaling a velocity probability density by `ρ` yields gas density `ρ`. -/
theorem gasDensity_const_mul_of_isVelocityProbDensity (ρ : ℝ)
    {fHat : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : IsVelocityProbDensity fHat) :
    gasDensity (fun v ↦ ρ * fHat v) = ρ := by
  rw [gasDensity_def, integral_const_mul, hf.2.2, mul_one]

/-- Mean velocity `U = ρ⁻¹ • ∫ v, f v • v`. -/
noncomputable def meanVel (f : EuclideanSpace ℝ (Fin 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (gasDensity f)⁻¹ • ∫ v, f v • v
theorem meanVel_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    meanVel f = (gasDensity f)⁻¹ • ∫ v, f v • v := by rfl
/-- Componentwise formula `U_i = m_{e_i}^{(0)} / ρ` under integrability of `v ↦ f v • v`. -/
theorem meanVel_apply {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : Integrable (fun v ↦ f v • v)) (i : Fin 3) :
    meanVel f i = velMoment (Pi.single i 1) 0 f / gasDensity f := by
  have hproj : (∫ v, f v • v) i = ∫ v, (f v • v) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hf).symm
  rw [meanVel_def, PiLp.smul_apply, smul_eq_mul, hproj, div_eq_inv_mul]
  congr 1; simp only [velMoment_def, pow_zero, mul_one]; congr 1; funext v
  have hprod : ∏ j : Fin 3, v j ^ (Pi.single i (1 : ℕ) j) = v i := by
    rw [Finset.prod_eq_single i]; · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod, PiLp.smul_apply, smul_eq_mul, mul_comm]
/-- Scaling `f` by a nonzero constant preserves `meanVel f`. -/
theorem meanVel_const_mul {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    meanVel (fun v ↦ c * f v) = meanVel f := by
  simp only [meanVel_def, gasDensity_def, integral_const_mul]
  rw [show (∫ v, (c * f v) • v) = c • ∫ v, f v • v from by
    simp_rw [mul_smul]; exact integral_smul c (fun v ↦ f v • v), smul_smul, mul_inv_rev,
    mul_assoc (∫ v, f v)⁻¹ c⁻¹ c, inv_mul_cancel₀ hc, mul_one]

/-- Fluctuating velocity `v' = v - U`. -/
def fluctVel (U v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := v - U
theorem fluctVel_def (U v : EuclideanSpace ℝ (Fin 3)) : fluctVel U v = v - U := by rfl
@[simp, grind =] theorem fluctVel_apply (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    fluctVel U v i = v i - U i := by rfl
@[simp, grind =] theorem fluctVel_zero (v : EuclideanSpace ℝ (Fin 3)) : fluctVel 0 v = v :=
  sub_zero v
@[simp, grind =] theorem fluctVel_self (v : EuclideanSpace ℝ (Fin 3)) : fluctVel v v = 0 :=
  sub_self v
/-- Velocity-weighted integral of `fluctVel (meanVel f)` vanishes when `gasDensity f ≠ 0`. -/
theorem integral_fluctVel_smul_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : gasDensity f ≠ 0) (hf : Integrable f) (hfv : Integrable (fun v ↦ f v • v)) :
    ∫ v, f v • fluctVel (meanVel f) v = 0 := by
  rw [show (fun v ↦ f v • fluctVel (meanVel f) v) = fun v ↦ f v • v - f v • meanVel f from
    funext fun v ↦ smul_sub (f v) v (meanVel f), integral_sub hfv (hf.smul_const (meanVel f)),
    integral_smul_const, meanVel_def, smul_smul, ← gasDensity_def, mul_inv_cancel₀ hρ, one_smul,
    sub_self]

/-- Central moment at explicit center `U`: `∫ v, (∏ i, (v - U)_i^{α_i}) * ‖v - U‖^p * f v`. -/
noncomputable def centralMomentAt (U : EuclideanSpace ℝ (Fin 3)) (α : Fin 3 → ℕ) (p : ℕ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (∏ i : Fin 3, (v - U) i ^ α i) * ‖v - U‖ ^ p * f v
theorem centralMomentAt_def (U : EuclideanSpace ℝ (Fin 3)) (α : Fin 3 → ℕ) (p : ℕ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    centralMomentAt U α p f = ∫ v, (∏ i : Fin 3, (v - U) i ^ α i) * ‖v - U‖ ^ p * f v := by rfl
@[simp, grind =] theorem centralMomentAt_zero (α : Fin 3 → ℕ) (p : ℕ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    centralMomentAt 0 α p f = velMoment α p f := by simp [centralMomentAt_def, velMoment_def]

/-- Central moment around `meanVel f`: `\tilde{m}_α^{(p)}(f)`. -/
noncomputable def centralMoment (α : Fin 3 → ℕ) (p : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  ∫ v, (∏ i : Fin 3, (v - meanVel f) i ^ α i) * ‖v - meanVel f‖ ^ p * f v
theorem centralMoment_def (α : Fin 3 → ℕ) (p : ℕ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    centralMoment α p f =
      ∫ v, (∏ i : Fin 3, (v - meanVel f) i ^ α i) * ‖v - meanVel f‖ ^ p * f v := by rfl
theorem centralMoment_eq_centralMomentAt (α : Fin 3 → ℕ) (p : ℕ)
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) : centralMoment α p f = centralMomentAt (meanVel f) α p f :=
  by rfl

/-- Scaled temperature parameter `θ = (∫ v, ‖v - U‖² f(v)) / (3 ρ)`. -/
noncomputable def thetaParam (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ v, ‖v - meanVel f‖ ^ 2 * f v) / (3 * gasDensity f)
theorem thetaParam_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    thetaParam f = (∫ v, ‖v - meanVel f‖ ^ 2 * f v) / (3 * gasDensity f) := by rfl

/-- Gas temperature `T = m θ / k_B`. -/
noncomputable def gasTemp (kB m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ := m * thetaParam f / kB
theorem gasTemp_def (kB m : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    gasTemp kB m f = m * thetaParam f / kB := by rfl
/-- Relation `T = \tilde{m}_0^{(2)} / (3 n k_B)` when `ρ = n m`. -/
theorem gasTemp_eq_centralMoment {kB m n : ℝ} (hm : m ≠ 0) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (hρ : gasDensity f = n * m) : gasTemp kB m f = centralMoment 0 2 f / (3 * n * kB) := by
  rw [gasTemp_def, thetaParam_def, centralMoment_def, hρ]
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul]
  by_cases hn : n = 0; · simp [hn]
  · by_cases hk : kB = 0; · simp [hk]
    · field_simp

/-- Scalar pressure `p = (∫ v, ‖v - U‖² f(v)) / 3`. -/
noncomputable def scalarPressure (f : EuclideanSpace ℝ (Fin 3) → ℝ) : ℝ :=
  (∫ v, ‖v - meanVel f‖ ^ 2 * f v) / 3
theorem scalarPressure_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    scalarPressure f = (∫ v, ‖v - meanVel f‖ ^ 2 * f v) / 3 := by rfl
/-- Ideal-gas identity `p = ρ θ` guarded by `gasDensity f ≠ 0`. -/
theorem scalarPressure_eq_gasDensity_mul_thetaParam {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hρ : gasDensity f ≠ 0) : scalarPressure f = gasDensity f * thetaParam f := by
  rw [scalarPressure_def, thetaParam_def]; field_simp

/-- Pressure tensor `Π_{ij} = ∫ v, (v - U)_i (v - U)_j f(v)`. -/
noncomputable def pressureTensor (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) : ℝ :=
  ∫ v, (v - meanVel f) i * (v - meanVel f) j * f v
theorem pressureTensor_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) :
    pressureTensor f i j = ∫ v, (v - meanVel f) i * (v - meanVel f) j * f v := by rfl
/-- Symmetry of the pressure tensor `Π_{ij} = Π_{ji}`. -/
theorem pressureTensor_symm (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) :
    pressureTensor f i j = pressureTensor f j i := by
  simp only [pressureTensor_def]; congr 1; funext v; ring
/-- Trace of `pressureTensor` equals `3 * scalarPressure f` under diagonal integrability. -/
theorem trace_pressureTensor_eq_three_mul_scalarPressure {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ i : Fin 3, Integrable (fun v ↦ (v - meanVel f) i * (v - meanVel f) i * f v)) :
    ∑ i : Fin 3, pressureTensor f i i = 3 * scalarPressure f := by
  simp only [pressureTensor_def, scalarPressure_def]
  rw [← integral_finsetSum Finset.univ (fun i _ ↦ hf i), mul_div_cancel₀ _ (by norm_num)]
  congr 1; funext v
  rw [← Finset.sum_mul, show ∑ i : Fin 3, (v - meanVel f) i * (v - meanVel f) i =
    ‖v - meanVel f‖ ^ 2 by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]]

/-- Traceless deviatoric stress tensor `σ_{ij} = Π_{ij} - p δ_{ij}`. -/
noncomputable def stressTensor (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) : ℝ :=
  pressureTensor f i j - (if i = j then scalarPressure f else 0)
theorem stressTensor_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) :
    stressTensor f i j = pressureTensor f i j - (if i = j then scalarPressure f else 0) := by rfl
/-- Symmetry of the stress tensor `σ_{ij} = σ_{ji}`. -/
theorem stressTensor_symm (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i j : Fin 3) :
    stressTensor f i j = stressTensor f j i := by
  simp only [stressTensor_def, pressureTensor_symm, eq_comm]
/-- The stress tensor is traceless (`∑ i, σ_{ii} = 0`) under diagonal integrability. -/
theorem trace_stressTensor_eq_zero {f : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : ∀ i : Fin 3, Integrable (fun v ↦ (v - meanVel f) i * (v - meanVel f) i * f v)) :
    ∑ i : Fin 3, stressTensor f i i = 0 := by
  simp only [stressTensor_def, ↓reduceIte, Finset.sum_sub_distrib,
    trace_pressureTensor_eq_three_mul_scalarPressure hf, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, sub_self]

/-- Heat-flux vector `q_i = (∫ v, (v - U)_i ‖v - U‖² f(v)) / 2`. -/
noncomputable def heatFlux (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) : ℝ :=
  (∫ v, (v - meanVel f) i * ‖v - meanVel f‖ ^ 2 * f v) / 2
theorem heatFlux_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) :
    heatFlux f i = (∫ v, (v - meanVel f) i * ‖v - meanVel f‖ ^ 2 * f v) / 2 := by rfl
/-- `heatFlux f i` expressed as `centralMoment (Pi.single i 1) 2 f / 2`. -/
theorem heatFlux_eq_centralMoment (f : EuclideanSpace ℝ (Fin 3) → ℝ) (i : Fin 3) :
    heatFlux f i = centralMoment (Pi.single i 1) 2 f / 2 := by
  simp only [heatFlux_def, centralMoment_def]; congr 1; congr 1; funext v
  have hprod : ∏ j : Fin 3, (v - meanVel f) j ^ (Pi.single i (1 : ℕ) j) = (v - meanVel f) i := by
    rw [Finset.prod_eq_single i]; · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hprod]

/-- Gas viscosity power law `μ = μ₀ (T / T₀)^ω`. -/
noncomputable def gasViscosity (μ₀ T₀ ω T : ℝ) : ℝ := μ₀ * (T / T₀) ^ ω
theorem gasViscosity_def (μ₀ T₀ ω T : ℝ) : gasViscosity μ₀ T₀ ω T = μ₀ * (T / T₀) ^ ω := by rfl
/-- Positivity of `gasViscosity` under positive reference viscosity and temperatures. -/
theorem gasViscosity_pos {μ₀ T₀ T : ℝ} (hμ : 0 < μ₀) (hT₀ : 0 < T₀) (hT : 0 < T) (ω : ℝ) :
    0 < gasViscosity μ₀ T₀ ω T := mul_pos hμ (Real.rpow_pos_of_pos (div_pos hT hT₀) ω)
/-- At `T = T₀ ≠ 0`, `gasViscosity μ₀ T₀ ω T₀ = μ₀`. -/
theorem gasViscosity_at_ref {μ₀ T₀ : ℝ} (hT₀ : T₀ ≠ 0) (ω : ℝ) :
    gasViscosity μ₀ T₀ ω T₀ = μ₀ := by rw [gasViscosity_def, div_self hT₀, Real.one_rpow, mul_one]

/-- Finset of particle indices `i : Fin N` residing in the spatial cell `S`. -/
noncomputable def mcCellParticles {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) : Finset (Fin N) := by
  classical exact Finset.univ.filter fun i ↦ X i ∈ S
theorem mcCellParticles_def {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) :
    mcCellParticles X S = by classical exact Finset.univ.filter fun i ↦ X i ∈ S := by rfl
@[simp, grind =] theorem mem_mcCellParticles {N : ℕ} (X : Fin N → EuclideanSpace ℝ (Fin 3))
    (S : Set (EuclideanSpace ℝ (Fin 3))) (i : Fin N) :
    i ∈ mcCellParticles X S ↔ X i ∈ S := by classical simp [mcCellParticles_def]

/-- Cell-wise Monte Carlo conditional expectation (Eq. (3)):
`\hat{\mathbb{E}}^{(N_S)}[F(M) | X ∈ S] = N_S⁻¹ • ∑_{X^{(i)} ∈ S} F(M^{(i)})`. -/
noncomputable def mcCondExpectation {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X M : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → E) : E :=
  ((mcCellParticles X S).card : ℝ)⁻¹ • ∑ i ∈ mcCellParticles X S, F (M i)
theorem mcCondExpectation_def {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X M : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (F : EuclideanSpace ℝ (Fin 3) → E) : mcCondExpectation X M S F =
      ((mcCellParticles X S).card : ℝ)⁻¹ • ∑ i ∈ mcCellParticles X S, F (M i) := by rfl
/-- On a nonempty cell (`N_S > 0`), `mcCondExpectation` preserves constant observables. -/
theorem mcCondExpectation_const {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {X M : Fin N → EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hne : (mcCellParticles X S).Nonempty) (c : E) :
    mcCondExpectation X M S (fun _ ↦ c) = c := by
  rw [mcCondExpectation_def, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hne)), one_smul]
/-- Additivity of `mcCondExpectation`. -/
theorem mcCondExpectation_add {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X M : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (F G : EuclideanSpace ℝ (Fin 3) → E) : mcCondExpectation X M S (fun v ↦ F v + G v) =
      mcCondExpectation X M S F + mcCondExpectation X M S G := by
  simp only [mcCondExpectation_def, Finset.sum_add_distrib, smul_add]
/-- Scalar homogeneity of `mcCondExpectation`. -/
theorem mcCondExpectation_smul {N : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (X M : Fin N → EuclideanSpace ℝ (Fin 3)) (S : Set (EuclideanSpace ℝ (Fin 3)))
    (a : ℝ) (F : EuclideanSpace ℝ (Fin 3) → E) :
    mcCondExpectation X M S (fun v ↦ a • F v) = a • mcCondExpectation X M S F := by
  simp only [mcCondExpectation_def, ← Finset.smul_sum, smul_comm _ a]
/-- Empirical mean of centered particle velocities vanishes on any nonempty cell. -/
theorem mcCondExpectation_fluct_eq_zero {N : ℕ}
    {X M : Fin N → EuclideanSpace ℝ (Fin 3)} {S : Set (EuclideanSpace ℝ (Fin 3))}
    (hne : (mcCellParticles X S).Nonempty) :
    mcCondExpectation X M S (fun v ↦ v - mcCondExpectation X M S id) = 0 := by
  have hadd := mcCondExpectation_add X M S id (fun _ ↦ -mcCondExpectation X M S id)
  simp only [id_eq, sub_eq_add_neg] at hadd ⊢
  rw [hadd, mcCondExpectation_const hne, add_neg_cancel]

end MomentsAndMacroscopic

/-! ### 3. Differential and Fokker–Planck operators -/

section DifferentialAndFPOperators

/-- Coordinate partial derivative `∂_{v_i} g(v)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def coordPartial (i : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ := fderiv ℝ g v (EuclideanSpace.single i 1)
theorem coordPartial_def (i : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    coordPartial i g = fun v ↦ fderiv ℝ g v (EuclideanSpace.single i 1) := by rfl
@[simp, grind =] theorem coordPartial_apply (i : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i g v = fderiv ℝ g v (EuclideanSpace.single i 1) := by rfl
theorem coordPartial_const (i : Fin 3) (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun _ ↦ c) v = 0 := by simp
theorem coordPartial_neg (i : Fin 3) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : coordPartial i (fun w ↦ -g w) v = -coordPartial i g v := by
  simp
theorem coordPartial_add (i : Fin 3) {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hg₁ : DifferentiableAt ℝ g₁ v)
    (hg₂ : DifferentiableAt ℝ g₂ v) :
    coordPartial i (fun w ↦ g₁ w + g₂ w) v = coordPartial i g₁ v + coordPartial i g₂ v := by
  simp [fderiv_fun_add hg₁ hg₂]
theorem coordPartial_const_mul (i : Fin 3) (c : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun w ↦ c * g w) v = c * coordPartial i g v := by
  rw [coordPartial_apply, show (fun w ↦ c * g w) = c • g from rfl, fderiv_const_smul_field]
  simp [smul_eq_mul]
theorem coordPartial_mul (i : Fin 3) {g₁ g₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {v : EuclideanSpace ℝ (Fin 3)} (hg₁ : DifferentiableAt ℝ g₁ v)
    (hg₂ : DifferentiableAt ℝ g₂ v) : coordPartial i (fun w ↦ g₁ w * g₂ w) v =
      coordPartial i g₁ v * g₂ v + g₁ v * coordPartial i g₂ v := by
  simp only [coordPartial_apply, fderiv_fun_mul hg₁ hg₂, add_apply, smul_apply, smul_eq_mul]; ring
theorem coordPartial_proj (i j : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ w j) v = if j = i then 1 else 0 := by
  rw [coordPartial_apply, show (fun w : EuclideanSpace ℝ (Fin 3) ↦ w j) =
    ⇑(EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) from rfl,
    ContinuousLinearMap.fderiv]; simp [PiLp.single_apply]
theorem coordPartial_norm_sq_sub (i : Fin 3) (U v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun w ↦ ‖w - U‖ ^ 2) v = 2 * (v i - U i) := by
  have hf : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w - U‖ ^ 2)
      (2 • (innerSL ℝ (v - U))) v := ((hasFDerivAt_id v).sub_const U).norm_sq
  rw [coordPartial_apply, hf.fderiv]; simp [EuclideanSpace.inner_single_right]
theorem coordPartial_norm_sq (i : Fin 3) (v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun w ↦ ‖w‖ ^ 2) v = 2 * v i := by simpa using coordPartial_norm_sq_sub i 0 v
private lemma coordPartial_sub_const_self (i : Fin 3) (U v : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w - U) i) v = 1 := by
  have hd : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ w i) v :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt
  rw [show (fun w : EuclideanSpace ℝ (Fin 3) ↦ (w - U) i) = fun w ↦ w i + (-U i) from
    funext fun _ ↦ sub_eq_add_neg _ _, coordPartial_add i hd (differentiableAt_const _),
    coordPartial_proj, coordPartial_const]; simp

/-- Velocity divergence `∇_v · F(v) = ∑ i, ∂_{v_i} F_i(v)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vecDiv (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i : Fin 3, coordPartial i (fun w ↦ F w i) v
theorem vecDiv_def (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) :
    vecDiv F = fun v ↦ ∑ i : Fin 3, coordPartial i (fun w ↦ F w i) v := by rfl
@[simp, grind =] theorem vecDiv_apply (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv F v = ∑ i : Fin 3, coordPartial i (fun w ↦ F w i) v := by rfl
theorem vecDiv_const (c : EuclideanSpace ℝ (Fin 3)) (v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (fun _ ↦ c) v = 0 := by simp
theorem vecDiv_const_smul (c : ℝ) (F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) : vecDiv (fun w ↦ c • F w) v = c * vecDiv F v := by
  simp only [vecDiv_apply, PiLp.smul_apply, smul_eq_mul, coordPartial_const_mul, Finset.mul_sum]
/-- Product rule for `vecDiv (fun w ↦ g w • F w)` under pointwise differentiability. -/
theorem vecDiv_smul {g : EuclideanSpace ℝ (Fin 3) → ℝ}
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {v : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g v) (hF : DifferentiableAt ℝ F v) :
    vecDiv (fun w ↦ g w • F w) v =
      (∑ i : Fin 3, coordPartial i g v * F v i) + g v * vecDiv F v := by
  simp only [vecDiv_apply, PiLp.smul_apply, smul_eq_mul]
  have hterm : ∀ i : Fin 3, coordPartial i (fun w ↦ g w * F w i) v =
      coordPartial i g v * F v i + g v * coordPartial i (fun w ↦ F w i) v := fun i ↦
    coordPartial_mul i hg ((EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp v hF)
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
/-- Divergence of the shifted velocity `w ↦ w - U` is `3`. -/
theorem vecDiv_sub_const (U v : EuclideanSpace ℝ (Fin 3)) : vecDiv (fun w ↦ w - U) v = 3 := by
  rw [vecDiv_apply]; simp_rw [coordPartial_sub_const_self]; norm_num

/-- Velocity Laplacian `Δ_{v,v} g(v) = ∑ i, ∂_{v_i} ∂_{v_i} g(v)` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def vecLaplacian (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : ℝ := ∑ i : Fin 3, coordPartial i (coordPartial i g) v
theorem vecLaplacian_def (g : EuclideanSpace ℝ (Fin 3) → ℝ) :
    vecLaplacian g = fun v ↦ ∑ i : Fin 3, coordPartial i (coordPartial i g) v := by rfl
@[simp, grind =] theorem vecLaplacian_apply (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    vecLaplacian g v = ∑ i : Fin 3, coordPartial i (coordPartial i g) v := by rfl
theorem vecLaplacian_const (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    vecLaplacian (fun _ ↦ c) v = 0 := by
  simp [vecLaplacian_apply, show ∀ i : Fin 3, coordPartial i (fun _ ↦ c) = fun _ ↦ 0 from
    fun i ↦ funext fun w ↦ coordPartial_const i c w]
theorem vecLaplacian_const_mul (c : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : vecLaplacian (fun w ↦ c * g w) v = c * vecLaplacian g v := by
  simp only [vecLaplacian_apply, show ∀ i : Fin 3, coordPartial i (fun w ↦ c * g w) =
    fun w ↦ c * coordPartial i g w from fun i ↦ funext fun w ↦ coordPartial_const_mul i c g w,
    coordPartial_const_mul, Finset.mul_sum]
/-- Laplacian of `w ↦ ‖w - U‖²` is `6`. -/
theorem vecLaplacian_norm_sq_sub (U v : EuclideanSpace ℝ (Fin 3)) :
    vecLaplacian (fun w ↦ ‖w - U‖ ^ 2) v = 6 := by
  rw [vecLaplacian_apply]; simp_rw [show ∀ i : Fin 3, coordPartial i (fun w ↦ ‖w - U‖ ^ 2) =
    fun w ↦ 2 * (w - U) i from fun i ↦ funext fun w ↦ coordPartial_norm_sq_sub i U w,
    coordPartial_const_mul, coordPartial_sub_const_self]; norm_num

/-- General Fokker–Planck operator (Eq. (6)): `S^{FP}[f] = -∇_v · (f A) + Δ_{v,v} (D f)`. -/
noncomputable def fpOperator (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  -vecDiv (fun w ↦ f w • A w) v + vecLaplacian (fun w ↦ D w * f w) v
theorem fpOperator_def (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D f : EuclideanSpace ℝ (Fin 3) → ℝ) : fpOperator A D f =
      fun v ↦ -vecDiv (fun w ↦ f w • A w) v + vecLaplacian (fun w ↦ D w * f w) v := by rfl
@[simp, grind =] theorem fpOperator_apply (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fpOperator A D f v = -vecDiv (fun w ↦ f w • A w) v + vecLaplacian (fun w ↦ D w * f w) v := by
  rfl
/-- Constant diffusion factors out of the Laplacian in `fpOperator`. -/
theorem fpOperator_const_diff (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (d : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    fpOperator A (fun _ ↦ d) f v = -vecDiv (fun w ↦ f w • A w) v + d * vecLaplacian f v := by
  rw [fpOperator_apply, vecLaplacian_const_mul]

/-- Linear-drift Fokker–Planck drift functional (Eq. (7a)): `A[f](v) = -τ⁻¹ • (v - U)`. -/
noncomputable def linearFpDrift (τ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := -(τ⁻¹) • (v - U)
theorem linearFpDrift_def (τ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    linearFpDrift τ U v = -(τ⁻¹) • (v - U) := by rfl
@[simp, grind =] theorem linearFpDrift_apply (τ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    linearFpDrift τ U v i = -(τ⁻¹) * (v i - U i) := by rfl
/-- Divergence of `linearFpDrift τ U` equals `-3 * τ⁻¹`. -/
theorem vecDiv_linearFpDrift (τ : ℝ) (U v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (linearFpDrift τ U) v = -3 * τ⁻¹ := by
  rw [show linearFpDrift τ U = fun w ↦ (-(τ⁻¹)) • (w - U) from rfl, vecDiv_const_smul,
    vecDiv_sub_const]; ring

/-- Linear/cubic Fokker–Planck scalar diffusion functional (Eq. (7b)): `D[f] = θ / τ`. -/
noncomputable def linearFpDiff (f : EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) : ℝ := thetaParam f / τ
theorem linearFpDiff_def (f : EuclideanSpace ℝ (Fin 3) → ℝ) (τ : ℝ) :
    linearFpDiff f τ = thetaParam f / τ := by rfl

/-- Cubic-drift Fokker–Planck drift functional (Eq. (8), `main.tex:206`), with `q_i = heatFlux f i`
and `v' = v - meanVel f`. -/
noncomputable def cubicFpDrift (τ Λ : ℝ) (c : Matrix (Fin 3) (Fin 3) ℝ)
    (γ : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦ -(τ⁻¹) * (v - meanVel f) i +
    (∑ j : Fin 3, c i j * (v - meanVel f) j) + γ i * (‖v - meanVel f‖ ^ 2 - 3 * thetaParam f) +
    Λ * ((v - meanVel f) i * ‖v - meanVel f‖ ^ 2 - 2 * heatFlux f i / gasDensity f)
theorem cubicFpDrift_def (τ Λ : ℝ) (c : Matrix (Fin 3) (Fin 3) ℝ) (γ : EuclideanSpace ℝ (Fin 3))
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    cubicFpDrift τ Λ c γ f v = WithLp.toLp 2 fun i : Fin 3 ↦ -(τ⁻¹) * (v - meanVel f) i +
      (∑ j : Fin 3, c i j * (v - meanVel f) j) + γ i * (‖v - meanVel f‖ ^ 2 - 3 * thetaParam f) +
      Λ * ((v - meanVel f) i * ‖v - meanVel f‖ ^ 2 - 2 * heatFlux f i / gasDensity f) := by rfl
@[simp, grind =] theorem cubicFpDrift_apply (τ Λ : ℝ) (c : Matrix (Fin 3) (Fin 3) ℝ)
    (γ : EuclideanSpace ℝ (Fin 3)) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : cubicFpDrift τ Λ c γ f v i =
      -(τ⁻¹) * (v - meanVel f) i + (∑ j : Fin 3, c i j * (v - meanVel f) j) +
        γ i * (‖v - meanVel f‖ ^ 2 - 3 * thetaParam f) +
        Λ * ((v - meanVel f) i * ‖v - meanVel f‖ ^ 2 - 2 * heatFlux f i / gasDensity f) := by rfl
/-- Setting `c = 0`, `γ = 0`, and `Λ = 0` reduces `cubicFpDrift` to `linearFpDrift`. -/
theorem cubicFpDrift_zero_coeffs (τ : ℝ) (f : EuclideanSpace ℝ (Fin 3) → ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    cubicFpDrift τ 0 0 0 f v = linearFpDrift τ (meanVel f) v := by ext i; simp

/-- Weak consistency (moment matching, Eq. (9)): `⟨H_α(v'), S^{FP}[f]⟩ = ⟨H_α(v'), sBoltz⟩`
for all `α ∈ I`. -/
def IsWeaklyConsistent (I : Finset (Fin 3 → ℕ)) (H : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D f sBoltz : EuclideanSpace ℝ (Fin 3) → ℝ) : Prop :=
  ∀ α ∈ I, velPairing (fun v ↦ MvPolynomial.eval (fluctVel (meanVel f) v : Fin 3 → ℝ) (H α))
      (fpOperator A D f) =
    velPairing (fun v ↦ MvPolynomial.eval (fluctVel (meanVel f) v : Fin 3 → ℝ) (H α)) sBoltz
@[simp, grind =] theorem isWeaklyConsistent_iff (I : Finset (Fin 3 → ℕ))
    (H : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (D f sBoltz : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsWeaklyConsistent I H A D f sBoltz ↔ ∀ α ∈ I,
      velPairing (fun v ↦ MvPolynomial.eval (fluctVel (meanVel f) v : Fin 3 → ℝ) (H α))
        (fpOperator A D f) =
      velPairing (fun v ↦ MvPolynomial.eval (fluctVel (meanVel f) v : Fin 3 → ℝ) (H α)) sBoltz :=
  Iff.rfl
/-- Any Fokker–Planck operator is weakly consistent with itself. -/
theorem isWeaklyConsistent_self (I : Finset (Fin 3 → ℕ)) (H : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ)
    (A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (D f : EuclideanSpace ℝ (Fin 3) → ℝ) :
    IsWeaklyConsistent I H A D f (fpOperator A D f) := fun _ _ ↦ rfl
/-- Monotonicity of `IsWeaklyConsistent` under shrinking `I`. -/
theorem isWeaklyConsistent_mono {I₁ I₂ : Finset (Fin 3 → ℕ)} (hI : I₁ ⊆ I₂)
    {H : (Fin 3 → ℕ) → MvPolynomial (Fin 3) ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D f sBoltz : EuclideanSpace ℝ (Fin 3) → ℝ} (h : IsWeaklyConsistent I₂ H A D f sBoltz) :
    IsWeaklyConsistent I₁ H A D f sBoltz := fun α hα ↦ h α (hI hα)

end DifferentialAndFPOperators

/-! ### 4. Non-vacuity witnesses, quadratic operator evaluations, and erratum check -/

section Witnesses

/-- Standard 3D isotropic Gaussian velocity density `(2π)^{-3/2} exp (-‖v‖² / 2)`. -/
noncomputable def stdGaussian3D (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖v‖ ^ 2) / 2)
theorem stdGaussian3D_def (v : EuclideanSpace ℝ (Fin 3)) :
    stdGaussian3D v = (2 * Real.pi) ^ (-(3 / 2 : ℝ)) * Real.exp (-(‖v‖ ^ 2) / 2) := by rfl

private lemma integral_odd_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ (Fin 3) → E) (hg : ∀ v, g (-v) = -g v) :
    ∫ v : EuclideanSpace ℝ (Fin 3), g v = 0 := by
  let e := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))
  have hneg : ∫ v, g v = -(∫ v, g v) := calc
    ∫ v, g v = ∫ v, g (e v) :=
      (e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) g).symm
    _ = ∫ v, -(g v) := integral_congr_ae (ae_of_all _ fun v ↦ hg v)
    _ = -(∫ v, g v) := integral_neg g
  have h2 : (2 : ℝ) • ∫ v, g v = 0 := by
    rw [two_smul]; calc (∫ v, g v) + (∫ v, g v) = (∫ v, g v) + -(∫ v, g v) := by rw [← hneg]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- `stdGaussian3D` satisfies `IsVelocityProbDensity`. -/
theorem isVelocityProbDensity_stdGaussian3D : IsVelocityProbDensity stdGaussian3D := by
  refine ⟨(Continuous.measurable (by unfold stdGaussian3D; fun_prop)),
    fun v ↦ by rw [stdGaussian3D_def]; positivity, ?_⟩
  simp_rw [stdGaussian3D_def, integral_const_mul]
  rw [show (fun v : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-(‖v‖ ^ 2) / 2)) =
      fun v ↦ Real.exp (-(1 / 2 : ℝ) * ‖v‖ ^ 2) from funext fun v ↦ by congr 1; ring,
    GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin 3))
      (by norm_num : (0 : ℝ) < 1 / 2), finrank_euclideanSpace_fin,
    show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring,
    show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num,
    ← Real.rpow_add (by positivity : (0 : ℝ) < 2 * Real.pi), neg_add_cancel, Real.rpow_zero]

/-- Negative witness: the zero function is not a velocity probability density. -/
theorem not_isVelocityProbDensity_zero : ¬ IsVelocityProbDensity (fun _ ↦ 0) := by
  intro h; have h1 : ∫ _ : EuclideanSpace ℝ (Fin 3), (0 : ℝ) = 1 := h.2.2; simp at h1

/-- Negative witness: `-stdGaussian3D` is not a velocity probability density. -/
theorem not_isVelocityProbDensity_neg_stdGaussian3D :
    ¬ IsVelocityProbDensity (fun v ↦ -stdGaussian3D v) := by
  intro h; have h0 : 0 ≤ -stdGaussian3D 0 := h.2.1 0
  have hpos : 0 < stdGaussian3D 0 := by rw [stdGaussian3D_def]; positivity
  linarith

/-- Gas density of `stdGaussian3D` is `1`. -/
theorem gasDensity_stdGaussian3D : gasDensity stdGaussian3D = 1 :=
  isVelocityProbDensity_stdGaussian3D.2.2

/-- Mean velocity of `stdGaussian3D` is `0`. -/
theorem meanVel_stdGaussian3D : meanVel stdGaussian3D = 0 := by
  rw [meanVel_def, gasDensity_stdGaussian3D, inv_one, one_smul]
  exact integral_odd_eq_zero _ fun v ↦ by simp [stdGaussian3D_def]

private lemma stdGaussian_eq_withDensity_stdGaussian3D :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) =
      volume.withDensity fun v ↦ ((stdGaussian3D v).toNNReal : ENNReal) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity (ι := Fin 3)]
  refine withDensity_congr_ae (ae_of_all _ fun v ↦ ?_); dsimp only
  conv_lhs =>
    rw [show (2 * Real.pi) ^ (-(Fintype.card (Fin 3) : ℝ) / 2) * Real.exp (-‖v‖ ^ 2 / 2) =
        stdGaussian3D v by simp [stdGaussian3D_def, neg_div],
      ← Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.2.1 v)]
  exact ENNReal.ofReal_coe_nnreal

private lemma memLp_coord_stdGaussian (k : Fin 3) :
    MemLp (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) 2
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) :=
  ProbabilityTheory.IsGaussian.memLp_dual _ (EuclideanSpace.proj k) 2 (by simp)

/-- Pressure tensor of `stdGaussian3D` is the identity matrix `δ_{ij}`. -/
theorem pressureTensor_stdGaussian3D (i j : Fin 3) :
    pressureTensor stdGaussian3D i j = if i = j then 1 else 0 := by
  rw [pressureTensor_def, meanVel_stdGaussian3D]; simp only [sub_zero]
  have hint_eq : ∫ v, v i * v j * stdGaussian3D v =
      ∫ v, v i * v j ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    rw [stdGaussian_eq_withDensity_stdGaussian3D,
      integral_withDensity_eq_integral_smul isVelocityProbDensity_stdGaussian3D.1.real_toNNReal]
    congr 1; funext v; rw [NNReal.smul_def,
      Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.2.1 v), smul_eq_mul, mul_comm]
  have hcov : ProbabilityTheory.covariance (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i)
      (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) =
      ∫ v : EuclideanSpace ℝ (Fin 3), v i * v j
        ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) := by
    rw [ProbabilityTheory.covariance_eq_sub (memLp_coord_stdGaussian i) (memLp_coord_stdGaussian j),
      show ∫ v : EuclideanSpace ℝ (Fin 3), v i
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) = 0 from
        ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj i),
      show ∫ v : EuclideanSpace ℝ (Fin 3), v j
          ∂ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3)) = 0 from
        ProbabilityTheory.integral_strongDual_stdGaussian (EuclideanSpace.proj j)]; simp
  have hproj : ∀ k : Fin 3, (fun v : EuclideanSpace ℝ (Fin 3) ↦ v k) =
      fun v ↦ inner ℝ (EuclideanSpace.single k (1 : ℝ)) v := fun k ↦
    funext fun v ↦ by rw [EuclideanSpace.inner_single_left, map_one, one_mul]
  rw [hint_eq, ← hcov, hproj i, hproj j, ← ProbabilityTheory.covarianceBilin_apply_eq_cov
    ProbabilityTheory.IsGaussian.memLp_two_id, ProbabilityTheory.covarianceBilin_stdGaussian,
    innerSL_apply_apply, EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.single_apply, eq_comm]

/-- Diagonal integrability of kinetic energy components for `stdGaussian3D`. -/
theorem integrable_diag_pressure_stdGaussian3D (i : Fin 3) :
    Integrable (fun v ↦ (v - meanVel stdGaussian3D) i * (v - meanVel stdGaussian3D) i *
      stdGaussian3D v) := by
  rw [meanVel_stdGaussian3D]; simp only [sub_zero]
  have hint_sg : Integrable (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i * v i)
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin 3))) := by
    simpa [sq] using (memLp_coord_stdGaussian i).integrable_sq
  rw [stdGaussian_eq_withDensity_stdGaussian3D, integrable_withDensity_iff_integrable_coe_smul
    isVelocityProbDensity_stdGaussian3D.1.real_toNNReal] at hint_sg
  refine hint_sg.congr (ae_of_all _ fun v ↦ ?_); dsimp only
  rw [Real.coe_toNNReal _ (isVelocityProbDensity_stdGaussian3D.2.1 v), smul_eq_mul, mul_comm]

/-- Scalar pressure of `stdGaussian3D` is `1`. -/
theorem scalarPressure_stdGaussian3D : scalarPressure stdGaussian3D = 1 := by
  have htr := trace_pressureTensor_eq_three_mul_scalarPressure
    integrable_diag_pressure_stdGaussian3D
  simp only [pressureTensor_stdGaussian3D, ↓reduceIte, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_ofNat] at htr; linarith

/-- Temperature parameter `θ` of `stdGaussian3D` is `1`. -/
theorem thetaParam_stdGaussian3D : thetaParam stdGaussian3D = 1 := by
  have h := scalarPressure_eq_gasDensity_mul_thetaParam
    (by rw [gasDensity_stdGaussian3D]; exact one_ne_zero)
  rw [scalarPressure_stdGaussian3D, gasDensity_stdGaussian3D, one_mul] at h; exact h.symm

/-- Stress tensor of `stdGaussian3D` vanishes identically. -/
theorem stressTensor_stdGaussian3D (i j : Fin 3) : stressTensor stdGaussian3D i j = 0 := by
  rw [stressTensor_def, pressureTensor_stdGaussian3D, scalarPressure_stdGaussian3D, sub_self]

/-- Erratum witness (`main.tex:176`): on `stdGaussian3D`, the literal source expression
`Π_{ij} - (1/3) p δ_{ij}` has trace `2 ≠ 0`, whereas `stressTensor` has trace `0`. -/
theorem source_stressTensor_trace_ne_zero :
    (∑ i : Fin 3, (pressureTensor stdGaussian3D i i - (1 / 3 : ℝ) * scalarPressure stdGaussian3D)) =
      2 ∧ ∑ i : Fin 3, stressTensor stdGaussian3D i i = 0 := by
  refine ⟨?_, trace_stressTensor_eq_zero integrable_diag_pressure_stdGaussian3D⟩
  simp only [pressureTensor_stdGaussian3D, ↓reduceIte, scalarPressure_stdGaussian3D, mul_one,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; norm_num

/-- Heat flux of `stdGaussian3D` vanishes by odd symmetry. -/
theorem heatFlux_stdGaussian3D (i : Fin 3) : heatFlux stdGaussian3D i = 0 := by
  rw [heatFlux_def, meanVel_stdGaussian3D, div_eq_zero_iff]
  left; refine integral_odd_eq_zero _ fun v ↦ ?_
  simp only [sub_zero, PiLp.neg_apply, norm_neg, stdGaussian3D_def]; ring

private lemma coordPartial_sq_coord (i j : Fin 3) (a : Fin 3 → ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    coordPartial i (fun z : EuclideanSpace ℝ (Fin 3) ↦ a j * z j ^ 2) w =
      if j = i then 2 * a j * w j else 0 := by
  have hf : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 3) ↦ z j ^ 2)
      ((2 * w j) • (EuclideanSpace.proj (𝕜 := ℝ) j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) w := by
    simpa [pow_one] using (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.pow 2
  rw [coordPartial_const_mul, coordPartial_apply, hf.fderiv]
  simp only [smul_apply, EuclideanSpace.coe_proj, smul_eq_mul, PiLp.single_apply]
  split_ifs <;> ring

/-- Quadratic benchmark for `vecDiv`: `∇_v · (a_i v_i²) = 2 ∑ i, a_i v_i`. -/
theorem vecDiv_quadratic_diag (a : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (fun w ↦ WithLp.toLp 2 fun i : Fin 3 ↦ a i * w i ^ 2) v =
      2 * ∑ i : Fin 3, a i * v i := by
  rw [vecDiv_apply]; simp only [show ∀ i : Fin 3,
    coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ a i * w i ^ 2) v = 2 * a i * v i from
      fun i ↦ by simpa using coordPartial_sq_coord i i a v, mul_assoc, ← Finset.mul_sum]

/-- Quadratic benchmark for `vecLaplacian`: `Δ_{v,v} (∑ j, a_j v_j²) = 2 ∑ j, a_j`. -/
theorem vecLaplacian_quadratic_diag (a : Fin 3 → ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    vecLaplacian (fun w ↦ ∑ j : Fin 3, a j * w j ^ 2) v = 2 * ∑ j : Fin 3, a j := by
  have hsum1 : ∀ i : Fin 3,
      coordPartial i (fun w ↦ ∑ j : Fin 3, a j * w j ^ 2) = fun w ↦ 2 * a i * w i :=
    fun i ↦ funext fun w ↦ by
      have hf : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ ∑ j : Fin 3, a j * z j ^ 2) w =
          ∑ j : Fin 3, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ a j * z j ^ 2) w :=
        fderiv_fun_sum fun j _ ↦
          ((EuclideanSpace.proj (𝕜 := ℝ) j).differentiableAt.pow 2).const_mul _
      rw [coordPartial_apply, hf, sum_apply]
      have hterm : ∀ j : Fin 3, fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦ a j * z j ^ 2) w
          (EuclideanSpace.single i 1) = if j = i then 2 * a j * w j else 0 :=
        fun j ↦ coordPartial_sq_coord i j a w
      simp [hterm]
  rw [vecLaplacian_apply]; simp_rw [hsum1,
    show ∀ i : Fin 3, coordPartial i (fun w : EuclideanSpace ℝ (Fin 3) ↦ 2 * a i * w i) v =
      2 * a i from fun i ↦ by rw [coordPartial_const_mul, coordPartial_proj]; simp,
    ← Finset.mul_sum]

/-- Cubic-radial benchmark for `vecDiv`: `∇_v · (‖v‖² v) = 5 ‖v‖²`. -/
theorem vecDiv_radial_cubic (v : EuclideanSpace ℝ (Fin 3)) :
    vecDiv (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 • w) v = 5 * ‖v‖ ^ 2 := by
  have hg : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2) v :=
    ((hasFDerivAt_id v).norm_sq).differentiableAt
  change vecDiv (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ ^ 2 • id w) v = _
  rw [vecDiv_smul hg differentiableAt_id]
  simp_rw [coordPartial_norm_sq, mul_assoc, ← Finset.mul_sum]
  rw [show (id : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = fun w ↦ w from rfl,
    show vecDiv (fun w : EuclideanSpace ℝ (Fin 3) ↦ w) v = 3 by simpa using vecDiv_sub_const 0 v,
    show ∑ i : Fin 3, v i * v i = ‖v‖ ^ 2 by rw [EuclideanSpace.real_norm_sq_eq]; simp [sq]]
  ring

/-- Negative witness for `IsWeaklyConsistent`: distinct integrals violate consistency on `1`. -/
theorem not_isWeaklyConsistent_of_integral_ne
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {D f sBoltz : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hne : ∫ v, fpOperator A D f v ≠ ∫ v, sBoltz v) :
    ¬ IsWeaklyConsistent {0} (fun _ ↦ (1 : MvPolynomial (Fin 3) ℝ)) A D f sBoltz := by
  intro h; have h0 := h 0 (Finset.mem_singleton_self 0)
  simp only [velPairing_def, map_one, one_mul] at h0; exact hne h0

end Witnesses

end Papers.arxiv_2509_06610
