module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duttatreya, Ipsika Mohanty, Sanjib Dey,
   "Improved coherence time of a non-Hermitian qubit in a $\mathcal{PT}$-symmetric Environment",
   arXiv:2511.09990 (v1), https://arxiv.org/abs/2511.09990v1, DOI:
   https://doi.org/10.1016/j.aop.2025.170298. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09990.QubitSimilarity
public import PaperLib.RingTheory.WeylAlgebra.Presentation
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Multi-Mode Bosonic Bath Hamiltonians and Dyson Similarity

Formalizes the multi-mode bosonic spin-boson Hamiltonians of Sections 2–3 (`NH_open.tex`,
lines 115 and 130–150) of Duttatreya, Mohanty, and Dey (`arXiv:2511.09990v1`), under standard
Lean axioms:

* Multi-mode bosonic ladder operators `aOp`, `aDagOp`, canonical quadratures `posOp`, `momOp`,
  and polynomial Weyl representation `weylPolyRep` on `WeylAlgebra ℂ (Fin M)`.
* Standard spin-boson Hamiltonian of Section 2 (`stdSpinBosonTotal`).
* Section 3 bosonic bath Dyson similarity `bathDysonEquiv` (with exact order-2 finite BCH match
  for generator `K = bathSimilarityGenerator`), Eqs. (7)–(10) (`bathNonHermitianHam`,
  `bathHermitianHam`, `totalHamNH`, `totalHam`, `totalHamNH_eq_ladder`, `totalHam_eq_ladder`),
  and composite similarity `compositeDysonEquiv`.
-/

public section

noncomputable section

namespace Papers.arxiv_2511_09990

open Complex
open scoped TensorProduct ComplexConjugate

/-! ### 1. Multi-Mode Bosonic Operators, Quadratures, and Polynomial Representation -/

/-- Bosonic annihilation operator $a_i$ for mode `i : Fin M` in `WeylAlgebra ℂ (Fin M)`. -/
def aOp {M : ℕ} (i : Fin M) : WeylAlgebra ℂ (Fin M) := WeylAlgebra.D ℂ i
/-- Unapplied definitional equality for `aOp`. -/
theorem aOp_def {M : ℕ} : (aOp : Fin M → WeylAlgebra ℂ (Fin M)) = WeylAlgebra.D ℂ := by rfl
/-- Pointwise evaluation of `aOp`. -/
theorem aOp_apply {M : ℕ} (i : Fin M) : aOp i = WeylAlgebra.D ℂ i := by rfl

/-- Bosonic creation operator $a_i^\dagger$ for mode `i : Fin M` in `WeylAlgebra ℂ (Fin M)`. -/
def aDagOp {M : ℕ} (i : Fin M) : WeylAlgebra ℂ (Fin M) := WeylAlgebra.X ℂ i
/-- Unapplied definitional equality for `aDagOp`. -/
theorem aDagOp_def {M : ℕ} : (aDagOp : Fin M → WeylAlgebra ℂ (Fin M)) = WeylAlgebra.X ℂ := by rfl
/-- Pointwise evaluation of `aDagOp`. -/
theorem aDagOp_apply {M : ℕ} (i : Fin M) : aDagOp i = WeylAlgebra.X ℂ i := by rfl

/-- Canonical bosonic commutation relation $a_i a_i^\dagger - a_i^\dagger a_i = 1$. -/
theorem aOp_mul_aDagOp_sub {M : ℕ} (i : Fin M) : aOp i * aDagOp i - aDagOp i * aOp i = 1 :=
  WeylAlgebra.D_mul_X_sub_X_mul_D_self i
/-- Canonical bosonic commutation relation $a_i a_i^\dagger = a_i^\dagger a_i + 1$. -/
theorem aOp_mul_aDagOp {M : ℕ} (i : Fin M) : aOp i * aDagOp i = aDagOp i * aOp i + 1 :=
  WeylAlgebra.D_mul_X_self i
/-- Distinct-mode annihilation and creation operators commute. -/
theorem commute_aOp_aDagOp_of_ne {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    Commute (aOp i) (aDagOp j) := WeylAlgebra.commute_D_X_of_ne hij
/-- Distinct-mode commutator $[a_i, a_j^\dagger] = 0$. -/
theorem aOp_mul_aDagOp_sub_of_ne {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    aOp i * aDagOp j - aDagOp j * aOp i = 0 := sub_eq_zero.mpr (commute_aOp_aDagOp_of_ne hij).eq
/-- Annihilation operators commute across all modes. -/
theorem commute_aOp {M : ℕ} (i j : Fin M) : Commute (aOp i) (aOp j) := WeylAlgebra.commute_D i j
/-- Creation operators commute across all modes. -/
theorem commute_aDagOp {M : ℕ} (i j : Fin M) : Commute (aDagOp i) (aDagOp j) :=
  WeylAlgebra.commute_X i j

/-- Number-operator commutator $[a_i^\dagger a_i, a_j^\dagger] = \delta_{ij} a_i^\dagger$. -/
theorem numOp_mul_aDagOp_sub {M : ℕ} (i j : Fin M) :
    (aDagOp i * aOp i) * aDagOp j - aDagOp j * (aDagOp i * aOp i) =
      if i = j then aDagOp i else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [show (aDagOp i * aOp i) * aDagOp i - aDagOp i * (aDagOp i * aOp i) =
      aDagOp i * (aOp i * aDagOp i - aDagOp i * aOp i) by noncomm_ring,
      aOp_mul_aDagOp_sub, mul_one]
  · simp only [hij, ↓reduceIte]
    exact sub_eq_zero.mpr ((commute_aDagOp i j).mul_left (commute_aOp_aDagOp_of_ne hij)).eq

/-- Number-operator commutator $[a_i^\dagger a_i, a_j] = -\delta_{ij} a_i$. -/
theorem numOp_mul_aOp_sub {M : ℕ} (i j : Fin M) :
    (aDagOp i * aOp i) * aOp j - aOp j * (aDagOp i * aOp i) = if i = j then -aOp i else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    rw [show (aDagOp i * aOp i) * aOp i - aOp i * (aDagOp i * aOp i) =
      -(aOp i * aDagOp i - aDagOp i * aOp i) * aOp i by noncomm_ring,
      aOp_mul_aDagOp_sub, neg_one_mul]
  · simp only [hij, ↓reduceIte]; exact sub_eq_zero.mpr
      (((commute_aOp_aDagOp_of_ne (Ne.symm hij)).symm).mul_left (commute_aOp i j)).eq

/-- Quadratic commutator $[a_i^2, a_j^\dagger] = 2 \delta_{ij} a_i$. -/
theorem aOp_sq_mul_aDagOp_sub {M : ℕ} (i j : Fin M) :
    aOp i ^ 2 * aDagOp j - aDagOp j * aOp i ^ 2 = if i = j then (2 : ℂ) • aOp i else 0 := by
  by_cases hij : i = j
  · subst hij; have h := WeylAlgebra.D_pow_mul_X_self (k := ℂ) i 2
    rw [← aOp_apply, ← aDagOp_apply] at h; simp [sub_eq_of_eq_add' h, two_smul]
  · simp only [hij, ↓reduceIte]
    exact sub_eq_zero.mpr ((commute_aOp_aDagOp_of_ne hij).pow_left 2).eq

/-- Quadratic commutator $[a_i^{\dagger 2}, a_j] = -2 \delta_{ij} a_i^\dagger$. -/
theorem aDagOp_sq_mul_aOp_sub {M : ℕ} (i j : Fin M) :
    aDagOp i ^ 2 * aOp j - aOp j * aDagOp i ^ 2 =
      if i = j then -((2 : ℂ) • aDagOp i) else 0 := by
  by_cases hij : i = j
  · subst hij; have h := WeylAlgebra.D_mul_X_pow_self (k := ℂ) i 2
    rw [← aOp_apply, ← aDagOp_apply] at h; simp only [↓reduceIte]
    rw [show aDagOp i ^ 2 * aOp i - aOp i * aDagOp i ^ 2 =
      -(aOp i * aDagOp i ^ 2 - aDagOp i ^ 2 * aOp i) by noncomm_ring, sub_eq_of_eq_add' h]
    simp [two_smul]
  · simp only [hij, ↓reduceIte]; exact sub_eq_zero.mpr
      (((commute_aOp_aDagOp_of_ne (Ne.symm hij)).symm).pow_left 2).eq

/-- Bosonic position quadrature $x_i = (2 m \omega_i)^{-1/2} (a_i^\dagger + a_i)$. -/
def posOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (i : Fin M) : WeylAlgebra ℂ (Fin M) :=
  (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) • (aDagOp i + aOp i)
/-- Unapplied definitional equality for `posOp`. -/
theorem posOp_def {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) : posOp m ω = fun i ↦
    (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) • (aDagOp i + aOp i) := by rfl
/-- Pointwise evaluation of `posOp`. -/
theorem posOp_apply {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (i : Fin M) :
    posOp m ω i = (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) • (aDagOp i + aOp i) := by rfl

/-- Bosonic momentum quadrature $p_i = i \sqrt{m \omega_i / 2} (a_i^\dagger - a_i)$. -/
def momOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (i : Fin M) : WeylAlgebra ℂ (Fin M) :=
  (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) • (aDagOp i - aOp i)
/-- Unapplied definitional equality for `momOp`. -/
theorem momOp_def {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) : momOp m ω = fun i ↦
    (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) • (aDagOp i - aOp i) := by rfl
/-- Pointwise evaluation of `momOp`. -/
theorem momOp_apply {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (i : Fin M) :
    momOp m ω i = (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) • (aDagOp i - aOp i) := by rfl

private theorem posOp_momOp_coeffs {m w : ℝ} (hm : 0 < m) (hw : 0 < w) :
    (Real.sqrt (m * w / 2) : ℂ) * (((Real.sqrt (2 * m * w))⁻¹ : ℝ) : ℂ) = (1 / 2 : ℂ) ∧
      (Complex.I * ((Real.sqrt (2 * m * w))⁻¹ : ℝ) : ℂ) *
        (Complex.I * (Real.sqrt (m * w / 2) : ℂ)) = -(1 / 2 : ℂ) := by
  have hsq : Real.sqrt (2 * m * w) = 2 * Real.sqrt (m * w / 2) := by
    rw [show 2 * m * w = 4 * (m * w / 2) by ring, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hr : Real.sqrt (m * w / 2) * (Real.sqrt (2 * m * w))⁻¹ = 1 / 2 := by
    rw [hsq]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < m * w / 2)).ne']
  have h1 : (Real.sqrt (m * w / 2) : ℂ) * (((Real.sqrt (2 * m * w))⁻¹ : ℝ) : ℂ) =
      (1 / 2 : ℂ) := by rw [← Complex.ofReal_mul, hr]; push_cast; rfl
  exact ⟨h1, by rw [mul_assoc, mul_left_comm Complex.I, ← mul_assoc Complex.I, Complex.I_mul_I,
    neg_one_mul, mul_neg, mul_comm, h1]⟩

/-- Expression for $a_i^\dagger$ in terms of `posOp` and `momOp` for `0 < m` and `0 < ω i`. -/
theorem aDagOp_eq_posOp_momOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) : aDagOp i = (Real.sqrt (m * ω i / 2) : ℂ) • posOp m ω i -
      (Complex.I * ((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) • momOp m ω i := by
  obtain ⟨h1, h2⟩ := posOp_momOp_coeffs hm hω
  rw [posOp_apply, momOp_apply, smul_smul, smul_smul, h1, h2]; module

/-- Expression for $a_i$ in terms of `posOp` and `momOp` for `0 < m` and `0 < ω i`. -/
theorem aOp_eq_posOp_momOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) : aOp i = (Real.sqrt (m * ω i / 2) : ℂ) • posOp m ω i +
      (Complex.I * ((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) • momOp m ω i := by
  obtain ⟨h1, h2⟩ := posOp_momOp_coeffs hm hω
  rw [posOp_apply, momOp_apply, smul_smul, smul_smul, h1, h2]; module

/-- Position quadratures pairwise commute across all modes. -/
theorem commute_posOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (i j : Fin M) :
    Commute (posOp m ω i) (posOp m ω j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact ((((commute_aDagOp i j).add_left (commute_aOp_aDagOp_of_ne hij)).add_right
      ((commute_aOp_aDagOp_of_ne (Ne.symm hij)).symm.add_left (commute_aOp i j))).smul_left
      _).smul_right _

/-- Momentum quadratures pairwise commute across all modes. -/
theorem commute_momOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (i j : Fin M) :
    Commute (momOp m ω i) (momOp m ω j) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  · exact ((((commute_aDagOp i j).sub_left (commute_aOp_aDagOp_of_ne hij)).sub_right
      ((commute_aOp_aDagOp_of_ne (Ne.symm hij)).symm.sub_left (commute_aOp i j))).smul_left
      _).smul_right _

/-- Distinct-mode position and momentum quadratures commute. -/
theorem commute_posOp_momOp_of_ne {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) {i j : Fin M}
    (hij : i ≠ j) : Commute (posOp m ω i) (momOp m ω j) :=
  ((((commute_aDagOp i j).add_left (commute_aOp_aDagOp_of_ne hij)).sub_right
    ((commute_aOp_aDagOp_of_ne hij.symm).symm.add_left (commute_aOp i j))).smul_left
    _).smul_right _

/-- Distinct-mode quadrature commutator $[x_i, p_j] = 0$ for `i ≠ j`. -/
theorem posOp_mul_momOp_sub_of_ne {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) {i j : Fin M}
    (hij : i ≠ j) : posOp m ω i * momOp m ω j - momOp m ω j * posOp m ω i = 0 :=
  sub_eq_zero.mpr (commute_posOp_momOp_of_ne m ω hij).eq

/-- Same-mode canonical quadrature commutation relation $[x_i, p_i] = i \cdot 1$. -/
theorem posOp_mul_momOp_sub_self {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) :
    posOp m ω i * momOp m ω i - momOp m ω i * posOp m ω i = Complex.I • 1 := by
  have hcomm : (aDagOp i + aOp i) * (aDagOp i - aOp i) - (aDagOp i - aOp i) * (aDagOp i + aOp i) =
      (2 : ℂ) • (1 : WeylAlgebra ℂ (Fin M)) := by
    rw [show (aDagOp i + aOp i) * (aDagOp i - aOp i) - (aDagOp i - aOp i) * (aDagOp i + aOp i) =
      (2 : ℂ) • (aOp i * aDagOp i - aDagOp i * aOp i) by rw [two_smul]; noncomm_ring,
      aOp_mul_aDagOp_sub]
  have hc : (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) *
      (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) * 2 = Complex.I := by
    rw [mul_left_comm, mul_assoc, mul_comm (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ),
      (posOp_momOp_coeffs hm hω).1]; ring
  rw [posOp_apply, momOp_apply, show ∀ (a b : ℂ) (x y : WeylAlgebra ℂ (Fin M)),
      (a • x) * (b • y) - (b • y) * (a • x) = (a * b) • (x * y - y * x) from fun a b x y ↦ by
      simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm b a, smul_sub],
    hcomm, smul_smul, hc]

/-- Same-mode momentum-position commutation relation $[p_i, x_i] = -i \cdot 1$. -/
theorem momOp_mul_posOp_sub_self {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) :
    momOp m ω i * posOp m ω i - posOp m ω i * momOp m ω i = (-Complex.I) • 1 := by
  rw [show momOp m ω i * posOp m ω i - posOp m ω i * momOp m ω i =
    -(posOp m ω i * momOp m ω i - momOp m ω i * posOp m ω i) by noncomm_ring,
    posOp_mul_momOp_sub_self hm hω, neg_smul]

/-- Multiplication and partial-derivative operators on `MvPolynomial (Fin M) ℂ` form a Weyl
pair. -/
theorem isWeylPair_mvPoly (M : ℕ) : IsWeylPair
    (fun i : Fin M ↦ Algebra.lmul ℂ (MvPolynomial (Fin M) ℂ) (MvPolynomial.X i))
    (fun i : Fin M ↦ (MvPolynomial.pderiv i).toLinearMap) := by
  refine ⟨fun i j ↦ LinearMap.ext fun p ↦ ?_, fun i j ↦ LinearMap.ext fun p ↦ ?_,
    fun i j hij ↦ LinearMap.ext fun p ↦ ?_, fun i ↦ LinearMap.ext fun p ↦ ?_⟩
  · simp [Algebra.coe_lmul_eq_mul, mul_left_comm]
  · exact MvPolynomial.pderiv_comm i j p
  · change MvPolynomial.pderiv i (MvPolynomial.X j * p) =
      MvPolynomial.X j * MvPolynomial.pderiv i p
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply,
      ite_eq_right_iff.mpr (fun h ↦ (hij.symm h).elim), zero_mul, zero_add]
  · change MvPolynomial.pderiv i (MvPolynomial.X i * p) =
      MvPolynomial.X i * MvPolynomial.pderiv i p + p
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same, one_mul, add_comm]

/-- Canonical polynomial differential representation of `WeylAlgebra ℂ (Fin M)` on
`MvPolynomial (Fin M) ℂ`. -/
def weylPolyRep (M : ℕ) : WeylAlgebra ℂ (Fin M) →ₐ[ℂ] Module.End ℂ (MvPolynomial (Fin M) ℂ) :=
  WeylAlgebra.lift ℂ ⟨(fun i ↦ Algebra.lmul ℂ (MvPolynomial (Fin M) ℂ) (MvPolynomial.X i),
    fun i ↦ (MvPolynomial.pderiv i).toLinearMap), isWeylPair_mvPoly M⟩
/-- Unapplied definitional equality for `weylPolyRep`. -/
theorem weylPolyRep_def (M : ℕ) : weylPolyRep M = WeylAlgebra.lift ℂ
    ⟨(fun i ↦ Algebra.lmul ℂ (MvPolynomial (Fin M) ℂ) (MvPolynomial.X i),
      fun i ↦ (MvPolynomial.pderiv i).toLinearMap), isWeylPair_mvPoly M⟩ := by rfl
/-- Action of `weylPolyRep` on `aDagOp i`. -/
@[simp] theorem weylPolyRep_aDagOp {M : ℕ} (i : Fin M) :
    weylPolyRep M (aDagOp i) = Algebra.lmul ℂ (MvPolynomial (Fin M) ℂ) (MvPolynomial.X i) := by
  rw [weylPolyRep_def, aDagOp_apply, WeylAlgebra.lift_X]
/-- Action of `weylPolyRep` on `aOp i`. -/
@[simp] theorem weylPolyRep_aOp {M : ℕ} (i : Fin M) :
    weylPolyRep M (aOp i) = (MvPolynomial.pderiv i).toLinearMap := by
  rw [weylPolyRep_def, aOp_apply, WeylAlgebra.lift_D]
/-- `weylPolyRep M (aDagOp i) 1 = MvPolynomial.X i`. -/
theorem weylPolyRep_aDagOp_one {M : ℕ} (i : Fin M) :
    weylPolyRep M (aDagOp i) 1 = MvPolynomial.X i := by simp [Algebra.coe_lmul_eq_mul]
/-- `weylPolyRep M (aOp i) 1 = 0`. -/
theorem weylPolyRep_aOp_one {M : ℕ} (i : Fin M) : weylPolyRep M (aOp i) 1 = 0 := by simp
/-- `weylPolyRep M (aOp i) (MvPolynomial.X j) = if j = i then 1 else 0`. -/
theorem weylPolyRep_aOp_X {M : ℕ} (i j : Fin M) :
    weylPolyRep M (aOp i) (MvPolynomial.X j) = if j = i then 1 else 0 := by
  simp only [weylPolyRep_aOp, Derivation.coeFn_coe, MvPolynomial.pderiv_X, Pi.single_apply]

/-- Evaluation linear map extracting `(A r c) • (T p)` from `Matrix (Fin 2) (Fin 2) ℂ ⊗ End`. -/
def tensorPolyEval (M : ℕ) (r c : Fin 2) (p : MvPolynomial (Fin M) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Module.End ℂ (MvPolynomial (Fin M) ℂ) →ₗ[ℂ]
      MvPolynomial (Fin M) ℂ :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun A T ↦ A r c • T p)
    (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [smul_smul])
    (fun _ _ _ ↦ by simp [smul_add]) (fun z _ _ ↦ by simp [smul_smul, mul_comm z]))
/-- Unapplied definitional equality for `tensorPolyEval`. -/
theorem tensorPolyEval_def (M : ℕ) (r c : Fin 2) (p : MvPolynomial (Fin M) ℂ) :
    tensorPolyEval M r c p = TensorProduct.lift (LinearMap.mk₂ ℂ (fun A T ↦ A r c • T p)
      (fun _ _ _ ↦ by simp [add_smul]) (fun _ _ _ ↦ by simp [smul_smul])
      (fun _ _ _ ↦ by simp [smul_add]) (fun z _ _ ↦ by simp [smul_smul, mul_comm z])) := by rfl
/-- Evaluation of `tensorPolyEval` on a pure tensor `A ⊗ₜ T`. -/
@[simp] theorem tensorPolyEval_tmul (M : ℕ) (r c : Fin 2) (p : MvPolynomial (Fin M) ℂ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (T : Module.End ℂ (MvPolynomial (Fin M) ℂ)) :
    tensorPolyEval M r c p (A ⊗ₜ[ℂ] T) = A r c • T p := by rfl

/-- Composite representation `id ⊗ weylPolyRep M` on `Matrix (Fin 2) (Fin 2) ℂ ⊗ WeylAlgebra`. -/
def compositePolyRep (M : ℕ) : Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) →ₐ[ℂ]
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] Module.End ℂ (MvPolynomial (Fin M) ℂ) :=
  Algebra.TensorProduct.map (AlgHom.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (weylPolyRep M)
/-- Unapplied definitional equality for `compositePolyRep`. -/
theorem compositePolyRep_def (M : ℕ) : compositePolyRep M =
    Algebra.TensorProduct.map (AlgHom.id ℂ (Matrix (Fin 2) (Fin 2) ℂ)) (weylPolyRep M) := by rfl
/-- Evaluation of `compositePolyRep` on a pure tensor `A ⊗ₜ w`. -/
@[simp] theorem compositePolyRep_tmul (M : ℕ) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (w : WeylAlgebra ℂ (Fin M)) :
    compositePolyRep M (A ⊗ₜ[ℂ] w) = A ⊗ₜ[ℂ] weylPolyRep M w := by rfl

/-- Injectivity of `c ↦ (σ_x^2) ⊗ₜ (c • 1)` in
`Matrix (Fin 2) (Fin 2) ℂ ⊗ WeylAlgebra ℂ (Fin M)`. -/
theorem smul_sigmaX_sq_tmul_one_eq_iff {M : ℕ} (c₁ c₂ : ℂ) :
    (sigmaX ^ 2) ⊗ₜ[ℂ] (c₁ • (1 : WeylAlgebra ℂ (Fin M))) =
      (sigmaX ^ 2) ⊗ₜ[ℂ] (c₂ • (1 : WeylAlgebra ℂ (Fin M))) ↔ c₁ = c₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  simpa [sigmaX_sq, MvPolynomial.smul_eq_C_mul] using congrArg (fun x ↦
    MvPolynomial.constantCoeff (tensorPolyEval M 0 0 1 (compositePolyRep M x))) h

/-- Linear independence of `σ_x ⊗ₜ ∑ (u_i a_i† + v_i a_i)` via `compositePolyRep` at `1` and
`X j`. -/
theorem sigmaX_tmul_ladder_eq_iff {M : ℕ} (u₁ v₁ u₂ v₂ : Fin M → ℂ) :
    sigmaX ⊗ₜ[ℂ] (∑ i : Fin M, (u₁ i • aDagOp i + v₁ i • aOp i)) =
      sigmaX ⊗ₜ[ℂ] (∑ i : Fin M, (u₂ i • aDagOp i + v₂ i • aOp i)) ↔
        ∀ i : Fin M, u₁ i = u₂ i ∧ v₁ i = v₂ i := by
  refine ⟨fun h j ↦ ?_, fun h ↦ congrArg (sigmaX ⊗ₜ[ℂ] ·) (Finset.sum_congr rfl fun i _ ↦ ?_)⟩
  · have hu := congrArg (fun x ↦
      (tensorPolyEval M 0 1 1 (compositePolyRep M x)).coeff (Finsupp.single j 1)) h
    have hv := congrArg (fun x ↦ MvPolynomial.constantCoeff
      (tensorPolyEval M 0 1 (MvPolynomial.X j) (compositePolyRep M x))) h
    simp only [compositePolyRep_tmul, tensorPolyEval_tmul, sigmaX_apply, zero_ne_one, ↓reduceIte,
      one_smul, map_sum, map_add, map_smul, LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smul_apply, weylPolyRep_aDagOp_one, weylPolyRep_aOp_one, smul_zero, add_zero,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_X,
      Finsupp.single_left_inj (by norm_num : (1 : ℕ) ≠ 0), mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hu
    simp only [compositePolyRep_tmul, tensorPolyEval_tmul, sigmaX_apply, zero_ne_one, ↓reduceIte,
      one_smul, map_sum, map_add, map_smul, LinearMap.sum_apply, LinearMap.add_apply,
      LinearMap.smul_apply, weylPolyRep_aDagOp, Algebra.coe_lmul_eq_mul, LinearMap.mul_apply',
      weylPolyRep_aOp_X, MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.constantCoeff_C,
      MvPolynomial.constantCoeff_X, mul_zero, zero_add,
      apply_ite (MvPolynomial.constantCoeff (R := ℂ) (σ := Fin M)), map_zero,
      mul_ite, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hv
    exact ⟨hu, hv⟩
  · obtain ⟨hu, hv⟩ := h i; rw [hu, hv]

/-! ### 2. Standard Spin-Boson Model (Section 2) and Bosonic Bath Dyson Similarity -/

/-- Standard spin-boson free system Hamiltonian $\mathcal{H}_S = (\omega_0 / 2) \sigma_z$
(`NH_open.tex:115`). -/
def stdSpinBosonSystem (ω₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := ((ω₀ / 2 : ℝ) : ℂ) • sigmaZ
/-- Unapplied definitional equality for `stdSpinBosonSystem`. -/
theorem stdSpinBosonSystem_def :
    stdSpinBosonSystem = fun ω₀ : ℝ ↦ ((ω₀ / 2 : ℝ) : ℂ) • sigmaZ := by rfl
/-- Entrywise evaluation of `stdSpinBosonSystem`. -/
@[simp] theorem stdSpinBosonSystem_apply (ω₀ : ℝ) (i j : Fin 2) : stdSpinBosonSystem ω₀ i j =
    if i = j then (if i = 0 then ((ω₀ / 2 : ℝ) : ℂ) else -((ω₀ / 2 : ℝ) : ℂ)) else 0 := by
  fin_cases i <;> fin_cases j <;> simp [stdSpinBosonSystem_def]

/-- Standard spin-boson free bath Hamiltonian $\mathcal{H}_E = \sum_i \omega_i a_i^\dagger a_i$. -/
def stdSpinBosonBath {M : ℕ} (ω : Fin M → ℝ) : WeylAlgebra ℂ (Fin M) :=
  ∑ i : Fin M, (ω i : ℂ) • (aDagOp i * aOp i)
/-- Definitional equality for `stdSpinBosonBath`. -/
theorem stdSpinBosonBath_def {M : ℕ} (ω : Fin M → ℝ) :
    stdSpinBosonBath ω = ∑ i : Fin M, (ω i : ℂ) • (aDagOp i * aOp i) := by rfl

/-- Standard spin-boson interaction Hamiltonian
$\mathcal{H}_{\mathrm{int}} = \sigma_z \otimes \sum_i (c_i a_i^\dagger + c_i^* a_i)$. -/
def stdSpinBosonInt {M : ℕ} (c : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  sigmaZ ⊗ₜ[ℂ] ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i)
/-- Definitional equality for `stdSpinBosonInt`. -/
theorem stdSpinBosonInt_def {M : ℕ} (c : Fin M → ℂ) :
    stdSpinBosonInt c = sigmaZ ⊗ₜ[ℂ] ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i) := by rfl

/-- Total standard spin-boson Hamiltonian (`NH_open.tex:115`). -/
def stdSpinBosonTotal {M : ℕ} (ω₀ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  stdSpinBosonSystem ω₀ ⊗ₜ[ℂ] 1 + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] stdSpinBosonBath ω +
    stdSpinBosonInt c
/-- Definitional equality for `stdSpinBosonTotal`. -/
theorem stdSpinBosonTotal_def {M : ℕ} (ω₀ : ℝ) (ω : Fin M → ℝ) (c : Fin M → ℂ) :
    stdSpinBosonTotal ω₀ ω c = stdSpinBosonSystem ω₀ ⊗ₜ[ℂ] 1 +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] stdSpinBosonBath ω + stdSpinBosonInt c := by rfl

/-- The free system Hamiltonian commutes with the interaction in the standard spin-boson model. -/
theorem commute_stdSpinBosonSystem_int {M : ℕ} (ω₀ : ℝ) (c : Fin M → ℂ) :
    (stdSpinBosonSystem ω₀ ⊗ₜ[ℂ] (1 : WeylAlgebra ℂ (Fin M))) * stdSpinBosonInt c -
      stdSpinBosonInt c * (stdSpinBosonSystem ω₀ ⊗ₜ[ℂ] (1 : WeylAlgebra ℂ (Fin M))) = 0 := by
  rw [stdSpinBosonSystem_def, stdSpinBosonInt_def]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Matrix.smul_mul,
    Matrix.mul_smul, sub_self]

/-- Non-Hermitian bosonic bath Hamiltonian $\mathcal{H}_E^{\mathrm{NH}}$ of Eq. (7)
(`NH_open.tex:132`). -/
def bathNonHermitianHam {M : ℕ} (m : ℝ) (k ω : Fin M → ℝ) (ζ δ τ : ℝ) : WeylAlgebra ℂ (Fin M) :=
  ∑ i : Fin M, ((((ζ - 4 * δ * τ ^ 2) / (2 * m) : ℝ) : ℂ) • momOp m ω i ^ 2 +
    ((δ * k i / 2 : ℝ) : ℂ) • posOp m ω i ^ 2 + (Complex.I * (δ * τ * ω i : ℝ) : ℂ) •
      (posOp m ω i * momOp m ω i + momOp m ω i * posOp m ω i))
/-- Definitional equality for `bathNonHermitianHam`. -/
theorem bathNonHermitianHam_def {M : ℕ} (m : ℝ) (k ω : Fin M → ℝ) (ζ δ τ : ℝ) :
    bathNonHermitianHam m k ω ζ δ τ = ∑ i : Fin M,
      ((((ζ - 4 * δ * τ ^ 2) / (2 * m) : ℝ) : ℂ) • momOp m ω i ^ 2 +
        ((δ * k i / 2 : ℝ) : ℂ) • posOp m ω i ^ 2 + (Complex.I * (δ * τ * ω i : ℝ) : ℂ) •
          (posOp m ω i * momOp m ω i + momOp m ω i * posOp m ω i)) := by rfl

/-- Hermitianized bosonic bath Hamiltonian $\mathcal{H}_E$ of Eq. (8) (`NH_open.tex:136`). -/
def bathHermitianHam {M : ℕ} (m : ℝ) (k ω : Fin M → ℝ) (ζ δ : ℝ) : WeylAlgebra ℂ (Fin M) :=
  ∑ i : Fin M,
    (((ζ / (2 * m) : ℝ) : ℂ) • momOp m ω i ^ 2 + ((δ * k i / 2 : ℝ) : ℂ) • posOp m ω i ^ 2)
/-- Definitional equality for `bathHermitianHam`. -/
theorem bathHermitianHam_def {M : ℕ} (m : ℝ) (k ω : Fin M → ℝ) (ζ δ : ℝ) :
    bathHermitianHam m k ω ζ δ = ∑ i : Fin M, (((ζ / (2 * m) : ℝ) : ℂ) • momOp m ω i ^ 2 +
      ((δ * k i / 2 : ℝ) : ℂ) • posOp m ω i ^ 2) := by rfl

/-- Ladder coefficient $\Theta_+ = \delta(\tau + 1/2)^2 - \zeta / 4$ (`NH_open.tex:146`). -/
def bathThetaPlus (δ τ ζ : ℝ) : ℝ := δ * (τ + 1 / 2) ^ 2 - ζ / 4
/-- Unapplied definitional equality for `bathThetaPlus`. -/
theorem bathThetaPlus_def : bathThetaPlus = fun δ τ ζ : ℝ ↦ δ * (τ + 1 / 2) ^ 2 - ζ / 4 := by rfl
/-- Evaluation of `bathThetaPlus`. -/
@[simp] theorem bathThetaPlus_apply (δ τ ζ : ℝ) :
    bathThetaPlus δ τ ζ = δ * (τ + 1 / 2) ^ 2 - ζ / 4 := by rfl

/-- Ladder coefficient $\Theta_- = \delta(\tau - 1/2)^2 - \zeta / 4$ (`NH_open.tex:146`). -/
def bathThetaMinus (δ τ ζ : ℝ) : ℝ := δ * (τ - 1 / 2) ^ 2 - ζ / 4
/-- Unapplied definitional equality for `bathThetaMinus`. -/
theorem bathThetaMinus_def :
    bathThetaMinus = fun δ τ ζ : ℝ ↦ δ * (τ - 1 / 2) ^ 2 - ζ / 4 := by rfl
/-- Evaluation of `bathThetaMinus`. -/
@[simp] theorem bathThetaMinus_apply (δ τ ζ : ℝ) :
    bathThetaMinus δ τ ζ = δ * (τ - 1 / 2) ^ 2 - ζ / 4 := by rfl

private theorem commute_aSub_of_ne {M : ℕ} {i j : Fin M} (hij : i ≠ j) :
    Commute (aOp i - aDagOp i) (aOp j - aDagOp j) ∧
      Commute (aDagOp i) (aOp j - aDagOp j) ∧ Commute (aOp i - aDagOp i) (aDagOp j) ∧
      Commute (aOp i) (aOp j - aDagOp j) ∧ Commute (aOp i - aDagOp i) (aOp j) := by
  have h1 := commute_aDagOp i j; have h2 := (commute_aOp_aDagOp_of_ne (Ne.symm hij)).symm
  have h3 := commute_aOp_aDagOp_of_ne hij; have h4 := commute_aOp i j
  exact ⟨(h4.sub_left h2).sub_right (h3.sub_left h1), h2.sub_right h1, h3.sub_left h1,
    h4.sub_right h3, h4.sub_left h2⟩

/-- The Dyson-transformed bosonic operators satisfy the canonical commutation relations. -/
theorem isWeylPair_bathDyson {M : ℕ} (τ : ℝ) :
    IsWeylPair (fun i : Fin M ↦ aDagOp i - (τ : ℂ) • (aOp i - aDagOp i))
      (fun i : Fin M ↦ aOp i - (τ : ℂ) • (aOp i - aDagOp i)) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨hu, hXu, huX, _, _⟩ := commute_aSub_of_ne hij
      exact (((commute_aDagOp i j).sub_right (hXu.smul_right _)).sub_left
        ((huX.sub_right (hu.smul_right _)).smul_left _)).eq
  · by_cases hij : i = j
    · subst hij; rfl
    · obtain ⟨hu, _, _, hDu, huD⟩ := commute_aSub_of_ne hij
      exact (((commute_aOp i j).sub_right (hDu.smul_right _)).sub_left
        ((huD.sub_right (hu.smul_right _)).smul_left _)).eq
  · obtain ⟨hu, _, huX, hDu, _⟩ := commute_aSub_of_ne hij
    exact (((commute_aOp_aDagOp_of_ne hij).sub_right (hDu.smul_right _)).sub_left
      ((huX.sub_right (hu.smul_right _)).smul_left _)).eq
  · have hccr := aOp_mul_aDagOp_sub i; set u := aOp i - aDagOp i
    have h1 : aOp i * u - u * aOp i = -1 := by
      rw [show aOp i * u - u * aOp i = -(aOp i * aDagOp i - aDagOp i * aOp i) by
        dsimp only [u]; noncomm_ring, hccr]
    have h2 : u * aDagOp i - aDagOp i * u = 1 := by
      rw [show u * aDagOp i - aDagOp i * u = aOp i * aDagOp i - aDagOp i * aOp i by
        dsimp only [u]; noncomm_ring, hccr]
    have hdist : (aOp i - (τ : ℂ) • u) * (aDagOp i - (τ : ℂ) • u) -
        (aDagOp i - (τ : ℂ) • u) * (aOp i - (τ : ℂ) • u) =
        (aOp i * aDagOp i - aDagOp i * aOp i) - (τ : ℂ) • (aOp i * u - u * aOp i) -
          (τ : ℂ) • (u * aDagOp i - aDagOp i * u) := by
      simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_smul, smul_sub]; abel
    exact eq_add_of_sub_eq' (by rw [hdist, hccr, h1, h2]; module)

/-- Auxiliary endomorphism implementing $\eta_E (\cdot) \eta_E^{-1}$ on `WeylAlgebra`. -/
def bathDysonHom {M : ℕ} (τ : ℝ) : WeylAlgebra ℂ (Fin M) →ₐ[ℂ] WeylAlgebra ℂ (Fin M) :=
  WeylAlgebra.lift ℂ ⟨(fun i ↦ aDagOp i - (τ : ℂ) • (aOp i - aDagOp i),
    fun i ↦ aOp i - (τ : ℂ) • (aOp i - aDagOp i)), isWeylPair_bathDyson τ⟩
/-- Definitional equality for `bathDysonHom`. -/
theorem bathDysonHom_def {M : ℕ} (τ : ℝ) : bathDysonHom (M := M) τ =
    WeylAlgebra.lift ℂ ⟨(fun i ↦ aDagOp i - (τ : ℂ) • (aOp i - aDagOp i),
      fun i ↦ aOp i - (τ : ℂ) • (aOp i - aDagOp i)), isWeylPair_bathDyson τ⟩ := by rfl
@[simp] private theorem bathDysonHom_aDagOp {M : ℕ} (τ : ℝ) (i : Fin M) :
    bathDysonHom τ (aDagOp i) = aDagOp i - (τ : ℂ) • (aOp i - aDagOp i) := by
  rw [bathDysonHom_def, aDagOp_apply, WeylAlgebra.lift_X]; rfl
@[simp] private theorem bathDysonHom_aOp {M : ℕ} (τ : ℝ) (i : Fin M) :
    bathDysonHom τ (aOp i) = aOp i - (τ : ℂ) • (aOp i - aDagOp i) := by
  rw [bathDysonHom_def, aOp_apply, WeylAlgebra.lift_D]; rfl

/-- Composition of `bathDysonHom τ` and `bathDysonHom (-τ)` is the identity. -/
theorem bathDysonHom_comp_neg {M : ℕ} (τ : ℝ) :
    (bathDysonHom (M := M) τ).comp (bathDysonHom (-τ)) = AlgHom.id ℂ _ := by
  refine WeylAlgebra.algHom_ext (fun i ↦ ?_) (fun i ↦ ?_)
  · simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq]
    rw [← aDagOp_apply, bathDysonHom_aDagOp, map_sub, map_smul, map_sub, bathDysonHom_aDagOp,
      bathDysonHom_aOp, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]; module
  · simp only [AlgHom.comp_apply, AlgHom.coe_id, id_eq]
    rw [← aOp_apply, bathDysonHom_aOp, map_sub, map_smul, map_sub, bathDysonHom_aDagOp,
      bathDysonHom_aOp, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]; module

/-- Bosonic bath Dyson similarity automorphism $\eta_E (\cdot) \eta_E^{-1}$ on
`WeylAlgebra ℂ (Fin M)`, with inverse `bathDysonEquiv (-τ)`. -/
def bathDysonEquiv {M : ℕ} (τ : ℝ) : WeylAlgebra ℂ (Fin M) ≃ₐ[ℂ] WeylAlgebra ℂ (Fin M) :=
  AlgEquiv.ofAlgHom (bathDysonHom τ) (bathDysonHom (-τ))
    (bathDysonHom_comp_neg τ) (by simpa using bathDysonHom_comp_neg (M := M) (-τ))
/-- Definitional equality for `bathDysonEquiv`. -/
theorem bathDysonEquiv_def {M : ℕ} (τ : ℝ) : bathDysonEquiv (M := M) τ =
    AlgEquiv.ofAlgHom (bathDysonHom τ) (bathDysonHom (-τ))
      (bathDysonHom_comp_neg τ) (by simpa using bathDysonHom_comp_neg (M := M) (-τ)) := by rfl
/-- Action of `bathDysonEquiv τ` on $a_i^\dagger$. -/
@[simp] theorem bathDysonEquiv_aDagOp {M : ℕ} (τ : ℝ) (i : Fin M) :
    bathDysonEquiv τ (aDagOp i) = aDagOp i - (τ : ℂ) • (aOp i - aDagOp i) := by
  rw [bathDysonEquiv_def]; exact bathDysonHom_aDagOp τ i
/-- Action of `bathDysonEquiv τ` on $a_i$. -/
@[simp] theorem bathDysonEquiv_aOp {M : ℕ} (τ : ℝ) (i : Fin M) :
    bathDysonEquiv τ (aOp i) = aOp i - (τ : ℂ) • (aOp i - aDagOp i) := by
  rw [bathDysonEquiv_def]; exact bathDysonHom_aOp τ i

/-- The inverse of `bathDysonEquiv τ` is `bathDysonEquiv (-τ)`. -/
theorem bathDysonEquiv_symm {M : ℕ} (τ : ℝ) :
    (bathDysonEquiv (M := M) τ).symm = bathDysonEquiv (-τ) := by
  refine WeylAlgebra.algEquiv_ext (fun i ↦ ?_) (fun i ↦ ?_) <;>
    simp [bathDysonEquiv_def, ← aDagOp_apply, ← aOp_apply]
/-- Action of `(bathDysonEquiv τ).symm` on $a_i^\dagger$. -/
@[simp] theorem bathDysonEquiv_symm_aDagOp {M : ℕ} (τ : ℝ) (i : Fin M) :
    (bathDysonEquiv τ).symm (aDagOp i) = aDagOp i + (τ : ℂ) • (aOp i - aDagOp i) := by
  rw [bathDysonEquiv_symm, bathDysonEquiv_aDagOp, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]
/-- Action of `(bathDysonEquiv τ).symm` on $a_i$. -/
@[simp] theorem bathDysonEquiv_symm_aOp {M : ℕ} (τ : ℝ) (i : Fin M) :
    (bathDysonEquiv τ).symm (aOp i) = aOp i + (τ : ℂ) • (aOp i - aDagOp i) := by
  rw [bathDysonEquiv_symm, bathDysonEquiv_aOp, Complex.ofReal_neg, neg_smul, sub_neg_eq_add]

/-- `bathDysonEquiv τ` leaves `momOp m ω i` invariant. -/
theorem bathDysonEquiv_momOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (τ : ℝ) (i : Fin M) :
    bathDysonEquiv τ (momOp m ω i) = momOp m ω i := by
  rw [momOp_apply, map_smul, map_sub, bathDysonEquiv_aDagOp, bathDysonEquiv_aOp]; congr 1; module

/-- `bathDysonEquiv τ` shifts `posOp m ω i` by $-(2 i \tau / (m \omega_i)) p_i$. -/
theorem bathDysonEquiv_posOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ) {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) : bathDysonEquiv τ (posOp m ω i) =
      posOp m ω i - (2 * Complex.I * ((τ / (m * ω i) : ℝ) : ℂ)) • momOp m ω i := by
  have hs2 : Real.sqrt (m * ω i / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hreal : (Real.sqrt (2 * m * ω i))⁻¹ * (2 * τ) =
      2 * (τ / (m * ω i)) * Real.sqrt (m * ω i / 2) := by
    rw [show Real.sqrt (2 * m * ω i) = 2 * Real.sqrt (m * ω i / 2) by
      rw [show 2 * m * ω i = 4 * (m * ω i / 2) by ring, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    field_simp [hm.ne', hω.ne', hs2]; rw [Real.sq_sqrt (by positivity)]; ring
  have hcoeff : (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) * (2 * (τ : ℂ)) =
      -(2 * Complex.I * ((τ / (m * ω i) : ℝ) : ℂ)) *
        (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) := by
    have hcr : (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) * (2 * (τ : ℂ)) =
        ((2 * (τ / (m * ω i)) * Real.sqrt (m * ω i / 2) : ℝ) : ℂ) := by exact_mod_cast hreal
    rw [hcr]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [posOp_apply, map_smul, map_add, bathDysonEquiv_aDagOp, bathDysonEquiv_aOp,
    show (aDagOp i - (τ : ℂ) • (aOp i - aDagOp i)) + (aOp i - (τ : ℂ) • (aOp i - aDagOp i)) =
      (aDagOp i + aOp i) + (2 * (τ : ℂ)) • (aDagOp i - aOp i) by module,
    smul_add, smul_smul, hcoeff, ← smul_smul, momOp_apply]; module

/-- Adjoint derivation operator `y ↦ x * y - y * x` in a `ℂ`-algebra `A`. -/
def lieAd {A : Type*} [Ring A] [Algebra ℂ A] (x : A) : A →ₗ[ℂ] A where
  toFun y := x * y - y * x
  map_add' _ _ := by noncomm_ring
  map_smul' _ _ := by simp [smul_sub]
/-- Definitional equality for `lieAd`. -/
theorem lieAd_def {A : Type*} [Ring A] [Algebra ℂ A] (x : A) :
    (lieAd x : A → A) = fun y ↦ x * y - y * x := by rfl
/-- Evaluation of `lieAd`. -/
theorem lieAd_apply {A : Type*} [Ring A] [Algebra ℂ A] (x y : A) :
    lieAd x y = x * y - y * x := by rfl

private theorem lieAd_sq_mul {A : Type*} [Ring A] [Algebra ℂ A] (x a b : A) :
    lieAd x (lieAd x (a * b)) =
      lieAd x (lieAd x a) * b + (2 : ℂ) • (lieAd x a * lieAd x b) + a * lieAd x (lieAd x b) := by
  have hm : ∀ u v : A, lieAd x (u * v) = lieAd x u * v + u * lieAd x v := fun u v ↦ by
    simp only [lieAd_apply]; noncomm_ring
  rw [hm, map_add, hm, hm, two_smul]; abel

private theorem lieAd_cubed_mul_of_sq_zero {A : Type*} [Ring A] [Algebra ℂ A] {x a b : A}
    (ha : lieAd x (lieAd x a) = 0) (hb : lieAd x (lieAd x b) = 0) :
    lieAd x (lieAd x (lieAd x (a * b))) = 0 := by
  rw [lieAd_sq_mul, ha, hb, zero_mul, mul_zero, zero_add, add_zero, map_smul,
    show lieAd x (lieAd x a * lieAd x b) = lieAd x (lieAd x a) * lieAd x b +
      lieAd x a * lieAd x (lieAd x b) by simp only [lieAd_apply]; noncomm_ring,
    ha, hb, zero_mul, mul_zero, add_zero, smul_zero]

private theorem bch_two_mul_of_sq_zero {A : Type*} [Ring A] [Algebra ℂ A] {x : A}
    (e : A ≃ₐ[ℂ] A) {a b : A} (ha : lieAd x (lieAd x a) = 0) (hb : lieAd x (lieAd x b) = 0)
    (hea : a + lieAd x a = e a) (heb : b + lieAd x b = e b) :
    a * b + lieAd x (a * b) + (1 / 2 : ℂ) • lieAd x (lieAd x (a * b)) = e (a * b) := by
  rw [lieAd_sq_mul, show lieAd x (a * b) = lieAd x a * b + a * lieAd x b by
    simp only [lieAd_apply]; noncomm_ring, ha, hb, zero_mul, mul_zero, zero_add, add_zero,
    smul_smul]
  norm_num; rw [← hea, ← heb]; noncomm_ring

private theorem bch_add {A : Type*} [Ring A] [Algebra ℂ A] {x : A} {e : A ≃ₐ[ℂ] A} {a b : A}
    (ha : a + lieAd x a + (1 / 2 : ℂ) • lieAd x (lieAd x a) = e a)
    (hb : b + lieAd x b + (1 / 2 : ℂ) • lieAd x (lieAd x b) = e b) :
    (a + b) + lieAd x (a + b) + (1 / 2 : ℂ) • lieAd x (lieAd x (a + b)) = e (a + b) := by
  simp only [map_add, smul_add, ← ha, ← hb]; module

private theorem bch_smul {A : Type*} [Ring A] [Algebra ℂ A] {x : A} {e : A ≃ₐ[ℂ] A}
    (c : ℂ) {a : A} (ha : a + lieAd x a + (1 / 2 : ℂ) • lieAd x (lieAd x a) = e a) :
    c • a + lieAd x (c • a) + (1 / 2 : ℂ) • lieAd x (lieAd x (c • a)) = e (c • a) := by
  simp only [map_smul, ← smul_add, smul_smul]; rw [← ha]; simp only [smul_add, smul_smul]; module

/-- Bosonic bath similarity exponent $K = \tau \sum_j (m \omega_j)^{-1} p_j^2$
(`NH_open.tex:138`). -/
def bathSimilarityGenerator {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (τ : ℝ) : WeylAlgebra ℂ (Fin M) :=
  (τ : ℂ) • ∑ j : Fin M, (((m * ω j : ℝ)⁻¹ : ℝ) : ℂ) • momOp m ω j ^ 2
/-- Definitional equality for `bathSimilarityGenerator`. -/
theorem bathSimilarityGenerator_def {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (τ : ℝ) :
    bathSimilarityGenerator m ω τ =
      (τ : ℂ) • ∑ j : Fin M, (((m * ω j : ℝ)⁻¹ : ℝ) : ℂ) • momOp m ω j ^ 2 := by rfl

/-- `[K, p_i] = 0`. -/
theorem lieAd_bathSimilarityGenerator_momOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (τ : ℝ)
    (i : Fin M) : lieAd (bathSimilarityGenerator m ω τ) (momOp m ω i) = 0 := by
  rw [lieAd_apply, bathSimilarityGenerator_def]
  have hcomm : Commute (∑ j : Fin M, (((m * ω j : ℝ)⁻¹ : ℝ) : ℂ) • momOp m ω j ^ 2)
      (momOp m ω i) :=
    Commute.sum_left _ _ _ fun j _ ↦ ((commute_momOp m ω j i).pow_left 2).smul_left _
  rw [smul_mul_assoc, mul_smul_comm, hcomm.eq, sub_self]

/-- `[K, [K, p_i]] = 0`. -/
theorem lieAd_sq_bathSimilarityGenerator_momOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (τ : ℝ)
    (i : Fin M) : lieAd (bathSimilarityGenerator m ω τ)
      (lieAd (bathSimilarityGenerator m ω τ) (momOp m ω i)) = 0 := by
  rw [lieAd_bathSimilarityGenerator_momOp, map_zero]

/-- `[K, x_i] = -(2 i τ / (m ω_i)) p_i` for `0 < m` and `0 < ω i`. -/
theorem lieAd_bathSimilarityGenerator_posOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ) (posOp m ω i) =
      -(2 * Complex.I * ((τ / (m * ω i) : ℝ) : ℂ)) • momOp m ω i := by
  rw [lieAd_apply, bathSimilarityGenerator_def, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hsingle : (∑ j : Fin M, ((((m * ω j : ℝ)⁻¹ : ℝ) : ℂ) • momOp m ω j ^ 2 * posOp m ω i -
      posOp m ω i * (((m * ω j : ℝ)⁻¹ : ℝ) : ℂ) • momOp m ω j ^ 2)) =
      (((m * ω i : ℝ)⁻¹ : ℝ) : ℂ) •
        (momOp m ω i ^ 2 * posOp m ω i - posOp m ω i * momOp m ω i ^ 2) := by
    rw [Finset.sum_eq_single i]
    · rw [smul_mul_assoc, mul_smul_comm, smul_sub]
    · intro j _ hji; rw [smul_mul_assoc, mul_smul_comm,
        (((commute_posOp_momOp_of_ne m ω hji.symm).symm).pow_left 2).eq, sub_self]
    · intro h; exact (h (Finset.mem_univ i)).elim
  have hsq : momOp m ω i ^ 2 * posOp m ω i - posOp m ω i * momOp m ω i ^ 2 =
      (-2 * Complex.I) • momOp m ω i := by
    rw [show momOp m ω i ^ 2 * posOp m ω i - posOp m ω i * momOp m ω i ^ 2 =
      momOp m ω i * (momOp m ω i * posOp m ω i - posOp m ω i * momOp m ω i) +
        (momOp m ω i * posOp m ω i - posOp m ω i * momOp m ω i) * momOp m ω i by noncomm_ring,
      momOp_mul_posOp_sub_self hm hω]; simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]
    module
  rw [hsingle, hsq, smul_smul, smul_smul]; congr 1; push_cast; ring

/-- `[K, [K, x_i]] = 0` for `0 < m` and `0 < ω i`. -/
theorem lieAd_sq_bathSimilarityGenerator_posOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ)
      (lieAd (bathSimilarityGenerator m ω τ) (posOp m ω i)) = 0 := by
  rw [lieAd_bathSimilarityGenerator_posOp τ hm hω, map_smul,
    lieAd_bathSimilarityGenerator_momOp, smul_zero]

/-- Finite BCH match on `momOp m ω i`. -/
theorem bch_bathSimilarityGenerator_momOp {M : ℕ} (m : ℝ) (ω : Fin M → ℝ) (τ : ℝ) (i : Fin M) :
    lieAd (bathSimilarityGenerator m ω τ) (lieAd (bathSimilarityGenerator m ω τ)
        (lieAd (bathSimilarityGenerator m ω τ) (momOp m ω i))) = 0 ∧
      momOp m ω i + lieAd (bathSimilarityGenerator m ω τ) (momOp m ω i) +
        (1 / 2 : ℂ) • lieAd (bathSimilarityGenerator m ω τ)
          (lieAd (bathSimilarityGenerator m ω τ) (momOp m ω i)) =
        bathDysonEquiv τ (momOp m ω i) := by
  rw [lieAd_bathSimilarityGenerator_momOp, map_zero, map_zero, add_zero, smul_zero, add_zero,
    bathDysonEquiv_momOp]; exact ⟨rfl, rfl⟩

/-- Finite BCH match on `posOp m ω i`. -/
theorem bch_bathSimilarityGenerator_posOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ) (lieAd (bathSimilarityGenerator m ω τ)
        (lieAd (bathSimilarityGenerator m ω τ) (posOp m ω i))) = 0 ∧
      posOp m ω i + lieAd (bathSimilarityGenerator m ω τ) (posOp m ω i) +
        (1 / 2 : ℂ) • lieAd (bathSimilarityGenerator m ω τ)
          (lieAd (bathSimilarityGenerator m ω τ) (posOp m ω i)) =
        bathDysonEquiv τ (posOp m ω i) := by
  refine ⟨by rw [lieAd_sq_bathSimilarityGenerator_posOp τ hm hω, map_zero], ?_⟩
  rw [lieAd_sq_bathSimilarityGenerator_posOp τ hm hω, smul_zero, add_zero,
    lieAd_bathSimilarityGenerator_posOp τ hm hω, bathDysonEquiv_posOp τ hm hω]; module

private theorem lieAd_sq_bathSimilarityGenerator_aDagOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) : lieAd (bathSimilarityGenerator m ω τ)
      (lieAd (bathSimilarityGenerator m ω τ) (aDagOp i)) = 0 := by
  rw [aDagOp_eq_posOp_momOp hm hω]; simp only [map_sub, map_smul,
    lieAd_sq_bathSimilarityGenerator_posOp τ hm hω, lieAd_sq_bathSimilarityGenerator_momOp,
    smul_zero, sub_self]

private theorem lieAd_sq_bathSimilarityGenerator_aOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) : lieAd (bathSimilarityGenerator m ω τ)
      (lieAd (bathSimilarityGenerator m ω τ) (aOp i)) = 0 := by
  rw [aOp_eq_posOp_momOp hm hω]; simp only [map_add, map_smul,
    lieAd_sq_bathSimilarityGenerator_posOp τ hm hω, lieAd_sq_bathSimilarityGenerator_momOp,
    smul_zero, add_zero]

/-- Finite BCH match on `aDagOp i` for `0 < m` and `0 < ω i`. -/
theorem bch_bathSimilarityGenerator_aDagOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ) (lieAd (bathSimilarityGenerator m ω τ)
        (lieAd (bathSimilarityGenerator m ω τ) (aDagOp i))) = 0 ∧
      aDagOp i + lieAd (bathSimilarityGenerator m ω τ) (aDagOp i) +
        (1 / 2 : ℂ) • lieAd (bathSimilarityGenerator m ω τ)
          (lieAd (bathSimilarityGenerator m ω τ) (aDagOp i)) =
        bathDysonEquiv τ (aDagOp i) := by
  refine ⟨by rw [lieAd_sq_bathSimilarityGenerator_aDagOp (m := m) (ω := ω) τ hm hω, map_zero], ?_⟩
  rw [aDagOp_eq_posOp_momOp hm hω]; simpa only [sub_eq_add_neg, ← neg_smul] using bch_add
    (bch_smul _ (bch_bathSimilarityGenerator_posOp (m := m) (ω := ω) τ hm hω).2)
    (bch_smul _ (bch_bathSimilarityGenerator_momOp m ω τ i).2)

/-- Finite BCH match on `aOp i` for `0 < m` and `0 < ω i`. -/
theorem bch_bathSimilarityGenerator_aOp {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} (τ : ℝ)
    {i : Fin M} (hm : 0 < m) (hω : 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ) (lieAd (bathSimilarityGenerator m ω τ)
        (lieAd (bathSimilarityGenerator m ω τ) (aOp i))) = 0 ∧
      aOp i + lieAd (bathSimilarityGenerator m ω τ) (aOp i) +
        (1 / 2 : ℂ) • lieAd (bathSimilarityGenerator m ω τ)
          (lieAd (bathSimilarityGenerator m ω τ) (aOp i)) =
        bathDysonEquiv τ (aOp i) := by
  refine ⟨by rw [lieAd_sq_bathSimilarityGenerator_aOp (m := m) (ω := ω) τ hm hω, map_zero], ?_⟩
  rw [aOp_eq_posOp_momOp hm hω]; exact bch_add
    (bch_smul _ (bch_bathSimilarityGenerator_posOp (m := m) (ω := ω) τ hm hω).2)
    (bch_smul _ (bch_bathSimilarityGenerator_momOp m ω τ i).2)

/-- Finite BCH match on `bathNonHermitianHam`. -/
theorem bch_bathSimilarityGenerator_bathNonHermitianHam {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ}
    (ζ δ τ : ℝ) (hm : 0 < m) (hω : ∀ i, 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ) (lieAd (bathSimilarityGenerator m ω τ)
        (lieAd (bathSimilarityGenerator m ω τ) (bathNonHermitianHam m k ω ζ δ τ))) = 0 ∧
      bathNonHermitianHam m k ω ζ δ τ +
          lieAd (bathSimilarityGenerator m ω τ) (bathNonHermitianHam m k ω ζ δ τ) +
          (1 / 2 : ℂ) • lieAd (bathSimilarityGenerator m ω τ)
            (lieAd (bathSimilarityGenerator m ω τ) (bathNonHermitianHam m k ω ζ δ τ)) =
        bathDysonEquiv τ (bathNonHermitianHam m k ω ζ δ τ) := by
  refine ⟨?_, ?_⟩
  · rw [bathNonHermitianHam_def, map_sum, map_sum, map_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hx2 := lieAd_sq_bathSimilarityGenerator_posOp (m := m) (ω := ω) τ hm (hω i)
    have hp2 := lieAd_sq_bathSimilarityGenerator_momOp m ω τ i; simp only [sq, map_add, map_smul]
    rw [lieAd_cubed_mul_of_sq_zero hp2 hp2, lieAd_cubed_mul_of_sq_zero hx2 hx2,
      lieAd_cubed_mul_of_sq_zero hx2 hp2, lieAd_cubed_mul_of_sq_zero hp2 hx2]; simp
  · rw [bathNonHermitianHam_def, map_sum, map_sum, map_sum, Finset.smul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hx2 := lieAd_sq_bathSimilarityGenerator_posOp (m := m) (ω := ω) τ hm (hω i)
    have hp2 := lieAd_sq_bathSimilarityGenerator_momOp m ω τ i
    have hx1 : posOp m ω i + lieAd (bathSimilarityGenerator m ω τ) (posOp m ω i) =
        bathDysonEquiv τ (posOp m ω i) := by
      have h := (bch_bathSimilarityGenerator_posOp (m := m) (ω := ω) τ hm (hω i)).2
      rwa [hx2, smul_zero, add_zero] at h
    have hp1 : momOp m ω i + lieAd (bathSimilarityGenerator m ω τ) (momOp m ω i) =
        bathDysonEquiv τ (momOp m ω i) := by
      have h := (bch_bathSimilarityGenerator_momOp m ω τ i).2; rwa [hp2, smul_zero, add_zero] at h
    simp only [sq]; exact bch_add (bch_add
      (bch_smul _ (bch_two_mul_of_sq_zero (bathDysonEquiv τ) hp2 hp2 hp1 hp1))
      (bch_smul _ (bch_two_mul_of_sq_zero (bathDysonEquiv τ) hx2 hx2 hx1 hx1)))
      (bch_smul _ (bch_add (bch_two_mul_of_sq_zero (bathDysonEquiv τ) hx2 hp2 hx1 hp1)
        (bch_two_mul_of_sq_zero (bathDysonEquiv τ) hp2 hx2 hp1 hx1)))

/-- Eq. (8) of `NH_open.tex:136`: under $0 < m$, $0 < \omega_i$, and $k_i = m \omega_i^2$,
`bathDysonEquiv τ` transforms `bathNonHermitianHam` into `bathHermitianHam`. -/
theorem bathDysonEquiv_bathNonHermitianHam {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ} (ζ δ τ : ℝ)
    (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    bathDysonEquiv τ (bathNonHermitianHam m k ω ζ δ τ) = bathHermitianHam m k ω ζ δ := by
  rw [bathNonHermitianHam_def, bathHermitianHam_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hω, hki⟩ := hk i; have hmne := hm.ne'; have hwne := hω.ne'
  set x := posOp m ω i; set p := momOp m ω i
  set a : ℂ := -(2 * Complex.I * ((τ / (m * ω i) : ℝ) : ℂ))
  have hx : bathDysonEquiv τ x = x + a • p := by
    rw [bathDysonEquiv_posOp τ hm hω, sub_eq_add_neg, ← neg_smul]
  have hp : bathDysonEquiv τ p = p := bathDysonEquiv_momOp m ω τ i
  simp only [map_add, map_smul, map_pow, map_mul, hx, hp]
  rw [show (x + a • p) ^ 2 = x ^ 2 + a • (x * p + p * x) + a ^ 2 • p ^ 2 by
      simp only [sq, add_mul, mul_add, smul_mul_assoc, mul_smul_comm]; module,
    show (x + a • p) * p + p * (x + a • p) = (x * p + p * x) + (2 * a) • p ^ 2 by
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, ← sq]; module]
  simp only [smul_add, smul_smul]
  have ha2 : a ^ 2 = -((4 * τ ^ 2 / (m ^ 2 * ω i ^ 2) : ℝ) : ℂ) := by
    rw [show a ^ 2 = 4 * Complex.I ^ 2 * ((τ / (m * ω i) : ℝ) : ℂ) ^ 2 by dsimp [a]; ring,
      Complex.I_sq]; push_cast; field_simp [hmne, hwne]
  have hca1 : ((δ * k i / 2 : ℝ) : ℂ) * a + (Complex.I * (δ * τ * ω i : ℝ) : ℂ) = 0 := by
    dsimp [a]; rw [hki]; push_cast; field_simp [hmne, hwne]; ring
  have hcp : (((ζ - 4 * δ * τ ^ 2) / (2 * m) : ℝ) : ℂ) + ((δ * k i / 2 : ℝ) : ℂ) * a ^ 2 +
      (Complex.I * (δ * τ * ω i : ℝ) : ℂ) * (2 * a) = ((ζ / (2 * m) : ℝ) : ℂ) := by
    rw [ha2, hki, show (Complex.I * (δ * τ * ω i : ℝ) : ℂ) * (2 * a) = -Complex.I ^ 2 *
      (4 * (δ : ℂ) * (τ : ℂ) * (ω i : ℂ) * ((τ / (m * ω i) : ℝ) : ℂ)) by
        dsimp [a]; push_cast; ring, Complex.I_sq]; push_cast; field_simp [hmne, hwne]; ring
  have hcollect : ∀ (c₁ c₂ c₃ c₄ c₅ c₆ : ℂ),
      c₁ • p ^ 2 + (c₂ • x ^ 2 + (c₃ • (x * p) + c₃ • (p * x)) + c₄ • p ^ 2) +
          (c₅ • (x * p) + c₅ • (p * x) + c₆ • p ^ 2) =
        (c₁ + c₄ + c₆) • p ^ 2 + c₂ • x ^ 2 + (c₃ + c₅) • (x * p + p * x) := by
    intro _ _ _ _ _ _; rw [smul_add]; module
  rw [hcollect, hcp, hca1, zero_smul, add_zero]

private theorem posOp_sq_eq_ladder {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) : posOp m ω i ^ 2 = (((2 * m * ω i : ℝ)⁻¹ : ℝ) : ℂ) •
      (aDagOp i ^ 2 + aOp i ^ 2 + (2 : ℂ) • (aDagOp i * aOp i) + 1) := by
  have hc : (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) ^ 2 = (((2 * m * ω i : ℝ)⁻¹ : ℝ) : ℂ) := by
    exact_mod_cast (by rw [inv_pow, Real.sq_sqrt (by positivity)] :
      (Real.sqrt (2 * m * ω i))⁻¹ ^ 2 = (2 * m * ω i)⁻¹)
  have h1 : (aDagOp i + aOp i) ^ 2 =
      aDagOp i ^ 2 + aOp i ^ 2 + (2 : ℂ) • (aDagOp i * aOp i) + 1 := by
    rw [sq, add_mul, mul_add, mul_add, aOp_mul_aDagOp i, two_smul]; noncomm_ring
  rw [posOp_apply, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq, hc, h1]

private theorem momOp_sq_eq_ladder {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) : momOp m ω i ^ 2 = ((m * ω i / 2 : ℝ) : ℂ) •
      (-aDagOp i ^ 2 - aOp i ^ 2 + (2 : ℂ) • (aDagOp i * aOp i) + 1) := by
  have hc : (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) ^ 2 = -((m * ω i / 2 : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have h1 : (aDagOp i - aOp i) ^ 2 =
      aDagOp i ^ 2 + aOp i ^ 2 - (2 : ℂ) • (aDagOp i * aOp i) - 1 := by
    rw [sq, sub_mul, mul_sub, mul_sub, aOp_mul_aDagOp i, two_smul]; noncomm_ring
  rw [momOp_apply, sq, smul_mul_assoc, mul_smul_comm, smul_smul, ← sq, ← sq, hc, h1, neg_smul,
    ← smul_neg]; congr 1; module

private theorem posOp_momOp_anti_eq_ladder {M : ℕ} {m : ℝ} {ω : Fin M → ℝ} {i : Fin M}
    (hm : 0 < m) (hω : 0 < ω i) : posOp m ω i * momOp m ω i + momOp m ω i * posOp m ω i =
      (Complex.I * (1 / 2 : ℂ)) • ((2 : ℂ) • (aDagOp i ^ 2 - aOp i ^ 2)) := by
  have hc : (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ) *
      (Complex.I * (Real.sqrt (m * ω i / 2) : ℂ)) = Complex.I * (1 / 2 : ℂ) := by
    rw [mul_left_comm, mul_comm (((Real.sqrt (2 * m * ω i))⁻¹ : ℝ) : ℂ),
      (posOp_momOp_coeffs hm hω).1]
  have h1 : (aDagOp i + aOp i) * (aDagOp i - aOp i) +
      (aDagOp i - aOp i) * (aDagOp i + aOp i) = (2 : ℂ) • (aDagOp i ^ 2 - aOp i ^ 2) := by
    rw [two_smul, sq, sq]; noncomm_ring
  rw [posOp_apply, momOp_apply]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm (Complex.I * _), ← smul_add,
    h1, hc]

/-- Eq. (9) bath ladder identity (`NH_open.tex:141–142`). -/
theorem bathNonHermitianHam_eq_ladder {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ} (ζ δ τ : ℝ)
    (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    bathNonHermitianHam m k ω ζ δ τ = ∑ i : Fin M, (ω i : ℂ) •
      ((bathThetaPlus δ τ ζ : ℂ) • aOp i ^ 2 + (bathThetaMinus δ τ ζ : ℂ) • aDagOp i ^ 2 +
        (((ζ + δ) / 4 - δ * τ ^ 2 : ℝ) : ℂ) • ((2 : ℂ) • (aDagOp i * aOp i) + 1)) := by
  rw [bathNonHermitianHam_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hω, hki⟩ := hk i; have hmne := hm.ne'; have hwne := hω.ne'
  rw [momOp_sq_eq_ladder hm hω, posOp_sq_eq_ladder hm hω, posOp_momOp_anti_eq_ladder hm hω,
    smul_smul, smul_smul, smul_smul,
    show (((ζ - 4 * δ * τ ^ 2) / (2 * m) : ℝ) : ℂ) * ((m * ω i / 2 : ℝ) : ℂ) =
      (ω i : ℂ) * (((ζ - 4 * δ * τ ^ 2) / 4 : ℝ) : ℂ) by push_cast; field_simp [hmne]; ring,
    show ((δ * k i / 2 : ℝ) : ℂ) * (((2 * m * ω i : ℝ)⁻¹ : ℝ) : ℂ) =
      (ω i : ℂ) * ((δ / 4 : ℝ) : ℂ) by rw [hki]; push_cast; field_simp [hmne, hwne]; ring,
    show (Complex.I * (δ * τ * ω i : ℝ) : ℂ) * (Complex.I * (1 / 2 : ℂ)) =
      (ω i : ℂ) * (-((δ * τ / 2 : ℝ) : ℂ)) by
        rw [mul_assoc, mul_left_comm (Complex.I), ← mul_assoc Complex.I, Complex.I_mul_I]
        push_cast; ring,
    mul_smul, mul_smul, mul_smul, ← smul_add, ← smul_add]; congr 1
  simp only [bathThetaPlus_apply, bathThetaMinus_apply]
  have hcomb : ∀ (a b c : ℂ) (x y z w : WeylAlgebra ℂ (Fin M)),
      a • (-y - x + (2 : ℂ) • z + w) + b • (y + x + (2 : ℂ) • z + w) +
          c • ((2 : ℂ) • (y - x)) =
        (b - a - 2 * c) • x + (b - a + 2 * c) • y + (a + b) • ((2 : ℂ) • z + w) := by
    intro _ _ _ _ _ _ _; rw [two_smul]; module
  rw [hcomb _ _ _ (aOp i ^ 2) (aDagOp i ^ 2) (aDagOp i * aOp i) 1]
  have hs1 : (((δ / 4 : ℝ) : ℂ) - (((ζ - 4 * δ * τ ^ 2) / 4 : ℝ) : ℂ) -
      2 * (-((δ * τ / 2 : ℝ) : ℂ))) = ((δ * (τ + 1 / 2) ^ 2 - ζ / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hs2 : (((δ / 4 : ℝ) : ℂ) - (((ζ - 4 * δ * τ ^ 2) / 4 : ℝ) : ℂ) +
      2 * (-((δ * τ / 2 : ℝ) : ℂ))) = ((δ * (τ - 1 / 2) ^ 2 - ζ / 4 : ℝ) : ℂ) := by
    push_cast; ring
  have hs3 : ((((ζ - 4 * δ * τ ^ 2) / 4 : ℝ) : ℂ) + ((δ / 4 : ℝ) : ℂ)) =
      (((ζ + δ) / 4 - δ * τ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hs1, hs2, hs3]

/-- Eq. (10) bath ladder identity (`NH_open.tex:149`). -/
theorem bathHermitianHam_eq_ladder {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ} (ζ δ : ℝ)
    (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    bathHermitianHam m k ω ζ δ = ∑ i : Fin M, (ω i : ℂ) •
      ((((ζ + δ) / 2 : ℝ) : ℂ) • (aDagOp i * aOp i + (1 / 2 : ℂ) • (1 : WeylAlgebra ℂ (Fin M))) +
        (((δ - ζ) / 4 : ℝ) : ℂ) • (aOp i ^ 2 + aDagOp i ^ 2)) := by
  have h0 : bathNonHermitianHam m k ω ζ δ 0 = bathHermitianHam m k ω ζ δ := by
    rw [bathNonHermitianHam_def, bathHermitianHam_def]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [← h0, bathNonHermitianHam_eq_ladder ζ δ 0 hm hk]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg ((ω i : ℂ) • ·) ?_
  have hsplit : ∀ (a c : ℂ) (x y z w : WeylAlgebra ℂ (Fin M)),
      a • x + a • y + c • (z + z + w) = (2 * c) • (z + (1 / 2 : ℂ) • w) + a • (x + y) := by
    intro _ _ _ _ _ _; simp only [smul_add, smul_smul]; norm_num; module
  rw [show bathThetaPlus δ 0 ζ = bathThetaMinus δ 0 ζ by simp,
    show (bathThetaMinus δ 0 ζ : ℂ) = (((δ - ζ) / 4 : ℝ) : ℂ) by simp; ring, two_smul, hsplit,
    show (2 : ℂ) * (((ζ + δ) / 4 - δ * (0 : ℝ) ^ 2 : ℝ) : ℂ) = (((ζ + δ) / 2 : ℝ) : ℂ) by
      push_cast; ring]

/-- Specialization of Eq. (10) at $\zeta = 1, \delta = 1$. -/
theorem bathHermitianHam_eq_ladder_one_one {M : ℕ} {m : ℝ} {k ω : Fin M → ℝ}
    (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) : bathHermitianHam m k ω 1 1 =
      ∑ i : Fin M, (ω i : ℂ) • (aDagOp i * aOp i +
        (1 / 2 : ℂ) • (1 : WeylAlgebra ℂ (Fin M))) := by
  rw [bathHermitianHam_eq_ladder 1 1 hm hk]
  exact Finset.sum_congr rfl fun i _ ↦ by push_cast; norm_num

/-! ### 3. Composite Dyson Similarity and Total Hamiltonians (Eqs. (9)–(10)) -/

/-- Qubit Dyson similarity automorphism `A ↦ η_S A η_S^{-1}` on `Matrix (Fin 2) (Fin 2) ℂ`. -/
def qubitDysonEquiv (αS : ℝ) : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun A := etaSystem αS * A * (etaSystem αS)⁻¹
  invFun B := (etaSystem αS)⁻¹ * B * etaSystem αS
  left_inv A := by simp only [etaSystem_inv, Matrix.mul_assoc]; rw [etaSystem_inv_mul,
    Matrix.mul_one, ← Matrix.mul_assoc, etaSystem_inv_mul, Matrix.one_mul]
  right_inv B := by simp only [etaSystem_inv, Matrix.mul_assoc]; rw [etaSystem_mul_inv,
    Matrix.mul_one, ← Matrix.mul_assoc, etaSystem_mul_inv, Matrix.one_mul]
  map_mul' A B := by
    rw [etaSystem_inv]
    calc etaSystem αS * (A * B) * etaSystem (-αS)
        = (etaSystem αS * A) * (etaSystem (-αS) * etaSystem αS) * (B * etaSystem (-αS)) := by
          rw [etaSystem_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (etaSystem αS * A * etaSystem (-αS)) * (etaSystem αS * B * etaSystem (-αS)) := by
          simp only [Matrix.mul_assoc]
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' _ := by simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, etaSystem_inv, etaSystem_mul_inv]
/-- Definitional equality for `qubitDysonEquiv`. -/
theorem qubitDysonEquiv_def (αS : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDysonEquiv αS A = etaSystem αS * A * (etaSystem αS)⁻¹ := by rfl
/-- Evaluation of `qubitDysonEquiv`. -/
@[simp] theorem qubitDysonEquiv_apply (αS : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) :
    qubitDysonEquiv αS A = etaSystem αS * A * (etaSystem αS)⁻¹ := by rfl

/-- Composite Dyson similarity equivalence $\eta_S \otimes \eta_E$. -/
def compositeDysonEquiv {M : ℕ} (αS τ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) ≃ₐ[ℂ]
      Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  Algebra.TensorProduct.congr (qubitDysonEquiv αS) (bathDysonEquiv (M := M) τ)
/-- Unapplied definitional equality for `compositeDysonEquiv`. -/
theorem compositeDysonEquiv_def {M : ℕ} (αS τ : ℝ) : compositeDysonEquiv (M := M) αS τ =
    Algebra.TensorProduct.congr (qubitDysonEquiv αS) (bathDysonEquiv (M := M) τ) := by rfl
/-- Action of `compositeDysonEquiv` on a pure tensor `A ⊗ₜ w`. -/
@[simp] theorem compositeDysonEquiv_tmul {M : ℕ} (αS τ : ℝ)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (w : WeylAlgebra ℂ (Fin M)) :
    compositeDysonEquiv αS τ (A ⊗ₜ[ℂ] w) = qubitDysonEquiv αS A ⊗ₜ[ℂ] bathDysonEquiv τ w := by rfl

/-- Hermitian bath interaction operator $\sum_i (c_i a_i^\dagger + c_i^* a_i)$. -/
def interactionBath {M : ℕ} (c : Fin M → ℂ) : WeylAlgebra ℂ (Fin M) :=
  ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i)
/-- Definitional equality for `interactionBath`. -/
theorem interactionBath_def {M : ℕ} (c : Fin M → ℂ) :
    interactionBath c = ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i) := by rfl

/-- Non-Hermitian bath interaction operator (`NH_open.tex:138`). -/
def interactionBathNH {M : ℕ} (τ : ℝ) (c : Fin M → ℂ) : WeylAlgebra ℂ (Fin M) :=
  ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i +
    (τ : ℂ) • (c i + star (c i)) • (aOp i - aDagOp i))
/-- Definitional equality for `interactionBathNH`. -/
theorem interactionBathNH_def {M : ℕ} (τ : ℝ) (c : Fin M → ℂ) : interactionBathNH τ c =
    ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i +
      (τ : ℂ) • (c i + star (c i)) • (aOp i - aDagOp i)) := by rfl

/-- `bathDysonEquiv τ` transforms `interactionBathNH τ c` to `interactionBath c`. -/
theorem bathDysonEquiv_interactionBathNH {M : ℕ} (τ : ℝ) (c : Fin M → ℂ) :
    bathDysonEquiv τ (interactionBathNH τ c) = interactionBath c := by
  rw [interactionBathNH_def, interactionBath_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [map_add, map_sub, map_smul, bathDysonEquiv_aDagOp, bathDysonEquiv_aOp]; module

/-- Finite BCH match on `interactionBathNH τ c` for `0 < m` and `∀ i, 0 < ω i`. -/
theorem bch_bathSimilarityGenerator_interactionBathNH {M : ℕ} {m : ℝ} {ω : Fin M → ℝ}
    (τ : ℝ) (c : Fin M → ℂ) (hm : 0 < m) (hω : ∀ i, 0 < ω i) :
    lieAd (bathSimilarityGenerator m ω τ) (lieAd (bathSimilarityGenerator m ω τ)
        (lieAd (bathSimilarityGenerator m ω τ) (interactionBathNH τ c))) = 0 ∧
      interactionBathNH τ c + lieAd (bathSimilarityGenerator m ω τ) (interactionBathNH τ c) +
        (1 / 2 : ℂ) • lieAd (bathSimilarityGenerator m ω τ)
          (lieAd (bathSimilarityGenerator m ω τ) (interactionBathNH τ c)) =
        bathDysonEquiv τ (interactionBathNH τ c) := by
  have h2 : lieAd (bathSimilarityGenerator m ω τ)
      (lieAd (bathSimilarityGenerator m ω τ) (interactionBathNH τ c)) = 0 := by
    rw [interactionBathNH_def, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ by simp only [map_add, map_sub, map_smul,
      lieAd_sq_bathSimilarityGenerator_aDagOp (m := m) (ω := ω) τ hm (hω i),
      lieAd_sq_bathSimilarityGenerator_aOp (m := m) (ω := ω) τ hm (hω i),
      smul_zero, sub_self, add_zero]
  refine ⟨by rw [h2, map_zero], ?_⟩
  rw [h2, smul_zero, add_zero, interactionBathNH_def, map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 := (bch_bathSimilarityGenerator_aDagOp (m := m) (ω := ω) τ hm (hω i)).2
  have h3 := (bch_bathSimilarityGenerator_aOp (m := m) (ω := ω) τ hm (hω i)).2
  rw [lieAd_sq_bathSimilarityGenerator_aDagOp (m := m) (ω := ω) τ hm (hω i),
    smul_zero, add_zero] at h1
  rw [lieAd_sq_bathSimilarityGenerator_aOp (m := m) (ω := ω) τ hm (hω i),
    smul_zero, add_zero] at h3
  simp only [map_add, map_sub, map_smul, ← h1, ← h3]; module

/-- Non-Hermitian interaction Hamiltonian $\mathcal{H}_{\mathrm{int}}^{\mathrm{NH}}$
(`NH_open.tex:138`). -/
def interactionHamNH {M : ℕ} (αS τ : ℝ) (c : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  qubitNH αS ⊗ₜ[ℂ] interactionBathNH τ c
/-- Definitional equality for `interactionHamNH`. -/
theorem interactionHamNH_def {M : ℕ} (αS τ : ℝ) (c : Fin M → ℂ) :
    interactionHamNH αS τ c = qubitNH αS ⊗ₜ[ℂ] ∑ i : Fin M,
      (c i • aDagOp i + star (c i) • aOp i +
        (τ : ℂ) • (c i + star (c i)) • (aOp i - aDagOp i)) := by rfl
/-- Tensor factorization of `interactionHamNH`. -/
theorem interactionHamNH_eq {M : ℕ} (αS τ : ℝ) (c : Fin M → ℂ) :
    interactionHamNH αS τ c = qubitNH αS ⊗ₜ[ℂ] interactionBathNH τ c := by rfl

/-- Hermitianized interaction Hamiltonian $\mathcal{H}_{\mathrm{int}} = E_1 \sigma_x \otimes
\sum_i (c_i a_i^\dagger + c_i^* a_i)$ (`NH_open.tex:138`). -/
def interactionHam {M : ℕ} (E1 : ℝ) (c : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] interactionBath c
/-- Definitional equality for `interactionHam`. -/
theorem interactionHam_def {M : ℕ} (E1 : ℝ) (c : Fin M → ℂ) : interactionHam E1 c =
    ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i) := by rfl
/-- Tensor factorization of `interactionHam`. -/
theorem interactionHam_eq {M : ℕ} (E1 : ℝ) (c : Fin M → ℂ) :
    interactionHam E1 c = ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] interactionBath c := by rfl

/-- Free Hermitianized Hamiltonian $\mathcal{H}_0 = \mathcal{H}_S \otimes 1 + 1 \otimes
\mathcal{H}_E$ (`NH_open.tex:157`). -/
def totalHamFree {M : ℕ} (E1 m : ℝ) (k ω : Fin M → ℝ) (ζ δ : ℝ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] 1 +
    (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] bathHermitianHam m k ω ζ δ
/-- Definitional equality for `totalHamFree`. -/
theorem totalHamFree_def {M : ℕ} (E1 m : ℝ) (k ω : Fin M → ℝ) (ζ δ : ℝ) :
    totalHamFree E1 m k ω ζ δ = ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] 1 +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] bathHermitianHam m k ω ζ δ := by rfl

/-- Total non-Hermitian spin-boson Hamiltonian $\mathcal{H}^{\mathrm{NH}}$ of Eq. (9)
(`NH_open.tex:140–145`). -/
def totalHamNH {M : ℕ} (αS m : ℝ) (k ω : Fin M → ℝ) (ζ δ τ : ℝ) (c : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  qubitNH αS ⊗ₜ[ℂ] 1 + (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] bathNonHermitianHam m k ω ζ δ τ +
    interactionHamNH αS τ c
/-- Definitional equality for `totalHamNH`. -/
theorem totalHamNH_def {M : ℕ} (αS m : ℝ) (k ω : Fin M → ℝ) (ζ δ τ : ℝ) (c : Fin M → ℂ) :
    totalHamNH αS m k ω ζ δ τ c = qubitNH αS ⊗ₜ[ℂ] 1 +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] bathNonHermitianHam m k ω ζ δ τ +
      interactionHamNH αS τ c := by rfl

/-- Total Hermitianized spin-boson Hamiltonian $\mathcal{H}$ of Eq. (10)
(`NH_open.tex:148–149`). -/
def totalHam {M : ℕ} (E1 m : ℝ) (k ω : Fin M → ℝ) (ζ δ : ℝ) (c : Fin M → ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ ⊗[ℂ] WeylAlgebra ℂ (Fin M) :=
  totalHamFree E1 m k ω ζ δ + interactionHam E1 c
/-- Definitional equality for `totalHam`. -/
theorem totalHam_def {M : ℕ} (E1 m : ℝ) (k ω : Fin M → ℝ) (ζ δ : ℝ) (c : Fin M → ℂ) :
    totalHam E1 m k ω ζ δ c = totalHamFree E1 m k ω ζ δ + interactionHam E1 c := by rfl

/-- Full Eq. (9) ladder form of `totalHamNH` (`NH_open.tex:140–145`). -/
theorem totalHamNH_eq_ladder {M : ℕ} {αS m : ℝ} {k ω : Fin M → ℝ} (ζ δ τ : ℝ) (c : Fin M → ℂ)
    (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    totalHamNH αS m k ω ζ δ τ c = qubitNH αS ⊗ₜ[ℂ] 1 +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] ∑ i : Fin M, (ω i : ℂ) •
        ((bathThetaPlus δ τ ζ : ℂ) • aOp i ^ 2 + (bathThetaMinus δ τ ζ : ℂ) • aDagOp i ^ 2 +
          (((ζ + δ) / 4 - δ * τ ^ 2 : ℝ) : ℂ) • ((2 : ℂ) • (aDagOp i * aOp i) + 1)) +
      qubitNH αS ⊗ₜ[ℂ] ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i +
        (τ : ℂ) • (c i + star (c i)) • (aOp i - aDagOp i)) := by
  rw [totalHamNH_def, bathNonHermitianHam_eq_ladder ζ δ τ hm hk, interactionHamNH_def]

/-- Full Eq. (10) ladder form of `totalHam` (`NH_open.tex:148–149`). -/
theorem totalHam_eq_ladder {M : ℕ} {E1 m : ℝ} {k ω : Fin M → ℝ} (ζ δ : ℝ) (c : Fin M → ℂ)
    (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    totalHam E1 m k ω ζ δ c = ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] 1 +
      ((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] ∑ i : Fin M, (c i • aDagOp i + star (c i) • aOp i) +
      (1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₜ[ℂ] ∑ i : Fin M, (ω i : ℂ) •
        ((((ζ + δ) / 2 : ℝ) : ℂ) • (aDagOp i * aOp i +
          (1 / 2 : ℂ) • (1 : WeylAlgebra ℂ (Fin M))) +
          (((δ - ζ) / 4 : ℝ) : ℂ) • (aOp i ^ 2 + aDagOp i ^ 2)) := by
  rw [totalHam_def, totalHamFree_def, bathHermitianHam_eq_ladder ζ δ hm hk, interactionHam_def]
  abel

/-- `compositeDysonEquiv αS τ` maps `interactionHamNH αS τ c` to `interactionHam (qubitE1 αS) c`
for `|αS| < 1`. -/
theorem compositeDysonEquiv_interactionHamNH {M : ℕ} {αS : ℝ} (hα : |αS| < 1) (τ : ℝ)
    (c : Fin M → ℂ) :
    compositeDysonEquiv αS τ (interactionHamNH αS τ c) = interactionHam (qubitE1 αS) c := by
  rw [interactionHamNH_eq, interactionHam_eq, compositeDysonEquiv_tmul, qubitDysonEquiv_apply,
    etaSystem_conj_qubitNH hα, bathDysonEquiv_interactionBathNH]

/-- Composite similarity theorem (Eqs. (9)–(10)): for `|αS| < 1`, `0 < m`, and
`∀ i, 0 < ω i ∧ k i = m * ω i ^ 2`, `compositeDysonEquiv αS τ` maps `totalHamNH` to
`totalHam (qubitE1 αS)`. -/
theorem compositeDysonEquiv_totalHamNH {M : ℕ} {αS m : ℝ} {k ω : Fin M → ℝ} (ζ δ τ : ℝ)
    (c : Fin M → ℂ) (hα : |αS| < 1) (hm : 0 < m) (hk : ∀ i, 0 < ω i ∧ k i = m * ω i ^ 2) :
    compositeDysonEquiv αS τ (totalHamNH αS m k ω ζ δ τ c) =
      totalHam (qubitE1 αS) m k ω ζ δ c := by
  rw [totalHamNH_def, totalHam_def, totalHamFree_def, map_add, map_add,
    compositeDysonEquiv_tmul, compositeDysonEquiv_tmul, map_one, map_one,
    qubitDysonEquiv_apply, etaSystem_conj_qubitNH hα,
    bathDysonEquiv_bathNonHermitianHam ζ δ τ hm hk, compositeDysonEquiv_interactionHamNH hα τ c]

/-- The Hermitianized qubit system Hamiltonian $E_1 \sigma_x \otimes 1$ commutes with
`interactionHam E1 c` (`NH_open.tex:192`). -/
theorem commute_systemHam_interactionHam {M : ℕ} (E1 : ℝ) (c : Fin M → ℂ) :
    (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] (1 : WeylAlgebra ℂ (Fin M))) * interactionHam E1 c -
      interactionHam E1 c * (((E1 : ℂ) • sigmaX) ⊗ₜ[ℂ] (1 : WeylAlgebra ℂ (Fin M))) = 0 := by
  rw [interactionHam_eq]
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, sub_self]

/-- For the special choice $\zeta = 1 + 4 \tau^2$ and $\delta = 1$ (`NH_open.tex:249`),
`bathNonHermitianHam` reduces to the non-Hermitian harmonic-oscillator bath Hamiltonian
$\sum_i (p_i^2 / (2 m) + (k_i / 2) x_i^2 + i \tau \omega_i (x_i p_i + p_i x_i))$. -/
theorem bathNonHermitianHam_quad_tau {M : ℕ} (m : ℝ) (k ω : Fin M → ℝ) (τ : ℝ) :
    bathNonHermitianHam m k ω (1 + 4 * τ ^ 2) 1 τ =
      ∑ i : Fin M, (((1 / (2 * m) : ℝ) : ℂ) • momOp m ω i ^ 2 +
        ((k i / 2 : ℝ) : ℂ) • posOp m ω i ^ 2 + (Complex.I * (τ * ω i : ℝ) : ℂ) •
          (posOp m ω i * momOp m ω i + momOp m ω i * posOp m ω i)) := by
  rw [bathNonHermitianHam_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (1 + 4 * τ ^ 2 - 4 * 1 * τ ^ 2) / (2 * m) = 1 / (2 * m) := by ring
  have h2 : 1 * k i / 2 = k i / 2 := by ring
  have h3 : 1 * τ * ω i = τ * ω i := by ring
  rw [h1, h2, h3]

end Papers.arxiv_2511_09990

end

end
