module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nigel Hitchin, "Remarks on the intersection
   of two quadrics", arXiv:2506.23671, https://arxiv.org/abs/2506.23671. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.WeylAlgebra.PolynomialBasis
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Papers.arxiv_2506_23671.SymplecticQuotient
public import TauCeti.RingTheory.Derivation.DifferentialOperator
public import TauCeti.RingTheory.Derivation.Localization

import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring

/-!
# Commuting Differential Operators on the Half-Canonical Bundle

This module formalizes Section 6 (*Differential operators*) of Nigel Hitchin, *Remarks on the
intersection of two quadrics* (`arXiv:2506.23671`).

## Main declarations

- `kohno_drinfeld_commute`: general Kohno–Drinfeld commutativity for Gaudin/KZ-type operators
  `Δᵢ = ∑_{j ≠ i} (μᵢ - μⱼ)⁻¹ • Ωᵢⱼ` in any associative `K`-algebra.
- `rotDerivGen`, `rotOpGen`, `omegaOpGen`, `deltaOpGen`, `eulerOp`, `qElem`, `q1Elem`:
  generalized `𝔰𝔬(N)` rotation derivations `Xᵢⱼ = xᵢ ∂ⱼ - xⱼ ∂ᵢ`, quadratic operators
  `Ωᵢⱼ = Xᵢⱼ²`, and second-order operators `Δᵢ` on any commutative `K`-algebra equipped with
  commuting coordinate derivations.
- `rotOpGen_bracket_shared`, `so3_casimir_commute_gen`, `deltaOpGen_commute`: `𝔰𝔬(N)` bracket
  relations, `𝔰𝔬(3)` Casimir commutation, and pairwise commutativity `[Δᵢ, Δⱼ] = 0`.
- `deltaOpGen_q1Elem`, `deltaOpGen_mul_q1Elem`, `deltaOpGen_preserves_quadricIdeal_halfCanonical`:
  exact action of `Δᵢ` on `q₁` and `f q₁`, showing that `Δᵢ` preserves the defining ideal
  `(q, q₁)` on local sections of `𝒪(k)` precisely for the half-canonical weight
  `2k = -(N - 4)`, corresponding to `K_X^{1/2} ≅ 𝒪(-(N - 4)/2)`.
- `rotOp`, `rotDeriv`, `omegaOp`, `deltaOp`, `deltaOp_mem_weylAlgebra`,
  `deltaOp_mem_differentialOperators_two`, `deltaOp_commute`: concrete realization in the Weyl
  algebra `MvPolynomial.weylAlgebra K (Fin N)` and `TauCeti.differentialOperators` of order `2`.
- `locX`, `locPderiv`, `deltaOpLoc`, `deltaOpLoc_commute`,
  `deltaOpLoc_preserves_quadricIdeal_halfCanonical`, `halfCanonical_benchmark_fin6`: instantiation
  on the affine projective chart `D₊(x_{i₀}) ⊂ ℙ^{N-1}` (`Localization.Away (MvPolynomial.X i₀)`),
  exhibiting nonzero local sections of negative degree `k - 2` (including `N = 6, k = -1`).

## Source correspondence

- `laumon12.tex`, Section 6 (lines 220–239).

## Formalization Notes

None in this section.
-/

public section

namespace Papers.arxiv_2506_23671

open scoped BigOperators

section KohnoDrinfeld

private lemma commute_iff_sub_eq_zero {A : Type*} [Ring A] {a b : A} :
    Commute a b ↔ a * b - b * a = 0 :=
  ⟨fun h ↦ sub_eq_zero.mpr h.eq, fun h ↦ sub_eq_zero.mp h⟩

private lemma so3_casimir_commute_ring {A : Type*} [Ring A] {a b c : A}
    (hab : a * b - b * a = -c) (hac : a * c - c * a = b) :
    Commute a (b * b + c * c) := by
  rw [commute_iff_sub_eq_zero]
  have h1 : a * (b * b + c * c) - (b * b + c * c) * a =
      (a * b - b * a) * b + b * (a * b - b * a) +
        (a * c - c * a) * c + c * (a * c - c * a) := by
    noncomm_ring
  rw [h1, hab, hac]
  noncomm_ring

/-- **Kohno–Drinfeld commutativity**: in any associative `K`-algebra `A`, operators
`Δᵢ = ∑_{k ≠ i} (μᵢ - μₖ)⁻¹ • Ωᵢₖ` built from pairwise distinct parameters `μ : Fin N → K` and
symmetric elements `Ωᵢⱼ = Ωⱼᵢ` satisfying the Kohno–Drinfeld relations (`[Ωᵢⱼ, Ωₖₗ] = 0` for
disjoint indices and `[Ωᵢⱼ, Ωᵢₖ + Ωⱼₖ] = 0` for distinct `i, j, k`) commute pairwise. -/
theorem kohno_drinfeld_commute {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {N : ℕ} (μ : Fin N → K) (hμ : Function.Injective μ)
    (Ω : Fin N → Fin N → A)
    (hsym : ∀ i j, Ω i j = Ω j i)
    (hdisj : ∀ i j k l, i ≠ k → i ≠ l → j ≠ k → j ≠ l → Commute (Ω i j) (Ω k l))
    (h3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → Commute (Ω i j) (Ω i k + Ω j k))
    (i j : Fin N) :
    Commute (∑ k ∈ Finset.univ.erase i, (μ i - μ k)⁻¹ • Ω i k)
      (∑ l ∈ Finset.univ.erase j, (μ j - μ l)⁻¹ • Ω j l) := by
  by_cases hij : i = j
  · subst hij; exact Commute.refl _
  rw [commute_iff_sub_eq_zero]
  set S : Finset (Fin N) := (Finset.univ.erase i).erase j
  have hSi : Finset.univ.erase i = insert j S :=
    (Finset.insert_erase (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)).symm
  have hSj : Finset.univ.erase j = insert i S := by
    ext k
    simp only [S, Finset.mem_erase, Finset.mem_insert, Finset.mem_univ, and_true]
    by_cases hki : k = i
    · subst hki; simp [hij]
    · by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hki, hkj]
  have hjS : j ∉ S := Finset.notMem_erase j _
  have hiS : i ∉ S := by simp [S]
  set a : A := (μ i - μ j)⁻¹ • Ω i j
  set b : A := (μ j - μ i)⁻¹ • Ω j i
  set Di : A := ∑ k ∈ S, (μ i - μ k)⁻¹ • Ω i k
  set Dj : A := ∑ l ∈ S, (μ j - μ l)⁻¹ • Ω j l
  have hsplit_i : ∑ k ∈ Finset.univ.erase i, (μ i - μ k)⁻¹ • Ω i k = a + Di := by
    rw [hSi, Finset.sum_insert hjS]
  have hsplit_j : ∑ l ∈ Finset.univ.erase j, (μ j - μ l)⁻¹ • Ω j l = b + Dj := by
    rw [hSj, Finset.sum_insert hiS]
  rw [hsplit_i, hsplit_j]
  have hexpand_total : (a + Di) * (b + Dj) - (b + Dj) * (a + Di) =
      (a * b - b * a) + (a * Dj - Dj * a) + (Di * b - b * Di) + (Di * Dj - Dj * Di) := by
    noncomm_ring
  have hcomm_ij : a * b - b * a = 0 := by
    simp only [a, b, hsym j i, smul_mul_smul_comm, mul_comm (μ i - μ j)⁻¹, sub_self]
  have hbr1 : a * Dj - Dj * a =
      ∑ k ∈ S, ((μ i - μ j)⁻¹ * (μ j - μ k)⁻¹) • (Ω i j * Ω j k - Ω j k * Ω i j) := by
    simp only [a, Dj, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (μ j - μ k)⁻¹, smul_sub]
  have hbr2 : Di * b - b * Di =
      ∑ k ∈ S, ((μ i - μ k)⁻¹ * (μ j - μ i)⁻¹) • (Ω i k * Ω j i - Ω j i * Ω i k) := by
    simp only [b, Di, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (μ j - μ i)⁻¹, smul_sub]
  have hbr3 : Di * Dj - Dj * Di =
      ∑ k ∈ S, ((μ i - μ k)⁻¹ * (μ j - μ k)⁻¹) • (Ω i k * Ω j k - Ω j k * Ω i k) := by
    have hmul1 : Di * Dj =
        ∑ k ∈ S, ∑ l ∈ S, ((μ i - μ k)⁻¹ * (μ j - μ l)⁻¹) • (Ω i k * Ω j l) := by
      rw [show Di * Dj = (∑ k ∈ S, (μ i - μ k)⁻¹ • Ω i k) * Dj from rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [show (μ i - μ k)⁻¹ • Ω i k * Dj =
            (μ i - μ k)⁻¹ • Ω i k * ∑ l ∈ S, (μ j - μ l)⁻¹ • Ω j l from rfl, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ smul_mul_smul_comm _ _ _ _
    have hmul2 : Dj * Di =
        ∑ k ∈ S, ∑ l ∈ S, ((μ i - μ k)⁻¹ * (μ j - μ l)⁻¹) • (Ω j l * Ω i k) := by
      have hswap : Dj * Di =
          ∑ l ∈ S, ∑ k ∈ S, ((μ j - μ l)⁻¹ * (μ i - μ k)⁻¹) • (Ω j l * Ω i k) := by
        rw [show Dj * Di = (∑ l ∈ S, (μ j - μ l)⁻¹ • Ω j l) * Di from rfl, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [show (μ j - μ l)⁻¹ • Ω j l * Di =
              (μ j - μ l)⁻¹ • Ω j l * ∑ k ∈ S, (μ i - μ k)⁻¹ • Ω i k from rfl, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ smul_mul_smul_comm _ _ _ _
      rw [hswap, Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [mul_comm (μ j - μ l)⁻¹]
    rw [hmul1, hmul2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [smul_sub]
    · intro l hl hlk
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hcomm : Commute (Ω i k) (Ω j l) := hdisj i k j l hij hli.symm hkj hlk.symm
      rw [← smul_sub, commute_iff_sub_eq_zero.mp hcomm, smul_zero]
    · intro hk'; exact absurd hk hk'
  rw [hexpand_total, hcomm_ij, zero_add, hbr1, hbr2, hbr3,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
  have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
  have h3_1 : Ω i j * Ω j k - Ω j k * Ω i j = -(Ω i j * Ω i k - Ω i k * Ω i j) := by
    have hc := commute_iff_sub_eq_zero.mp (h3 i j k hij hki.symm hkj.symm)
    have hsp : Ω i j * (Ω i k + Ω j k) - (Ω i k + Ω j k) * Ω i j =
        (Ω i j * Ω i k - Ω i k * Ω i j) + (Ω i j * Ω j k - Ω j k * Ω i j) := by noncomm_ring
    rw [hsp] at hc; exact eq_neg_of_add_eq_zero_right hc
  have h3_2 : Ω i k * Ω j k - Ω j k * Ω i k = Ω i j * Ω i k - Ω i k * Ω i j := by
    have hc := commute_iff_sub_eq_zero.mp (h3 i k j hki.symm hij hkj)
    rw [hsym k j] at hc
    have hsp : Ω i k * (Ω i j + Ω j k) - (Ω i j + Ω j k) * Ω i k =
        (Ω i k * Ω i j - Ω i j * Ω i k) + (Ω i k * Ω j k - Ω j k * Ω i k) := by noncomm_ring
    rw [hsp] at hc
    have hneg := eq_neg_of_add_eq_zero_right hc
    rw [neg_sub] at hneg; exact hneg
  have hbr_ji : Ω i k * Ω j i - Ω j i * Ω i k = -(Ω i j * Ω i k - Ω i k * Ω i j) := by
    rw [hsym j i, neg_sub]
  rw [h3_1, h3_2, hbr_ji, smul_neg, smul_neg, ← neg_smul, ← neg_smul, ← add_smul, ← add_smul]
  have hμij : μ i - μ j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hij (hμ h))
  have hμik : μ i - μ k ≠ 0 := sub_ne_zero.mpr (fun h ↦ hki.symm (hμ h))
  have hμjk : μ j - μ k ≠ 0 := sub_ne_zero.mpr (fun h ↦ hkj.symm (hμ h))
  have hμji : μ j - μ i ≠ 0 := sub_ne_zero.mpr (fun h ↦ (Ne.symm hij) (hμ h))
  have hcoeff :
      -((μ i - μ j)⁻¹ * (μ j - μ k)⁻¹) + -((μ i - μ k)⁻¹ * (μ j - μ i)⁻¹) +
        (μ i - μ k)⁻¹ * (μ j - μ k)⁻¹ = 0 := by
    field_simp [hμij, hμik, hμjk, hμji]
    ring
  rw [hcoeff, zero_smul]

end KohnoDrinfeld

section GeneralDifferentialOperators

section CommRingGen

variable {K : Type*} [CommRing K] {A : Type*} [CommRing A] [Algebra K A] {N : ℕ}

/-- Rotation derivation `Xᵢⱼ = xᵢ ∂ⱼ - xⱼ ∂ᵢ` on a commutative `K`-algebra `A` with coordinate
functions `x : Fin N → A` and derivations `d : Fin N → Derivation K A A`. -/
def rotDerivGen (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    Derivation K A A :=
  x i • d j - x j • d i

lemma rotDerivGen_def (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    rotDerivGen x d i j = x i • d j - x j • d i := by rfl

@[simp]
lemma rotDerivGen_apply (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) (f : A) :
    rotDerivGen x d i j f = x i * d j f - x j * d i f := by
  simp [rotDerivGen, smul_eq_mul]

@[simp]
lemma rotDerivGen_self (x : Fin N → A) (d : Fin N → Derivation K A A) (i : Fin N) :
    rotDerivGen x d i i = 0 := by
  ext f; simp

lemma rotDerivGen_swap (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    rotDerivGen x d i j = -rotDerivGen x d j i := by
  ext f; simp [sub_eq_add_neg]

/-- Linear endomorphism `Xᵢⱼ = xᵢ ∂ⱼ - xⱼ ∂ᵢ` associated to `rotDerivGen`. -/
def rotOpGen (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) : Module.End K A :=
  (rotDerivGen x d i j).toLinearMap

lemma rotOpGen_def (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    rotOpGen x d i j = (rotDerivGen x d i j).toLinearMap := by rfl

@[simp]
lemma rotOpGen_apply (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) (f : A) :
    rotOpGen x d i j f = x i * d j f - x j * d i f := by
  simp [rotOpGen]

@[simp]
lemma rotOpGen_self (x : Fin N → A) (d : Fin N → Derivation K A A) (i : Fin N) :
    rotOpGen x d i i = 0 := by
  ext f; simp

lemma rotOpGen_swap (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    rotOpGen x d i j = -rotOpGen x d j i := by
  ext f; simp [sub_eq_add_neg]

/-- `Xᵢⱼ` is a first-order differential operator on `A`. -/
theorem rotOpGen_mem_differentialOperators_one (x : Fin N → A)
    (d : Fin N → Derivation K A A) (i j : Fin N) :
    rotOpGen x d i j ∈ TauCeti.differentialOperators K A A A 1 :=
  Derivation.mem_differentialOperators_one (rotDerivGen x d i j)

/-- Quadratic operator `Ωᵢⱼ = Xᵢⱼ²` on `A`. -/
def omegaOpGen (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) : Module.End K A :=
  rotOpGen x d i j * rotOpGen x d i j

lemma omegaOpGen_def (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    omegaOpGen x d i j = rotOpGen x d i j * rotOpGen x d i j := by rfl

@[simp]
lemma omegaOpGen_apply (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) (f : A) :
    omegaOpGen x d i j f = rotOpGen x d i j (rotOpGen x d i j f) := by rfl

@[simp]
lemma omegaOpGen_self (x : Fin N → A) (d : Fin N → Derivation K A A) (i : Fin N) :
    omegaOpGen x d i i = 0 := by
  simp [omegaOpGen]

lemma omegaOpGen_swap (x : Fin N → A) (d : Fin N → Derivation K A A) (i j : Fin N) :
    omegaOpGen x d i j = omegaOpGen x d j i := by
  rw [omegaOpGen_def, omegaOpGen_def, rotOpGen_swap x d i j]
  exact neg_mul_neg (rotOpGen x d j i) (rotOpGen x d j i)

/-- `Ωᵢⱼ = Xᵢⱼ²` is a second-order differential operator on `A`. -/
theorem omegaOpGen_mem_differentialOperators_two (x : Fin N → A)
    (d : Fin N → Derivation K A A) (i j : Fin N) :
    omegaOpGen x d i j ∈ TauCeti.differentialOperators K A A A 2 :=
  TauCeti.comp_mem_differentialOperators
    (rotOpGen_mem_differentialOperators_one x d i j)
    (rotOpGen_mem_differentialOperators_one x d i j)

/-- The Euler derivation `E = ∑ⱼ xⱼ ∂ⱼ` on `A`. -/
def eulerOp (x : Fin N → A) (d : Fin N → Derivation K A A) : Derivation K A A :=
  ∑ j : Fin N, x j • d j

lemma eulerOp_def (x : Fin N → A) (d : Fin N → Derivation K A A) :
    eulerOp x d = ∑ j : Fin N, x j • d j := by rfl

@[simp]
lemma eulerOp_apply (x : Fin N → A) (d : Fin N → Derivation K A A) (f : A) :
    eulerOp x d f = ∑ j : Fin N, x j * d j f := by
  classical
  rw [eulerOp_def]
  have hsum : ∀ s : Finset (Fin N), (∑ j ∈ s, x j • d j) f = ∑ j ∈ s, x j * d j f := by
    intro s
    refine Finset.induction_on s (by simp) fun a s ha ih ↦ ?_
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, smul_apply, smul_eq_mul, ih]
  exact hsum Finset.univ

/-- The first quadric element `q = ∑ⱼ xⱼ²` in `A`. -/
def qElem (x : Fin N → A) : A :=
  ∑ j : Fin N, x j ^ 2

lemma qElem_def (x : Fin N → A) : qElem x = ∑ j : Fin N, x j ^ 2 := by rfl

/-- The second quadric element `q₁ = ∑ⱼ μⱼ • xⱼ²` in `A`. -/
def q1Elem (μ : Fin N → K) (x : Fin N → A) : A :=
  ∑ j : Fin N, μ j • x j ^ 2

lemma q1Elem_def (μ : Fin N → K) (x : Fin N → A) :
    q1Elem μ x = ∑ j : Fin N, μ j • x j ^ 2 := by rfl

/-- Rotations in orthogonal coordinate planes commute: `[Xᵢⱼ, Xₖₗ] = 0` for disjoint index pairs. -/
theorem rotOpGen_commute_disjoint {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k l : Fin N} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (rotOpGen x d i j) (rotOpGen x d k l) := by
  ext f
  simp only [mul_apply_eq_comp, rotOpGen_apply, map_sub, Derivation.leibniz, smul_eq_mul, hdx,
    hik, hil, hjk, hjl, hik.symm, hil.symm, hjk.symm, hjl.symm, ite_false, mul_zero, add_zero]
  rw [hdcomm j l f, hdcomm j k f, hdcomm i l f, hdcomm i k f]
  ring

/-- `Ωᵢⱼ` and `Ωₖₗ` commute for disjoint index pairs. -/
theorem omegaOpGen_commute_disjoint {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k l : Fin N} (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (omegaOpGen x d i j) (omegaOpGen x d k l) := by
  have hc := rotOpGen_commute_disjoint hdx hdcomm hik hil hjk hjl
  exact (hc.mul_left hc).mul_right (hc.mul_left hc)

/-- `𝔰𝔬(N)` Lie bracket relation `[Xᵢⱼ, Xᵢₖ] = -Xⱼₖ` for distinct indices `i, j, k`. -/
theorem rotOpGen_bracket_shared {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rotOpGen x d i j * rotOpGen x d i k - rotOpGen x d i k * rotOpGen x d i j =
      -rotOpGen x d j k := by
  ext f
  simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, rotOpGen_apply,
    map_sub, Derivation.leibniz, smul_eq_mul, hdx, hij, hik, hjk, hij.symm, hik.symm, hjk.symm,
    ite_true, ite_false, mul_zero, mul_one, add_zero]
  rw [hdcomm j k f, hdcomm j i f, hdcomm k i f]
  ring

/-- `𝔰𝔬(N)` Lie bracket relation `[Xᵢⱼ, Xⱼₖ] = Xᵢₖ` for distinct indices `i, j, k`. -/
theorem rotOpGen_bracket_shared_right {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rotOpGen x d i j * rotOpGen x d j k - rotOpGen x d j k * rotOpGen x d i j =
      rotOpGen x d i k := by
  have h := rotOpGen_bracket_shared hdx hdcomm hij.symm hjk hik
  rw [rotOpGen_swap x d i j]
  calc (-rotOpGen x d j i) * rotOpGen x d j k - rotOpGen x d j k * (-rotOpGen x d j i)
      = -(rotOpGen x d j i * rotOpGen x d j k - rotOpGen x d j k * rotOpGen x d j i) := by
        ext f
        simp only [LinearMap.sub_apply, mul_apply_eq_comp, LinearMap.neg_apply, map_neg]
        ring
    _ = -(-rotOpGen x d i k) := by rw [h]
    _ = rotOpGen x d i k := neg_neg _

/-- `𝔰𝔬(3)` Casimir commutation: `Xᵢⱼ` commutes with `Ωᵢₖ + Ωⱼₖ` for distinct `i, j, k`. -/
theorem so3_casimir_commute_gen {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (rotOpGen x d i j) (omegaOpGen x d i k + omegaOpGen x d j k) :=
  so3_casimir_commute_ring
    (rotOpGen_bracket_shared hdx hdcomm hij hik hjk)
    (rotOpGen_bracket_shared_right hdx hdcomm hij hik hjk)

/-- Second Kohno–Drinfeld relation for `Ωᵢⱼ = Xᵢⱼ²`: `[Ωᵢⱼ, Ωᵢₖ + Ωⱼₖ] = 0`. -/
theorem omegaOpGen_so3_commute_gen {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (omegaOpGen x d i j) (omegaOpGen x d i k + omegaOpGen x d j k) := by
  have hc := so3_casimir_commute_gen hdx hdcomm hij hik hjk
  exact hc.mul_left hc

/-- Full `𝔰𝔬(3)` Casimir `Ωᵢⱼ + Ωᵢₖ + Ωⱼₖ` commutes with `Ωᵢⱼ`. -/
theorem omegaOpGen_so3_casimir_commute_gen {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f))
    {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (omegaOpGen x d i j)
      (omegaOpGen x d i j + omegaOpGen x d i k + omegaOpGen x d j k) := by
  rw [add_assoc]
  exact (Commute.refl _).add_right (omegaOpGen_so3_commute_gen hdx hdcomm hij hik hjk)

/-- Each rotation operator `Xᵢⱼ` commutes with the Euler operator `E = ∑ₗ xₗ ∂ₗ`. -/
theorem rotOpGen_commute_eulerOp {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f)) (i j : Fin N) (f : A) :
    eulerOp x d (rotOpGen x d i j f) = rotOpGen x d i j (eulerOp x d f) := by
  have heuler_x : ∀ a : Fin N, eulerOp x d (x a) = x a := by
    intro a
    rw [eulerOp_apply, Finset.sum_eq_single a]
    · simp [hdx]
    · intro l _ hla; simp [hdx, hla]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  have hsingle : ∀ a b : Fin N,
      eulerOp x d (x a * d b f) = x a * d b (eulerOp x d f) := by
    intro a b
    have hL : eulerOp x d (x a * d b f) =
        x a * d b f + ∑ l : Fin N, x a * (x l * d l (d b f)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, heuler_x, eulerOp_apply, Finset.mul_sum,
        add_comm, mul_comm (d b f)]
    have hR : x a * d b (eulerOp x d f) =
        x a * d b f + ∑ l : Fin N, x a * (x l * d b (d l f)) := by
      simp only [eulerOp_apply, map_sum, Derivation.leibniz, smul_eq_mul, hdx,
        Finset.sum_add_distrib, mul_add]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_eq_single b]
        · simp [mul_comm]
        · intro l _ hlb; simp [hlb.symm]
        · intro hb; exact absurd (Finset.mem_univ b) hb
      · rw [Finset.mul_sum]
    rw [hL, hR]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hdcomm l b f]
  simp only [rotOpGen_apply, map_sub]
  rw [hsingle i j, hsingle j i]

lemma d_qElem {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i : Fin N) :
    d i (qElem x) = (2 : K) • x i := by
  simp only [qElem, map_sum, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, smul_eq_mul, hdx]
  rw [Finset.sum_eq_single i]
  · simp [two_smul]
  · intro j _ hji; simp [hji.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

lemma d_q1Elem (μ : Fin N → K) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i : Fin N) :
    d i (q1Elem μ x) = (2 * μ i) • x i := by
  rw [q1Elem_def, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, smul_eq_mul, hdx,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      mul_comm, Nat.cast_ofNat]
  · intro j _ hji
    rw [Derivation.map_smul, Derivation.leibniz_pow, Nat.add_one_sub_one, pow_one, smul_eq_mul, hdx,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji.symm), mul_zero, smul_zero, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- `Xᵢⱼ(q) = 0`: every rotation vector field is tangent to the quadric `Q = {q = 0}`. -/
theorem rotDerivGen_qElem {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i j : Fin N) :
    rotDerivGen x d i j (qElem x) = 0 := by
  simp only [rotDerivGen_apply, d_qElem hdx, Algebra.mul_smul_comm, mul_comm (x i) (x j), sub_self]

/-- `Xᵢⱼ(q₁) = 2 (μⱼ - μᵢ) xᵢ xⱼ` (Section 6, line 225). -/
theorem rotDerivGen_q1Elem (μ : Fin N → K) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i j : Fin N) :
    rotDerivGen x d i j (q1Elem μ x) = (2 * (μ j - μ i)) • (x i * x j) := by
  simp only [rotDerivGen_apply, d_q1Elem μ hdx, Algebra.mul_smul_comm]
  rw [mul_comm (x j) (x i), ← sub_smul]
  congr 1; ring

end CommRingGen

section FieldGen

variable {K : Type*} [Field K] {A : Type*} [CommRing A] [Algebra K A] {N : ℕ}

/-- Second-order differential operator `Δᵢ = ∑_{j ≠ i} (μᵢ - μⱼ)⁻¹ • Xᵢⱼ²` on `A`. -/
def deltaOpGen (μ : Fin N → K) (x : Fin N → A) (d : Fin N → Derivation K A A) (i : Fin N) :
    Module.End K A :=
  ∑ j ∈ Finset.univ.erase i, (μ i - μ j)⁻¹ • omegaOpGen x d i j

lemma deltaOpGen_def (μ : Fin N → K) (x : Fin N → A) (d : Fin N → Derivation K A A) (i : Fin N) :
    deltaOpGen μ x d i = ∑ j ∈ Finset.univ.erase i, (μ i - μ j)⁻¹ • omegaOpGen x d i j := by rfl

lemma deltaOpGen_apply (μ : Fin N → K) (x : Fin N → A) (d : Fin N → Derivation K A A)
    (i : Fin N) (f : A) :
    deltaOpGen μ x d i f = ∑ j ∈ Finset.univ.erase i, (μ i - μ j)⁻¹ • omegaOpGen x d i j f := by
  simp [deltaOpGen, LinearMap.sum_apply, LinearMap.smul_apply]

/-- `Δᵢ` is a second-order differential operator on `A`. -/
theorem deltaOpGen_mem_differentialOperators_two (μ : Fin N → K) (x : Fin N → A)
    (d : Fin N → Derivation K A A) (i : Fin N) :
    deltaOpGen μ x d i ∈ TauCeti.differentialOperators K A A A 2 := by
  rw [deltaOpGen_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (omegaOpGen_mem_differentialOperators_two x d i j)

/-- Pairwise commutativity `[Δᵢ, Δⱼ] = 0` on `A` (Section 6, lines 234–238). -/
theorem deltaOpGen_commute {μ : Fin N → K} (hμ : Function.Injective μ)
    {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f)) (i j : Fin N) :
    Commute (deltaOpGen μ x d i) (deltaOpGen μ x d j) := by
  simpa only [deltaOpGen_def] using
    kohno_drinfeld_commute μ hμ (omegaOpGen x d)
      (fun a b ↦ omegaOpGen_swap x d a b)
      (fun a b c e hac hae hbc hbe ↦ omegaOpGen_commute_disjoint hdx hdcomm hac hae hbc hbe)
      (fun a b c hab hac hbc ↦ omegaOpGen_so3_commute_gen hdx hdcomm hab hac hbc)
      i j

/-- `Δᵢ` commutes with the Euler operator `E`, hence preserves Euler homogeneity of every weight. -/
theorem deltaOpGen_eulerOp (μ : Fin N → K) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (hdcomm : ∀ a b f, d a (d b f) = d b (d a f)) (i : Fin N) (f : A) :
    eulerOp x d (deltaOpGen μ x d i f) = deltaOpGen μ x d i (eulerOp x d f) := by
  simp only [deltaOpGen_apply, map_sum, omegaOpGen_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Derivation.map_smul, rotOpGen_commute_eulerOp hdx hdcomm i j,
    rotOpGen_commute_eulerOp hdx hdcomm i j]

/-- Product rule for `Δᵢ` (Section 6, line 224). -/
theorem deltaOpGen_mul (μ : Fin N → K) (x : Fin N → A) (d : Fin N → Derivation K A A)
    (i : Fin N) (f g : A) :
    deltaOpGen μ x d i (f * g) =
      deltaOpGen μ x d i f * g +
        (2 : K) • ∑ j ∈ Finset.univ.erase i,
          (μ i - μ j)⁻¹ • (rotDerivGen x d i j f * rotDerivGen x d i j g) +
        f * deltaOpGen μ x d i g := by
  have hsq : ∀ (D : Derivation K A A),
      D (D (f * g)) = D (D f) * g + (2 : K) • (D f * D g) + f * D (D g) := by
    intro D
    simp only [Derivation.leibniz, map_add, smul_eq_mul, two_smul]
    ring
  have hterm : ∀ j : Fin N,
      omegaOpGen x d i j (f * g) =
        omegaOpGen x d i j f * g +
          (2 : K) • (rotDerivGen x d i j f * rotDerivGen x d i j g) +
          f * omegaOpGen x d i j g := fun j ↦ hsq (rotDerivGen x d i j)
  simp only [deltaOpGen_apply, hterm, smul_add, Finset.sum_add_distrib, Finset.smul_sum,
    Finset.sum_mul, Finset.mul_sum]
  congr 1
  · congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.smul_mul_assoc]
    · refine Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul, mul_comm, mul_smul]
  · refine Finset.sum_congr rfl fun j _ ↦ by rw [Algebra.mul_smul_comm]

/-- `Δᵢ(q) = 0`. -/
theorem deltaOpGen_qElem (μ : Fin N → K) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i : Fin N) :
    deltaOpGen μ x d i (qElem x) = 0 := by
  simp only [deltaOpGen_apply, omegaOpGen_apply]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change (μ i - μ j)⁻¹ • rotOpGen x d i j (rotDerivGen x d i j (qElem x)) = 0
  rw [rotDerivGen_qElem hdx i j, map_zero, smul_zero]

/-- `Δᵢ(g q) = Δᵢ(g) q`. -/
theorem deltaOpGen_mul_qElem (μ : Fin N → K) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i : Fin N) (g : A) :
    deltaOpGen μ x d i (g * qElem x) = deltaOpGen μ x d i g * qElem x := by
  rw [deltaOpGen_mul, deltaOpGen_qElem μ hdx i, mul_zero, add_zero]
  have hmid : ∑ j ∈ Finset.univ.erase i,
      (μ i - μ j)⁻¹ • (rotDerivGen x d i j g * rotDerivGen x d i j (qElem x)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ by rw [rotDerivGen_qElem hdx i j, mul_zero, smul_zero]
  rw [hmid, smul_zero, add_zero]

/-- Exact evaluation `Δᵢ(q₁) = -2 N xᵢ² + 2 q` (Section 6, line 228: `-2 N xᵢ²` modulo `q`). -/
theorem deltaOpGen_q1Elem {μ : Fin N → K} (hμ : Function.Injective μ)
    {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0) (i : Fin N) :
    deltaOpGen μ x d i (q1Elem μ x) = (-2 * (N : K)) • x i ^ 2 + (2 : K) • qElem x := by
  rw [deltaOpGen_apply]
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (μ i - μ j)⁻¹ • omegaOpGen x d i j (q1Elem μ x) = (-2 : K) • (x i ^ 2 - x j ^ 2) := by
    intro j hj
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hji.symm (hμ h))
    have h1 : omegaOpGen x d i j (q1Elem μ x) =
        rotOpGen x d i j ((2 * (μ j - μ i)) • (x i * x j)) := by
      change rotOpGen x d i j (rotDerivGen x d i j (q1Elem μ x)) = _
      rw [rotDerivGen_q1Elem μ hdx i j]
    rw [h1, map_smul, smul_smul]
    have hcoeff : (μ i - μ j)⁻¹ * (2 * (μ j - μ i)) = -2 := by
      field_simp [hμne]; ring
    rw [hcoeff]
    congr 1
    simp only [rotOpGen_apply, Derivation.leibniz, smul_eq_mul, hdx, hji, hji.symm, ite_true,
      ite_false, mul_one, mul_zero, add_zero, zero_add]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  have hsum_q : ∑ j ∈ Finset.univ.erase i, x j ^ 2 = qElem x - x i ^ 2 := by
    rw [qElem_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
  rw [hsum_q]
  have hN : 1 ≤ N := by have := i.isLt; omega
  have hcast : ((N - 1 : ℕ) : K) = (N : K) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
  rw [← Nat.cast_smul_eq_nsmul K, hcast, smul_sub, smul_sub, smul_smul]
  have h1 : (-2 * ((N : K) - 1)) • x i ^ 2 = (-2 * (N : K)) • x i ^ 2 + (2 : K) • x i ^ 2 := by
    rw [← add_smul]; congr 1; ring
  have h2 : -((-2 : K) • qElem x) = (2 : K) • qElem x := by rw [← neg_smul, neg_neg]
  rw [h1, sub_sub_eq_add_sub, sub_eq_add_neg, h2, add_assoc ((-2 * (N : K)) • x i ^ 2),
    ← add_smul, add_neg_cancel, zero_smul, add_zero]

/-- Action of `Δᵢ` on `f q₁` for any Euler-homogeneous element `f` of degree `k - 2`
(Section 6, lines 224–230). -/
theorem deltaOpGen_mul_q1Elem {μ : Fin N → K} (hμ : Function.Injective μ)
    {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (i : Fin N) (k : K) {f : A} (hf : eulerOp x d f = (k - 2) • f) :
    deltaOpGen μ x d i (f * q1Elem μ x) =
      deltaOpGen μ x d i f * q1Elem μ x +
        ((4 : K) • (x i * d i f) + (2 : K) • f) * qElem x +
        (-4 * (k - 2) - 2 * (N : K)) • (x i ^ 2 * f) := by
  rw [deltaOpGen_mul, deltaOpGen_q1Elem hμ hdx i]
  have hmid :
      (2 : K) • ∑ j ∈ Finset.univ.erase i,
        (μ i - μ j)⁻¹ • (rotDerivGen x d i j f * rotDerivGen x d i j (q1Elem μ x)) =
      (-4 * (k - 2)) • (x i ^ 2 * f) + ((4 : K) • (x i * d i f)) * qElem x := by
    have hterm : ∀ j ∈ Finset.univ.erase i,
        (μ i - μ j)⁻¹ • (rotDerivGen x d i j f * rotDerivGen x d i j (q1Elem μ x)) =
          (-2 : K) • (x i ^ 2 * (x j * d j f) - (x i * d i f) * x j ^ 2) := by
      intro j hj
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      have hμne : μ i - μ j ≠ 0 := sub_ne_zero.mpr (fun h ↦ hji.symm (hμ h))
      rw [rotDerivGen_q1Elem μ hdx i j, Algebra.mul_smul_comm, smul_smul]
      have hcoeff : (μ i - μ j)⁻¹ * (2 * (μ j - μ i)) = -2 := by field_simp [hμne]; ring
      rw [hcoeff]
      congr 1; simp only [rotDerivGen_apply]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.smul_sum, smul_smul, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum1 : ∑ j ∈ Finset.univ.erase i, x j * d j f = (k - 2) • f - x i * d i f := by
      have hE := hf
      rw [eulerOp_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hE
      exact eq_sub_of_add_eq' hE
    have hsum2 : ∑ j ∈ Finset.univ.erase i, x j ^ 2 = qElem x - x i ^ 2 := by
      rw [qElem_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; ring
    rw [hsum1, hsum2, mul_sub, mul_sub, Algebra.mul_smul_comm]
    have hcancel : x i ^ 2 * (x i * d i f) = x i * d i f * x i ^ 2 := by ring
    have hcomb :
        (k - 2) • (x i ^ 2 * f) - x i ^ 2 * (x i * d i f) -
          (x i * d i f * qElem x - x i * d i f * x i ^ 2) =
        (k - 2) • (x i ^ 2 * f) - x i * d i f * qElem x := by
      rw [hcancel]; ring
    rw [hcomb, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul, Algebra.smul_mul_assoc]
    congr 2 <;> norm_num
  rw [hmid, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm]
  have h1 : f * x i ^ 2 = x i ^ 2 * f := mul_comm _ _
  rw [h1, add_mul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc]
  have hcomm :
      deltaOpGen μ x d i f * q1Elem μ x +
          ((-4 * (k - 2)) • (x i ^ 2 * f) + (4 : K) • (x i * d i f * qElem x)) +
        ((-2 * (N : K)) • (x i ^ 2 * f) + (2 : K) • (f * qElem x)) =
      deltaOpGen μ x d i f * q1Elem μ x +
          ((4 : K) • (x i * d i f * qElem x) + (2 : K) • (f * qElem x)) +
        ((-4 * (k - 2)) • (x i ^ 2 * f) + (-2 * (N : K)) • (x i ^ 2 * f)) := by
    abel
  rw [hcomm, ← add_smul]
  congr 2; ring

/-- **Descent to the half-canonical bundle `K_X^{1/2} = 𝒪_X(-(N - 4)/2)`** (Section 6,
lines 230–232): when `2 k = -(N - 4)` and `f` is Euler-homogeneous of degree `k - 2`, the
operator `Δᵢ` maps `g q + f q₁` explicitly back into the defining ideal `(q, q₁)`. -/
theorem deltaOpGen_preserves_quadricIdeal_halfCanonical {μ : Fin N → K}
    (hμ : Function.Injective μ) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (i : Fin N) (k : K) (hk : 2 * k = -((N : K) - 4))
    (g : A) {f : A} (hf : eulerOp x d f = (k - 2) • f) :
    deltaOpGen μ x d i (g * qElem x + f * q1Elem μ x) =
      (deltaOpGen μ x d i g + (4 : K) • (x i * d i f) + (2 : K) • f) * qElem x +
        deltaOpGen μ x d i f * q1Elem μ x := by
  rw [map_add, deltaOpGen_mul_qElem μ hdx i g, deltaOpGen_mul_q1Elem hμ hdx i k hf]
  have hvanish : -4 * (k - 2) - 2 * (N : K) = 0 := by linear_combination -2 * hk
  rw [hvanish, zero_smul, add_zero]
  ring

/-- Ideal-membership form of `deltaOpGen_preserves_quadricIdeal_halfCanonical`: for
`2 k = -(N - 4)` and `f` homogeneous of degree `k - 2`, `Δᵢ(g q + f q₁) ∈ Ideal.span {q, q₁}`. -/
theorem deltaOpGen_mem_quadricIdeal_halfCanonical {μ : Fin N → K}
    (hμ : Function.Injective μ) {x : Fin N → A} {d : Fin N → Derivation K A A}
    (hdx : ∀ a b, d a (x b) = if a = b then 1 else 0)
    (i : Fin N) (k : K) (hk : 2 * k = -((N : K) - 4))
    (g : A) {f : A} (hf : eulerOp x d f = (k - 2) • f) :
    deltaOpGen μ x d i (g * qElem x + f * q1Elem μ x) ∈
      Ideal.span ({qElem x, q1Elem μ x} : Set A) := by
  rw [deltaOpGen_preserves_quadricIdeal_halfCanonical hμ hdx i k hk g hf]
  exact Ideal.add_mem _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))

end FieldGen

end GeneralDifferentialOperators

section WeylAlgebraOperators

section CommRingWeyl

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Rotation operator `Xᵢⱼ = xᵢ ∂ⱼ - xⱼ ∂ᵢ` in `Module.End K (MvPolynomial (Fin N) K)`, built
directly from the canonical Weyl-algebra generators `MvPolynomial.weylMulX` and
`MvPolynomial.weylPderiv`. -/
noncomputable def rotOp (i j : Fin N) : Module.End K (MvPolynomial (Fin N) K) :=
  MvPolynomial.weylMulX K i * MvPolynomial.weylPderiv K j -
    MvPolynomial.weylMulX K j * MvPolynomial.weylPderiv K i

lemma rotOp_def (i j : Fin N) :
    rotOp K i j = MvPolynomial.weylMulX K i * MvPolynomial.weylPderiv K j -
      MvPolynomial.weylMulX K j * MvPolynomial.weylPderiv K i := by rfl

@[simp]
lemma rotOp_apply (i j : Fin N) (f : MvPolynomial (Fin N) K) :
    rotOp K i j f = MvPolynomial.X i * MvPolynomial.pderiv j f -
      MvPolynomial.X j * MvPolynomial.pderiv i f := by
  simp [rotOp, MvPolynomial.weylMulX_apply, MvPolynomial.weylPderiv_apply]

lemma rotOp_eq_rotOpGen (i j : Fin N) :
    rotOp K i j = rotOpGen (MvPolynomial.X (R := K)) (fun l ↦ MvPolynomial.pderiv l) i j := by
  ext f; simp

@[simp]
lemma rotOp_self (i : Fin N) : rotOp K i i = 0 := by
  rw [rotOp_eq_rotOpGen]; exact rotOpGen_self _ _ i

lemma rotOp_swap (i j : Fin N) : rotOp K i j = -rotOp K j i := by
  rw [rotOp_eq_rotOpGen, rotOp_eq_rotOpGen]; exact rotOpGen_swap _ _ i j

/-- `Xᵢⱼ` lies in the Weyl algebra `MvPolynomial.weylAlgebra K (Fin N)`. -/
theorem rotOp_mem_weylAlgebra (i j : Fin N) :
    rotOp K i j ∈ MvPolynomial.weylAlgebra K (Fin N) := by
  rw [rotOp_def]
  exact Subalgebra.sub_mem _
    (Subalgebra.mul_mem _ (MvPolynomial.weylMulX_mem_weylAlgebra K i)
      (MvPolynomial.weylPderiv_mem_weylAlgebra K j))
    (Subalgebra.mul_mem _ (MvPolynomial.weylMulX_mem_weylAlgebra K j)
      (MvPolynomial.weylPderiv_mem_weylAlgebra K i))

/-- `Xᵢⱼ` satisfies the Leibniz rule on `MvPolynomial (Fin N) K`. -/
theorem rotOp_isDerivation (i j : Fin N) (f g : MvPolynomial (Fin N) K) :
    rotOp K i j (f * g) = rotOp K i j f * g + f * rotOp K i j g := by
  simp only [rotOp_apply, Derivation.leibniz, smul_eq_mul]; ring

/-- `Xᵢⱼ` bundled as a `K`-derivation of `MvPolynomial (Fin N) K`. -/
noncomputable def rotDeriv (i j : Fin N) :
    Derivation K (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K) :=
  rotDerivGen (MvPolynomial.X (R := K)) (fun l ↦ MvPolynomial.pderiv l) i j

lemma rotDeriv_def (i j : Fin N) :
    rotDeriv K i j = rotDerivGen (MvPolynomial.X (R := K)) (fun l ↦ MvPolynomial.pderiv l) i j := by
  rfl

@[simp]
lemma rotDeriv_apply (i j : Fin N) (f : MvPolynomial (Fin N) K) :
    rotDeriv K i j f = MvPolynomial.X i * MvPolynomial.pderiv j f -
      MvPolynomial.X j * MvPolynomial.pderiv i f := by
  simp [rotDeriv]

lemma rotDeriv_toLinearMap (i j : Fin N) :
    (rotDeriv K i j).toLinearMap = rotOp K i j := by
  ext f; simp

/-- `Xᵢⱼ` is a first-order differential operator on `MvPolynomial (Fin N) K`. -/
theorem rotOp_mem_differentialOperators_one (i j : Fin N) :
    rotOp K i j ∈ TauCeti.differentialOperators K (MvPolynomial (Fin N) K)
      (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K) 1 := by
  rw [rotOp_def]
  exact Submodule.sub_mem _
    (TauCeti.comp_mem_differentialOperators
      (MvPolynomial.weylMulX_mem_differentialOperators_zero K i)
      (MvPolynomial.weylPderiv_mem_differentialOperators_one K j))
    (TauCeti.comp_mem_differentialOperators
      (MvPolynomial.weylMulX_mem_differentialOperators_zero K j)
      (MvPolynomial.weylPderiv_mem_differentialOperators_one K i))

/-- Quadratic rotation operator `Ωᵢⱼ = Xᵢⱼ²` on `MvPolynomial (Fin N) K`. -/
noncomputable def omegaOp (i j : Fin N) : Module.End K (MvPolynomial (Fin N) K) :=
  rotOp K i j * rotOp K i j

lemma omegaOp_def (i j : Fin N) : omegaOp K i j = rotOp K i j * rotOp K i j := by rfl

@[simp]
lemma omegaOp_apply (i j : Fin N) (f : MvPolynomial (Fin N) K) :
    omegaOp K i j f = rotOp K i j (rotOp K i j f) := by rfl

lemma omegaOp_eq_omegaOpGen (i j : Fin N) :
    omegaOp K i j = omegaOpGen (MvPolynomial.X (R := K)) (fun l ↦ MvPolynomial.pderiv l) i j := by
  simp [omegaOp, omegaOpGen, rotOp_eq_rotOpGen]

@[simp]
lemma omegaOp_self (i : Fin N) : omegaOp K i i = 0 := by simp [omegaOp]

lemma omegaOp_swap (i j : Fin N) : omegaOp K i j = omegaOp K j i := by
  rw [omegaOp_def, omegaOp_def, rotOp_swap K i j]
  exact neg_mul_neg (rotOp K j i) (rotOp K j i)

/-- `Ωᵢⱼ = Xᵢⱼ²` lies in `MvPolynomial.weylAlgebra K (Fin N)`. -/
theorem omegaOp_mem_weylAlgebra (i j : Fin N) :
    omegaOp K i j ∈ MvPolynomial.weylAlgebra K (Fin N) :=
  Subalgebra.mul_mem _ (rotOp_mem_weylAlgebra K i j) (rotOp_mem_weylAlgebra K i j)

/-- `Ωᵢⱼ = Xᵢⱼ²` is a second-order differential operator on `MvPolynomial (Fin N) K`. -/
theorem omegaOp_mem_differentialOperators_two (i j : Fin N) :
    omegaOp K i j ∈ TauCeti.differentialOperators K (MvPolynomial (Fin N) K)
      (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K) 2 :=
  TauCeti.comp_mem_differentialOperators
    (rotOp_mem_differentialOperators_one K i j)
    (rotOp_mem_differentialOperators_one K i j)

private lemma pderiv_X_ite (a b : Fin N) :
    MvPolynomial.pderiv a (MvPolynomial.X b : MvPolynomial (Fin N) K) =
      if a = b then 1 else 0 := by
  by_cases h : a = b
  · subst h; simp
  · simp [h, MvPolynomial.pderiv_X_of_ne (Ne.symm h)]

/-- Rotations in orthogonal coordinate planes commute in the Weyl algebra. -/
theorem rotOp_commute_disjoint {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (rotOp K i j) (rotOp K k l) := by
  rw [rotOp_eq_rotOpGen, rotOp_eq_rotOpGen]
  exact rotOpGen_commute_disjoint (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f)
    hik hil hjk hjl

/-- `Ωᵢⱼ` and `Ωₖₗ` commute for disjoint index pairs in the Weyl algebra. -/
theorem omegaOp_commute_disjoint {i j k l : Fin N}
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    Commute (omegaOp K i j) (omegaOp K k l) := by
  rw [omegaOp_eq_omegaOpGen, omegaOp_eq_omegaOpGen]
  exact omegaOpGen_commute_disjoint (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f)
    hik hil hjk hjl

/-- `[Xᵢⱼ, Xᵢₖ] = -Xⱼₖ` for distinct `i, j, k`. -/
theorem rotOp_bracket_shared {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rotOp K i j * rotOp K i k - rotOp K i k * rotOp K i j = -rotOp K j k := by
  rw [rotOp_eq_rotOpGen, rotOp_eq_rotOpGen, rotOp_eq_rotOpGen]
  exact rotOpGen_bracket_shared (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f)
    hij hik hjk

/-- `[Xᵢⱼ, Xⱼₖ] = Xᵢₖ` for distinct `i, j, k`. -/
theorem rotOp_bracket_shared_right {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    rotOp K i j * rotOp K j k - rotOp K j k * rotOp K i j = rotOp K i k := by
  rw [rotOp_eq_rotOpGen, rotOp_eq_rotOpGen, rotOp_eq_rotOpGen]
  exact rotOpGen_bracket_shared_right (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f)
    hij hik hjk

/-- `𝔰𝔬(3)` Casimir commutation in the Weyl algebra: `[Xᵢⱼ, Ωᵢₖ + Ωⱼₖ] = 0`. -/
theorem so3_casimir_commute {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (rotOp K i j) (omegaOp K i k + omegaOp K j k) := by
  rw [rotOp_eq_rotOpGen, omegaOp_eq_omegaOpGen, omegaOp_eq_omegaOpGen]
  exact so3_casimir_commute_gen (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f)
    hij hik hjk

/-- Second Kohno–Drinfeld relation `[Ωᵢⱼ, Ωᵢₖ + Ωⱼₖ] = 0` in the Weyl algebra. -/
theorem omegaOp_so3_commute {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (omegaOp K i j) (omegaOp K i k + omegaOp K j k) := by
  rw [omegaOp_eq_omegaOpGen, omegaOp_eq_omegaOpGen, omegaOp_eq_omegaOpGen]
  exact omegaOpGen_so3_commute_gen (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f)
    hij hik hjk

/-- The full `𝔰𝔬(3)` Casimir `Ωᵢⱼ + Ωᵢₖ + Ωⱼₖ` commutes with `Ωᵢⱼ`. -/
theorem omegaOp_so3_casimir_commute {i j k : Fin N} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Commute (omegaOp K i j) (omegaOp K i j + omegaOp K i k + omegaOp K j k) := by
  rw [omegaOp_eq_omegaOpGen, omegaOp_eq_omegaOpGen, omegaOp_eq_omegaOpGen]
  exact omegaOpGen_so3_casimir_commute_gen (pderiv_X_ite K)
    (fun a b f ↦ MvPolynomial.pderiv_comm a b f) hij hik hjk

/-- The quadric polynomial `q = ∑ⱼ Xⱼ² ∈ MvPolynomial (Fin N) K`. -/
noncomputable def qPoly (N : ℕ) : MvPolynomial (Fin N) K :=
  qElem (MvPolynomial.X (R := K))

lemma qPoly_def (N : ℕ) :
    qPoly K N = ∑ j : Fin N, (MvPolynomial.X j : MvPolynomial (Fin N) K) ^ 2 := by rfl

/-- `Xᵢⱼ(q) = 0` on `MvPolynomial (Fin N) K`. -/
theorem rotOp_qPoly (i j : Fin N) : rotOp K i j (qPoly K N) = 0 := by
  rw [rotOp_eq_rotOpGen]
  exact rotDerivGen_qElem (pderiv_X_ite K) i j

end CommRingWeyl

section CommRingWeylImplicit

variable {K : Type*} [CommRing K] {N : ℕ}

/-- The second quadric polynomial `q₁ = ∑ⱼ μⱼ Xⱼ² ∈ MvPolynomial (Fin N) K`. -/
noncomputable def q1Poly (μ : Fin N → K) : MvPolynomial (Fin N) K :=
  q1Elem μ (MvPolynomial.X (R := K))

lemma q1Poly_def (μ : Fin N → K) :
    q1Poly μ = ∑ j : Fin N, μ j • (MvPolynomial.X j : MvPolynomial (Fin N) K) ^ 2 := by rfl

/-- `Xᵢⱼ(q₁) = 2 (μⱼ - μᵢ) Xᵢ Xⱼ` on `MvPolynomial (Fin N) K`. -/
theorem rotOp_q1Poly (μ : Fin N → K) (i j : Fin N) :
    rotOp K i j (q1Poly μ) =
      (2 * (μ j - μ i)) • ((MvPolynomial.X i : MvPolynomial (Fin N) K) * MvPolynomial.X j) := by
  rw [rotOp_eq_rotOpGen]
  exact rotDerivGen_q1Elem μ (pderiv_X_ite K) i j

end CommRingWeylImplicit

section FieldWeyl

variable {K : Type*} [Field K] {N : ℕ}

/-- Evaluating `qPoly` at `x : Fin N → K` recovers `quadricForm K N x` from `SymplecticQuotient`. -/
theorem eval_qPoly_eq_quadricForm (x : Fin N → K) :
    MvPolynomial.eval x (qPoly K N) = quadricForm K N x := by
  simp [qPoly, qElem, quadricForm_apply]

/-- Evaluating `q1Poly μ` at `x` recovers `quadricForm1 μ x` from `SymplecticQuotient`. -/
theorem eval_q1Poly_eq_quadricForm1 (μ x : Fin N → K) :
    MvPolynomial.eval x (q1Poly μ) = quadricForm1 μ x := by
  simp [q1Poly, q1Elem, quadricForm1_apply]

/-- Hitchin's second-order differential operator `Δᵢ = ∑_{j ≠ i} (μᵢ - μⱼ)⁻¹ • Xᵢⱼ²` acting on
`MvPolynomial (Fin N) K`. -/
noncomputable def deltaOp (μ : Fin N → K) (i : Fin N) : Module.End K (MvPolynomial (Fin N) K) :=
  ∑ j ∈ Finset.univ.erase i, (μ i - μ j)⁻¹ • omegaOp K i j

lemma deltaOp_def (μ : Fin N → K) (i : Fin N) :
    deltaOp μ i = ∑ j ∈ Finset.univ.erase i, (μ i - μ j)⁻¹ • omegaOp K i j := by rfl

lemma deltaOp_apply (μ : Fin N → K) (i : Fin N) (f : MvPolynomial (Fin N) K) :
    deltaOp μ i f = ∑ j ∈ Finset.univ.erase i, (μ i - μ j)⁻¹ • omegaOp K i j f := by
  simp [deltaOp, LinearMap.sum_apply, LinearMap.smul_apply]

lemma deltaOp_eq_deltaOpGen (μ : Fin N → K) (i : Fin N) :
    deltaOp μ i = deltaOpGen μ (MvPolynomial.X (R := K)) (fun l ↦ MvPolynomial.pderiv l) i := by
  simp only [deltaOp_def, deltaOpGen_def, omegaOp_eq_omegaOpGen]

/-- `Δᵢ` lies in the Weyl algebra `MvPolynomial.weylAlgebra K (Fin N)`. -/
theorem deltaOp_mem_weylAlgebra (μ : Fin N → K) (i : Fin N) :
    deltaOp μ i ∈ MvPolynomial.weylAlgebra K (Fin N) := by
  rw [deltaOp_def]
  exact Subalgebra.sum_mem _ fun j _ ↦
    Subalgebra.smul_mem _ (omegaOp_mem_weylAlgebra K i j) _

/-- `Δᵢ` is a second-order differential operator in `TauCeti.differentialOperators` of order `2`. -/
theorem deltaOp_mem_differentialOperators_two (μ : Fin N → K) (i : Fin N) :
    deltaOp μ i ∈ TauCeti.differentialOperators K (MvPolynomial (Fin N) K)
      (MvPolynomial (Fin N) K) (MvPolynomial (Fin N) K) 2 := by
  rw [deltaOp_def]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (omegaOp_mem_differentialOperators_two K i j)

/-- **Pairwise commutativity `[Δᵢ, Δⱼ] = 0`** in `Module.End K (MvPolynomial (Fin N) K)`
(Section 6, lines 234–238). -/
theorem deltaOp_commute {μ : Fin N → K} (hμ : Function.Injective μ) (i j : Fin N) :
    Commute (deltaOp μ i) (deltaOp μ j) := by
  rw [deltaOp_eq_deltaOpGen, deltaOp_eq_deltaOpGen]
  exact deltaOpGen_commute hμ (pderiv_X_ite K) (fun a b f ↦ MvPolynomial.pderiv_comm a b f) i j

/-- `Δᵢ(q₁) = -2 N Xᵢ² + 2 q` on `MvPolynomial (Fin N) K`. -/
theorem deltaOp_q1Poly {μ : Fin N → K} (hμ : Function.Injective μ) (i : Fin N) :
    deltaOp μ i (q1Poly μ) =
      (-2 * (N : K)) • (MvPolynomial.X i : MvPolynomial (Fin N) K) ^ 2 +
        (2 : K) • qPoly K N := by
  rw [deltaOp_eq_deltaOpGen]
  exact deltaOpGen_q1Elem hμ (pderiv_X_ite K) i

/-- `Δᵢ(g q) = Δᵢ(g) q` on `MvPolynomial (Fin N) K`. -/
theorem deltaOp_mul_qPoly (μ : Fin N → K) (i : Fin N) (g : MvPolynomial (Fin N) K) :
    deltaOp μ i (g * qPoly K N) = deltaOp μ i g * qPoly K N := by
  rw [deltaOp_eq_deltaOpGen]
  exact deltaOpGen_mul_qElem μ (pderiv_X_ite K) i g

/-- Action of `Δᵢ` on `f q₁` for a homogeneous polynomial `f` of degree `d`. -/
theorem deltaOp_mul_q1Poly {μ : Fin N → K} (hμ : Function.Injective μ) (i : Fin N)
    {d : ℕ} {f : MvPolynomial (Fin N) K} (hf : f.IsHomogeneous d) :
    deltaOp μ i (f * q1Poly μ) =
      deltaOp μ i f * q1Poly μ +
        ((4 : K) • (MvPolynomial.X i * MvPolynomial.pderiv i f) + (2 : K) • f) * qPoly K N +
        (-4 * (d : K) - 2 * (N : K)) • ((MvPolynomial.X i : MvPolynomial (Fin N) K) ^ 2 * f) := by
  have heuler :
      eulerOp (MvPolynomial.X (R := K)) (fun l ↦ MvPolynomial.pderiv l) f =
        (((d : K) + 2) - 2) • f := by
    rw [add_sub_cancel_right, eulerOp_apply, hf.sum_X_mul_pderiv, Nat.cast_smul_eq_nsmul]
  rw [deltaOp_eq_deltaOpGen]
  have h := deltaOpGen_mul_q1Elem hμ (pderiv_X_ite K) i ((d : K) + 2) heuler
  rw [add_sub_cancel_right] at h
  exact h

end FieldWeyl

end WeylAlgebraOperators

section LocalizedChartOperators

section CommRingLoc

variable (K : Type*) [CommRing K] {N : ℕ}

/-- Coordinate function `xᵢ` on the affine chart `D₊(x_{i₀}) ⊂ ℙ^{N-1}`, represented in
`Localization.Away (MvPolynomial.X i₀)`. -/
noncomputable def locX (i₀ i : Fin N) :
    Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) :=
  algebraMap (MvPolynomial (Fin N) K) _ (MvPolynomial.X i)

lemma locX_def (i₀ i : Fin N) :
    locX K i₀ i = algebraMap (MvPolynomial (Fin N) K)
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) (MvPolynomial.X i) := by
  rfl

/-- Extension of `MvPolynomial.pderiv i` to a `K`-derivation on the chart coordinate ring
`Localization.Away (MvPolynomial.X i₀)`. -/
noncomputable def locPderiv (i₀ i : Fin N) :
    Derivation K (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) :=
  ((Algebra.linearMap (MvPolynomial (Fin N) K) _).compDer
    (MvPolynomial.pderiv i)).extendOfIsLocalization
      (Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))

lemma locPderiv_def (i₀ i : Fin N) :
    locPderiv K i₀ i = ((Algebra.linearMap (MvPolynomial (Fin N) K) _).compDer
      (MvPolynomial.pderiv i)).extendOfIsLocalization
        (Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) := by rfl

@[simp]
lemma locPderiv_algebraMap (i₀ i : Fin N) (p : MvPolynomial (Fin N) K) :
    locPderiv K i₀ i (algebraMap (MvPolynomial (Fin N) K) _ p) =
      algebraMap (MvPolynomial (Fin N) K) _ (MvPolynomial.pderiv i p) := by
  simp [locPderiv]

/-- Canonical coordinate differentiation `∂ᵢ(xⱼ) = δᵢⱼ` on `D₊(x_{i₀})`. -/
theorem locPderiv_locX (i₀ i j : Fin N) :
    locPderiv K i₀ i (locX K i₀ j) = if i = j then 1 else 0 := by
  rw [locX_def, locPderiv_algebraMap, pderiv_X_ite]
  split_ifs <;> simp

/-- Localized partial derivations commute on `D₊(x_{i₀})`. -/
theorem locPderiv_comm (i₀ i j : Fin N)
    (u : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) :
    locPderiv K i₀ i (locPderiv K i₀ j u) = locPderiv K i₀ j (locPderiv K i₀ i u) := by
  let D : Derivation K (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) :=
    ⁅locPderiv K i₀ i, locPderiv K i₀ j⁆
  have hzero : (D : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) → _) = 0 :=
    IsLocalization.eq_of_leibniz (Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
      (δ₁ := D) (δ₂ := 0)
      (fun a b ↦ D.leibniz a b) (fun _ _ ↦ by simp) (fun p ↦ by
        change locPderiv K i₀ i (locPderiv K i₀ j (algebraMap _ _ p)) -
          locPderiv K i₀ j (locPderiv K i₀ i (algebraMap _ _ p)) = 0
        simp [MvPolynomial.pderiv_comm i j p])
  exact sub_eq_zero.mp (congrFun hzero u)

/-- The inverse coordinate `x_{i₀}⁻¹` on the chart `D₊(x_{i₀})`. -/
noncomputable def locInvX (i₀ : Fin N) :
    Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) :=
  IsLocalization.Away.invSelf
    (R := MvPolynomial (Fin N) K)
    (S := Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
    (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)

lemma locInvX_def (i₀ : Fin N) :
    locInvX K i₀ = IsLocalization.Away.invSelf
      (R := MvPolynomial (Fin N) K)
      (S := Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
      (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) := by rfl

lemma locX_mul_locInvX (i₀ : Fin N) :
    locX K i₀ i₀ * locInvX K i₀ = 1 := by
  rw [locX_def, locInvX_def]
  exact IsLocalization.Away.mul_invSelf (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)

/-- Differentiation of `x_{i₀}⁻¹` on `D₊(x_{i₀})`: `∂ⱼ(x_{i₀}⁻¹) = -δ_{j,i₀} x_{i₀}⁻²`. -/
theorem locPderiv_locInvX (i₀ j : Fin N) :
    locPderiv K i₀ j (locInvX K i₀) = -(if j = i₀ then 1 else 0) * locInvX K i₀ ^ 2 := by
  have h1 := congrArg (locPderiv K i₀ j) (locX_mul_locInvX K i₀)
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, locPderiv_locX, smul_eq_mul,
    smul_eq_mul] at h1
  have h2 := congrArg (fun t ↦ locInvX K i₀ * t) h1
  simp only [mul_add, mul_zero] at h2
  have hcancel : locInvX K i₀ * (locX K i₀ i₀ * locPderiv K i₀ j (locInvX K i₀)) =
      locPderiv K i₀ j (locInvX K i₀) := by
    rw [← mul_assoc, mul_comm (locInvX K i₀), locX_mul_locInvX, one_mul]
  rw [hcancel] at h2
  have h3 := eq_neg_of_add_eq_zero_left h2
  rw [h3]; ring

/-- `x_{i₀}⁻ᵐ` is Euler-homogeneous of negative degree `-m` on `D₊(x_{i₀})`, providing concrete
local sections of `𝒪(-m)` on `ℙ^{N-1}`. -/
theorem eulerOp_locInvX_pow (i₀ : Fin N) (m : ℕ) :
    eulerOp (locX K i₀) (locPderiv K i₀) (locInvX K i₀ ^ m) =
      (-(m : K)) • (locInvX K i₀ ^ m) := by
  rcases m with _ | m
  · simp
  · rw [eulerOp_apply]
    have hterm : ∀ j : Fin N,
        locX K i₀ j * locPderiv K i₀ j (locInvX K i₀ ^ (m + 1)) =
          if j = i₀ then (-((m + 1 : ℕ) : K)) • (locInvX K i₀ ^ (m + 1)) else 0 := by
      intro j
      rw [Derivation.leibniz_pow, Nat.add_one_sub_one, smul_eq_mul, locPderiv_locInvX]
      split_ifs with h
      · rw [h, ← Nat.cast_smul_eq_nsmul K, neg_smul, Algebra.mul_smul_comm]
        have hpow : locX K i₀ i₀ * (locInvX K i₀ ^ m *
            (-(1 : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) *
              locInvX K i₀ ^ 2)) =
            -(locX K i₀ i₀ * locInvX K i₀) * locInvX K i₀ ^ (m + 1) := by ring
        rw [hpow, locX_mul_locInvX, neg_one_mul, smul_neg]
      · simp
    simp_rw [hterm]
    simp

/-- Any ratio `p / x_{i₀}^m` with `p` homogeneous of degree `d` is Euler-homogeneous of degree
`d - m` on `D₊(x_{i₀})`, representing a local section of `𝒪(d - m)`. -/
theorem eulerOp_homog_mul_locInvX_pow (i₀ : Fin N) {d : ℕ}
    {p : MvPolynomial (Fin N) K} (hp : p.IsHomogeneous d) (m : ℕ) :
    eulerOp (locX K i₀) (locPderiv K i₀)
        (algebraMap (MvPolynomial (Fin N) K) _ p * locInvX K i₀ ^ m) =
      ((d : K) - (m : K)) • (algebraMap (MvPolynomial (Fin N) K) _ p * locInvX K i₀ ^ m) := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, eulerOp_locInvX_pow]
  have hp_euler :
      eulerOp (locX K i₀) (locPderiv K i₀) (algebraMap (MvPolynomial (Fin N) K) _ p) =
        (d : K) • algebraMap (MvPolynomial (Fin N) K) _ p := by
    rw [eulerOp_apply]
    simp only [locX_def, locPderiv_algebraMap, ← map_mul, ← map_sum]
    rw [hp.sum_X_mul_pderiv, map_nsmul, Nat.cast_smul_eq_nsmul]
  rw [hp_euler, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
    mul_comm (locInvX K i₀ ^ m), sub_smul, ← add_comm, neg_smul, sub_eq_add_neg]

end CommRingLoc

section FieldLoc

variable {K : Type*} [Field K] {N : ℕ}

/-- Hitchin's operator `Δᵢ` acting on regular functions on the affine chart
`D₊(x_{i₀}) ⊂ ℙ^{N-1}`. -/
noncomputable def deltaOpLoc (μ : Fin N → K) (i₀ i : Fin N) :
    Module.End K (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) :=
  deltaOpGen μ (locX K i₀) (locPderiv K i₀) i

lemma deltaOpLoc_def (μ : Fin N → K) (i₀ i : Fin N) :
    deltaOpLoc μ i₀ i = deltaOpGen μ (locX K i₀) (locPderiv K i₀) i := by rfl

/-- `Δᵢ` on `D₊(x_{i₀})` is a second-order differential operator. -/
theorem deltaOpLoc_mem_differentialOperators_two (μ : Fin N → K) (i₀ i : Fin N) :
    deltaOpLoc μ i₀ i ∈ TauCeti.differentialOperators K
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
      (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) 2 :=
  deltaOpGen_mem_differentialOperators_two μ (locX K i₀) (locPderiv K i₀) i

/-- Pairwise commutativity `[Δᵢ, Δⱼ] = 0` on local sections over `D₊(x_{i₀})`. -/
theorem deltaOpLoc_commute {μ : Fin N → K} (hμ : Function.Injective μ) (i₀ i j : Fin N) :
    Commute (deltaOpLoc μ i₀ i) (deltaOpLoc μ i₀ j) :=
  deltaOpGen_commute hμ (locPderiv_locX K i₀) (locPderiv_comm K i₀) i j

/-- `Δᵢ` commutes with the Euler operator on `D₊(x_{i₀})`, preserving local sections of `𝒪(k)`. -/
theorem deltaOpLoc_eulerOp (μ : Fin N → K) (i₀ i : Fin N)
    (f : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) :
    eulerOp (locX K i₀) (locPderiv K i₀) (deltaOpLoc μ i₀ i f) =
      deltaOpLoc μ i₀ i (eulerOp (locX K i₀) (locPderiv K i₀) f) :=
  deltaOpGen_eulerOp μ (locPderiv_locX K i₀) (locPderiv_comm K i₀) i f

/-- On `D₊(x_{i₀})`, when `2 k = -(N - 4)` (`K_X^{1/2} = 𝒪_X(k)`), `Δᵢ` preserves the defining
ideal `(q, q₁)` on local sections `g q + f q₁` with `f ∈ Γ(D₊(x_{i₀}), 𝒪(k - 2))`. -/
theorem deltaOpLoc_preserves_quadricIdeal_halfCanonical {μ : Fin N → K}
    (hμ : Function.Injective μ) (i₀ i : Fin N) (k : K) (hk : 2 * k = -((N : K) - 4))
    (g : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))
    {f : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)}
    (hf : eulerOp (locX K i₀) (locPderiv K i₀) f = (k - 2) • f) :
    deltaOpLoc μ i₀ i (g * qElem (locX K i₀) + f * q1Elem μ (locX K i₀)) ∈
      Ideal.span ({qElem (locX K i₀), q1Elem μ (locX K i₀)} :
        Set (Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K))) :=
  deltaOpGen_mem_quadricIdeal_halfCanonical hμ (locPderiv_locX K i₀) i k hk g hf

/-- On `D₊(x_{i₀})`, every power `x_{i₀}⁻ᵐ` is nonzero (over any field `K`). -/
theorem locInvX_pow_ne_zero (i₀ : Fin N) (m : ℕ) :
    locInvX K i₀ ^ m ≠ 0 := by
  intro h0
  have h1 : (1 : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K)) = 0 := by
    have hmul : (locX K i₀ i₀ * locInvX K i₀) ^ m = 1 := by
      rw [locX_mul_locInvX, one_pow]
    rw [mul_pow, h0, mul_zero] at hmul
    exact hmul.symm
  have hev : ∀ y : Submonoid.powers (MvPolynomial.X i₀ : MvPolynomial (Fin N) K),
      IsUnit (MvPolynomial.eval (fun _ ↦ (1 : K)) (y : MvPolynomial (Fin N) K)) := by
    rintro ⟨p, n, rfl⟩
    simp
  let φ : Localization.Away (MvPolynomial.X i₀ : MvPolynomial (Fin N) K) →+* K :=
    IsLocalization.lift hev
  have h10 : (1 : K) = 0 := by
    simpa only [map_one, map_zero] using congrArg φ h1
  exact one_ne_zero h10

/-- Non-vacuous benchmark for the `3`-dimensional intersection of two quadrics (`N = 6`,
`K_X ≅ 𝒪_X(-2)`, `K_X^{1/2} ≅ 𝒪_X(-1)`): on `D₊(x₀) ⊂ ℙ⁵`, the section `f = x₀⁻³` is a nonzero
local section of `𝒪(-3) = K_X^{1/2}(-2)` and `Δᵢ(f q₁) ∈ (q, q₁)` for every `i : Fin 6`. -/
theorem halfCanonical_benchmark_fin6 {μ : Fin 6 → K} (hμ : Function.Injective μ) (i : Fin 6) :
    let f : Localization.Away (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) K) :=
      locInvX K (0 : Fin 6) ^ 3
    f ≠ 0 ∧
      eulerOp (locX K (0 : Fin 6)) (locPderiv K (0 : Fin 6)) f = ((-1 : K) - 2) • f ∧
      deltaOpLoc μ (0 : Fin 6) i (f * q1Elem μ (locX K (0 : Fin 6))) ∈
        Ideal.span ({qElem (locX K (0 : Fin 6)), q1Elem μ (locX K (0 : Fin 6))} :
          Set (Localization.Away (MvPolynomial.X (0 : Fin 6) : MvPolynomial (Fin 6) K))) := by
  dsimp only
  have hf_ne : locInvX K (0 : Fin 6) ^ 3 ≠ 0 := locInvX_pow_ne_zero (0 : Fin 6) 3
  have hf_euler :
      eulerOp (locX K (0 : Fin 6)) (locPderiv K (0 : Fin 6)) (locInvX K (0 : Fin 6) ^ 3) =
        ((-1 : K) - 2) • (locInvX K (0 : Fin 6) ^ 3) := by
    rw [eulerOp_locInvX_pow]
    congr 1; norm_num
  have hk : (2 : K) * (-1 : K) = -((6 : ℕ) - 4 : K) := by norm_num
  have hmem := deltaOpLoc_preserves_quadricIdeal_halfCanonical hμ (0 : Fin 6) i (-1 : K) hk 0
    hf_euler
  rw [zero_mul, zero_add] at hmem
  exact ⟨hf_ne, hf_euler, hmem⟩

end FieldLoc

end LocalizedChartOperators

end Papers.arxiv_2506_23671
