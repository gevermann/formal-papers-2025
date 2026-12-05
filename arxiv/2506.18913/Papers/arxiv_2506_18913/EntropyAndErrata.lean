module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "p-adic Ghobber-Jaming
   Uncertainty Principle", arXiv:2506.18913, https://arxiv.org/abs/2506.18913. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18913.PadicHilbertBasis
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Finite $p$-adic Shannon Entropy, Question 3.9 Observation, and Definition 2.1 Note

This module formalizes Section 3's finite $p$-adic Shannon entropy, an illustrative observation
for Question 3.9 (on a $p$-adic version of Buzano's inequality), and the genuine-carrier
counterexample for the typographical misprint in Definition 2.1 (item (iii))
of K. Mahesh Krishna, *p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`, source
`P-ADIC_GHOBBER-JAMING.tex`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2506_18913.padicShannonEntropy`: finite $p$-adic Shannon entropy
  `- ∑ j, ‖padicInner K x (τ j)‖^2 * log (‖padicInner K x (τ j)‖^2)` relative to a basis `τ`,
  with `padicShannonEntropy_def`, `padicShannonEntropy_apply`, and
  `padicShannonEntropy_eq_sum_inv`.
* `Papers.arxiv_2506_18913.padicEntropyDomain`: domain of unit-norm vectors whose coefficients
  with respect to `τ` are all nonzero (denoted `\mathcal{X}_\tau` on source line 484 and
  `\mathcal{H}_\tau` on source line 488), with `padicEntropyDomain_def` and
  `mem_padicEntropyDomain_iff`.
* `Papers.arxiv_2506_18913.padicShannonEntropy_nonneg_of_norm_le_one`,
  `Papers.arxiv_2506_18913.padicShannonEntropy_nonneg`: nonnegativity of the $p$-adic Shannon
  entropy for any $p$-adic orthonormal basis `τ` whenever `‖x‖ ≤ 1` (and in particular on
  `padicEntropyDomain K τ`).
* `Papers.arxiv_2506_18913.padicShannonEntropy_witness_padicFive`: non-vacuity witness on
  `Fin 2 → ℚ_[5]` evaluating `padicShannonEntropy` at `x = ![1, 5]` to `(2 / 25 : ℝ) * log 5 > 0`.
* `Papers.arxiv_2506_18913.classicalBuzano_fails_padicFive`: illustrative counterexample on
  `Fin 2 → ℚ_[5]` showing that the classical factor-`1/2` Buzano inequality fails as stated,
  motivating Question 3.9 (an open problem in the source, not a claimed theorem).
* `Papers.arxiv_2506_18913.padicPi_two_one_isPadicHilbertSpace`,
  `Papers.arxiv_2506_18913.padicInnerProduct_literal_add_left_false`,
  `Papers.arxiv_2506_18913.padicInnerProduct_literal_add_left_forces_zero`: verification that
  `Fin 1 → ℚ_[2]` is a genuine $p$-adic Hilbert space together with formal refutations of the
  literal left-additivity misprint in Definition 2.1 item (iii) on `Fin 1 → ℚ_[2]` and over
  arbitrary nondegenerate symmetric pairings.

## Source correspondence

- Section 2, Definition 2.1 (item (iii), line 160): literal statement
  `\langle \alpha x + y, z \rangle = \alpha \langle x, y \rangle + \langle y, z \rangle`
  refuted by `padicInnerProduct_literal_add_left_false` and
  `padicInnerProduct_literal_add_left_forces_zero` on the valid carrier verified in
  `padicPi_two_one_isPadicHilbertSpace` (see `README.md#formalization-notes`).
- Section 3, finite $p$-adic Shannon entropy (lines 484--488): `padicShannonEntropy`,
  `padicEntropyDomain`, `padicShannonEntropy_nonneg`, and `padicShannonEntropy_witness_padicFive`.
- Section 3, Question 3.9 (lines 501--503): open problem motivated by
  `classicalBuzano_fails_padicFive`.
-/

public section

namespace Papers.arxiv_2506_18913

/-! ### Finite $p$-adic Shannon entropy -/

/-- The **finite $p$-adic Shannon entropy** of `x : X` relative to a finite basis
`τ : Module.Basis ι K X` of a non-Archimedean inner-product space `X` over `K`, defined by
`- ∑ j : ι, ‖padicInner K x (τ j)‖^2 * Real.log (‖padicInner K x (τ j)‖^2)`. -/
noncomputable def padicShannonEntropy (K : Type*) {X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] [Fintype ι]
    (τ : Module.Basis ι K X) (x : X) : ℝ :=
  -∑ j : ι, ‖NormedSpace.padicInner K x (τ j)‖ ^ 2 *
    Real.log (‖NormedSpace.padicInner K x (τ j)‖ ^ 2)

/-- Unapplied definitional equality for `padicShannonEntropy`. -/
theorem padicShannonEntropy_def (K : Type*) {X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] [Fintype ι] (τ : Module.Basis ι K X) :
    padicShannonEntropy K τ = fun x ↦
      -∑ j : ι, ‖NormedSpace.padicInner K x (τ j)‖ ^ 2 *
        Real.log (‖NormedSpace.padicInner K x (τ j)‖ ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `padicShannonEntropy`. -/
@[simp]
theorem padicShannonEntropy_apply (K : Type*) {X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] [Fintype ι]
    (τ : Module.Basis ι K X) (x : X) :
    padicShannonEntropy K τ x =
      -∑ j : ι, ‖NormedSpace.padicInner K x (τ j)‖ ^ 2 *
        Real.log (‖NormedSpace.padicInner K x (τ j)‖ ^ 2) := by
  rfl

/-- Reciprocal-logarithm form of `padicShannonEntropy`:
`∑ j : ι, ‖padicInner K x (τ j)‖^2 * Real.log (1 / ‖padicInner K x (τ j)‖^2)`. -/
theorem padicShannonEntropy_eq_sum_inv (K : Type*) {X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] [Fintype ι]
    (τ : Module.Basis ι K X) (x : X) :
    padicShannonEntropy K τ x =
      ∑ j : ι, ‖NormedSpace.padicInner K x (τ j)‖ ^ 2 *
        Real.log (1 / ‖NormedSpace.padicInner K x (τ j)‖ ^ 2) := by
  rw [padicShannonEntropy_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [one_div, Real.log_inv]
  ring

/-- The **$p$-adic Shannon entropy domain** relative to `τ : Module.Basis ι K X`, consisting of
unit vectors `x : X` with `padicInner K x (τ j) ≠ 0` for all `j : ι` (written both as
`\mathcal{X}_\tau` and `\mathcal{H}_\tau` in the source). -/
def padicEntropyDomain (K : Type*) {X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) : Set X :=
  {x : X | ‖x‖ = 1 ∧ ∀ j : ι, NormedSpace.padicInner K x (τ j) ≠ 0}

/-- Definitional set-builder equality for `padicEntropyDomain`. -/
theorem padicEntropyDomain_def (K : Type*) {X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) :
    padicEntropyDomain K τ =
      {x : X | ‖x‖ = 1 ∧ ∀ j : ι, NormedSpace.padicInner K x (τ j) ≠ 0} := by
  rfl

/-- Membership characterization for `padicEntropyDomain`. -/
@[simp]
theorem mem_padicEntropyDomain_iff {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) (x : X) :
    x ∈ padicEntropyDomain K τ ↔
      ‖x‖ = 1 ∧ ∀ j : ι, NormedSpace.padicInner K x (τ j) ≠ 0 :=
  Iff.rfl

/-- Nonnegativity of `padicShannonEntropy` for any $p$-adic orthonormal basis `τ` and any vector
`x` in the closed unit ball `‖x‖ ≤ 1`. -/
theorem padicShannonEntropy_nonneg_of_norm_le_one {K X ι : Type*} [NormedField K]
    [IsUltrametricDist K] [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] [Fintype ι]
    {τ : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    {x : X} (hx : ‖x‖ ≤ 1) :
    0 ≤ padicShannonEntropy K τ x := by
  rw [padicShannonEntropy_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hcoeff_nn : 0 ≤ ‖NormedSpace.padicInner K x (τ j)‖ := norm_nonneg _
  have hcoeff_le : ‖NormedSpace.padicInner K x (τ j)‖ ≤ 1 := by
    calc
      ‖NormedSpace.padicInner K x (τ j)‖ ≤ ‖x‖ * ‖τ j‖ :=
        NormedSpace.PadicInnerProductSpace.norm_padicInner_le x (τ j)
      _ ≤ 1 * 1 := mul_le_mul hx (hτ.norm_le_one j) (norm_nonneg (τ j)) zero_le_one
      _ = 1 := one_mul 1
  have hsq_nn : 0 ≤ ‖NormedSpace.padicInner K x (τ j)‖ ^ 2 := sq_nonneg _
  have hsq_le : ‖NormedSpace.padicInner K x (τ j)‖ ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hcoeff_nn hcoeff_le 2
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hsq_nn (Real.log_nonpos hsq_nn hsq_le))

/-- **Nonnegativity of $p$-adic Shannon entropy**: for any $p$-adic orthonormal basis `τ` and
`x ∈ padicEntropyDomain K τ`, `0 ≤ padicShannonEntropy K τ x`. -/
theorem padicShannonEntropy_nonneg {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] [Fintype ι]
    {τ : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    {x : X} (hx : x ∈ padicEntropyDomain K τ) :
    0 ≤ padicShannonEntropy K τ x :=
  padicShannonEntropy_nonneg_of_norm_le_one hτ ((mem_padicEntropyDomain_iff τ x).mp hx).1.le

/-! ### Non-vacuity witness, Question 3.9 observation, and Definition 2.1(iii) counterexample -/

section ConcreteWitnesses

local instance instFactPrimeFiveEntropy : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

local instance instFactPrimeTwoEntropy : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem padicInner_pi_eq {K' ι' : Type*} [NormedField K'] [IsUltrametricDist K']
    [Fintype ι'] (a b : ι' → K') :
    NormedSpace.padicInner K' a b = NormedSpace.piPadicInner a b :=
  NormedSpace.padicInner_pi_apply a b

private theorem norm_five_padicFive : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by
  simpa using Padic.norm_p (p := 5)

private theorem padicInner_piBasisFun_padicFive (x : Fin 2 → ℚ_[5]) (j : Fin 2) :
    NormedSpace.padicInner ℚ_[5] x (Pi.basisFun ℚ_[5] (Fin 2) j) = x j := by
  rw [padicInner_pi_eq, Pi.basisFun_apply, NormedSpace.piPadicInner_single_right, mul_one]

/-- Non-vacuity witness for `padicShannonEntropy` on `Fin 2 → ℚ_[5]` with the standard basis
`τ = Pi.basisFun ℚ_[5] (Fin 2)` and `x = ![1, 5]`: `x` belongs to `padicEntropyDomain ℚ_[5] τ`
and `padicShannonEntropy ℚ_[5] τ x = (2 / 25 : ℝ) * Real.log 5 > 0`. -/
theorem padicShannonEntropy_witness_padicFive :
    let τ : Module.Basis (Fin 2) ℚ_[5] (Fin 2 → ℚ_[5]) := Pi.basisFun ℚ_[5] (Fin 2)
    let x : Fin 2 → ℚ_[5] := ![1, 5]
    IsPadicOrthonormalBasis ℚ_[5] τ ∧ x ∈ padicEntropyDomain ℚ_[5] τ ∧
      padicShannonEntropy ℚ_[5] τ x = (2 / 25 : ℝ) * Real.log 5 ∧
      0 < padicShannonEntropy ℚ_[5] τ x := by
  intro τ x
  have hτ : IsPadicOrthonormalBasis ℚ_[5] τ := isPadicOrthonormalBasis_piBasisFun ℚ_[5] (Fin 2)
  have hx_norm : ‖x‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i
      · simp [x]
      · change ‖(5 : ℚ_[5])‖ ≤ 1
        rw [norm_five_padicFive]
        norm_num
    · simpa [x] using norm_le_pi_norm x 0
  have hx_ne : ∀ j : Fin 2, NormedSpace.padicInner ℚ_[5] x (τ j) ≠ 0 := by
    intro j
    rw [padicInner_piBasisFun_padicFive]
    fin_cases j
    · simp [x]
    · change (5 : ℚ_[5]) ≠ 0
      norm_num
  have hx_dom : x ∈ padicEntropyDomain ℚ_[5] τ :=
    (mem_padicEntropyDomain_iff τ x).mpr ⟨hx_norm, hx_ne⟩
  have hentropy : padicShannonEntropy ℚ_[5] τ x = (2 / 25 : ℝ) * Real.log 5 := by
    rw [padicShannonEntropy_apply, Fin.sum_univ_two, padicInner_piBasisFun_padicFive,
      padicInner_piBasisFun_padicFive]
    change -(‖(1 : ℚ_[5])‖ ^ 2 * Real.log (‖(1 : ℚ_[5])‖ ^ 2) +
      ‖(5 : ℚ_[5])‖ ^ 2 * Real.log (‖(5 : ℚ_[5])‖ ^ 2)) = (2 / 25 : ℝ) * Real.log 5
    rw [norm_one, one_pow, Real.log_one, mul_zero, zero_add, norm_five_padicFive, inv_pow,
      Real.log_inv, Real.log_pow]
    push_cast
    ring
  have hpos : 0 < padicShannonEntropy ℚ_[5] τ x := by
    rw [hentropy]
    exact mul_pos (by norm_num) (Real.log_pos (by norm_num))
  exact ⟨hτ, hx_dom, hentropy, hpos⟩

/-- Illustrative counterexample motivating the source's open problem on a $p$-adic analogue of
Buzano's inequality (posed as an open question in the source, not a claimed theorem). On
`Fin 2 → ℚ_[5]`, the vectors `τ = ![1, 0]`, `ω = ![0, 1]`, and `h = ![1, 1]` violate the
classical Archimedean factor-`1/2` Buzano inequality (`1 > 1 / 2`) because the supremum norm gives
`‖![1, 1]‖ = 1` rather than `√2`. -/
theorem classicalBuzano_fails_padicFive :
    let τ : Fin 2 → ℚ_[5] := ![1, 0]
    let ω : Fin 2 → ℚ_[5] := ![0, 1]
    let h : Fin 2 → ℚ_[5] := ![1, 1]
    ¬ (‖NormedSpace.padicInner ℚ_[5] τ h * NormedSpace.padicInner ℚ_[5] h ω‖ ≤
      ‖h‖ ^ 2 * (‖NormedSpace.padicInner ℚ_[5] τ ω‖ + ‖τ‖ * ‖ω‖) / 2) := by
  intro τ ω h
  have hτ_norm : ‖τ‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [τ]
    · simpa [τ] using norm_le_pi_norm τ 0
  have hω_norm : ‖ω‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [ω]
    · simpa [ω] using norm_le_pi_norm ω 1
  have hh_norm : ‖h‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp [h]
    · simpa [h] using norm_le_pi_norm h 0
  have hτh : NormedSpace.padicInner ℚ_[5] τ h = 1 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
    simp [τ, h]
  have hhω : NormedSpace.padicInner ℚ_[5] h ω = 1 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
    simp [h, ω]
  have hτω : NormedSpace.padicInner ℚ_[5] τ ω = 0 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
    simp [τ, ω]
  rw [hτh, hhω, hτω, hh_norm, hτ_norm, hω_norm]
  norm_num

/-- Verification that `Fin 1 → ℚ_[2]` is a genuine $p$-adic Hilbert space whose canonical
pairing `NormedSpace.padicInner ℚ_[2]` satisfies `NormedSpace.IsPadicInnerProduct`. -/
theorem padicPi_two_one_isPadicHilbertSpace :
    NormedSpace.IsPadicHilbertSpace ℚ_[2] (Fin 1 → ℚ_[2]) ∧
      NormedSpace.IsPadicInnerProduct ℚ_[2]
        (NormedSpace.padicInner ℚ_[2] (X := Fin 1 → ℚ_[2])) :=
  ⟨padicPi_isPadicHilbertSpace 2 1,
    NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner⟩

/-- Counterexample refuting the literal left-additivity misprint in the source definition of a
$p$-adic Hilbert space: on `Fin 1 → ℚ_[2]`, the literal identity
`⟨α • x + y, z⟩ = α * ⟨x, y⟩ + ⟨y, z⟩` (a typographical misprint for
`α * ⟨x, z⟩ + ⟨y, z⟩`) fails at `α = 1`, `x = ![1]`, `y = 0`, `z = ![1]`. -/
theorem padicInnerProduct_literal_add_left_false :
    ¬ ∀ (α : ℚ_[2]) (x y z : Fin 1 → ℚ_[2]),
      NormedSpace.padicInner ℚ_[2] (α • x + y) z =
        α * NormedSpace.padicInner ℚ_[2] x y + NormedSpace.padicInner ℚ_[2] y z := by
  intro hlit
  have hinst := hlit (1 : ℚ_[2]) ![1] 0 ![1]
  rw [one_smul, add_zero] at hinst
  have hlhs : NormedSpace.padicInner ℚ_[2] (![1] : Fin 1 → ℚ_[2]) ![1] = 1 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_one]
    simp
  have hrhs1 : NormedSpace.padicInner ℚ_[2] (![1] : Fin 1 → ℚ_[2]) 0 = 0 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_one]
    simp
  have hrhs2 : NormedSpace.padicInner ℚ_[2] (0 : Fin 1 → ℚ_[2]) ![1] = 0 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_one]
    simp
  rw [hlhs, hrhs1, hrhs2, mul_zero, add_zero] at hinst
  exact one_ne_zero hinst

end ConcreteWitnesses

/-- Abstract consequence of the literal left-additivity misprint: any pairing `B : X → X → K`
satisfying left nondegeneracy, symmetry, and the literal misprinted identity
`B (α • x + y) z = α * B x y + B y z` forces `X` to be trivial. -/
theorem padicInnerProduct_literal_add_left_forces_zero {K X : Type*} [Ring K]
    [AddCommMonoid X] [Module K X] (B : X → X → K)
    (h1 : ∀ x : X, (∀ y : X, B x y = 0) → x = 0)
    (h2 : ∀ x y : X, B x y = B y x)
    (h3 : ∀ (α : K) (x y z : X), B (α • x + y) z = α * B x y + B y z) :
    ∀ x : X, x = 0 := by
  have h0y : ∀ y : X, B 0 y = 0 := fun y ↦ by
    have h := h3 1 0 y y
    rw [smul_zero, zero_add, one_mul] at h
    exact add_right_cancel (b := B y y) (by simpa [zero_add] using h.symm)
  have hy0 : ∀ y : X, B y 0 = 0 := fun y ↦ by
    rw [h2, h0y]
  intro x
  refine h1 x fun z ↦ ?_
  have h := h3 1 x 0 z
  rw [one_smul, add_zero, hy0, h0y, mul_zero, add_zero] at h
  exact h

end Papers.arxiv_2506_18913
