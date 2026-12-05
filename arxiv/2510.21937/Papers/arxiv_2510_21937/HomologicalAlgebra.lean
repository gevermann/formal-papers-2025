module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandra Celletti, Christoph Lhotka,
   Giuseppe Pucacco, "The dynamics around the collinear points of the elliptic three-body
   problem: A normal form approach", arXiv:2510.21937, https://arxiv.org/abs/2510.21937v1, DOI:
   https://doi.org/10.1016/j.physd.2024.134302. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_21937.TrigPhasePoly

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resonant Homological Splitting, Kernel Invariants, and Resonant Counterexample

This module formalizes the synchronous `1:1` normal-form kernel predicates, the finite-order
homological splitting equation `F = K + ({χ, H₀^{(res)}} + ∂_f χ)` under explicit primary-frequency
non-resonance `NonResonantUpTo`, and an explicit resonant counterexample from Celletti, Lhotka, and
Pucacco (`arXiv:2510.21937v1`), under standard Lean axioms.

## Main declarations

- `IsAngleIndependent`, `DependsOnlyOnProdQ1P1`, `HasResonantBalance`, `HasEvenPhaseDegree`,
  `HasTotalDegreeLe`, `NonResonantUpTo`, `isResonantIndex`: normal-form kernel predicates and
  finite-order integer non-resonance `k ω_z + m ≠ 0` (`0 < |k| ≤ D`).
- `trigPoisson_X0_X3_eq_zero_iff`, `exists_aeval_of_dependsOnlyOnProdQ1P1`,
  `trigPoisson_X1_X4_add_X2_X5_eq_zero_of_hasResonantBalance`,
  `hasEvenPhaseDegree_of_prod_of_resonant`: structural characterizations of the hyperbolic action
  product `q₁ p₁` and synchronous `1:1` elliptic balance.
- `homKernel`, `homGenerator`, `eq_homKernel_add_homologicalOp`, `homological_decomp`,
  `homologicalOp_eq_zero_iff_eq_homKernel`: explicit projection onto the angle-independent normal
  form kernel, homological generator `χ`, and exact finite-order splitting theorem.
- `resonant_counterexample`: explicit kernel element at `ω_z = 2` (`NonResonantUpTo 2 2` violated)
  that retains true-anomaly dependence and odd phase-space degree.

## Source correspondence

- Section 2.5 (`\label{normf}`, Proposition `\label{pro:cm}`, items `(i)`–`(iii)`,
  `E_HALO_v15_C.tex`, lines 577–620): `DependsOnlyOnProdQ1P1`, `IsAngleIndependent`,
  `HasResonantBalance`, `NonResonantUpTo`, `homKernel`, `homGenerator`, `homological_decomp`.

## Formalization Notes

- Proposition `\label{pro:cm}` (`E_HALO_v15_C.tex`, lines 577–601) omits the finite-order integer
  non-resonance hypothesis `k ω_z + m ≠ 0` (`0 < |k| ≤ D`) needed to eliminate true-anomaly (`f`)
  harmonics from the homological kernel; `NonResonantUpTo` supplies this sharp condition and
  `resonant_counterexample` exhibits an explicit `ω_z = 2` kernel element violating angle
  independence and even phase-space degree.
-/

public section

namespace Papers.arxiv_2510_21937

noncomputable section

open MvPolynomial

/-- A `TrigPhasePoly` is angle-independent (`f`-free) if all nonzero Fourier modes vanish. -/
def IsAngleIndependent (F : TrigPhasePoly) : Prop :=
  ∀ α : Fin 6 →₀ ℕ, ∀ m : ℤ, m ≠ 0 → (F.coeff α).coeff m = 0

/-- Definitional unfolding of `IsAngleIndependent`. -/
theorem isAngleIndependent_def (F : TrigPhasePoly) :
    IsAngleIndependent F = (∀ α : Fin 6 →₀ ℕ, ∀ m : ℤ, m ≠ 0 → (F.coeff α).coeff m = 0) := by rfl

/-- Characterization of `IsAngleIndependent`. -/
@[simp]
theorem isAngleIndependent_iff (F : TrigPhasePoly) :
    IsAngleIndependent F ↔ ∀ α : Fin 6 →₀ ℕ, ∀ m : ℤ, m ≠ 0 → (F.coeff α).coeff m = 0 := by rfl

/-- Support characterization of `IsAngleIndependent`. -/
theorem isAngleIndependent_iff_support (F : TrigPhasePoly) :
    IsAngleIndependent F ↔ ∀ α : Fin 6 →₀ ℕ, (F.coeff α).coeff.support ⊆ {0} := by
  simp only [isAngleIndependent_iff, Finset.subset_singleton_iff', Finsupp.mem_support_iff, ne_eq,
    not_imp_comm]

/-- Derivation characterization: `F` is angle-independent iff `pderivAnglePoly F = 0`. -/
theorem isAngleIndependent_iff_pderivAnglePoly (F : TrigPhasePoly) :
    IsAngleIndependent F ↔ pderivAnglePoly F = 0 := by
  rw [isAngleIndependent_iff, MvPolynomial.ext_iff]
  refine forall_congr' fun α ↦ ?_
  rw [coeff_pderivAnglePoly, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply,
    pderivAngle_eq_zero_iff]

/-- Polynomial characterization: `F` is angle-independent iff it lifts from
`MvPolynomial (Fin 6) ℂ` via `LaurentPolynomial.C`. -/
theorem isAngleIndependent_iff_exists_map (F : TrigPhasePoly) :
    IsAngleIndependent F ↔
      ∃ P : MvPolynomial (Fin 6) ℂ, F = MvPolynomial.map LaurentPolynomial.C P := by
  constructor
  · intro h
    refine ⟨∑ α ∈ F.support, monomial α ((F.coeff α).coeff 0), ?_⟩
    refine MvPolynomial.ext _ _ fun α ↦ ?_
    rw [map_sum]
    simp only [map_monomial, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
    refine LaurentPolynomial.ext fun m ↦ ?_
    by_cases hα : α ∈ F.support
    · simp only [hα, ↓reduceIte, LaurentPolynomial.C_apply]
      split_ifs with hm
      · rw [hm]
      · exact h α m hm
    · have h0 : F.coeff α = 0 := notMem_support_iff.mp hα
      simp [hα, h0]
  · rintro ⟨P, rfl⟩ α m hm
    simp [coeff_map, LaurentPolynomial.C_apply, hm]

/-- A `TrigPhasePoly` depends on `(q₁, p₁)` only through their product `q₁ p₁` when every
monomial in its support satisfies `α 0 = α 3`. -/
def DependsOnlyOnProdQ1P1 (F : TrigPhasePoly) : Prop :=
  ∀ α ∈ F.support, α 0 = α 3

/-- Definitional unfolding of `DependsOnlyOnProdQ1P1`. -/
theorem dependsOnlyOnProdQ1P1_def (F : TrigPhasePoly) :
    DependsOnlyOnProdQ1P1 F = (∀ α ∈ F.support, α 0 = α 3) := by rfl

/-- Characterization of `DependsOnlyOnProdQ1P1`. -/
@[simp]
theorem dependsOnlyOnProdQ1P1_iff (F : TrigPhasePoly) :
    DependsOnlyOnProdQ1P1 F ↔ ∀ α ∈ F.support, α 0 = α 3 := by rfl

/-- Conservation of `q₁ p₁`: `{F, q₁ p₁} = 0` iff `F` depends on `(q₁, p₁)` only through `q₁ p₁`. -/
theorem trigPoisson_X0_X3_eq_zero_iff (F : TrigPhasePoly) :
    trigPoisson F (X 0 * X 3) = 0 ↔ DependsOnlyOnProdQ1P1 F := by
  have hstep : ∀ (G : TrigPhasePoly) (α : Fin 6 →₀ ℕ),
      (trigPoisson G (X 0 * X 3)).coeff α =
        ((α 0 : ℂ) - (α 3 : ℂ)) • G.coeff α := by
    intro G α
    induction G using MvPolynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        h₁, h₂, smul_add]
    | monomial β b =>
      have hp := trigPoisson_monomial_X_pair β b 0
      change trigPoisson (monomial β b) (X 0 * X 3) = _ at hp
      rw [hp, smul_monomial]
      classical
      simp only [coeff_monomial]
      split_ifs with h
      · subst h; rfl
      · simp
  rw [MvPolynomial.ext_iff, dependsOnlyOnProdQ1P1_iff]
  refine ⟨fun h α hα ↦ ?_, fun h α ↦ ?_⟩
  · have h0 := h α
    rw [hstep, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h0
    have hcoeff : F.coeff α ≠ 0 := mem_support_iff.mp hα
    rw [Ne, LaurentPolynomial.ext_iff] at hcoeff
    push Not at hcoeff
    obtain ⟨m, hm⟩ := hcoeff
    have hm0 := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff m) h0
    simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, mul_eq_zero] at hm0
    have hsub : ((α 0 : ℂ) - (α 3 : ℂ)) = 0 := hm0.resolve_right hm
    exact_mod_cast sub_eq_zero.mp hsub
  · rw [hstep, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hα : α ∈ F.support
    · simp [h α hα]
    · simp [notMem_support_iff.mp hα]

/-- Every `F` satisfying `DependsOnlyOnProdQ1P1 F` lies in the subalgebra generated by
`q₁ p₁, q₂, q₃, p₂, p₃`. -/
theorem exists_aeval_of_dependsOnlyOnProdQ1P1 {F : TrigPhasePoly}
    (hF : DependsOnlyOnProdQ1P1 F) :
    ∃ P : MvPolynomial (Fin 5) (LaurentPolynomial ℂ),
      F = aeval ![X 0 * X 3, X 1, X 2, X 4, X 5] P := by
  refine ⟨∑ α ∈ F.support,
    C (F.coeff α) * X 0 ^ α 0 * X 1 ^ α 1 * X 2 ^ α 2 * X 3 ^ α 4 * X 4 ^ α 5, ?_⟩
  conv_lhs => rw [F.as_sum]
  rw [map_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  simp only [map_mul, map_pow, aeval_C, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have h03 : α 0 = α 3 := hF α hα
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_six, h03]
  change C (F.coeff α) * _ = C (F.coeff α) * _ * _ * _ * _ * _
  ring

/-- A `TrigPhasePoly` has `1:1` elliptic resonant balance when every monomial in its support
satisfies `α 1 + α 2 = α 4 + α 5`. -/
def HasResonantBalance (F : TrigPhasePoly) : Prop :=
  ∀ α ∈ F.support, α 1 + α 2 = α 4 + α 5

/-- Definitional unfolding of `HasResonantBalance`. -/
theorem hasResonantBalance_def (F : TrigPhasePoly) :
    HasResonantBalance F = (∀ α ∈ F.support, α 1 + α 2 = α 4 + α 5) := by rfl

/-- Characterization of `HasResonantBalance`. -/
@[simp]
theorem hasResonantBalance_iff (F : TrigPhasePoly) :
    HasResonantBalance F ↔ ∀ α ∈ F.support, α 1 + α 2 = α 4 + α 5 := by rfl

/-- Resonant balance implies `{F, q₂ p₂ + q₃ p₃} = 0`. -/
theorem trigPoisson_X1_X4_add_X2_X5_eq_zero_of_hasResonantBalance {F : TrigPhasePoly}
    (hF : HasResonantBalance F) :
    trigPoisson F (X 1 * X 4 + X 2 * X 5) = 0 := by
  conv_lhs => rw [F.as_sum]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun α hα ↦ ?_
  have h14 := trigPoisson_monomial_X_pair α (F.coeff α) 1
  have h25 := trigPoisson_monomial_X_pair α (F.coeff α) 2
  change trigPoisson (monomial α (F.coeff α)) (X 1 * X 4) = _ at h14
  change trigPoisson (monomial α (F.coeff α)) (X 2 * X 5) = _ at h25
  rw [map_add, h14, h25]
  change ((α 1 : ℂ) - (α 4 : ℂ)) • monomial α (F.coeff α) +
      ((α 2 : ℂ) - (α 5 : ℂ)) • monomial α (F.coeff α) = 0
  rw [← add_smul]
  have hcast : ((α 1 + α 2 : ℕ) : ℂ) = ((α 4 + α 5 : ℕ) : ℂ) := congrArg Nat.cast (hF α hα)
  push_cast at hcast
  have hzero : ((α 1 : ℂ) - (α 4 : ℂ)) + ((α 2 : ℂ) - (α 5 : ℂ)) = 0 := by
    linear_combination hcast
  rw [hzero, zero_smul]

/-- A `TrigPhasePoly` has even phase-space degree when every monomial in its support has even
exponent sum `∑ i : Fin 6, α i`. -/
def HasEvenPhaseDegree (F : TrigPhasePoly) : Prop :=
  ∀ α ∈ F.support, Even (∑ i : Fin 6, α i)

/-- Definitional unfolding of `HasEvenPhaseDegree`. -/
theorem hasEvenPhaseDegree_def (F : TrigPhasePoly) :
    HasEvenPhaseDegree F = (∀ α ∈ F.support, Even (∑ i : Fin 6, α i)) := by rfl

/-- Characterization of `HasEvenPhaseDegree`. -/
@[simp]
theorem hasEvenPhaseDegree_iff (F : TrigPhasePoly) :
    HasEvenPhaseDegree F ↔ ∀ α ∈ F.support, Even (∑ i : Fin 6, α i) := by rfl

/-- Any polynomial depending on `(q₁, p₁)` only via `q₁ p₁` and having `1:1` resonant balance
automatically has even total phase-space degree. -/
theorem hasEvenPhaseDegree_of_prod_of_resonant {F : TrigPhasePoly}
    (h1 : DependsOnlyOnProdQ1P1 F) (h2 : HasResonantBalance F) :
    HasEvenPhaseDegree F := by
  intro α hα
  have h03 := h1 α hα
  have hbal := h2 α hα
  rw [Fin.sum_univ_six]
  exact ⟨α 0 + α 1 + α 2, by omega⟩

/-- Bounded total degree predicate `F.totalDegree ≤ D`. -/
def HasTotalDegreeLe (D : ℕ) (F : TrigPhasePoly) : Prop :=
  F.totalDegree ≤ D

/-- Definitional unfolding of `HasTotalDegreeLe`. -/
theorem hasTotalDegreeLe_def (D : ℕ) (F : TrigPhasePoly) :
    HasTotalDegreeLe D F = (F.totalDegree ≤ D) := by rfl

/-- Characterization of `HasTotalDegreeLe`. -/
@[simp]
theorem hasTotalDegreeLe_iff (D : ℕ) (F : TrigPhasePoly) :
    HasTotalDegreeLe D F ↔ F.totalDegree ≤ D := by rfl

/-- Non-resonance condition up to order `D`: no nonzero `k : ℤ` with `|k| ≤ D` and `m : ℤ`
satisfies `k * ω_z + m = 0`. -/
def NonResonantUpTo (omegaz : ℝ) (D : ℕ) : Prop :=
  ∀ (k m : ℤ), k ≠ 0 → |k| ≤ D → (k : ℝ) * omegaz + m ≠ 0

/-- Definitional unfolding of `NonResonantUpTo`. -/
theorem nonResonantUpTo_def (omegaz : ℝ) (D : ℕ) :
    NonResonantUpTo omegaz D =
      (∀ (k m : ℤ), k ≠ 0 → |k| ≤ D → (k : ℝ) * omegaz + m ≠ 0) := by rfl

/-- Characterization of `NonResonantUpTo`. -/
@[simp]
theorem nonResonantUpTo_iff (omegaz : ℝ) (D : ℕ) :
    NonResonantUpTo omegaz D ↔ ∀ (k m : ℤ), k ≠ 0 → |k| ≤ D → (k : ℝ) * omegaz + m ≠ 0 := by rfl

/-- Resonant multi-index condition `α₀ = α₃ ∧ α₁ + α₂ = α₄ + α₅ ∧ m = 0`. -/
def isResonantIndex (α : Fin 6 →₀ ℕ) (m : ℤ) : Prop :=
  α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 ∧ m = 0

/-- Definitional unfolding of `isResonantIndex`. -/
theorem isResonantIndex_def (α : Fin 6 →₀ ℕ) (m : ℤ) :
    isResonantIndex α m = (α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 ∧ m = 0) := by rfl

/-- Characterization of `isResonantIndex`. -/
@[simp]
theorem isResonantIndex_iff (α : Fin 6 →₀ ℕ) (m : ℤ) :
    isResonantIndex α m ↔ α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 ∧ m = 0 := by rfl

/-- Decidability instance for `isResonantIndex α m`. -/
instance instDecidableIsResonantIndex (α : Fin 6 →₀ ℕ) (m : ℤ) :
    Decidable (isResonantIndex α m) :=
  decidable_of_iff' (α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 ∧ m = 0) (isResonantIndex_iff α m)

/-- Projection of `F : TrigPhasePoly` onto the resonant, angle-independent normal-form subspace
`α₀ = α₃ ∧ α₁ + α₂ = α₄ + α₅ ∧ m = 0`. -/
def homKernel (F : TrigPhasePoly) : TrigPhasePoly :=
  ∑ α ∈ F.support,
    if α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 then
      monomial α (LaurentPolynomial.C ((F.coeff α).coeff 0))
    else 0

/-- Definitional unfolding of `homKernel`. -/
theorem homKernel_def (F : TrigPhasePoly) :
    homKernel F =
      ∑ α ∈ F.support,
        if α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 then
          monomial α (LaurentPolynomial.C ((F.coeff α).coeff 0))
        else 0 := by rfl

/-- Coefficient formula for `homKernel F`. -/
@[simp]
theorem coeff_homKernel (F : TrigPhasePoly) (α : Fin 6 →₀ ℕ) :
    (homKernel F).coeff α =
      if α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 then
        LaurentPolynomial.C ((F.coeff α).coeff 0)
      else 0 := by
  classical
  rw [homKernel_def, coeff_sum]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · split_ifs <;> simp
    · intro β _ hβα; split_ifs <;> simp [coeff_monomial, hβα]
    · intro hnot; exact (hnot hα).elim
  · rw [Finset.sum_eq_zero]
    · split_ifs
      · have h0 : F.coeff α = 0 := notMem_support_iff.mp hα
        simp [h0]
      · rfl
    · intro β hβ
      have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
      split_ifs <;> simp [coeff_monomial, hne]

private lemma finsupp_sum_apply {ι : Type*} (s : Finset ι) (f : ι → ℤ →₀ ℂ) (m : ℤ) :
    (∑ i ∈ s, f i) m = ∑ i ∈ s, f i m := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha _ => simp [Finset.sum_insert ha]

private def homGenCoeff (lamx omegaz : ℝ) (α : Fin 6 →₀ ℕ) (p : LaurentPolynomial ℂ) :
    LaurentPolynomial ℂ :=
  ∑ m ∈ p.coeff.support,
    if isResonantIndex α m then 0
    else LaurentPolynomial.C (p.coeff m / homEig lamx omegaz α m) * LaurentPolynomial.T m

private lemma coeff_homGenCoeff (lamx omegaz : ℝ) (α : Fin 6 →₀ ℕ) (p : LaurentPolynomial ℂ)
    (m : ℤ) :
    (homGenCoeff lamx omegaz α p).coeff m =
      if isResonantIndex α m then 0 else p.coeff m / homEig lamx omegaz α m := by
  rw [homGenCoeff, AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  by_cases hm : m ∈ p.coeff.support
  · rw [Finset.sum_eq_single m]
    · split_ifs
      · simp
      · rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same]
    · intro n _ hnm
      split_ifs
      · simp
      · rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne (Ne.symm hnm)]
    · intro hnot; exact (hnot hm).elim
  · rw [Finset.sum_eq_zero]
    · split_ifs
      · rfl
      · rw [Finsupp.notMem_support_iff.mp hm, zero_div]
    · intro n hn
      have hne : m ≠ n := fun heq ↦ hm (heq ▸ hn)
      split_ifs
      · simp
      · rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_of_ne hne]

/-- Finite-order homological generator `χ = homGenerator lamx omegaz F` solving
`F = homKernel F + homologicalOp lamx omegaz χ` by dividing each non-resonant mode by its
nonzero eigenvalue `homEig lamx omegaz α m`. -/
def homGenerator (lamx omegaz : ℝ) (F : TrigPhasePoly) : TrigPhasePoly :=
  ∑ α ∈ F.support, monomial α (homGenCoeff lamx omegaz α (F.coeff α))

/-- Definitional unfolding of `homGenerator`. -/
theorem homGenerator_def (lamx omegaz : ℝ) (F : TrigPhasePoly) :
    homGenerator lamx omegaz F =
      ∑ α ∈ F.support, monomial α
        (∑ m ∈ (F.coeff α).coeff.support,
          if isResonantIndex α m then 0
          else LaurentPolynomial.C ((F.coeff α).coeff m / homEig lamx omegaz α m) *
            LaurentPolynomial.T m) := by rfl

/-- Fourier-coefficient formula for `homGenerator`. -/
@[simp]
theorem coeff_coeff_homGenerator (lamx omegaz : ℝ) (F : TrigPhasePoly) (α : Fin 6 →₀ ℕ) (m : ℤ) :
    ((homGenerator lamx omegaz F).coeff α).coeff m =
      if isResonantIndex α m then 0
      else (F.coeff α).coeff m / homEig lamx omegaz α m := by
  classical
  have h : (homGenerator lamx omegaz F).coeff α =
      (∑ β ∈ F.support, monomial β (homGenCoeff lamx omegaz β (F.coeff β))).coeff α := rfl
  rw [h, coeff_sum]
  by_cases hα : α ∈ F.support
  · rw [Finset.sum_eq_single α]
    · simp only [coeff_monomial, ↓reduceIte, coeff_homGenCoeff]
    · intro β _ hβα; simp [coeff_monomial, hβα]
    · intro hnot; exact (hnot hα).elim
  · rw [Finset.sum_eq_zero]
    · rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      split_ifs
      · rfl
      · have h0 : F.coeff α = 0 := notMem_support_iff.mp hα
        simp [h0]
    · intro β hβ
      have hne : β ≠ α := fun heq ↦ hα (heq ▸ hβ)
      simp [coeff_monomial, hne]

/-- Support inclusion `(homKernel F).support ⊆ F.support`. -/
theorem support_homKernel_subset (F : TrigPhasePoly) : (homKernel F).support ⊆ F.support := by
  intro α hα
  rw [mem_support_iff] at hα
  change (homKernel F).coeff α ≠ 0 at hα
  rw [coeff_homKernel] at hα
  by_contra hnot
  apply hα
  split_ifs
  · have h0 : F.coeff α = 0 := notMem_support_iff.mp hnot
    simp [h0]
  · rfl

/-- Support inclusion `(homGenerator lamx omegaz F).support ⊆ F.support`. -/
theorem support_homGenerator_subset (lamx omegaz : ℝ) (F : TrigPhasePoly) :
    (homGenerator lamx omegaz F).support ⊆ F.support := by
  intro α hα
  rw [mem_support_iff] at hα
  by_contra hnot
  apply hα
  refine LaurentPolynomial.ext fun m ↦ ?_
  change ((homGenerator lamx omegaz F).coeff α).coeff m = 0
  rw [coeff_coeff_homGenerator]
  have h0 : F.coeff α = 0 := notMem_support_iff.mp hnot
  split_ifs <;> simp [h0]

/-- `homKernel F` is always angle-independent. -/
theorem isAngleIndependent_homKernel (F : TrigPhasePoly) : IsAngleIndependent (homKernel F) := by
  intro α m hm
  rw [coeff_homKernel]
  split_ifs <;> simp [LaurentPolynomial.C_apply, hm]

/-- `homKernel F` always satisfies `DependsOnlyOnProdQ1P1`. -/
theorem dependsOnlyOnProdQ1P1_homKernel (F : TrigPhasePoly) :
    DependsOnlyOnProdQ1P1 (homKernel F) := by
  intro α hα
  rw [mem_support_iff] at hα
  change (homKernel F).coeff α ≠ 0 at hα
  rw [coeff_homKernel] at hα
  split_ifs at hα with h
  · exact h.1
  · exact (hα rfl).elim

/-- `homKernel F` always satisfies `HasResonantBalance`. -/
theorem hasResonantBalance_homKernel (F : TrigPhasePoly) :
    HasResonantBalance (homKernel F) := by
  intro α hα
  rw [mem_support_iff] at hα
  change (homKernel F).coeff α ≠ 0 at hα
  rw [coeff_homKernel] at hα
  split_ifs at hα with h
  · exact h.2
  · exact (hα rfl).elim

/-- `homKernel F` always has even phase-space degree. -/
theorem hasEvenPhaseDegree_homKernel (F : TrigPhasePoly) :
    HasEvenPhaseDegree (homKernel F) :=
  hasEvenPhaseDegree_of_prod_of_resonant (dependsOnlyOnProdQ1P1_homKernel F)
    (hasResonantBalance_homKernel F)

/-- `homKernel F` lies in the kernel of `homologicalOp lamx omegaz` for all `lamx, omegaz`. -/
theorem homologicalOp_homKernel (lamx omegaz : ℝ) (F : TrigPhasePoly) :
    homologicalOp lamx omegaz (homKernel F) = 0 := by
  rw [homKernel_def, map_sum]
  refine Finset.sum_eq_zero fun α _ ↦ ?_
  split_ifs with h
  · rw [← mul_one (LaurentPolynomial.C _), ← LaurentPolynomial.T_zero,
      homologicalOp_monomial_C_T]
    have h0 : homEig lamx omegaz α 0 = 0 := by
      rw [homEig_def]
      have h03 : (α 0 : ℂ) = (α 3 : ℂ) := congrArg Nat.cast h.1
      have hbal : (α 1 : ℂ) + (α 2 : ℂ) = (α 4 : ℂ) + (α 5 : ℂ) := by exact_mod_cast h.2
      have hdiff : (α 1 : ℂ) - (α 4 : ℂ) + (α 2 : ℂ) - (α 5 : ℂ) = 0 := by
        linear_combination hbal
      rw [h03, hdiff]; simp
    simp [h0]
  · simp

/-- Total degree of `homKernel F` is at most `F.totalDegree`. -/
theorem totalDegree_homKernel_le (F : TrigPhasePoly) :
    (homKernel F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_homKernel_subset F)

/-- Total degree of `homGenerator lamx omegaz F` is at most `F.totalDegree`. -/
theorem totalDegree_homGenerator_le (lamx omegaz : ℝ) (F : TrigPhasePoly) :
    (homGenerator lamx omegaz F).totalDegree ≤ F.totalDegree :=
  totalDegree_le_of_support_subset (support_homGenerator_subset lamx omegaz F)

/-- Non-vanishing of `homEig` on non-resonant indices of degree at most `D`. -/
theorem homEig_ne_zero_of_nonResonant {lamx omegaz : ℝ} {D : ℕ} (hlam : lamx ≠ 0)
    (hnr : NonResonantUpTo omegaz D) {α : Fin 6 →₀ ℕ} {m : ℤ}
    (hdeg : (∑ i : Fin 6, α i) ≤ D) (hnot : ¬ isResonantIndex α m) :
    homEig lamx omegaz α m ≠ 0 := by
  intro heq
  apply hnot
  let x : ℝ := lamx * ((α 0 : ℤ) - (α 3 : ℤ))
  let y : ℝ := omegaz * ((α 1 : ℤ) - (α 4 : ℤ) + (α 2 : ℤ) - (α 5 : ℤ)) + (m : ℤ)
  have heq' : (x : ℂ) + Complex.I * (y : ℂ) = 0 := by simpa [homEig_def, x, y] using heq
  have hxy : x = 0 ∧ y = 0 := by
    have hre := congrArg Complex.re heq'
    have him := congrArg Complex.im heq'
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, zero_mul, mul_zero, sub_self, add_zero] at hre
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.zero_im, zero_mul, one_mul, zero_add] at him
    exact ⟨hre, him⟩
  have h03 : α 0 = α 3 := by
    have hx := (mul_eq_zero.mp hxy.1).resolve_left hlam
    have hx' : ((α 0 : ℤ) - (α 3 : ℤ)) = 0 := by exact_mod_cast hx
    omega
  let k : ℤ := (α 1 : ℤ) - (α 4 : ℤ) + (α 2 : ℤ) - (α 5 : ℤ)
  have hk_le : |k| ≤ D := by
    rw [Fin.sum_univ_six] at hdeg
    rw [abs_le]; constructor <;> (dsimp only [k]; omega)
  have hy' : (k : ℝ) * omegaz + (m : ℝ) = 0 := by simpa [y, k, mul_comm] using hxy.2
  have hk0 : k = 0 := by
    by_contra hk; exact hnr k m hk hk_le hy'
  have hm0 : m = 0 := by
    have hmR : (m : ℝ) = 0 := by simpa [hk0] using hy'
    exact_mod_cast hmR
  refine ⟨h03, ?_, hm0⟩
  dsimp only [k] at hk0; omega

private lemma laurent_as_sum (p : LaurentPolynomial ℂ) :
    p = ∑ m ∈ p.coeff.support, LaurentPolynomial.C (p.coeff m) * LaurentPolynomial.T m := by
  refine LaurentPolynomial.ext fun n ↦ ?_
  rw [AddMonoidAlgebra.coeff_sum, finsupp_sum_apply]
  simp_rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply]
  rw [Finset.sum_ite_eq']
  split_ifs with hn
  · rfl
  · exact Finsupp.notMem_support_iff.mp hn

/-- Standalone finite-order homological splitting equation
`F = homKernel F + homologicalOp lamx omegaz (homGenerator lamx omegaz F)`. -/
theorem eq_homKernel_add_homologicalOp {lamx omegaz : ℝ} {D : ℕ} (hlam : lamx ≠ 0)
    (hnr : NonResonantUpTo omegaz D) {F : TrigPhasePoly} (hdeg : F.totalDegree ≤ D) :
    F = homKernel F + homologicalOp lamx omegaz (homGenerator lamx omegaz F) := by
  classical
  have hterm : ∀ α ∈ F.support,
      homologicalOp lamx omegaz (monomial α (homGenCoeff lamx omegaz α (F.coeff α))) =
        ∑ m ∈ (F.coeff α).coeff.support,
          if isResonantIndex α m then 0
          else monomial α (LaurentPolynomial.C ((F.coeff α).coeff m) * LaurentPolynomial.T m) := by
    intro α hα
    rw [homGenCoeff, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    split_ifs with hres
    · simp
    · rw [homologicalOp_monomial_C_T]
      have hα_deg : (∑ i : Fin 6, α i) ≤ D := by
        have hle := le_totalDegree hα
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
        exact hle.trans hdeg
      rw [div_mul_cancel₀ _ (homEig_ne_zero_of_nonResonant hlam hnr hα_deg hres)]
  have hgen : homGenerator lamx omegaz F =
      ∑ α ∈ F.support, monomial α (homGenCoeff lamx omegaz α (F.coeff α)) := rfl
  rw [hgen, map_sum]
  calc
    F = ∑ α ∈ F.support, monomial α (F.coeff α) := F.as_sum
    _ = ∑ α ∈ F.support,
          monomial α (∑ m ∈ (F.coeff α).coeff.support,
            LaurentPolynomial.C ((F.coeff α).coeff m) * LaurentPolynomial.T m) := by
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [← laurent_as_sum (F.coeff α)]
    _ = ∑ α ∈ F.support,
          ((if α 0 = α 3 ∧ α 1 + α 2 = α 4 + α 5 then
              monomial α (LaurentPolynomial.C ((F.coeff α).coeff 0)) else 0) +
            homologicalOp lamx omegaz (monomial α (homGenCoeff lamx omegaz α (F.coeff α)))) := by
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        rw [hterm α hα, map_sum]
        split_ifs with hbal
        · by_cases hm0 : (0 : ℤ) ∈ (F.coeff α).coeff.support
          · rw [← Finset.add_sum_erase _ _ hm0,
              ← Finset.add_sum_erase _ (fun m ↦ if isResonantIndex α m then _ else _) hm0]
            have hres0 : isResonantIndex α 0 := ⟨hbal.1, hbal.2, rfl⟩
            simp only [hres0, ↓reduceIte, zero_add, LaurentPolynomial.T_zero, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hne0 : m ≠ 0 := Finset.ne_of_mem_erase hm
            have hnot : ¬ isResonantIndex α m := fun hr ↦ hne0 hr.2.2
            simp only [hnot, ↓reduceIte]
          · have hc0 : (F.coeff α).coeff 0 = 0 := Finsupp.notMem_support_iff.mp hm0
            rw [hc0, map_zero, monomial_zero, zero_add]
            refine Finset.sum_congr rfl fun m hm ↦ ?_
            have hnot : ¬ isResonantIndex α m := fun hr ↦ hm0 (hr.2.2 ▸ hm)
            simp only [hnot, ↓reduceIte]
        · rw [zero_add]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hnot : ¬ isResonantIndex α m := fun hr ↦ hbal ⟨hr.1, hr.2.1⟩
          simp only [hnot, ↓reduceIte]
    _ = homKernel F + ∑ α ∈ F.support,
          homologicalOp lamx omegaz (monomial α (homGenCoeff lamx omegaz α (F.coeff α))) := by
        rw [Finset.sum_add_distrib, homKernel_def]

/-- **Finite-order homological splitting theorem**: under `lamx ≠ 0` and `NonResonantUpTo omegaz D`,
every `F` of total degree `≤ D` splits as `F = homKernel F + homologicalOp lamx omegaz χ` where
`homKernel F` is angle-independent, depends on `(q₁, p₁)` only via `q₁ p₁`, has `1:1` resonant
balance and even phase-space degree, lies in `ker (homologicalOp lamx omegaz)`, and both
`homKernel F` and `χ = homGenerator lamx omegaz F` have total degree `≤ F.totalDegree`. -/
theorem homological_decomp {lamx omegaz : ℝ} {D : ℕ} (hlam : lamx ≠ 0)
    (hnr : NonResonantUpTo omegaz D) {F : TrigPhasePoly} (hdeg : F.totalDegree ≤ D) :
    F = homKernel F + homologicalOp lamx omegaz (homGenerator lamx omegaz F) ∧
      IsAngleIndependent (homKernel F) ∧
      DependsOnlyOnProdQ1P1 (homKernel F) ∧
      HasResonantBalance (homKernel F) ∧
      HasEvenPhaseDegree (homKernel F) ∧
      homologicalOp lamx omegaz (homKernel F) = 0 ∧
      (homKernel F).totalDegree ≤ F.totalDegree ∧
      (homGenerator lamx omegaz F).totalDegree ≤ F.totalDegree :=
  ⟨eq_homKernel_add_homologicalOp hlam hnr hdeg,
    isAngleIndependent_homKernel F,
    dependsOnlyOnProdQ1P1_homKernel F,
    hasResonantBalance_homKernel F,
    hasEvenPhaseDegree_homKernel F,
    homologicalOp_homKernel lamx omegaz F,
    totalDegree_homKernel_le F,
    totalDegree_homGenerator_le lamx omegaz F⟩

/-- Kernel characterization under non-resonance: `homologicalOp lamx omegaz F = 0` iff
`F = homKernel F`. -/
theorem homologicalOp_eq_zero_iff_eq_homKernel {lamx omegaz : ℝ} {D : ℕ} (hlam : lamx ≠ 0)
    (hnr : NonResonantUpTo omegaz D) {F : TrigPhasePoly} (hdeg : F.totalDegree ≤ D) :
    homologicalOp lamx omegaz F = 0 ↔ F = homKernel F := by
  classical
  refine ⟨fun hF ↦ ?_, fun hF ↦ hF ▸ homologicalOp_homKernel lamx omegaz F⟩
  refine MvPolynomial.ext _ _ fun α ↦ LaurentPolynomial.ext fun m ↦ ?_
  rw [coeff_homKernel]
  have hcoeff : ((homologicalOp lamx omegaz F).coeff α).coeff m = 0 := by
    rw [hF, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, AddMonoidAlgebra.coeff_zero,
      Finsupp.zero_apply]
  have hcalc : ∀ (G : TrigPhasePoly),
      ((homologicalOp lamx omegaz G).coeff α).coeff m =
        ((G.coeff α).coeff m) * homEig lamx omegaz α m := by
    intro G
    induction G using MvPolynomial.induction_on' with
    | add G₁ G₂ h₁ h₂ =>
      simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h₁, h₂, add_mul]
    | monomial β b =>
      induction b using LaurentPolynomial.induction_on' with
      | add b₁ b₂ hb₁ hb₂ =>
        rw [map_add, map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hb₁, hb₂,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul]
      | C_mul_T n c =>
        rw [homologicalOp_monomial_C_T]
        simp only [coeff_monomial]
        split_ifs with hβα
        · subst hβα
          rw [← LaurentPolynomial.single_eq_C_mul_T, ← LaurentPolynomial.single_eq_C_mul_T]
          simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
          split_ifs with hnm <;> simp [hnm]
        · simp
  rw [hcalc F] at hcoeff
  by_cases hα : α ∈ F.support
  · have hα_deg : (∑ i : Fin 6, α i) ≤ D := by
      have hle := le_totalDegree hα
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hle
      exact hle.trans hdeg
    by_cases hres : isResonantIndex α m
    · rcases hres with ⟨h03, hbal, rfl⟩
      simp [h03, hbal]
    · have heig := homEig_ne_zero_of_nonResonant hlam hnr hα_deg hres
      have h0 := (mul_eq_zero.mp hcoeff).resolve_right heig
      split_ifs with hbal
      · have hm0 : m ≠ 0 := fun hm ↦ hres ⟨hbal.1, hbal.2, hm⟩
        simp [LaurentPolynomial.C_apply, hm0, h0]
      · simp [h0]
  · have h0 : F.coeff α = 0 := notMem_support_iff.mp hα
    rw [h0]; split_ifs <;> simp

/-- Explicit resonant counterexample: when `ω_z = 2` (so `NonResonantUpTo 2 2` fails at
`k = 1, m = -2`), `F₀ = C (T (-2)) * X 1` lies in `ker (homologicalOp lamx 2)` yet depends on `f`
and has odd phase-space degree `1`. -/
theorem resonant_counterexample (lamx : ℝ) :
    let F₀ : TrigPhasePoly := C (LaurentPolynomial.T (-2)) * X 1
    homologicalOp lamx 2 F₀ = 0 ∧
      ¬ IsAngleIndependent F₀ ∧
      ¬ HasEvenPhaseDegree F₀ ∧
      ¬ NonResonantUpTo 2 2 := by
  intro F₀
  have hF₀ : F₀ =
      monomial (Finsupp.single 1 1) (LaurentPolynomial.C 1 * LaurentPolynomial.T (-2)) := by
    simp [F₀, X, C_mul_monomial]
  have hT_ne : (LaurentPolynomial.T (-2) : LaurentPolynomial ℂ) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : LaurentPolynomial ℂ ↦ p.coeff (-2)) h
    rw [← one_mul (LaurentPolynomial.T (-2)), ← map_one LaurentPolynomial.C,
      ← LaurentPolynomial.single_eq_C_mul_T] at hc
    simp at hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hF₀, homologicalOp_monomial_C_T]
    have heig : homEig lamx 2 (Finsupp.single 1 1) (-2) = 0 := by simp [homEig_def]
    simp [heig]
  · intro hAI
    have h := hAI (Finsupp.single 1 1) (-2) (by decide)
    simp only [hF₀, coeff_monomial, ↓reduceIte, ← LaurentPolynomial.single_eq_C_mul_T] at h
    simp at h
  · intro hEven
    have hmem : Finsupp.single 1 1 ∈ F₀.support := by
      rw [hF₀, mem_support_iff, coeff_monomial]
      simpa using hT_ne
    have he := hEven (Finsupp.single 1 1) hmem
    have hsum : (∑ i : Fin 6, (Finsupp.single (α := Fin 6) (1 : Fin 6) (1 : ℕ)) i) = 1 := by
      rw [Fin.sum_univ_six]; simp
    rw [hsum] at he
    exact Nat.not_even_one he
  · intro hnr
    exact hnr 1 (-2) (by decide) (by norm_num) (by norm_num)

end

end Papers.arxiv_2510_21937
