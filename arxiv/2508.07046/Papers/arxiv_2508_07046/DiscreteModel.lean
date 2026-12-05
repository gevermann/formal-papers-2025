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

public import PaperLib.LinearAlgebra.QuantumInformation.BosonicLadder
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2508_07046.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Discrete Cavity-QED Model and Single-Excitation Sector (`arXiv:2508.07046v2`)

Formalizes the discrete two-qubit plus `Nm`-mode cavity/waveguide Hamiltonian, total excitation
number conservation, block-diagonality across excitation sectors, exact reduction to the
single-excitation sector Hamiltonian, and collective symmetric/antisymmetric dark-channel
decoupling.

## Main declarations
- `DiscreteFockBasis`, `fockExcitationCount`: truncated Fock basis
  `(Fin 2 × Fin 2) × (Fin Nm → Fin (Ncut + 1))` and total excitation count.
- `discreteFullHamiltonian`, `totalExcitationNumber`,
  `commute_discreteFullHamiltonian_totalExcitationNumber`,
  `discreteFullHamiltonian_eq_zero_of_excitation_ne`: full two-qubit + `Nm`-mode Hamiltonian,
  conservation of total excitation number `[H, N_ex] = 0`, and excitation-sector block-diagonality.
- `singleExcitationHamiltonian`, `singleExcitationFockEmb`,
  `discreteFullHamiltonian_submatrix_singleExcitation`: single-excitation sector Hamiltonian and
  exact submatrix restriction of `discreteFullHamiltonian` to the single-excitation Fock subspace.
- `IsSingleExcitationSchrodingerAt`, `singleExcitation_normSq_deriv_zero`,
  `hasDerivAt_symAmp`, `hasDerivAt_antisymAmp`: single-excitation Schrödinger equations and norm
  conservation.
- `hasDerivAt_antisymAmp_of_sin_eq_zero`, `antisymAmp_eq_of_sin_eq_zero`,
  `hasDerivAt_symAmp_of_cos_eq_zero`, `symAmp_eq_of_cos_eq_zero`: geometry-controlled
  dark-channel decoupling at `sin(k₀ d) = 0` and `cos(k₀ d) = 0`.
- `phase_sign_eq_phases_k0_counterexample`: Case-1 discrepancy between `Manuscript.tex:75–76`
  (Eq. `eq:phases_k0`) and `Manuscript.tex:61, 73, 95` (Eq. `eq:bright_dark_coupling`).

## Source correspondence
- `Manuscript.tex` lines 60–109, Eqs. `(eq:H_full)`–`(eq:bright_dark_coupling)`
  (`arXiv:2508.07046v2`).

## Formalization Notes
- `Manuscript.tex:75–76` (`eq:phases_k0`) swaps `g_k^(1), g_k^(2)` signs for `x₁ = -d, x₂ = +d`
  (lines 61, 73), flipping `+i sin(k₀ d)` to `-i sin(k₀ d)` in `eq:bright_dark_coupling` (line 95);
  see `phase_sign_eq_phases_k0_counterexample`.
-/

namespace Papers.arxiv_2508_07046

open Complex QuantumInformation
open scoped ComplexOrder Matrix

public section

/-- Truncated Fock basis `(Fin 2 × Fin 2) × (Fin Nm → Fin (Ncut + 1))` for two qubits (`0 = |g⟩`,
`1 = |e⟩`) coupled to `Nm` bosonic bath modes truncated at occupation `Ncut`. -/
abbrev DiscreteFockBasis (Nm Ncut : ℕ) :=
  (Fin 2 × Fin 2) × (Fin Nm → Fin (Ncut + 1))

/-- Raising operator `σ₁⁺` for the first qubit on the truncated Fock space. -/
noncomputable def qubitPlusOne (Nm Ncut : ℕ) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  Matrix.of fun i j ↦
    if i.1.2 = j.1.2 ∧ i.2 = j.2 then bosonCreate 2 i.1.1 j.1.1 else 0

/-- Lowering operator `σ₁⁻ = (σ₁⁺)†` for the first qubit on the truncated Fock space. -/
noncomputable def qubitMinusOne (Nm Ncut : ℕ) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  (qubitPlusOne Nm Ncut)ᴴ

/-- Raising operator `σ₂⁺` for the second qubit on the truncated Fock space. -/
noncomputable def qubitPlusTwo (Nm Ncut : ℕ) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  Matrix.of fun i j ↦
    if i.1.1 = j.1.1 ∧ i.2 = j.2 then bosonCreate 2 i.1.2 j.1.2 else 0

/-- Lowering operator `σ₂⁻ = (σ₂⁺)†` for the second qubit on the truncated Fock space. -/
noncomputable def qubitMinusTwo (Nm Ncut : ℕ) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  (qubitPlusTwo Nm Ncut)ᴴ

/-- Bosonic creation operator `b_k†` for bath mode `k : Fin Nm` on the truncated Fock space. -/
noncomputable def bathModeCreate (Nm Ncut : ℕ) (k : Fin Nm) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  Matrix.of fun i j ↦
    if i.1 = j.1 ∧ ∀ l, l ≠ k → i.2 l = j.2 l then
      bosonCreate (Ncut + 1) (i.2 k) (j.2 k)
    else 0

/-- Bosonic annihilation operator `b_k = (b_k†)†` for bath mode `k : Fin Nm`. -/
noncomputable def bathModeAnnihilate (Nm Ncut : ℕ) (k : Fin Nm) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  (bathModeCreate Nm Ncut k)ᴴ

/-- Full two-qubit plus `Nm`-mode cavity/waveguide Hamiltonian `H` in the dipole and rotating-wave
approximations with resonance phase factors `g_k^(1) = g_k e^{-i k₀ d}` and
`g_k^(2) = g_k e^{+i k₀ d}` on `σ_j⁻ b_k†` (from `x₁ = -d, x₂ = +d` in `Manuscript.tex:61, 73`),
so the Hermitian-conjugate absorption terms carry `e^{+i k₀ d} σ₁⁺ b_k + e^{-i k₀ d} σ₂⁺ b_k`,
matching Eq. `(eq:bright_dark_coupling)` (`Manuscript.tex:95`). -/
noncomputable def discreteFullHamiltonian (Nm Ncut : ℕ) (ω₀ J k₀ d : ℝ)
    (ω g : Fin Nm → ℝ) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  let sp1 := qubitPlusOne Nm Ncut
  let sm1 := qubitMinusOne Nm Ncut
  let sp2 := qubitPlusTwo Nm Ncut
  let sm2 := qubitMinusTwo Nm Ncut
  (ω₀ : ℂ) • (sp1 * sm1 + sp2 * sm2) +
  (J : ℂ) • (sp1 * sm2 + sm1 * sp2) +
  ∑ k : Fin Nm, (ω k : ℂ) • (bathModeCreate Nm Ncut k * bathModeAnnihilate Nm Ncut k) +
  ∑ k : Fin Nm,
    (((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) • (sp1 * bathModeAnnihilate Nm Ncut k) +
     ((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) • (sp2 * bathModeAnnihilate Nm Ncut k) +
     (((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) • (sp1 * bathModeAnnihilate Nm Ncut k))ᴴ +
     (((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) • (sp2 * bathModeAnnihilate Nm Ncut k))ᴴ)

/-- Total excitation number operator `N_ex = σ₁⁺ σ₁⁻ + σ₂⁺ σ₂⁻ + ∑_k b_k† b_k`. -/
noncomputable def totalExcitationNumber (Nm Ncut : ℕ) :
    Matrix (DiscreteFockBasis Nm Ncut) (DiscreteFockBasis Nm Ncut) ℂ :=
  qubitPlusOne Nm Ncut * qubitMinusOne Nm Ncut +
  qubitPlusTwo Nm Ncut * qubitMinusTwo Nm Ncut +
  ∑ k : Fin Nm, bathModeCreate Nm Ncut k * bathModeAnnihilate Nm Ncut k

/-- Total excitation count of a Fock basis state `((q₁, q₂), m)`. -/
def fockExcitationCount {Nm Ncut : ℕ} (i : DiscreteFockBasis Nm Ncut) : ℕ :=
  (i.1.1 : ℕ) + (i.1.2 : ℕ) + ∑ k : Fin Nm, (i.2 k : ℕ)

private lemma qubitPlusOne_apply {Nm Ncut : ℕ} (i j : DiscreteFockBasis Nm Ncut) :
    qubitPlusOne Nm Ncut i j =
      if i.1.2 = j.1.2 ∧ i.2 = j.2 then bosonCreate 2 i.1.1 j.1.1 else 0 := rfl

private lemma qubitMinusOne_apply {Nm Ncut : ℕ} (i j : DiscreteFockBasis Nm Ncut) :
    qubitMinusOne Nm Ncut i j =
      if i.1.2 = j.1.2 ∧ i.2 = j.2 then bosonAnnihilate 2 i.1.1 j.1.1 else 0 := by
  rw [qubitMinusOne, Matrix.conjTranspose_apply, qubitPlusOne_apply]
  by_cases hij : i.1.2 = j.1.2 ∧ i.2 = j.2
  · have hji : j.1.2 = i.1.2 ∧ j.2 = i.2 := ⟨hij.1.symm, hij.2.symm⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hji h),
      bosonCreate_apply, bosonAnnihilate_apply]
    split_ifs <;> simp [Complex.conj_ofReal]
  · have hji : ¬(j.1.2 = i.1.2 ∧ j.2 = i.2) := fun h ↦ hij ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji), star_zero]

private lemma qubitPlusTwo_apply {Nm Ncut : ℕ} (i j : DiscreteFockBasis Nm Ncut) :
    qubitPlusTwo Nm Ncut i j =
      if i.1.1 = j.1.1 ∧ i.2 = j.2 then bosonCreate 2 i.1.2 j.1.2 else 0 := rfl

private lemma qubitMinusTwo_apply {Nm Ncut : ℕ} (i j : DiscreteFockBasis Nm Ncut) :
    qubitMinusTwo Nm Ncut i j =
      if i.1.1 = j.1.1 ∧ i.2 = j.2 then bosonAnnihilate 2 i.1.2 j.1.2 else 0 := by
  rw [qubitMinusTwo, Matrix.conjTranspose_apply, qubitPlusTwo_apply]
  by_cases hij : i.1.1 = j.1.1 ∧ i.2 = j.2
  · have hji : j.1.1 = i.1.1 ∧ j.2 = i.2 := ⟨hij.1.symm, hij.2.symm⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hji h),
      bosonCreate_apply, bosonAnnihilate_apply]
    split_ifs <;> simp [Complex.conj_ofReal]
  · have hji : ¬(j.1.1 = i.1.1 ∧ j.2 = i.2) := fun h ↦ hij ⟨h.1.symm, h.2.symm⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji), star_zero]

private lemma bathModeCreate_apply {Nm Ncut : ℕ} (k : Fin Nm) (i j : DiscreteFockBasis Nm Ncut) :
    bathModeCreate Nm Ncut k i j =
      if i.1 = j.1 ∧ ∀ l, l ≠ k → i.2 l = j.2 l then
        bosonCreate (Ncut + 1) (i.2 k) (j.2 k)
      else 0 := rfl

private lemma bathModeAnnihilate_apply {Nm Ncut : ℕ} (k : Fin Nm)
    (i j : DiscreteFockBasis Nm Ncut) :
    bathModeAnnihilate Nm Ncut k i j =
      if i.1 = j.1 ∧ ∀ l, l ≠ k → i.2 l = j.2 l then
        bosonAnnihilate (Ncut + 1) (i.2 k) (j.2 k)
      else 0 := by
  rw [bathModeAnnihilate, Matrix.conjTranspose_apply, bathModeCreate_apply]
  by_cases hij : i.1 = j.1 ∧ ∀ l, l ≠ k → i.2 l = j.2 l
  · have hji : j.1 = i.1 ∧ ∀ l, l ≠ k → j.2 l = i.2 l :=
      ⟨hij.1.symm, fun l hl ↦ (hij.2 l hl).symm⟩
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hji h),
      bosonCreate_apply, bosonAnnihilate_apply]
    split_ifs <;> simp [Complex.conj_ofReal]
  · have hji : ¬(j.1 = i.1 ∧ ∀ l, l ≠ k → j.2 l = i.2 l) :=
      fun h ↦ hij ⟨h.1.symm, fun l hl ↦ (h.2 l hl).symm⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hji), star_zero]

private lemma qubitPlusOne_mul_minusOne_apply {Nm Ncut : ℕ}
    (i j : DiscreteFockBasis Nm Ncut) :
    (qubitPlusOne Nm Ncut * qubitMinusOne Nm Ncut) i j =
      if i = j then ((i.1.1 : ℕ) : ℂ) else 0 := by
  simp only [Matrix.mul_apply, qubitPlusOne_apply, qubitMinusOne_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have heq :
        (∑ x : DiscreteFockBasis Nm Ncut,
          (if i.1.2 = x.1.2 ∧ i.2 = x.2 then bosonCreate 2 i.1.1 x.1.1 else 0) *
          (if x.1.2 = i.1.2 ∧ x.2 = i.2 then bosonAnnihilate 2 x.1.1 i.1.1 else 0)) =
        ∑ q : Fin 2, bosonCreate 2 i.1.1 q * bosonAnnihilate 2 q i.1.1 := by
      refine (Fintype.sum_of_injective (fun q : Fin 2 ↦ ((q, i.1.2), i.2))
        (fun a b h ↦ by simpa using congrArg (fun z : DiscreteFockBasis Nm Ncut ↦ z.1.1) h)
        (fun q ↦ bosonCreate 2 i.1.1 q * bosonAnnihilate 2 q i.1.1)
        (fun x ↦ (if i.1.2 = x.1.2 ∧ i.2 = x.2 then bosonCreate 2 i.1.1 x.1.1 else 0) *
          (if x.1.2 = i.1.2 ∧ x.2 = i.2 then bosonAnnihilate 2 x.1.1 i.1.1 else 0))
        (fun x hx ↦ by
          by_cases h1 : i.1.2 = x.1.2 ∧ i.2 = x.2
          · exact absurd ⟨x.1.1, Prod.ext (Prod.ext rfl h1.1) h1.2⟩ hx
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul])
        (fun q ↦ by simp)).symm
    rw [heq, ← Matrix.mul_apply, ← bosonNumber_def, bosonNumber_apply]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : i.1.2 = x.1.2 ∧ i.2 = x.2
    · by_cases h2 : x.1.2 = j.1.2 ∧ x.2 = j.2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          bosonCreate_apply, bosonAnnihilate_apply]
        split_ifs with hc ha
        · exact absurd (Prod.ext (Prod.ext (Fin.ext (by omega)) (h1.1.trans h2.1))
            (h1.2.trans h2.2)) hij
        all_goals simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

private lemma qubitPlusTwo_mul_minusTwo_apply {Nm Ncut : ℕ}
    (i j : DiscreteFockBasis Nm Ncut) :
    (qubitPlusTwo Nm Ncut * qubitMinusTwo Nm Ncut) i j =
      if i = j then ((i.1.2 : ℕ) : ℂ) else 0 := by
  simp only [Matrix.mul_apply, qubitPlusTwo_apply, qubitMinusTwo_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have heq :
        (∑ x : DiscreteFockBasis Nm Ncut,
          (if i.1.1 = x.1.1 ∧ i.2 = x.2 then bosonCreate 2 i.1.2 x.1.2 else 0) *
          (if x.1.1 = i.1.1 ∧ x.2 = i.2 then bosonAnnihilate 2 x.1.2 i.1.2 else 0)) =
        ∑ q : Fin 2, bosonCreate 2 i.1.2 q * bosonAnnihilate 2 q i.1.2 := by
      refine (Fintype.sum_of_injective (fun q : Fin 2 ↦ ((i.1.1, q), i.2))
        (fun a b h ↦ by simpa using congrArg (fun z : DiscreteFockBasis Nm Ncut ↦ z.1.2) h)
        (fun q ↦ bosonCreate 2 i.1.2 q * bosonAnnihilate 2 q i.1.2)
        (fun x ↦ (if i.1.1 = x.1.1 ∧ i.2 = x.2 then bosonCreate 2 i.1.2 x.1.2 else 0) *
          (if x.1.1 = i.1.1 ∧ x.2 = i.2 then bosonAnnihilate 2 x.1.2 i.1.2 else 0))
        (fun x hx ↦ by
          by_cases h1 : i.1.1 = x.1.1 ∧ i.2 = x.2
          · exact absurd ⟨x.1.2, Prod.ext (Prod.ext h1.1 rfl) h1.2⟩ hx
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul])
        (fun q ↦ by simp)).symm
    rw [heq, ← Matrix.mul_apply, ← bosonNumber_def, bosonNumber_apply]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : i.1.1 = x.1.1 ∧ i.2 = x.2
    · by_cases h2 : x.1.1 = j.1.1 ∧ x.2 = j.2
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          bosonCreate_apply, bosonAnnihilate_apply]
        split_ifs with hc ha
        · exact absurd (Prod.ext (Prod.ext (h1.1.trans h2.1) (Fin.ext (by omega)))
            (h1.2.trans h2.2)) hij
        all_goals simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

private lemma bathModeCreate_mul_annihilate_apply {Nm Ncut : ℕ} (k : Fin Nm)
    (i j : DiscreteFockBasis Nm Ncut) :
    (bathModeCreate Nm Ncut k * bathModeAnnihilate Nm Ncut k) i j =
      if i = j then ((i.2 k : ℕ) : ℂ) else 0 := by
  simp only [Matrix.mul_apply, bathModeCreate_apply, bathModeAnnihilate_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
    have heq :
        (∑ x : DiscreteFockBasis Nm Ncut,
          (if i.1 = x.1 ∧ ∀ l, l ≠ k → i.2 l = x.2 l then
            bosonCreate (Ncut + 1) (i.2 k) (x.2 k) else 0) *
          (if x.1 = i.1 ∧ ∀ l, l ≠ k → x.2 l = i.2 l then
            bosonAnnihilate (Ncut + 1) (x.2 k) (i.2 k) else 0)) =
        ∑ q : Fin (Ncut + 1),
          bosonCreate (Ncut + 1) (i.2 k) q * bosonAnnihilate (Ncut + 1) q (i.2 k) := by
      refine (Fintype.sum_of_injective
        (fun q : Fin (Ncut + 1) ↦ (i.1, Function.update i.2 k q))
        (fun a b h ↦ by simpa using congrFun (congrArg Prod.snd h) k)
        (fun q ↦ bosonCreate (Ncut + 1) (i.2 k) q * bosonAnnihilate (Ncut + 1) q (i.2 k))
        (fun x ↦
          (if i.1 = x.1 ∧ ∀ l, l ≠ k → i.2 l = x.2 l then
            bosonCreate (Ncut + 1) (i.2 k) (x.2 k) else 0) *
          (if x.1 = i.1 ∧ ∀ l, l ≠ k → x.2 l = i.2 l then
            bosonAnnihilate (Ncut + 1) (x.2 k) (i.2 k) else 0))
        (fun x hx ↦ by
          by_cases h1 : i.1 = x.1 ∧ ∀ l, l ≠ k → i.2 l = x.2 l
          · refine absurd ⟨x.2 k, ?_⟩ hx
            refine Prod.ext h1.1 (funext fun l ↦ ?_)
            dsimp only
            by_cases hlk : l = k
            · subst hlk; simp
            · rw [Function.update_of_ne hlk]; exact h1.2 l hlk
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul])
        (fun q ↦ by
          have h1 : i.1 = i.1 ∧ ∀ l, l ≠ k → i.2 l = Function.update i.2 k q l :=
            ⟨rfl, fun l hlk ↦ (Function.update_of_ne hlk q i.2).symm⟩
          have h2 : i.1 = i.1 ∧ ∀ l, l ≠ k → Function.update i.2 k q l = i.2 l :=
            ⟨rfl, fun l hlk ↦ Function.update_of_ne hlk q i.2⟩
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_left_iff.mpr (fun h ↦ absurd h2 h)]
          simp)).symm
    rw [heq, ← Matrix.mul_apply, ← bosonNumber_def, bosonNumber_apply]
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases h1 : i.1 = x.1 ∧ ∀ l, l ≠ k → i.2 l = x.2 l
    · by_cases h2 : x.1 = j.1 ∧ ∀ l, l ≠ k → x.2 l = j.2 l
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
          ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
          bosonCreate_apply, bosonAnnihilate_apply]
        split_ifs with hc ha
        · exfalso; apply hij
          refine Prod.ext (h1.1.trans h2.1) (funext fun l ↦ ?_)
          by_cases hlk : l = k
          · subst hlk; exact Fin.ext (by omega)
          · exact (h1.2 l hlk).trans (h2.2 l hlk)
        all_goals simp
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2), mul_zero]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), zero_mul]

theorem totalExcitationNumber_eq_diagonal (Nm Ncut : ℕ) :
    totalExcitationNumber Nm Ncut =
      Matrix.diagonal fun i : DiscreteFockBasis Nm Ncut ↦
        ((fockExcitationCount i : ℕ) : ℂ) := by
  ext i j
  simp only [totalExcitationNumber, Matrix.add_apply, Matrix.sum_apply,
    qubitPlusOne_mul_minusOne_apply, qubitPlusTwo_mul_minusTwo_apply,
    bathModeCreate_mul_annihilate_apply, Matrix.diagonal_apply, fockExcitationCount]
  split_ifs with hij
  · push_cast; ring
  · simp

private lemma commute_diagonal_of_entry_eq {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (A : Matrix α α ℂ)
    (h : ∀ i j, A i j ≠ 0 → d i = d j) :
    Commute A (Matrix.diagonal d) := by
  ext i j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hA : A i j = 0
  · simp [hA]
  · rw [h i j hA, mul_comm]

private lemma commute_diagonal_conjTranspose {α : Type*} [Fintype α] [DecidableEq α]
    (d : α → ℂ) (A : Matrix α α ℂ)
    (h : ∀ i j, A i j ≠ 0 → d i = d j) :
    Commute Aᴴ (Matrix.diagonal d) := by
  refine commute_diagonal_of_entry_eq d Aᴴ fun i j hA ↦ ?_
  rw [Matrix.conjTranspose_apply, star_ne_zero] at hA
  exact (h j i hA).symm

private lemma commute_qubitNumber_diagN (Nm Ncut : ℕ) :
    Commute
      (qubitPlusOne Nm Ncut * qubitMinusOne Nm Ncut +
        qubitPlusTwo Nm Ncut * qubitMinusTwo Nm Ncut)
      (Matrix.diagonal fun i : DiscreteFockBasis Nm Ncut ↦ ((fockExcitationCount i : ℕ) : ℂ)) := by
  refine (commute_diagonal_of_entry_eq _ _ fun i j hne ↦ ?_).add_left
    (commute_diagonal_of_entry_eq _ _ fun i j hne ↦ ?_)
  · rw [qubitPlusOne_mul_minusOne_apply] at hne
    split_ifs at hne with hij
    · rw [hij]
    · exact absurd rfl hne
  · rw [qubitPlusTwo_mul_minusTwo_apply] at hne
    split_ifs at hne with hij
    · rw [hij]
    · exact absurd rfl hne

private lemma commute_qubitExchange_diagN (Nm Ncut : ℕ) :
    Commute
      (qubitPlusOne Nm Ncut * qubitMinusTwo Nm Ncut +
        qubitMinusOne Nm Ncut * qubitPlusTwo Nm Ncut)
      (Matrix.diagonal fun i : DiscreteFockBasis Nm Ncut ↦ ((fockExcitationCount i : ℕ) : ℂ)) := by
  refine (commute_diagonal_of_entry_eq _ _ fun i j hne ↦ ?_).add_left
    (commute_diagonal_of_entry_eq _ _ fun i j hne ↦ ?_)
  · simp only [Matrix.mul_apply, qubitPlusOne_apply, qubitMinusTwo_apply] at hne
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hb with h1' h2'
    · rw [bosonCreate_apply, bosonAnnihilate_apply] at hb
      split_ifs at hb with hc1 ha2
      · congr 1
        simp only [fockExcitationCount, h1'.1, h1'.2, ← h2'.1, h2'.2]
        omega
      all_goals simp at hb
    all_goals simp at hb
  · simp only [Matrix.mul_apply, qubitMinusOne_apply, qubitPlusTwo_apply] at hne
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hb with h1' h2'
    · rw [bosonAnnihilate_apply, bosonCreate_apply] at hb
      split_ifs at hb with ha1 hc2
      · congr 1
        simp only [fockExcitationCount, h1'.1, h1'.2, ← h2'.1, h2'.2]
        omega
      all_goals simp at hb
    all_goals simp at hb

private lemma entry_eq_of_qubitPlus_bathAnnihilate {Nm Ncut : ℕ}
    (q1 q2 : Fin 2) (hq1 : (q1 : ℕ) = (q2 : ℕ) + 1)
    {b1 b2 : Fin 2} (hb : b1 = b2)
    {m1 m2 : Fin Nm → Fin (Ncut + 1)} {k : Fin Nm}
    (hm_ne : ∀ l, l ≠ k → m1 l = m2 l)
    (hm_k : (m1 k : ℕ) + 1 = (m2 k : ℕ)) :
    (q1 : ℕ) + (b1 : ℕ) + ∑ l : Fin Nm, (m1 l : ℕ) =
      (q2 : ℕ) + (b2 : ℕ) + ∑ l : Fin Nm, (m2 l : ℕ) := by
  have hi := Finset.add_sum_erase Finset.univ (fun l ↦ (m1 l : ℕ)) (Finset.mem_univ k)
  have hj := Finset.add_sum_erase Finset.univ (fun l ↦ (m2 l : ℕ)) (Finset.mem_univ k)
  have herase :
      ∑ l ∈ Finset.univ.erase k, (m1 l : ℕ) = ∑ l ∈ Finset.univ.erase k, (m2 l : ℕ) :=
    Finset.sum_congr rfl fun l hl ↦ congrArg Fin.val (hm_ne l (Finset.mem_erase.mp hl).1)
  have hb_nat : (b1 : ℕ) = (b2 : ℕ) := congrArg Fin.val hb
  omega

private lemma entry_eq_of_qubitPlusOne_bathAnnihilate {Nm Ncut : ℕ} (k : Fin Nm)
    (i j : DiscreteFockBasis Nm Ncut)
    (hne : (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) i j ≠ 0) :
    ((fockExcitationCount i : ℕ) : ℂ) = ((fockExcitationCount j : ℕ) : ℂ) := by
  simp only [Matrix.mul_apply, qubitPlusOne_apply, bathModeAnnihilate_apply] at hne
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hb with h1' h2'
  · rw [bosonCreate_apply, bosonAnnihilate_apply] at hb
    split_ifs at hb with hc1 ha2
    · congr 1
      have hc1' : (j.1.1 : ℕ) + 1 = (i.1.1 : ℕ) := by
        simpa [congrArg Prod.fst h2'.1] using hc1
      have ha2' : (i.2 k : ℕ) + 1 = (j.2 k : ℕ) := by
        simpa [congrFun h1'.2 k] using ha2
      exact entry_eq_of_qubitPlus_bathAnnihilate i.1.1 j.1.1 hc1'.symm
        (h1'.1.trans (congrArg Prod.snd h2'.1))
        (fun l hlk ↦ (congrFun h1'.2 l).trans (h2'.2 l hlk)) ha2'
    all_goals simp at hb
  all_goals simp at hb

private lemma entry_eq_of_qubitPlusTwo_bathAnnihilate {Nm Ncut : ℕ} (k : Fin Nm)
    (i j : DiscreteFockBasis Nm Ncut)
    (hne : (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) i j ≠ 0) :
    ((fockExcitationCount i : ℕ) : ℂ) = ((fockExcitationCount j : ℕ) : ℂ) := by
  simp only [Matrix.mul_apply, qubitPlusTwo_apply, bathModeAnnihilate_apply] at hne
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  split_ifs at hb with h1' h2'
  · rw [bosonCreate_apply, bosonAnnihilate_apply] at hb
    split_ifs at hb with hc2 ha2
    · congr 1
      have hc2' : (j.1.2 : ℕ) + 1 = (i.1.2 : ℕ) := by
        simpa [congrArg Prod.snd h2'.1] using hc2
      have ha2' : (i.2 k : ℕ) + 1 = (j.2 k : ℕ) := by
        simpa [congrFun h1'.2 k] using ha2
      have h := entry_eq_of_qubitPlus_bathAnnihilate i.1.2 j.1.2 hc2'.symm
        (h1'.1.trans (congrArg Prod.fst h2'.1))
        (fun l hlk ↦ (congrFun h1'.2 l).trans (h2'.2 l hlk)) ha2'
      simp only [fockExcitationCount]
      omega
    all_goals simp at hb
  all_goals simp at hb

private lemma commute_bathNumber_diagN (Nm Ncut : ℕ) (ω : Fin Nm → ℝ) :
    Commute
      (∑ k : Fin Nm, (ω k : ℂ) •
        (bathModeCreate Nm Ncut k * bathModeAnnihilate Nm Ncut k))
      (Matrix.diagonal fun i : DiscreteFockBasis Nm Ncut ↦ ((fockExcitationCount i : ℕ) : ℂ)) :=
  Commute.sum_left Finset.univ _ _ fun k _ ↦
    (commute_diagonal_of_entry_eq _ _ fun i j hne ↦ by
      rw [bathModeCreate_mul_annihilate_apply] at hne
      split_ifs at hne with hij
      · rw [hij]
      · exact absurd rfl hne).smul_left _

private lemma commute_int_diagN (Nm Ncut : ℕ) (k₀ d : ℝ) (g : Fin Nm → ℝ) :
    Commute
      (∑ k : Fin Nm,
        (((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) •
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) +
         ((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) •
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) +
         (((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) •
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k))ᴴ +
         (((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) •
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k))ᴴ))
      (Matrix.diagonal fun i : DiscreteFockBasis Nm Ncut ↦ ((fockExcitationCount i : ℕ) : ℂ)) := by
  let diagVec : DiscreteFockBasis Nm Ncut → ℂ := fun i ↦ ((fockExcitationCount i : ℕ) : ℂ)
  refine Commute.sum_left Finset.univ _ _ fun k _ ↦ ?_
  let A1 := ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) •
    (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k)
  let A2 := ((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) •
    (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k)
  have hc1 : Commute A1 (Matrix.diagonal diagVec) :=
    (commute_diagonal_of_entry_eq diagVec _
      (entry_eq_of_qubitPlusOne_bathAnnihilate (Ncut := Ncut) k)).smul_left _
  have hc2 : Commute A2 (Matrix.diagonal diagVec) :=
    (commute_diagonal_of_entry_eq diagVec _
      (entry_eq_of_qubitPlusTwo_bathAnnihilate (Ncut := Ncut) k)).smul_left _
  have hc1H : Commute A1ᴴ (Matrix.diagonal diagVec) :=
    commute_diagonal_conjTranspose diagVec A1 fun i j hne ↦ by
      dsimp only [A1] at hne
      rw [Matrix.smul_apply, smul_eq_mul] at hne
      exact entry_eq_of_qubitPlusOne_bathAnnihilate (Ncut := Ncut) k i j (right_ne_zero_of_mul hne)
  have hc2H : Commute A2ᴴ (Matrix.diagonal diagVec) :=
    commute_diagonal_conjTranspose diagVec A2 fun i j hne ↦ by
      dsimp only [A2] at hne
      rw [Matrix.smul_apply, smul_eq_mul] at hne
      exact entry_eq_of_qubitPlusTwo_bathAnnihilate (Ncut := Ncut) k i j (right_ne_zero_of_mul hne)
  exact ((hc1.add_left hc2).add_left hc1H).add_left hc2H

/-- Conservation of total excitation number `[H, N_ex] = 0` (`Manuscript.tex`, line 84). -/
theorem commute_discreteFullHamiltonian_totalExcitationNumber
    (Nm Ncut : ℕ) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ) :
    Commute (discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g)
      (totalExcitationNumber Nm Ncut) := by
  rw [totalExcitationNumber_eq_diagonal, discreteFullHamiltonian]
  have h1 := ((commute_qubitNumber_diagN Nm Ncut).smul_left (ω₀ : ℂ)).add_left
    ((commute_qubitExchange_diagN Nm Ncut).smul_left (J : ℂ))
  exact (h1.add_left (commute_bathNumber_diagN Nm Ncut ω)).add_left
    (commute_int_diagN Nm Ncut k₀ d g)

/-- Excitation-number block-diagonality of `discreteFullHamiltonian`: any matrix element between
Fock basis states with different total excitation counts vanishes (`[H, N_ex] = 0`). -/
theorem discreteFullHamiltonian_eq_zero_of_excitation_ne
    (Nm Ncut : ℕ) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ)
    {i j : DiscreteFockBasis Nm Ncut}
    (hne : fockExcitationCount i ≠ fockExcitationCount j) :
    discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g i j = 0 := by
  have hcomm := commute_discreteFullHamiltonian_totalExcitationNumber Nm Ncut ω₀ J k₀ d ω g
  rw [Commute, SemiconjBy, totalExcitationNumber_eq_diagonal] at hcomm
  have hij := congrFun (congrFun hcomm i) j
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hij
  have hdiff : ((fockExcitationCount j : ℕ) : ℂ) - ((fockExcitationCount i : ℕ) : ℂ) ≠ 0 :=
    fun hsub ↦ hne (Nat.cast_injective (sub_eq_zero.mp hsub).symm)
  have hmul : discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g i j *
      (((fockExcitationCount j : ℕ) : ℂ) - ((fockExcitationCount i : ℕ) : ℂ)) = 0 := by
    linear_combination hij
  exact (mul_eq_zero.mp hmul).resolve_right hdiff

/-- Single-excitation sector Hamiltonian `H₁` acting on `(α₁, α₂, β)` indexed by
`Unit ⊕ Unit ⊕ Fin Nm`, where `Sum.inl ()` is `|eg,{0}⟩`, `Sum.inr (Sum.inl ())` is `|ge,{0}⟩`,
and `Sum.inr (Sum.inr k)` is `|gg,1_k⟩`. -/
@[expose] noncomputable def singleExcitationHamiltonian (Nm : ℕ) (ω₀ J k₀ d : ℝ)
    (ω g : Fin Nm → ℝ) :
    Matrix (Unit ⊕ Unit ⊕ Fin Nm) (Unit ⊕ Unit ⊕ Fin Nm) ℂ :=
  Matrix.of fun i j ↦
    match i, j with
    | Sum.inl (), Sum.inl () => (ω₀ : ℂ)
    | Sum.inl (), Sum.inr (Sum.inl ()) => (J : ℂ)
    | Sum.inl (), Sum.inr (Sum.inr k) => (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))
    | Sum.inr (Sum.inl ()), Sum.inl () => (J : ℂ)
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => (ω₀ : ℂ)
    | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr k) =>
        (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))
    | Sum.inr (Sum.inr k), Sum.inl () => (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inl ()) =>
        (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))
    | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) => if k = l then (ω k : ℂ) else 0

theorem singleExcitationHamiltonian_def (Nm : ℕ) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ) :
    singleExcitationHamiltonian Nm ω₀ J k₀ d ω g =
      Matrix.of fun i j ↦
        match i, j with
        | Sum.inl (), Sum.inl () => (ω₀ : ℂ)
        | Sum.inl (), Sum.inr (Sum.inl ()) => (J : ℂ)
        | Sum.inl (), Sum.inr (Sum.inr k) => (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))
        | Sum.inr (Sum.inl ()), Sum.inl () => (J : ℂ)
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => (ω₀ : ℂ)
        | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr k) =>
            (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))
        | Sum.inr (Sum.inr k), Sum.inl () => (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))
        | Sum.inr (Sum.inr k), Sum.inr (Sum.inl ()) =>
            (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))
        | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) => if k = l then (ω k : ℂ) else 0 := rfl

@[simp]
theorem singleExcitationHamiltonian_apply (Nm : ℕ) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ)
    (i j : Unit ⊕ Unit ⊕ Fin Nm) :
    singleExcitationHamiltonian Nm ω₀ J k₀ d ω g i j =
      match i, j with
      | Sum.inl (), Sum.inl () => (ω₀ : ℂ)
      | Sum.inl (), Sum.inr (Sum.inl ()) => (J : ℂ)
      | Sum.inl (), Sum.inr (Sum.inr k) => (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))
      | Sum.inr (Sum.inl ()), Sum.inl () => (J : ℂ)
      | Sum.inr (Sum.inl ()), Sum.inr (Sum.inl ()) => (ω₀ : ℂ)
      | Sum.inr (Sum.inl ()), Sum.inr (Sum.inr k) =>
          (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))
      | Sum.inr (Sum.inr k), Sum.inl () => (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inl ()) =>
          (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))
      | Sum.inr (Sum.inr k), Sum.inr (Sum.inr l) => if k = l then (ω k : ℂ) else 0 := rfl

/-- Canonical embedding of the single-excitation basis `{|eg,{0}⟩, |ge,{0}⟩} ∪ {|gg,1_k⟩}_k`
into `DiscreteFockBasis Nm Ncut` for `1 ≤ Ncut`. -/
@[expose] def singleExcitationFockEmb (Nm Ncut : ℕ) (hN : 1 ≤ Ncut) :
    Unit ⊕ Unit ⊕ Fin Nm → DiscreteFockBasis Nm Ncut
  | Sum.inl () => ((1, 0), 0)
  | Sum.inr (Sum.inl ()) => ((0, 1), 0)
  | Sum.inr (Sum.inr k) => ((0, 0), Pi.single k ⟨1, by omega⟩)

private lemma fock_sum_ite_eq_single {Nm Ncut : ℕ} (x₀ : DiscreteFockBasis Nm Ncut)
    (P Q : DiscreteFockBasis Nm Ncut → Prop) [DecidablePred P] [DecidablePred Q]
    (a b : DiscreteFockBasis Nm Ncut → ℂ)
    (huniq : ∀ x, P x → Q x → x = x₀) :
    (∑ x : DiscreteFockBasis Nm Ncut,
      (if P x then a x else 0) * (if Q x then b x else 0)) =
      (if P x₀ then a x₀ else 0) * (if Q x₀ then b x₀ else 0) := by
  refine Finset.sum_eq_single x₀ (fun x _ hx ↦ ?_)
    (fun hmem ↦ absurd (Finset.mem_univ _) hmem)
  split_ifs with hp hq
  · exact absurd (huniq x hp hq) hx
  all_goals simp

private lemma fock_sum_ite_eq_zero {Nm Ncut : ℕ}
    (P Q : DiscreteFockBasis Nm Ncut → Prop) [DecidablePred P] [DecidablePred Q]
    (a b : DiscreteFockBasis Nm Ncut → ℂ)
    (hempty : ∀ x, P x → Q x → a x ≠ 0 → b x ≠ 0 → False) :
    (∑ x : DiscreteFockBasis Nm Ncut,
      (if P x then a x else 0) * (if Q x then b x else 0)) = 0 := by
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  split_ifs with hp hq
  · by_cases ha : a x = 0
    · simp [ha]
    · by_cases hb : b x = 0
      · simp [hb]
      · exact absurd (hempty x hp hq ha hb) id
  all_goals simp

private lemma qubitPlusOne_mul_minusTwo_apply {Nm Ncut : ℕ}
    (i j : DiscreteFockBasis Nm Ncut) :
    (qubitPlusOne Nm Ncut * qubitMinusTwo Nm Ncut) i j =
      if i.1 = (1, 0) ∧ j.1 = (0, 1) ∧ i.2 = j.2 then 1 else 0 := by
  simp only [Matrix.mul_apply, qubitPlusOne_apply, qubitMinusTwo_apply]
  by_cases hij : i.1 = (1, 0) ∧ j.1 = (0, 1) ∧ i.2 = j.2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), fock_sum_ite_eq_single ((0, 0), i.2)]
    · have hi1 : i.1.1 = 1 := congrArg Prod.fst hij.1
      have hi2 : i.1.2 = 0 := congrArg Prod.snd hij.1
      have hj1 : j.1.1 = 0 := congrArg Prod.fst hij.2.1
      have hj2 : j.1.2 = 1 := congrArg Prod.snd hij.2.1
      have h1 : i.1.2 = ((0 : Fin 2), (0 : Fin 2)).2 ∧ i.2 = i.2 := ⟨hi2, rfl⟩
      have h2 : ((0 : Fin 2), (0 : Fin 2)).1 = j.1.1 ∧ i.2 = j.2 := ⟨hj1.symm, hij.2.2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        bosonCreate_apply, bosonAnnihilate_apply]
      simp [hi1, hj2]
    · intro x h1 h2
      have hij1 : i.1.2 = 0 := congrArg Prod.snd hij.1
      have hij2 : j.1.1 = 0 := congrArg Prod.fst hij.2.1
      have hx1 : x.1.1 = ((0 : Fin 2), (0 : Fin 2)).1 := h2.1.trans hij2
      have hx2 : x.1.2 = ((0 : Fin 2), (0 : Fin 2)).2 := h1.1.symm.trans hij1
      exact Prod.ext (Prod.ext hx1 hx2) h1.2.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine fock_sum_ite_eq_zero _ _ _ _ fun x h1 h2 ha hb ↦ hij ?_
    rw [bosonCreate_apply] at ha
    rw [bosonAnnihilate_apply] at hb
    split_ifs at ha with hc
    · split_ifs at hb with ha'
      · have h1_0 : (x.1.2 : ℕ) = (i.1.2 : ℕ) := congrArg Fin.val h1.1.symm
        have h2_0 : (x.1.1 : ℕ) = (j.1.1 : ℕ) := congrArg Fin.val h2.1
        refine ⟨Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)),
          Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)), h1.2.trans h2.2⟩
      · exact absurd rfl hb
    · exact absurd rfl ha

private lemma qubitMinusOne_mul_plusTwo_apply {Nm Ncut : ℕ}
    (i j : DiscreteFockBasis Nm Ncut) :
    (qubitMinusOne Nm Ncut * qubitPlusTwo Nm Ncut) i j =
      if i.1 = (0, 1) ∧ j.1 = (1, 0) ∧ i.2 = j.2 then 1 else 0 := by
  simp only [Matrix.mul_apply, qubitMinusOne_apply, qubitPlusTwo_apply]
  by_cases hij : i.1 = (0, 1) ∧ j.1 = (1, 0) ∧ i.2 = j.2
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), fock_sum_ite_eq_single ((1, 1), i.2)]
    · have hi1 : i.1.1 = 0 := congrArg Prod.fst hij.1
      have hi2 : i.1.2 = 1 := congrArg Prod.snd hij.1
      have hj1 : j.1.1 = 1 := congrArg Prod.fst hij.2.1
      have hj2 : j.1.2 = 0 := congrArg Prod.snd hij.2.1
      have h1 : i.1.2 = ((1 : Fin 2), (1 : Fin 2)).2 ∧ i.2 = i.2 := ⟨hi2, rfl⟩
      have h2 : ((1 : Fin 2), (1 : Fin 2)).1 = j.1.1 ∧ i.2 = j.2 := ⟨hj1.symm, hij.2.2⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        bosonAnnihilate_apply, bosonCreate_apply]
      simp [hi1, hj2]
    · intro x h1 h2
      have hij1 : i.1.2 = 1 := congrArg Prod.snd hij.1
      have hij2 : j.1.1 = 1 := congrArg Prod.fst hij.2.1
      have hx1 : x.1.1 = ((1 : Fin 2), (1 : Fin 2)).1 := h2.1.trans hij2
      have hx2 : x.1.2 = ((1 : Fin 2), (1 : Fin 2)).2 := h1.1.symm.trans hij1
      exact Prod.ext (Prod.ext hx1 hx2) h1.2.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine fock_sum_ite_eq_zero _ _ _ _ fun x h1 h2 ha hb ↦ hij ?_
    rw [bosonAnnihilate_apply] at ha
    rw [bosonCreate_apply] at hb
    split_ifs at ha with ha'
    · split_ifs at hb with hc
      · have h1_0 : (x.1.2 : ℕ) = (i.1.2 : ℕ) := congrArg Fin.val h1.1.symm
        have h2_0 : (x.1.1 : ℕ) = (j.1.1 : ℕ) := congrArg Fin.val h2.1
        refine ⟨Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)),
          Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)), h1.2.trans h2.2⟩
      · exact absurd rfl hb
    · exact absurd rfl ha

private lemma qubitPlusOne_mul_bathAnnihilate_apply {Nm Ncut : ℕ} (k : Fin Nm)
    (i j : DiscreteFockBasis Nm Ncut) :
    (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) i j =
      if i.1.1 = 1 ∧ j.1.1 = 0 ∧ i.1.2 = j.1.2 ∧ (∀ l, l ≠ k → i.2 l = j.2 l) ∧
          (i.2 k : ℕ) + 1 = (j.2 k : ℕ) then
        (Real.sqrt ((j.2 k : ℕ) : ℝ) : ℂ)
      else 0 := by
  simp only [Matrix.mul_apply, qubitPlusOne_apply, bathModeAnnihilate_apply]
  by_cases hij : i.1.1 = 1 ∧ j.1.1 = 0 ∧ i.1.2 = j.1.2 ∧ (∀ l, l ≠ k → i.2 l = j.2 l) ∧
      (i.2 k : ℕ) + 1 = (j.2 k : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), fock_sum_ite_eq_single ((0, i.1.2), i.2)]
    · have h1 : i.1.2 = ((0 : Fin 2), i.1.2).2 ∧ i.2 = i.2 := ⟨rfl, rfl⟩
      have h2 : ((0 : Fin 2), i.1.2) = j.1 ∧ ∀ l, l ≠ k → i.2 l = j.2 l :=
        ⟨Prod.ext hij.2.1.symm hij.2.2.1, hij.2.2.2.1⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        bosonCreate_apply, bosonAnnihilate_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [hij.1]) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij.2.2.2.2 h)]
      simp [hij.1]
    · intro x h1 h2
      have hx1 : x.1.1 = ((0 : Fin 2), i.1.2).1 := (congrArg Prod.fst h2.1).trans hij.2.1
      exact Prod.ext (Prod.ext hx1 h1.1.symm) h1.2.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine fock_sum_ite_eq_zero _ _ _ _ fun x h1 h2 ha hb ↦ hij ?_
    rw [bosonCreate_apply] at ha
    rw [bosonAnnihilate_apply] at hb
    split_ifs at ha with hc
    · split_ifs at hb with ha'
      · have hx1 : (x.1.1 : ℕ) = (j.1.1 : ℕ) := congrArg Fin.val (congrArg Prod.fst h2.1)
        have hc' : (x.1.1 : ℕ) + 1 = (i.1.1 : ℕ) := hc
        have hi1_lt : (i.1.1 : ℕ) < 2 := i.1.1.isLt
        have hx1_lt : (x.1.1 : ℕ) < 2 := x.1.1.isLt
        have hj1_lt : (j.1.1 : ℕ) < 2 := j.1.1.isLt
        refine ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega),
          h1.1.trans (congrArg Prod.snd h2.1),
          fun l hl ↦ by rw [congrFun h1.2 l, h2.2 l hl],
          by rw [congrFun h1.2 k]; exact ha'⟩
      · exact absurd rfl hb
    · exact absurd rfl ha

private lemma qubitPlusTwo_mul_bathAnnihilate_apply {Nm Ncut : ℕ} (k : Fin Nm)
    (i j : DiscreteFockBasis Nm Ncut) :
    (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) i j =
      if i.1.1 = j.1.1 ∧ i.1.2 = 1 ∧ j.1.2 = 0 ∧ (∀ l, l ≠ k → i.2 l = j.2 l) ∧
          (i.2 k : ℕ) + 1 = (j.2 k : ℕ) then
        (Real.sqrt ((j.2 k : ℕ) : ℝ) : ℂ)
      else 0 := by
  simp only [Matrix.mul_apply, qubitPlusTwo_apply, bathModeAnnihilate_apply]
  by_cases hij : i.1.1 = j.1.1 ∧ i.1.2 = 1 ∧ j.1.2 = 0 ∧ (∀ l, l ≠ k → i.2 l = j.2 l) ∧
      (i.2 k : ℕ) + 1 = (j.2 k : ℕ)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hij h), fock_sum_ite_eq_single ((i.1.1, 0), i.2)]
    · have h1 : i.1.1 = (i.1.1, (0 : Fin 2)).1 ∧ i.2 = i.2 := ⟨rfl, rfl⟩
      have h2 : (i.1.1, (0 : Fin 2)) = j.1 ∧ ∀ l, l ≠ k → i.2 l = j.2 l :=
        ⟨Prod.ext hij.1 hij.2.2.1.symm, hij.2.2.2.1⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        bosonCreate_apply, bosonAnnihilate_apply,
        ite_eq_left_iff.mpr (fun h ↦ absurd (by simp [hij.2.1]) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hij.2.2.2.2 h)]
      simp [hij.2.1]
    · intro x h1 h2
      have hx2 : x.1.2 = (i.1.1, (0 : Fin 2)).2 := (congrArg Prod.snd h2.1).trans hij.2.2.1
      exact Prod.ext (Prod.ext h1.1.symm hx2) h1.2.symm
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
    refine fock_sum_ite_eq_zero _ _ _ _ fun x h1 h2 ha hb ↦ hij ?_
    rw [bosonCreate_apply] at ha
    rw [bosonAnnihilate_apply] at hb
    split_ifs at ha with hc
    · split_ifs at hb with ha'
      · have hx2 : (x.1.2 : ℕ) = (j.1.2 : ℕ) := congrArg Fin.val (congrArg Prod.snd h2.1)
        have hc' : (x.1.2 : ℕ) + 1 = (i.1.2 : ℕ) := hc
        have hi2_lt : (i.1.2 : ℕ) < 2 := i.1.2.isLt
        have hx2_lt : (x.1.2 : ℕ) < 2 := x.1.2.isLt
        have hj2_lt : (j.1.2 : ℕ) < 2 := j.1.2.isLt
        refine ⟨h1.1.trans (congrArg Prod.fst h2.1), Fin.ext (by simp; omega),
          Fin.ext (by simp; omega),
          fun l hl ↦ by rw [congrFun h1.2 l, h2.2 l hl],
          by rw [congrFun h1.2 k]; exact ha'⟩
      · exact absurd rfl hb
    · exact absurd rfl ha

private lemma sum_bathNumber_singleExcitation_eq_zero {Nm Ncut : ℕ}
    (ω : Fin Nm → ℝ) (i j : DiscreteFockBasis Nm Ncut) (hij : i ≠ j) :
    (∑ m : Fin Nm, (ω m : ℂ) •
      (bathModeCreate Nm Ncut m * bathModeAnnihilate Nm Ncut m) i j) = 0 := by
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rw [smul_eq_mul, bathModeCreate_mul_annihilate_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hij), mul_zero]

private lemma interaction_sum_apply {Nm Ncut : ℕ}
    (k₀ d : ℝ) (g : Fin Nm → ℝ) (x y : DiscreteFockBasis Nm Ncut) :
    (∑ k : Fin Nm,
      (((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) x y +
       ((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) x y +
       star (((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ))) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) y x) +
       star (((g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ))) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) y x))) =
    (∑ k : Fin Nm,
      ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) x y +
       (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) x y)) +
    star (∑ k : Fin Nm,
      ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) y x +
       (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) y x)) := by
  simp only [star_sum, star_add, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma sum_int_qubit_bath_aux {Nm Ncut : ℕ} (hN : 1 ≤ Ncut)
    (k₀ d : ℝ) (g : Fin Nm → ℝ) (q : Fin 2 × Fin 2)
    (hq1 : q ≠ (1, 0) → q = (0, 1)) (l : Fin Nm) (fwd : Bool) :
    (∑ k : Fin Nm,
      ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then (q, 0) else ((0, 0), Pi.single l ⟨1, by omega⟩))
          (if fwd then ((0, 0), Pi.single l ⟨1, by omega⟩) else (q, 0)) +
       (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then (q, 0) else ((0, 0), Pi.single l ⟨1, by omega⟩))
          (if fwd then ((0, 0), Pi.single l ⟨1, by omega⟩) else (q, 0)))) +
    star (∑ k : Fin Nm,
      ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then ((0, 0), Pi.single l ⟨1, by omega⟩) else (q, 0))
          (if fwd then (q, 0) else ((0, 0), Pi.single l ⟨1, by omega⟩)) +
       (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then ((0, 0), Pi.single l ⟨1, by omega⟩) else (q, 0))
          (if fwd then (q, 0) else ((0, 0), Pi.single l ⟨1, by omega⟩)))) =
    (g l : ℂ) * Complex.exp
      ((if fwd then (if q = (1, 0) then I else -I) else (if q = (1, 0) then -I else I)) *
        ((k₀ * d : ℝ) : ℂ)) := by
  let e_l : Fin Nm → Fin (Ncut + 1) := Pi.single l ⟨1, by omega⟩
  change (∑ k : Fin Nm,
      ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then (q, 0) else ((0, 0), e_l))
          (if fwd then ((0, 0), e_l) else (q, 0)) +
       (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then (q, 0) else ((0, 0), e_l))
          (if fwd then ((0, 0), e_l) else (q, 0)))) +
    star (∑ k : Fin Nm,
      ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then ((0, 0), e_l) else (q, 0))
          (if fwd then (q, 0) else ((0, 0), e_l)) +
       (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
        (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k)
          (if fwd then ((0, 0), e_l) else (q, 0))
          (if fwd then (q, 0) else ((0, 0), e_l)))) =
    (g l : ℂ) * Complex.exp
      ((if fwd then (if q = (1, 0) then I else -I) else (if q = (1, 0) then -I else I)) *
        ((k₀ * d : ℝ) : ℂ))
  have hcond : (∀ r : Fin Nm, r ≠ l → (0 : Fin Nm → Fin (Ncut + 1)) r = e_l r) ∧
      ((0 : Fin Nm → Fin (Ncut + 1)) l : ℕ) + 1 = (e_l l : ℕ) :=
    ⟨fun r hr ↦ by simp [e_l, Pi.single_eq_of_ne hr], by simp [e_l]⟩
  have he1 : (e_l l : ℕ) = 1 := by simp [e_l]
  have hback_sum :
      (∑ m : Fin Nm,
        ((g m : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut m) ((0, 0), e_l) (q, 0) +
         (g m : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut m) ((0, 0), e_l) (q, 0))) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [qubitPlusOne_mul_bathAnnihilate_apply, qubitPlusTwo_mul_bathAnnihilate_apply]
    simp
  have hfwd_sum :
      (∑ m : Fin Nm,
        ((g m : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut m) (q, 0) ((0, 0), e_l) +
         (g m : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut m) (q, 0) ((0, 0), e_l))) =
      (g l : ℂ) * Complex.exp ((if q = (1, 0) then I else -I) * ((k₀ * d : ℝ) : ℂ)) := by
    rw [Finset.sum_eq_single l]
    · rw [qubitPlusOne_mul_bathAnnihilate_apply, qubitPlusTwo_mul_bathAnnihilate_apply]
      by_cases hq : q = (1, 0)
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by simp [hq], rfl, by simp [hq], hcond⟩ h),
          ite_eq_right_iff.mpr (fun h ↦ by have := h.2.1; simp [hq] at this), hq]
        simp [he1]
      · have hq' : q = (0, 1) := hq1 hq
        rw [ite_eq_right_iff.mpr (fun h ↦ by have := h.1; simp [hq'] at this),
          ite_eq_left_iff.mpr (fun h ↦ absurd ⟨by simp [hq'], by simp [hq'], rfl, hcond⟩ h), hq']
        simp [he1]
    · intro m _ hml
      have hm0 : (e_l m : ℕ) = 0 := by
        simp only [e_l, Pi.single_eq_of_ne hml]
        rfl
      rw [qubitPlusOne_mul_bathAnnihilate_apply, qubitPlusTwo_mul_bathAnnihilate_apply,
        ite_eq_right_iff.mpr (fun h ↦ by have := h.2.2.2.2; simp [hm0] at this),
        ite_eq_right_iff.mpr (fun h ↦ by have := h.2.2.2.2; simp [hm0] at this)]
      simp
    · exact fun hmem ↦ absurd (Finset.mem_univ _) hmem
  cases fwd
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hback_sum, zero_add, hfwd_sum]
    by_cases hq : q = (1, 0) <;> simp [hq, ← Complex.exp_conj, Complex.conj_ofReal]
  · simp only [↓reduceIte]
    rw [hback_sum, star_zero, add_zero, hfwd_sum]

private lemma discreteFullHamiltonian_apply (Nm Ncut : ℕ) (ω₀ J k₀ d : ℝ)
    (ω g : Fin Nm → ℝ) (x y : DiscreteFockBasis Nm Ncut) :
    discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g x y =
      (ω₀ : ℂ) * ((qubitPlusOne Nm Ncut * qubitMinusOne Nm Ncut) x y +
        (qubitPlusTwo Nm Ncut * qubitMinusTwo Nm Ncut) x y) +
      (J : ℂ) * ((qubitPlusOne Nm Ncut * qubitMinusTwo Nm Ncut) x y +
        (qubitMinusOne Nm Ncut * qubitPlusTwo Nm Ncut) x y) +
      (∑ k : Fin Nm, (ω k : ℂ) *
        (bathModeCreate Nm Ncut k * bathModeAnnihilate Nm Ncut k) x y) +
      ((∑ k : Fin Nm,
        ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) x y +
         (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) x y)) +
      star (∑ k : Fin Nm,
        ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) y x +
         (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) y x))) := by
  simp only [discreteFullHamiltonian, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.conjTranspose_apply, smul_eq_mul]
  congr 1
  exact interaction_sum_apply k₀ d g x y

private lemma singleExcitation_offdiag_aux {Nm Ncut : ℕ} (hN : 1 ≤ Ncut)
    (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ) (q : Fin 2 × Fin 2)
    (hq1 : q ≠ (1, 0) → q = (0, 1)) (hq00 : q ≠ (0, 0)) (k : Fin Nm) (fwd : Bool) :
    discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g
        (if fwd then (q, 0) else ((0, 0), Pi.single k ⟨1, by omega⟩))
        (if fwd then ((0, 0), Pi.single k ⟨1, by omega⟩) else (q, 0)) =
      (g k : ℂ) * Complex.exp
        ((if fwd then (if q = (1, 0) then I else -I) else (if q = (1, 0) then -I else I)) *
          ((k₀ * d : ℝ) : ℂ)) := by
  let e_k : Fin Nm → Fin (Ncut + 1) := Pi.single k ⟨1, by omega⟩
  let x : DiscreteFockBasis Nm Ncut := if fwd then (q, 0) else ((0, 0), e_k)
  let y : DiscreteFockBasis Nm Ncut := if fwd then ((0, 0), e_k) else (q, 0)
  change discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g x y = _
  rw [discreteFullHamiltonian_apply]
  have hxy : x ≠ y := by
    cases fwd
    · intro h; exact hq00 (congrArg Prod.fst h).symm
    · intro h; exact hq00 (congrArg Prod.fst h)
  have hqxy : ¬(x.1 = (1, 0) ∧ y.1 = (0, 1) ∧ x.2 = y.2) := by
    cases fwd <;> intro h
    · exact absurd h.1 (by dsimp only [x]; simp)
    · exact absurd h.2.1 (by dsimp only [y]; simp)
  have hyx : ¬(x.1 = (0, 1) ∧ y.1 = (1, 0) ∧ x.2 = y.2) := by
    cases fwd <;> intro h
    · exact absurd h.1 (by dsimp only [x]; simp)
    · exact absurd h.2.1 (by dsimp only [y]; simp)
  have hd1 : (qubitPlusOne Nm Ncut * qubitMinusOne Nm Ncut) x y = 0 := by
    rw [qubitPlusOne_mul_minusOne_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
  have hd2 : (qubitPlusTwo Nm Ncut * qubitMinusTwo Nm Ncut) x y = 0 := by
    rw [qubitPlusTwo_mul_minusTwo_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hxy)]
  have hex1 : (qubitPlusOne Nm Ncut * qubitMinusTwo Nm Ncut) x y = 0 := by
    rw [qubitPlusOne_mul_minusTwo_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hqxy)]
  have hex2 : (qubitMinusOne Nm Ncut * qubitPlusTwo Nm Ncut) x y = 0 := by
    rw [qubitMinusOne_mul_plusTwo_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hyx)]
  have hbath :
      (∑ m : Fin Nm, (ω m : ℂ) *
        (bathModeCreate Nm Ncut m * bathModeAnnihilate Nm Ncut m) x y) = 0 := by
    simpa [smul_eq_mul] using sum_bathNumber_singleExcitation_eq_zero ω x y hxy
  rw [hd1, hd2, hex1, hex2, hbath]
  simp only [add_zero, mul_zero, zero_add]
  exact sum_int_qubit_bath_aux hN k₀ d g q hq1 k fwd

private lemma singleExcitation_qubit_aux {Nm Ncut : ℕ}
    (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ) (q₁ q₂ : Fin 2 × Fin 2)
    (hq1 : q₁ = (1, 0) ∨ q₁ = (0, 1)) (hq2 : q₂ = (1, 0) ∨ q₂ = (0, 1)) :
    discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g (q₁, 0) (q₂, 0) =
      (if q₁ = q₂ then (ω₀ : ℂ) else 0) +
        (if (q₁ = (1, 0) ∧ q₂ = (0, 1)) ∨ (q₁ = (0, 1) ∧ q₂ = (1, 0)) then (J : ℂ) else 0) := by
  have hq2_00 : q₂ ≠ (0, 0) := by rcases hq2 with rfl | rfl <;> decide
  have hq1_00 : q₁ ≠ (0, 0) := by rcases hq1 with rfl | rfl <;> decide
  rw [discreteFullHamiltonian_apply, qubitPlusOne_mul_minusOne_apply,
    qubitPlusTwo_mul_minusTwo_apply, qubitPlusOne_mul_minusTwo_apply,
    qubitMinusOne_mul_plusTwo_apply]
  have hbath :
      (∑ k : Fin Nm, (ω k : ℂ) *
        (bathModeCreate Nm Ncut k * bathModeAnnihilate Nm Ncut k) (q₁, 0) (q₂, 0)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [bathModeCreate_mul_annihilate_apply]; split_ifs <;> simp
  have hint : ∀ a b : Fin 2 × Fin 2,
      (∑ k : Fin Nm,
        ((g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusOne Nm Ncut * bathModeAnnihilate Nm Ncut k) (a, 0) (b, 0) +
         (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) *
          (qubitPlusTwo Nm Ncut * bathModeAnnihilate Nm Ncut k) (a, 0) (b, 0))) = 0 := by
    intro a b
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [qubitPlusOne_mul_bathAnnihilate_apply, qubitPlusTwo_mul_bathAnnihilate_apply]
    simp
  rw [hbath, hint q₁ q₂, hint q₂ q₁, star_zero, add_zero, add_zero, add_zero]
  rcases hq1 with rfl | rfl <;> rcases hq2 with rfl | rfl <;> simp

/-- Exact reduction of the full Fock-space Hamiltonian `discreteFullHamiltonian` onto the
single-excitation sector (`Manuscript.tex`, Eqs. `eq:H_full` and `eq:bright_dark_coupling`):
restricting `discreteFullHamiltonian` along `singleExcitationFockEmb` yields
`singleExcitationHamiltonian` identically. -/
theorem discreteFullHamiltonian_submatrix_singleExcitation
    (Nm Ncut : ℕ) (hN : 1 ≤ Ncut) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ) :
    (discreteFullHamiltonian Nm Ncut ω₀ J k₀ d ω g).submatrix
        (singleExcitationFockEmb Nm Ncut hN) (singleExcitationFockEmb Nm Ncut hN) =
      singleExcitationHamiltonian Nm ω₀ J k₀ d ω g := by
  ext i j
  rw [Matrix.submatrix_apply, singleExcitationHamiltonian_apply]
  have h10 : ((1 : Fin 2), (0 : Fin 2)) = (1, 0) ∨ ((1 : Fin 2), (0 : Fin 2)) = (0, 1) :=
    Or.inl rfl
  have h01 : ((0 : Fin 2), (1 : Fin 2)) = (1, 0) ∨ ((0 : Fin 2), (1 : Fin 2)) = (0, 1) :=
    Or.inr rfl
  have h10_00 : ((1 : Fin 2), (0 : Fin 2)) ≠ (0, 0) := by decide
  have h01_00 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have h00_10 : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0) := by decide
  have h00_01 : ((0 : Fin 2), (0 : Fin 2)) ≠ (0, 1) := by decide
  rcases i with ⟨⟩ | ⟨⟨⟩ | k⟩ <;> rcases j with ⟨⟩ | ⟨⟨⟩ | l⟩
  · simpa [singleExcitationFockEmb] using
      singleExcitation_qubit_aux (Ncut := Ncut) ω₀ J k₀ d ω g (1, 0) (1, 0) h10 h10
  · simpa [singleExcitationFockEmb] using
      singleExcitation_qubit_aux (Ncut := Ncut) ω₀ J k₀ d ω g (1, 0) (0, 1) h10 h01
  · simpa [singleExcitationFockEmb] using
      singleExcitation_offdiag_aux hN ω₀ J k₀ d ω g (1, 0) (fun h ↦ absurd rfl h) h10_00 l true
  · simpa [singleExcitationFockEmb] using
      singleExcitation_qubit_aux (Ncut := Ncut) ω₀ J k₀ d ω g (0, 1) (1, 0) h01 h10
  · simpa [singleExcitationFockEmb] using
      singleExcitation_qubit_aux (Ncut := Ncut) ω₀ J k₀ d ω g (0, 1) (0, 1) h01 h01
  · simpa [singleExcitationFockEmb] using
      singleExcitation_offdiag_aux hN ω₀ J k₀ d ω g (0, 1) (fun _ ↦ rfl) h01_00 l true
  · simpa [singleExcitationFockEmb] using
      singleExcitation_offdiag_aux hN ω₀ J k₀ d ω g (1, 0) (fun h ↦ absurd rfl h) h10_00 k false
  · simpa [singleExcitationFockEmb] using
      singleExcitation_offdiag_aux hN ω₀ J k₀ d ω g (0, 1) (fun _ ↦ rfl) h01_00 k false
  · rw [discreteFullHamiltonian_apply]
    let e_k : Fin Nm → Fin (Ncut + 1) := Pi.single k ⟨1, by omega⟩
    let e_l : Fin Nm → Fin (Ncut + 1) := Pi.single l ⟨1, by omega⟩
    have hbath' :
        (∑ x : Fin Nm, (ω x : ℂ) *
          (bathModeCreate Nm Ncut x * bathModeAnnihilate Nm Ncut x) ((0, 0), e_k) ((0, 0), e_l)) =
        if k = l then (ω k : ℂ) else 0 := by
      by_cases hkl : k = l
      · subst hkl
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), Finset.sum_eq_single k]
        · rw [bathModeCreate_mul_annihilate_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          simp [e_k]
        · intro m _ hmk
          rw [bathModeCreate_mul_annihilate_apply, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
          have h0 : (e_k m : ℕ) = 0 := by
            simp only [e_k, Pi.single_eq_of_ne hmk]
            rfl
          simp [h0]
        · intro hmem
          exact absurd (Finset.mem_univ _) hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hkl)]
        refine sum_bathNumber_singleExcitation_eq_zero ω ((0, 0), e_k) ((0, 0), e_l) fun h ↦ ?_
        have hk_eq : e_k k = e_l k := congrFun (congrArg Prod.snd h) k
        have h1 : (e_k k : ℕ) = 1 := by simp [e_k]
        have h0 : (e_l k : ℕ) = 0 := by simp [e_l, Pi.single_eq_of_ne hkl]
        have hval : (e_k k : ℕ) = (e_l k : ℕ) := congrArg Fin.val hk_eq
        omega
    dsimp only [singleExcitationFockEmb]
    rw [qubitPlusOne_mul_minusOne_apply, qubitPlusTwo_mul_minusTwo_apply,
      qubitPlusOne_mul_minusTwo_apply, qubitMinusOne_mul_plusTwo_apply]
    simp only [Prod.mk.injEq, Fin.isValue, zero_ne_one, and_false]
    rw [hbath']
    simp [qubitPlusOne_mul_bathAnnihilate_apply, qubitPlusTwo_mul_bathAnnihilate_apply]

/-- Hermiticity of the single-excitation sector Hamiltonian `H₁`. -/
@[simp]
theorem singleExcitationHamiltonian_isHermitian (Nm : ℕ) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ) :
    (singleExcitationHamiltonian Nm ω₀ J k₀ d ω g).IsHermitian := by
  ext i j
  rcases i with ⟨⟩ | ⟨⟨⟩ | k⟩ <;> rcases j with ⟨⟩ | ⟨⟨⟩ | l⟩ <;>
    simp [Matrix.conjTranspose_apply, ← Complex.exp_conj, Complex.conj_ofReal]
  by_cases hkl : k = l
  · subst hkl; simp
  · have hlk : l ≠ k := fun h ↦ hkl h.symm
    simp [hkl, hlk]

/-- Time-dependent amplitudes `(α₁, α₂, β)` satisfy the single-excitation Schrödinger equation
`i dΨ/dt = H₁ Ψ` at time `t`. -/
@[expose] def IsSingleExcitationSchrodingerAt (Nm : ℕ) (ω₀ J k₀ d : ℝ) (ω g : Fin Nm → ℝ)
    (α₁ α₂ : ℝ → ℂ) (β : ℝ → Fin Nm → ℂ) (t : ℝ) : Prop :=
  HasDerivAt α₁
    (-I * ((ω₀ : ℂ) * α₁ t + (J : ℂ) * α₂ t +
      ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * β t k)) t ∧
  HasDerivAt α₂
    (-I * ((J : ℂ) * α₁ t + (ω₀ : ℂ) * α₂ t +
      ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * β t k)) t ∧
  ∀ k : Fin Nm, HasDerivAt (fun s ↦ β s k)
    (-I * ((ω k : ℂ) * β t k +
      (g k : ℂ) * Complex.exp (-I * ((k₀ * d : ℝ) : ℂ)) * α₁ t +
      (g k : ℂ) * Complex.exp (I * ((k₀ * d : ℝ) : ℂ)) * α₂ t)) t

private lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ ‖f s‖ ^ 2) (2 * (f' * star (f t)).re) t := by
  have hre : HasDerivAt (fun s ↦ (f s).re) f'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
  have him : HasDerivAt (fun s ↦ (f s).im) f'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
  have hsq : HasDerivAt (fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im)
      (f'.re * (f t).re + (f t).re * f'.re + (f'.im * (f t).im + (f t).im * f'.im)) t :=
    (hre.mul hre).add (him.mul him)
  have heq : (fun s ↦ ‖f s‖ ^ 2) = (fun s ↦ (f s).re * (f s).re + (f s).im * (f s).im) := by
    ext s; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  rw [heq]
  convert hsq using 1
  rw [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

private lemma re_negI_ofReal_self_star (r : ℝ) (z : ℂ) :
    (-I * ((r : ℂ) * (z * star z))).re = 0 := by
  have hz : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj']; push_cast; rfl
  rw [hz, ← Complex.ofReal_mul, Complex.mul_re, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma re_negI_ofReal_add_star (r : ℝ) (z : ℂ) :
    (-I * ((r : ℂ) * (z + star z))).re = 0 := by
  have him : (z + star z).im = 0 := by
    simp only [Complex.add_im, Complex.star_def, Complex.conj_im]; ring
  rw [Complex.mul_re, Complex.mul_re, him]; simp

/-- Single-excitation norm conservation `d/dt (‖α₁(t)‖^2 + ‖α₂(t)‖^2 + ∑_k ‖β_k(t)‖^2) = 0`
along any solution of the single-excitation Schrödinger equation. -/
theorem singleExcitation_normSq_deriv_zero {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ} {t : ℝ}
    (hsol : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    HasDerivAt (fun s ↦ ‖α₁ s‖ ^ 2 + ‖α₂ s‖ ^ 2 + ∑ k : Fin Nm, ‖β s k‖ ^ 2) 0 t := by
  rcases hsol with ⟨hα₁, hα₂, hβ⟩
  have htot := ((hasDerivAt_normSq_complex hα₁).add (hasDerivAt_normSq_complex hα₂)).add
    (HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hasDerivAt_normSq_complex (hβ k))
  have hfn :
      (((fun s ↦ ‖α₁ s‖ ^ 2) + fun s ↦ ‖α₂ s‖ ^ 2) + ∑ i : Fin Nm, fun s ↦ ‖β s i‖ ^ 2) =
        fun s ↦ ‖α₁ s‖ ^ 2 + ‖α₂ s‖ ^ 2 + ∑ k : Fin Nm, ‖β s k‖ ^ 2 := by
    ext s; simp
  rw [hfn] at htot
  convert htot using 1
  set φ : ℂ := ((k₀ * d : ℝ) : ℂ)
  have hexp_star : star (Complex.exp (I * φ)) = Complex.exp (-I * φ) := by
    rw [Complex.star_def, ← Complex.exp_conj]; simp [φ, Complex.conj_ofReal]
  have hexp_star_neg : star (Complex.exp (-I * φ)) = Complex.exp (I * φ) := by
    rw [← hexp_star, star_star]
  have h1' :
      ((-I * ((ω₀ : ℂ) * α₁ t + (J : ℂ) * α₂ t +
        ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * φ) * β t k)) * star (α₁ t)).re =
      (-I * ((ω₀ : ℂ) * (α₁ t * star (α₁ t)))).re +
      (-I * ((J : ℂ) * (α₂ t * star (α₁ t)))).re +
      ∑ k : Fin Nm, (-I * ((g k : ℂ) * (Complex.exp (I * φ) * β t k * star (α₁ t)))).re := by
    have hmul :
        (-I * ((ω₀ : ℂ) * α₁ t + (J : ℂ) * α₂ t +
          ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * φ) * β t k)) * star (α₁ t) =
        -I * ((ω₀ : ℂ) * (α₁ t * star (α₁ t))) +
        -I * ((J : ℂ) * (α₂ t * star (α₁ t))) +
        ∑ k : Fin Nm, -I * ((g k : ℂ) * (Complex.exp (I * φ) * β t k * star (α₁ t))) := by
      rw [mul_add, mul_add, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1 <;> ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, Complex.add_re, Complex.add_re, Complex.re_sum]
  have h2' :
      ((-I * ((J : ℂ) * α₁ t + (ω₀ : ℂ) * α₂ t +
        ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-I * φ) * β t k)) * star (α₂ t)).re =
      (-I * ((J : ℂ) * (α₁ t * star (α₂ t)))).re +
      (-I * ((ω₀ : ℂ) * (α₂ t * star (α₂ t)))).re +
      ∑ k : Fin Nm, (-I * ((g k : ℂ) * (Complex.exp (-I * φ) * β t k * star (α₂ t)))).re := by
    have hmul :
        (-I * ((J : ℂ) * α₁ t + (ω₀ : ℂ) * α₂ t +
          ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-I * φ) * β t k)) * star (α₂ t) =
        -I * ((J : ℂ) * (α₁ t * star (α₂ t))) +
        -I * ((ω₀ : ℂ) * (α₂ t * star (α₂ t))) +
        ∑ k : Fin Nm, -I * ((g k : ℂ) * (Complex.exp (-I * φ) * β t k * star (α₂ t))) := by
      rw [mul_add, mul_add, add_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      · congr 1 <;> ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hmul, Complex.add_re, Complex.add_re, Complex.re_sum]
  have hk' : ∀ k : Fin Nm,
      ((-I * ((ω k : ℂ) * β t k +
        (g k : ℂ) * Complex.exp (-I * φ) * α₁ t +
        (g k : ℂ) * Complex.exp (I * φ) * α₂ t)) * star (β t k)).re =
      (-I * ((ω k : ℂ) * (β t k * star (β t k)))).re +
      (-I * ((g k : ℂ) * (Complex.exp (-I * φ) * α₁ t * star (β t k)))).re +
      (-I * ((g k : ℂ) * (Complex.exp (I * φ) * α₂ t * star (β t k)))).re := by
    intro k
    have hmul :
        (-I * ((ω k : ℂ) * β t k +
          (g k : ℂ) * Complex.exp (-I * φ) * α₁ t +
          (g k : ℂ) * Complex.exp (I * φ) * α₂ t)) * star (β t k) =
        -I * ((ω k : ℂ) * (β t k * star (β t k))) +
        -I * ((g k : ℂ) * (Complex.exp (-I * φ) * α₁ t * star (β t k))) +
        -I * ((g k : ℂ) * (Complex.exp (I * φ) * α₂ t * star (β t k))) := by ring
    rw [hmul, Complex.add_re, Complex.add_re]
  have h12 :
      (-I * ((J : ℂ) * (α₂ t * star (α₁ t)))).re +
      (-I * ((J : ℂ) * (α₁ t * star (α₂ t)))).re = 0 := by
    rw [← Complex.add_re]
    convert re_negI_ofReal_add_star J (α₂ t * star (α₁ t)) using 2
    simp only [star_mul, star_star]; ring
  have hsum12 :
      ∑ k : Fin Nm,
        ((-I * ((g k : ℂ) * (Complex.exp (I * φ) * β t k * star (α₁ t)))).re +
         (-I * ((g k : ℂ) * (Complex.exp (-I * φ) * α₁ t * star (β t k)))).re) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [← Complex.add_re]
      convert re_negI_ofReal_add_star (g k) (Complex.exp (I * φ) * β t k * star (α₁ t)) using 2
      simp only [star_mul, star_star, hexp_star]; ring
  have hsum22 :
      ∑ k : Fin Nm,
        ((-I * ((g k : ℂ) * (Complex.exp (-I * φ) * β t k * star (α₂ t)))).re +
         (-I * ((g k : ℂ) * (Complex.exp (I * φ) * α₂ t * star (β t k)))).re) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by
      rw [← Complex.add_re]
      convert re_negI_ofReal_add_star (g k) (Complex.exp (-I * φ) * β t k * star (α₂ t)) using 2
      simp only [star_mul, star_star, hexp_star_neg]; ring
  have hbath_sum : ∑ k : Fin Nm, (-I * ((ω k : ℂ) * (β t k * star (β t k)))).re = 0 :=
    Finset.sum_eq_zero fun k _ ↦ re_negI_ofReal_self_star (ω k) (β t k)
  have hq1 := re_negI_ofReal_self_star ω₀ (α₁ t)
  have hq2 := re_negI_ofReal_self_star ω₀ (α₂ t)
  have hsum_zero :
      ((-I * ((ω₀ : ℂ) * α₁ t + (J : ℂ) * α₂ t +
        ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * φ) * β t k)) * star (α₁ t)).re +
      ((-I * ((J : ℂ) * α₁ t + (ω₀ : ℂ) * α₂ t +
        ∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-I * φ) * β t k)) * star (α₂ t)).re +
      ∑ k : Fin Nm,
        ((-I * ((ω k : ℂ) * β t k +
          (g k : ℂ) * Complex.exp (-I * φ) * α₁ t +
          (g k : ℂ) * Complex.exp (I * φ) * α₂ t)) * star (β t k)).re = 0 := by
    rw [h1', h2']
    simp only [hk', Finset.sum_add_distrib]
    rw [Finset.sum_add_distrib] at hsum12 hsum22
    linarith
  rw [← Finset.mul_sum]
  linear_combination -2 * hsum_zero

/-- Derivative of the symmetric collective amplitude `s(t) = (α₁(t) + α₂(t)) / √2` along any
single-excitation Schrödinger solution (`Manuscript.tex`, Eq. `eq:bright_dark_coupling`). -/
theorem hasDerivAt_symAmp {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ} {t : ℝ}
    (hsol : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    HasDerivAt (fun r ↦ symAmp (α₁ r) (α₂ r))
      (-I * (((ω₀ + J : ℝ) : ℂ) * symAmp (α₁ t) (α₂ t) +
        ∑ k : Fin Nm, ((Real.sqrt 2 * g k * Real.cos (k₀ * d) : ℝ) : ℂ) * β t k)) t := by
  rcases hsol with ⟨hα₁, hα₂, _⟩
  have hsum := (hα₁.add hα₂).div_const ((Real.sqrt 2 : ℝ) : ℂ)
  change HasDerivAt (fun r ↦ (α₁ r + α₂ r) / ((Real.sqrt 2 : ℝ) : ℂ)) _ t
  convert hsum using 1
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hcos :
      Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) + Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ)))) =
        2 * ((Real.cos (k₀ * d) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    have h1 : ((k₀ * d : ℝ) : ℂ) * I = I * ((k₀ : ℂ) * (d : ℂ)) := by push_cast; ring
    have h2 : -((k₀ * d : ℝ) : ℂ) * I = -(I * ((k₀ : ℂ) * (d : ℂ))) := by push_cast; ring
    rw [h1, h2]; ring
  rw [symAmp_def]
  field_simp [hne]
  simp only [Complex.ofReal_add, Complex.ofReal_mul]
  have hsum_cos :
      (Real.sqrt 2 : ℂ) *
        ∑ k : Fin Nm, (Real.sqrt 2 : ℂ) * (g k : ℂ) * ((Real.cos (k₀ * d) : ℝ) : ℂ) * β t k =
      (∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) * β t k) +
        (∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ)))) * β t k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 : ℂ) * (g k : ℂ) * ((Real.cos (k₀ * d) : ℝ) : ℂ) * β t k)
          = ((Real.sqrt 2 : ℂ) ^ 2) * (g k : ℂ) * ((Real.cos (k₀ * d) : ℝ) : ℂ) * β t k := by ring
      _ = (g k : ℂ) * (2 * ((Real.cos (k₀ * d) : ℝ) : ℂ)) * β t k := by rw [hs2]; ring
      _ = (g k : ℂ) * (Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) +
            Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ))))) * β t k := by rw [hcos]
      _ = (g k : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) * β t k +
            (g k : ℂ) * Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ)))) * β t k := by ring
  linear_combination -hsum_cos

/-- Derivative of the antisymmetric collective amplitude `a(t) = (α₁(t) - α₂(t)) / √2` along any
single-excitation Schrödinger solution (`Manuscript.tex`, Eq. `eq:bright_dark_coupling`). -/
theorem hasDerivAt_antisymAmp {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ} {t : ℝ}
    (hsol : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    HasDerivAt (fun r ↦ antisymAmp (α₁ r) (α₂ r))
      (-I * (((ω₀ - J : ℝ) : ℂ) * antisymAmp (α₁ t) (α₂ t) +
        I * ∑ k : Fin Nm, ((Real.sqrt 2 * g k * Real.sin (k₀ * d) : ℝ) : ℂ) * β t k)) t := by
  rcases hsol with ⟨hα₁, hα₂, _⟩
  have hsub := (hα₁.sub hα₂).div_const ((Real.sqrt 2 : ℝ) : ℂ)
  change HasDerivAt (fun r ↦ (α₁ r - α₂ r) / ((Real.sqrt 2 : ℝ) : ℂ)) _ t
  convert hsub using 1
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsin :
      Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) - Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ)))) =
        2 * I * ((Real.sin (k₀ * d) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sin, Complex.sin]
    have h1 : ((k₀ * d : ℝ) : ℂ) * I = I * ((k₀ : ℂ) * (d : ℂ)) := by push_cast; ring
    have h2 : -((k₀ * d : ℝ) : ℂ) * I = -(I * ((k₀ : ℂ) * (d : ℂ))) := by push_cast; ring
    rw [h1, h2]
    have h2I : (2 * I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
    field_simp [h2I]
    have hI2 : I ^ 2 = -1 := Complex.I_sq
    rw [hI2]
    ring
  rw [antisymAmp_def]
  field_simp [hne]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul]
  have hsum_sin :
      I * (Real.sqrt 2 : ℂ) *
        ∑ k : Fin Nm, (Real.sqrt 2 : ℂ) * (g k : ℂ) * ((Real.sin (k₀ * d) : ℝ) : ℂ) * β t k =
      (∑ k : Fin Nm, (g k : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) * β t k) -
        (∑ k : Fin Nm, (g k : ℂ) * Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ)))) * β t k) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      I * (Real.sqrt 2 : ℂ) *
          ((Real.sqrt 2 : ℂ) * (g k : ℂ) * ((Real.sin (k₀ * d) : ℝ) : ℂ) * β t k)
          = ((Real.sqrt 2 : ℂ) ^ 2) * I * (g k : ℂ) *
              ((Real.sin (k₀ * d) : ℝ) : ℂ) * β t k := by ring
      _ = (g k : ℂ) * (2 * I * ((Real.sin (k₀ * d) : ℝ) : ℂ)) * β t k := by rw [hs2]; ring
      _ = (g k : ℂ) * (Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) -
            Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ))))) * β t k := by rw [hsin]
      _ = (g k : ℂ) * Complex.exp (I * ((k₀ : ℂ) * (d : ℂ))) * β t k -
            (g k : ℂ) * Complex.exp (-(I * ((k₀ : ℂ) * (d : ℂ)))) * β t k := by ring
  linear_combination -hsum_sin

private lemma solve_phase_ode {f : ℝ → ℂ} {Ω : ℝ}
    (hf : ∀ t : ℝ, HasDerivAt f (-I * (Ω : ℂ) * f t) t) (t : ℝ) :
    f t = f 0 * Complex.exp (-I * (Ω : ℂ) * (t : ℂ)) := by
  let g : ℝ → ℂ := fun r ↦ f r * Complex.exp (I * (Ω : ℂ) * (r : ℂ))
  have hg : ∀ r : ℝ, HasDerivAt g 0 r := by
    intro r
    have hexp_arg : HasDerivAt (fun s : ℝ ↦ I * (Ω : ℂ) * (s : ℂ)) (I * (Ω : ℂ)) r := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := r)).const_mul (I * (Ω : ℂ))
    have hexp := (Complex.hasDerivAt_exp (I * (Ω : ℂ) * (r : ℂ))).comp r hexp_arg
    have hprod := (hf r).mul hexp
    have hfn : f * (Complex.exp ∘ fun s : ℝ ↦ I * (Ω : ℂ) * (s : ℂ)) = g := rfl
    rw [hfn] at hprod
    convert hprod using 1
    simp only [Function.comp_apply]; ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun r ↦ (hg r).differentiableAt) (fun r ↦ (hg r).deriv) t 0
  dsimp only [g] at hconst
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hconst
  calc
    f t = f t * (Complex.exp (I * (Ω : ℂ) * (t : ℂ)) *
          Complex.exp (-I * (Ω : ℂ) * (t : ℂ))) := by
        rw [← Complex.exp_add]
        have : I * (Ω : ℂ) * (t : ℂ) + -I * (Ω : ℂ) * (t : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero, mul_one]
    _ = (f t * Complex.exp (I * (Ω : ℂ) * (t : ℂ))) *
          Complex.exp (-I * (Ω : ℂ) * (t : ℂ)) := by ring
    _ = f 0 * Complex.exp (-I * (Ω : ℂ) * (t : ℂ)) := by rw [hconst]

/-- Geometry-controlled dark-channel decoupling of the antisymmetric Bell state `|A⟩`: when
`sin(k₀ d) = 0` (`d = n λ₀ / 2`), `da/dt = -i(ω₀ - J) a(t)` decouples completely from the bath. -/
theorem hasDerivAt_antisymAmp_of_sin_eq_zero {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ} {t : ℝ}
    (hsin : Real.sin (k₀ * d) = 0)
    (hsol : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    HasDerivAt (fun r ↦ antisymAmp (α₁ r) (α₂ r))
      (-I * ((ω₀ - J : ℝ) : ℂ) * antisymAmp (α₁ t) (α₂ t)) t := by
  have h := hasDerivAt_antisymAmp hsol
  have hzero :
      -I * (((ω₀ - J : ℝ) : ℂ) * antisymAmp (α₁ t) (α₂ t) +
        I * ∑ k : Fin Nm, ((Real.sqrt 2 * g k * Real.sin (k₀ * d) : ℝ) : ℂ) * β t k) =
      -I * ((ω₀ - J : ℝ) : ℂ) * antisymAmp (α₁ t) (α₂ t) := by
    simp only [hsin, mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  rw [hzero] at h
  exact h

/-- Closed-form free evolution `a(t) = a(0) exp(-i(ω₀ - J) t)` and population freezing
`‖a(t)‖^2 = ‖a(0)‖^2` when `sin(k₀ d) = 0`. -/
theorem antisymAmp_eq_of_sin_eq_zero {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ}
    (hsin : Real.sin (k₀ * d) = 0)
    (hsol : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) (t : ℝ) :
    antisymAmp (α₁ t) (α₂ t) =
      antisymAmp (α₁ 0) (α₂ 0) * Complex.exp (-I * ((ω₀ - J : ℝ) : ℂ) * (t : ℂ)) ∧
    ‖antisymAmp (α₁ t) (α₂ t)‖ ^ 2 = ‖antisymAmp (α₁ 0) (α₂ 0)‖ ^ 2 := by
  have heq := solve_phase_ode (fun r ↦ hasDerivAt_antisymAmp_of_sin_eq_zero hsin (hsol r)) t
  refine ⟨heq, ?_⟩
  rw [heq, norm_mul]
  have hnorm : ‖Complex.exp (-I * ((ω₀ - J : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    have : -I * ((ω₀ - J : ℝ) : ℂ) * (t : ℂ) = (((-(ω₀ - J) * t : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, mul_one]

/-- Geometry-controlled dark-channel decoupling of the symmetric Bell state `|S⟩`: when
`cos(k₀ d) = 0` (`d = (2n + 1) λ₀ / 4`), `ds/dt = -i(ω₀ + J) s(t)` decouples completely. -/
theorem hasDerivAt_symAmp_of_cos_eq_zero {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ} {t : ℝ}
    (hcos : Real.cos (k₀ * d) = 0)
    (hsol : IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) :
    HasDerivAt (fun r ↦ symAmp (α₁ r) (α₂ r))
      (-I * ((ω₀ + J : ℝ) : ℂ) * symAmp (α₁ t) (α₂ t)) t := by
  have h := hasDerivAt_symAmp hsol
  have hzero :
      -I * (((ω₀ + J : ℝ) : ℂ) * symAmp (α₁ t) (α₂ t) +
        ∑ k : Fin Nm, ((Real.sqrt 2 * g k * Real.cos (k₀ * d) : ℝ) : ℂ) * β t k) =
      -I * ((ω₀ + J : ℝ) : ℂ) * symAmp (α₁ t) (α₂ t) := by
    simp only [hcos, mul_zero, Complex.ofReal_zero, zero_mul, Finset.sum_const_zero, add_zero]
    ring
  rw [hzero] at h
  exact h

/-- Closed-form free evolution `s(t) = s(0) exp(-i(ω₀ + J) t)` and population freezing
`‖s(t)‖^2 = ‖s(0)‖^2` when `cos(k₀ d) = 0`. -/
theorem symAmp_eq_of_cos_eq_zero {Nm : ℕ} {ω₀ J k₀ d : ℝ} {ω g : Fin Nm → ℝ}
    {α₁ α₂ : ℝ → ℂ} {β : ℝ → Fin Nm → ℂ}
    (hcos : Real.cos (k₀ * d) = 0)
    (hsol : ∀ t : ℝ, IsSingleExcitationSchrodingerAt Nm ω₀ J k₀ d ω g α₁ α₂ β t) (t : ℝ) :
    symAmp (α₁ t) (α₂ t) =
      symAmp (α₁ 0) (α₂ 0) * Complex.exp (-I * ((ω₀ + J : ℝ) : ℂ) * (t : ℂ)) ∧
    ‖symAmp (α₁ t) (α₂ t)‖ ^ 2 = ‖symAmp (α₁ 0) (α₂ 0)‖ ^ 2 := by
  have heq := solve_phase_ode (fun r ↦ hasDerivAt_symAmp_of_cos_eq_zero hcos (hsol r)) t
  refine ⟨heq, ?_⟩
  rw [heq, norm_mul]
  have hnorm : ‖Complex.exp (-I * ((ω₀ + J : ℝ) : ℂ) * (t : ℂ))‖ = 1 := by
    have : -I * ((ω₀ + J : ℝ) : ℂ) * (t : ℂ) = (((-(ω₀ + J) * t : ℝ) : ℂ) * I) := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hnorm, mul_one]

/-- Case-1 discrepancy for Eq. `(eq:phases_k0)` (`Manuscript.tex:75–76` vs. `:61, 73, 95`):
`e^{+i φ} σ₁⁺ + e^{-i φ} σ₂⁺ = √2 (cos φ · σ_S⁺ + i sin φ · σ_A⁺)` (`eq:bright_dark_coupling`),
while the printed `eq:phases_k0` signs flip `+i sin φ` to `-i sin φ`, differing at `φ = π / 2`. -/
theorem phase_sign_eq_phases_k0_counterexample (φ : ℝ) :
    let sp1 := qubitPlusOne 1 1; let sp2 := qubitPlusTwo 1 1
    let spS := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (sp1 + sp2)
    let spA := ((1 / Real.sqrt 2 : ℝ) : ℂ) • (sp1 - sp2)
    (Complex.exp (I * (φ : ℂ)) • sp1 + Complex.exp (-I * (φ : ℂ)) • sp2 =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (((Real.cos φ : ℝ) : ℂ) • spS + (I * ((Real.sin φ : ℝ) : ℂ)) • spA)) ∧
    (Complex.exp (-I * (φ : ℂ)) • sp1 + Complex.exp (I * (φ : ℂ)) • sp2 =
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (((Real.cos φ : ℝ) : ℂ) • spS - (I * ((Real.sin φ : ℝ) : ℂ)) • spA)) ∧
    (Complex.exp (-I * ((Real.pi / 2 : ℝ) : ℂ)) • sp1 +
        Complex.exp (I * ((Real.pi / 2 : ℝ) : ℂ)) • sp2 ≠
      ((Real.sqrt 2 : ℝ) : ℂ) •
        (((Real.cos (Real.pi / 2) : ℝ) : ℂ) • spS +
          (I * ((Real.sin (Real.pi / 2) : ℝ) : ℂ)) • spA)) := by
  intro sp1 sp2 spS spA
  have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, mul_one_div_cancel (Real.sqrt_pos.mpr (by norm_num)).ne',
      Complex.ofReal_one]
  have hp (θ : ℝ) : Complex.exp (I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) + I * ((Real.sin θ : ℝ) : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]; simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have hm (θ : ℝ) : Complex.exp (-I * (θ : ℂ)) =
      ((Real.cos θ : ℝ) : ℂ) - I * ((Real.sin θ : ℝ) : ℂ) := by
    have h := hp (-θ); simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at h
    convert h using 1 <;> [congr 1; skip] <;> ring
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [spS, spA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hp, hm]; linear_combination -(((Real.cos φ : ℝ) : ℂ) * (sp1 i j + sp2 i j) +
      I * ((Real.sin φ : ℝ) : ℂ) * (sp1 i j - sp2 i j)) * hs2
  · ext i j
    simp only [spS, spA, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hp, hm]; linear_combination -(((Real.cos φ : ℝ) : ℂ) * (sp1 i j + sp2 i j) -
      I * ((Real.sin φ : ℝ) : ℂ) * (sp1 i j - sp2 i j)) * hs2
  · intro heq; have hval := congrFun (congrFun heq ((1, 0), fun _ ↦ 0)) ((0, 0), fun _ ↦ 0)
    simp only [spS, spA, sp1, sp2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, qubitPlusOne_apply, qubitPlusTwo_apply, bosonCreate_apply, Real.cos_pi_div_two,
      Real.sin_pi_div_two, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, mul_zero, mul_one,
      Fin.isValue, Fin.val_one, Fin.val_zero, one_ne_zero, and_self, false_and, ↓reduceIte,
      add_zero, sub_zero, zero_add, Nat.cast_one, Real.sqrt_one, hm] at hval
    have him := congrArg Complex.im (show (-I : ℂ) = I by linear_combination hval + I * hs2)
    norm_num at him
end
end Papers.arxiv_2508_07046
