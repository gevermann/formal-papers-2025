module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: M. H. M. Rashid, "Certain Upper Bounds on
the A-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications",
arXiv:2507.05398 (v1), https://arxiv.org/abs/2507.05398v1. Original paper copyright (c) 2025
M. H. M. Rashid, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See Papers/arxiv_2507_05398/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SemiHilbert
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Papers.arxiv_2507_05398.UpperBounds

/-!
# Applications to Quantum Harmonic Oscillators and Two-Qubit Spin Systems

This module formalizes Subsections 5.3 and 5.4 of M. H. M. Rashid, *Certain Upper Bounds on the
$A$-Numerical Radius of Operators in Semi-Hilbertian Spaces and Their Applications*
(`arXiv:2507.05398v1`, `MOHD-2.tex`, lines 899–995):

1. **Quantum Harmonic Oscillator on `lp (fun _ : ℕ ↦ ℂ) 2`** (`MOHD-2.tex`, Subsection 5.3, lines
   899–948): We construct the orthonormal Fock basis `fockKet`, the dense finite-particle domain
   `fockDomain`, the annihilation, creation, number, and quadrature operators `annihilationOp`,
   `creationOp`, `numberOp`, and `oscillatorPositionOp` on `fockDomain`, prove `N = a† a` and the
   canonical commutation relation `[a, a†] = I`, prove that `⟨|n⟩, N (a + a†) |n⟩⟩ = 0` for every
   Fock basis state `|n⟩` (including `n = 0` and `n = 1`, refuting the `n = 1` expectation value `2`
   claimed on line 942), and construct explicit normalized `N`-seminorm superpositions showing that
   the `N`-numerical radius of `a + a†` is unbounded on `fockDomain` (exceeding `2` for `n ≥ 15`).
2. **Two-Qubit Spin Systems on `EuclideanSpace ℂ (Fin 4)`** (`MOHD-2.tex`, Subsection 5.4, lines
   950–995): We construct the first-qubit observable `spinXFirstCLM` (`σ_x ⊗ I`), the Heisenberg
   XXZ/XY-with-Zeeman Hamiltonian `twoQubitHamiltonian J B`, and the high-temperature maximally
   mixed density operator `maxMixedDensity = (1 / 4 : ℂ) • 1`. We specialize Theorem 3.1
   (`semiNumericalRadius_pow_four_le_add_mul`) at `α = 1 / 2`, `β = 1`, establish general
   positive-scalar invariance of `deformedOpSeminorm`, `semiNumericalRadius`, and `semiAdjoint`,
   and compute exact high-temperature values (`w_ρ(S) = 1`, `‖S♯_ρ S + S S♯_ρ‖_ρ = 2`,
   `w_ρ(S²) = 1`), showing that Theorem 3.1 holds with equality `1 ≤ 1` while refuting the
   unnormalized values `1 / 2`, `1 / 4`, `0.41`, and `0.5` on lines 976–982 and 994.
-/

public section

namespace Papers.arxiv_2507_05398

open ContinuousLinearMap
open scoped ComplexConjugate ComplexInnerProductSpace InnerProductSpace

/-! ### Subsection 5.3: Quantum Harmonic Oscillator -/

section QuantumHarmonicOscillator

/-- Standard Fock number state `|n⟩` in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
@[expose] noncomputable def fockKet (n : ℕ) : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single 2 n (1 : ℂ)

theorem fockKet_def (n : ℕ) : fockKet n = lp.single 2 n (1 : ℂ) := rfl

@[simp] theorem fockKet_apply (n m : ℕ) : fockKet n m = if m = n then 1 else 0 := by
  simp [fockKet_def, lp.single_apply, Pi.single_apply]

/-- The Fock basis states `{|n⟩}_{n ∈ ℕ}` form an orthonormal family in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem orthonormal_fockKet : Orthonormal ℂ fockKet := by
  refine orthonormal_iff_ite.mpr fun i j ↦ ?_
  rw [fockKet_def, fockKet_def, lp.inner_single_left, lp.single_apply, Pi.single_apply,
    RCLike.inner_apply, map_one, mul_one]

@[simp] theorem norm_fockKet (n : ℕ) : ‖fockKet n‖ = 1 := by
  simp [fockKet_def]

theorem inner_fockKet_self (n : ℕ) : ⟪fockKet n, fockKet n⟫_ℂ = 1 := by
  simp [fockKet_def]

theorem inner_fockKet_ne {n m : ℕ} (h : n ≠ m) : ⟪fockKet n, fockKet m⟫_ℂ = 0 :=
  orthonormal_fockKet.inner_eq_zero h

/-- The finite-particle Fock subspace spanned by `{|n⟩}_{n ∈ ℕ}`. -/
@[expose] noncomputable def fockDomain : Submodule ℂ (lp (fun _ : ℕ ↦ ℂ) 2) :=
  Submodule.span ℂ (Set.range fockKet)

theorem fockDomain_def : fockDomain = Submodule.span ℂ (Set.range fockKet) := rfl

theorem mem_fockDomain_fockKet (n : ℕ) : fockKet n ∈ fockDomain :=
  Submodule.subset_span ⟨n, rfl⟩

/-- The finite-particle Fock domain is dense in `lp (fun _ : ℕ ↦ ℂ) 2`. -/
theorem topologicalClosure_fockDomain : fockDomain.topologicalClosure = ⊤ := by
  have horth : fockDomainᗮ = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    ext n
    have h0 : ⟪x, fockKet n⟫_ℂ = 0 :=
      (Submodule.mem_orthogonal' fockDomain x).mp hx (fockKet n) (mem_fockDomain_fockKet n)
    rw [fockKet_def, lp.inner_single_right, RCLike.inner_apply, one_mul, map_eq_zero] at h0
    rw [h0]
    rfl
  have hcoe : ⇑(HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockKet horth) = fockKet :=
    HilbertBasis.coe_mkOfOrthogonalEqBot orthonormal_fockKet horth
  simpa only [fockDomain_def, hcoe] using
    (HilbertBasis.mkOfOrthogonalEqBot orthonormal_fockKet horth).dense_span

/-- Algebraic basis of `fockDomain` indexed by particle number `n : ℕ`. -/
@[expose] noncomputable def fockBasis : Module.Basis ℕ ℂ fockDomain :=
  Module.Basis.span orthonormal_fockKet.linearIndependent

theorem fockBasis_def :
    fockBasis = Module.Basis.span orthonormal_fockKet.linearIndependent := rfl

@[simp] theorem coe_fockBasis (n : ℕ) :
    ((fockBasis n : fockDomain) : lp (fun _ : ℕ ↦ ℂ) 2) = fockKet n :=
  congrArg Subtype.val (Module.Basis.span_apply orthonormal_fockKet.linearIndependent n)

/-- Bosonic annihilation operator `a` on `fockDomain`. -/
noncomputable def annihilationOp : fockDomain →ₗ[ℂ] fockDomain :=
  fockBasis.constr ℂ fun n ↦
    match n with
    | 0 => 0
    | k + 1 => ((Real.sqrt (k + 1) : ℝ) : ℂ) • fockBasis k

@[simp] theorem annihilationOp_zero : annihilationOp (fockBasis 0) = 0 :=
  fockBasis.constr_basis ℂ _ 0

@[simp] theorem annihilationOp_succ (n : ℕ) :
    annihilationOp (fockBasis (n + 1)) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • fockBasis n :=
  fockBasis.constr_basis ℂ _ (n + 1)

/-- Bosonic creation operator `a†` on `fockDomain`. -/
noncomputable def creationOp : fockDomain →ₗ[ℂ] fockDomain :=
  fockBasis.constr ℂ fun n ↦ ((Real.sqrt (n + 1) : ℝ) : ℂ) • fockBasis (n + 1)

@[simp] theorem creationOp_basis (n : ℕ) :
    creationOp (fockBasis n) = ((Real.sqrt (n + 1) : ℝ) : ℂ) • fockBasis (n + 1) :=
  fockBasis.constr_basis ℂ _ n

/-- Particle number operator `N` on `fockDomain`. -/
noncomputable def numberOp : fockDomain →ₗ[ℂ] fockDomain :=
  fockBasis.constr ℂ fun n ↦ (n : ℂ) • fockBasis n

@[simp] theorem numberOp_basis (n : ℕ) :
    numberOp (fockBasis n) = (n : ℂ) • fockBasis n :=
  fockBasis.constr_basis ℂ _ n

/-- Dimensionless position quadrature operator `a + a†` on `fockDomain`. -/
@[expose] noncomputable def oscillatorPositionOp : fockDomain →ₗ[ℂ] fockDomain :=
  annihilationOp + creationOp

theorem oscillatorPositionOp_def : oscillatorPositionOp = annihilationOp + creationOp := rfl

@[simp] theorem oscillatorPositionOp_apply (ψ : fockDomain) :
    oscillatorPositionOp ψ = annihilationOp ψ + creationOp ψ := rfl

/-- On `fockDomain`, the number operator factors as `N = a† a`. -/
theorem numberOp_eq_creation_comp_annihilation (ψ : fockDomain) :
    numberOp ψ = creationOp (annihilationOp ψ) := by
  change numberOp ψ = (creationOp ∘ₗ annihilationOp) ψ
  refine LinearMap.congr_fun (Module.Basis.ext fockBasis fun n ↦ ?_) ψ
  cases n with
  | zero => simp
  | succ k =>
    simp only [LinearMap.comp_apply, numberOp_basis, annihilationOp_succ, map_smul,
      creationOp_basis, smul_smul, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (by positivity)]
    push_cast
    rfl

/-- Canonical bosonic commutation relation `[a, a†] = I` on `fockDomain`. -/
theorem commutator_annihilation_creation (ψ : fockDomain) :
    annihilationOp (creationOp ψ) - creationOp (annihilationOp ψ) = ψ := by
  change (annihilationOp ∘ₗ creationOp - creationOp ∘ₗ annihilationOp) ψ =
    (LinearMap.id : fockDomain →ₗ[ℂ] fockDomain) ψ
  refine LinearMap.congr_fun (Module.Basis.ext fockBasis fun n ↦ ?_) ψ
  cases n with
  | zero => simp
  | succ k =>
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, creationOp_basis,
      map_smul, annihilationOp_succ, smul_smul, ← Complex.ofReal_mul]
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity), ← sub_smul]
    push_cast
    simp

/-- For every Fock number state `|n⟩`, the `N`-deformed expectation value
`⟪|n⟩, N (a + a†) |n⟩⟫_ℂ` vanishes identically. -/
theorem oscillator_fockKet_expectation_zero (n : ℕ) :
    ⟪fockKet n, (numberOp (oscillatorPositionOp (fockBasis n)) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = 0 := by
  cases n with
  | zero => simp [inner_fockKet_ne (by decide : (0 : ℕ) ≠ 1)]
  | succ k =>
    simp only [oscillatorPositionOp_apply, annihilationOp_succ, creationOp_basis, map_add,
      map_smul, numberOp_basis, Submodule.coe_add, Submodule.coe_smul, coe_fockBasis,
      inner_add_right, inner_smul_right]
    rw [inner_fockKet_ne (by omega : k + 1 ≠ k), inner_fockKet_ne (by omega : k + 1 ≠ k + 2)]
    simp

/-- At the first excited state `|1⟩`, `⟪|1⟩, N (a + a†) |1⟩⟫_ℂ = 0 ≠ 2`, refuting line 942
of `arXiv:2507.05398v1`. -/
theorem oscillator_first_excited_ne_two :
    ⟪fockKet 1, (numberOp (oscillatorPositionOp (fockBasis 1)) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = 0 ∧
      ⟪fockKet 1,
        (numberOp (oscillatorPositionOp (fockBasis 1)) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ ≠ (2 : ℂ) := by
  refine ⟨oscillator_fockKet_expectation_zero 1, ?_⟩
  rw [oscillator_fockKet_expectation_zero 1]
  norm_num

private noncomputable def oscCoeff (k : ℕ) : ℝ :=
  1 / Real.sqrt (2 * ((k : ℝ) + 1))

/-- Normalized `N`-seminorm superposition state
`ψ_n = (2(n + 1))^{-1/2} |n + 1⟩ + (2(n + 2))^{-1/2} |n + 2⟩` in `fockDomain`. -/
noncomputable def oscillatorTestState (n : ℕ) : fockDomain :=
  ((oscCoeff n : ℝ) : ℂ) • fockBasis (n + 1) +
    ((oscCoeff (n + 1) : ℝ) : ℂ) • fockBasis (n + 2)

/-- Every `oscillatorTestState n` has unit `N`-seminorm: `Re ⟪ψ_n, N ψ_n⟫_ℂ = 1`. -/
theorem oscillatorTestState_unit_numberNorm (n : ℕ) :
    RCLike.re ⟪(oscillatorTestState n : lp (fun _ : ℕ ↦ ℂ) 2),
      (numberOp (oscillatorTestState n) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ = 1 := by
  have hnum : (numberOp (oscillatorTestState n) : lp (fun _ : ℕ ↦ ℂ) 2) =
      ((oscCoeff n * ((n : ℝ) + 1) : ℝ) : ℂ) • fockKet (n + 1) +
        ((oscCoeff (n + 1) * ((n : ℝ) + 2) : ℝ) : ℂ) • fockKet (n + 2) := by
    dsimp only [oscillatorTestState]
    simp only [map_add, map_smul, numberOp_basis, Submodule.coe_add, Submodule.coe_smul,
      coe_fockBasis, smul_smul, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    push_cast
    rfl
  have hpsi : (oscillatorTestState n : lp (fun _ : ℕ ↦ ℂ) 2) =
      (oscCoeff n : ℂ) • fockKet (n + 1) + (oscCoeff (n + 1) : ℂ) • fockKet (n + 2) := by
    simp only [oscillatorTestState, Submodule.coe_add, Submodule.coe_smul, coe_fockBasis]
  rw [hpsi, hnum]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    inner_fockKet_self, inner_fockKet_ne (by omega : n + 1 ≠ n + 2),
    inner_fockKet_ne (by omega : n + 2 ≠ n + 1), Complex.conj_ofReal, mul_zero, add_zero, zero_add,
    mul_one, ← Complex.ofReal_mul, ← Complex.ofReal_add]
  rw [show ∀ r : ℝ, RCLike.re (r : ℂ) = r from fun _ ↦ rfl]
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hs1 : oscCoeff n * (oscCoeff n * ((n : ℝ) + 1)) = 1 / 2 := by
    simp only [oscCoeff]
    rw [← mul_assoc, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity)]
    field_simp [hn1.ne']
  have hs2 : oscCoeff (n + 1) * (oscCoeff (n + 1) * ((n : ℝ) + 2)) = 1 / 2 := by
    simp only [oscCoeff, Nat.cast_add, Nat.cast_one]
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    rw [h2, ← mul_assoc, div_mul_div_comm, one_mul, ← sq, Real.sq_sqrt (by positivity)]
    field_simp [hn2.ne']
  linarith

/-- Unboundedness of the `N`-numerical radius of `a + a†` on `fockDomain`:
for every `n : ℕ`, `‖⟪ψ_n, N (a + a†) ψ_n⟫_ℂ‖ ≥ √(n + 2) / 2` (exceeding `2` for `n ≥ 15`). -/
theorem oscillator_superposition_unbounded (n : ℕ) :
    Real.sqrt ((n : ℝ) + 2) / 2 ≤
      ‖⟪(oscillatorTestState n : lp (fun _ : ℕ ↦ ℂ) 2),
        (numberOp (oscillatorPositionOp (oscillatorTestState n)) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ‖ := by
  have hpsi : (oscillatorTestState n : lp (fun _ : ℕ ↦ ℂ) 2) =
      (oscCoeff n : ℂ) • fockKet (n + 1) + (oscCoeff (n + 1) : ℂ) • fockKet (n + 2) := by
    simp only [oscillatorTestState, Submodule.coe_add, Submodule.coe_smul, coe_fockBasis]
  have hop : (numberOp (oscillatorPositionOp (oscillatorTestState n)) : lp (fun _ : ℕ ↦ ℂ) 2) =
      ((oscCoeff n * Real.sqrt ((n : ℝ) + 1) * (n : ℝ) : ℝ) : ℂ) • fockKet n +
        ((oscCoeff (n + 1) * Real.sqrt ((n : ℝ) + 2) * ((n : ℝ) + 1) : ℝ) : ℂ) •
          fockKet (n + 1) +
        ((oscCoeff n * Real.sqrt ((n : ℝ) + 2) * ((n : ℝ) + 2) : ℝ) : ℂ) • fockKet (n + 2) +
        ((oscCoeff (n + 1) * Real.sqrt ((n : ℝ) + 3) * ((n : ℝ) + 3) : ℝ) : ℂ) •
          fockKet (n + 3) := by
    dsimp only [oscillatorTestState]
    simp only [oscillatorPositionOp_apply, map_add, map_smul, annihilationOp_succ, creationOp_basis,
      numberOp_basis, Submodule.coe_add, Submodule.coe_smul, coe_fockBasis, smul_smul,
      Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
    have h2 : (n : ℝ) + 1 + 1 = (n : ℝ) + 2 := by ring
    have h3 : (n : ℝ) + 2 + 1 = (n : ℝ) + 3 := by ring
    rw [h2, h3]
    module
  have hinner :
      ⟪(oscillatorTestState n : lp (fun _ : ℕ ↦ ℂ) 2),
        (numberOp (oscillatorPositionOp (oscillatorTestState n)) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ =
        ((oscCoeff n * oscCoeff (n + 1) * Real.sqrt ((n : ℝ) + 2) *
          (2 * (n : ℝ) + 3) : ℝ) : ℂ) := by
    rw [hpsi, hop]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    rw [inner_fockKet_ne (by omega : n + 1 ≠ n), inner_fockKet_self,
      inner_fockKet_ne (by omega : n + 1 ≠ n + 2), inner_fockKet_ne (by omega : n + 1 ≠ n + 3),
      inner_fockKet_ne (by omega : n + 2 ≠ n), inner_fockKet_ne (by omega : n + 2 ≠ n + 1),
      inner_fockKet_self, inner_fockKet_ne (by omega : n + 2 ≠ n + 3)]
    simp only [mul_zero, zero_add, add_zero, mul_one, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  have hval_nonneg :
      0 ≤ oscCoeff n * oscCoeff (n + 1) * Real.sqrt ((n : ℝ) + 2) * (2 * (n : ℝ) + 3) := by
    dsimp only [oscCoeff]; positivity
  rw [hinner, Complex.norm_real, Real.norm_of_nonneg hval_nonneg]
  set d₁ : ℝ := Real.sqrt (2 * ((n : ℝ) + 1))
  set d₂ : ℝ := Real.sqrt (2 * ((n : ℝ) + 2))
  have hd₁ : 0 < d₁ := Real.sqrt_pos.mpr (by positivity)
  have hd₂ : 0 < d₂ := Real.sqrt_pos.mpr (by positivity)
  have hprod : d₁ * d₂ ≤ 2 * (2 * (n : ℝ) + 3) := by
    have hsq : (d₁ * d₂) ^ 2 ≤ (2 * (2 * (n : ℝ) + 3)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      nlinarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hmul : Real.sqrt ((n : ℝ) + 2) * (d₁ * d₂) ≤
      Real.sqrt ((n : ℝ) + 2) * (2 * (2 * (n : ℝ) + 3)) :=
    mul_le_mul_of_nonneg_left hprod (Real.sqrt_nonneg _)
  have hden : 0 < 2 * d₁ * d₂ := by positivity
  refine le_of_mul_le_mul_right ?_ hden
  calc Real.sqrt ((n : ℝ) + 2) / 2 * (2 * d₁ * d₂)
      = Real.sqrt ((n : ℝ) + 2) * (d₁ * d₂) := by ring
    _ ≤ Real.sqrt ((n : ℝ) + 2) * (2 * (2 * (n : ℝ) + 3)) := hmul
    _ = (oscCoeff n * oscCoeff (n + 1) * Real.sqrt ((n : ℝ) + 2) * (2 * (n : ℝ) + 3)) *
          (2 * d₁ * d₂) := by
        have hc1 : oscCoeff n = 1 / d₁ := rfl
        have hc2 : oscCoeff (n + 1) = 1 / d₂ := by
          simp only [oscCoeff, d₂, Nat.cast_add, Nat.cast_one]; ring_nf
        rw [hc1, hc2]
        field_simp [hd₁.ne', hd₂.ne']

/-- For every `n ≥ 15`, `‖⟪ψ_n, N (a + a†) ψ_n⟫_ℂ‖ > 2` on the unit `N`-seminorm state `ψ_n`. -/
theorem oscillator_superposition_gt_two {n : ℕ} (hn : 15 ≤ n) :
    (2 : ℝ) <
      ‖⟪(oscillatorTestState n : lp (fun _ : ℕ ↦ ℂ) 2),
        (numberOp (oscillatorPositionOp (oscillatorTestState n)) : lp (fun _ : ℕ ↦ ℂ) 2)⟫_ℂ‖ := by
  have hlt : (2 : ℝ) < Real.sqrt ((n : ℝ) + 2) / 2 := by
    have h17 : (16 : ℝ) < (n : ℝ) + 2 := by exact_mod_cast (by omega : 16 < n + 2)
    have h4 : (4 : ℝ) < Real.sqrt ((n : ℝ) + 2) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
    linarith
  exact hlt.trans_le (oscillator_superposition_unbounded n)

end QuantumHarmonicOscillator

/-! ### Subsection 5.4: Two-Qubit Spin Systems -/

section TwoQubitSpinSystems

private def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
private def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
private def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private def twoQubitKron (A B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j ↦
    A ⟨i.val / 2, Nat.div_lt_of_lt_mul i.isLt⟩ ⟨j.val / 2, Nat.div_lt_of_lt_mul j.isLt⟩ *
      B ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩ ⟨j.val % 2, Nat.mod_lt _ (by decide)⟩

/-- First-qubit Pauli-X observable `S = σ_x ⊗ I` on `EuclideanSpace ℂ (Fin 4)`. -/
noncomputable def spinXFirstCLM :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (twoQubitKron pauliXMat 1)

@[simp] theorem spinXFirstCLM_apply_zero (x : EuclideanSpace ℂ (Fin 4)) :
    spinXFirstCLM x 0 = x 2 := by
  simp [spinXFirstCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, twoQubitKron, pauliXMat, Matrix.one_apply]

@[simp] theorem spinXFirstCLM_apply_one (x : EuclideanSpace ℂ (Fin 4)) :
    spinXFirstCLM x 1 = x 3 := by
  simp [spinXFirstCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, twoQubitKron, pauliXMat, Matrix.one_apply]

@[simp] theorem spinXFirstCLM_apply_two (x : EuclideanSpace ℂ (Fin 4)) :
    spinXFirstCLM x 2 = x 0 := by
  simp [spinXFirstCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, twoQubitKron, pauliXMat, Matrix.one_apply]

@[simp] theorem spinXFirstCLM_apply_three (x : EuclideanSpace ℂ (Fin 4)) :
    spinXFirstCLM x 3 = x 1 := by
  simp [spinXFirstCLM, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Fin.sum_univ_four, twoQubitKron, pauliXMat, Matrix.one_apply]

/-- Two-qubit spin Hamiltonian matrix
`H = J(σ_x ⊗ σ_x + σ_y ⊗ σ_y) + B(σ_z ⊗ I + I ⊗ σ_z)` on `Fin 4`. -/
noncomputable def twoQubitHamiltonianMat (J B : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  (J : ℂ) • (twoQubitKron pauliXMat pauliXMat + twoQubitKron pauliYMat pauliYMat) +
    (B : ℂ) • (twoQubitKron pauliZMat 1 + twoQubitKron 1 pauliZMat)

/-- Two-qubit spin Hamiltonian
`H = J(σ_x ⊗ σ_x + σ_y ⊗ σ_y) + B(σ_z ⊗ I + I ⊗ σ_z)` on `EuclideanSpace ℂ (Fin 4)`. -/
noncomputable def twoQubitHamiltonian (J B : ℝ) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) (twoQubitHamiltonianMat J B)

/-- Unnormalized Gibbs operator `exp(-β H)` for the two-qubit spin Hamiltonian
`H = twoQubitHamiltonian J B`. -/
@[expose] noncomputable def thermalGibbsOp (β J B : ℝ) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  NormedSpace.exp (((-β : ℝ) : ℂ) • twoQubitHamiltonian J B)

theorem thermalGibbsOp_def (β J B : ℝ) :
    thermalGibbsOp β J B = NormedSpace.exp (((-β : ℝ) : ℂ) • twoQubitHamiltonian J B) := rfl

/-- Partition function `Z(β, J, B) = tr(exp(-β H))` computed in the standard basis of
`EuclideanSpace ℂ (Fin 4)`. -/
@[expose] noncomputable def thermalPartitionFn (β J B : ℝ) : ℝ :=
  ∑ i : Fin 4, RCLike.re
    ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
      thermalGibbsOp β J B (EuclideanSpace.single i (1 : ℂ))⟫_ℂ

theorem thermalPartitionFn_def (β J B : ℝ) :
    thermalPartitionFn β J B =
      ∑ i : Fin 4, RCLike.re
        ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
          thermalGibbsOp β J B (EuclideanSpace.single i (1 : ℂ))⟫_ℂ :=
  rfl

/-- Thermal equilibrium density operator `ρ(β, J, B) = exp(-β H) / tr(exp(-β H))` on
`EuclideanSpace ℂ (Fin 4)`. -/
@[expose] noncomputable def thermalDensity (β J B : ℝ) :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  (((thermalPartitionFn β J B : ℝ)⁻¹ : ℝ) : ℂ) • thermalGibbsOp β J B

theorem thermalDensity_def (β J B : ℝ) :
    thermalDensity β J B =
      (((thermalPartitionFn β J B : ℝ)⁻¹ : ℝ) : ℂ) • thermalGibbsOp β J B := rfl

/-- Maximally mixed two-qubit thermal density operator `ρ = (1 / 4) I` at infinite temperature. -/
@[expose] noncomputable def maxMixedDensity :
    EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) :=
  ((1 / 4 : ℝ) : ℂ) • 1

theorem maxMixedDensity_def :
    maxMixedDensity =
      ((1 / 4 : ℝ) : ℂ) • (1 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) := rfl

/-- `spinXFirstCLM` (`σ_x ⊗ I`) is self-adjoint on `EuclideanSpace ℂ (Fin 4)`. -/
theorem isSelfAdjoint_spinXFirstCLM : IsSelfAdjoint spinXFirstCLM := by
  dsimp only [spinXFirstCLM]
  rw [IsSelfAdjoint, ← map_star]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, twoQubitKron, pauliXMat, Matrix.one_apply]

/-- `spinXFirstCLM` is an involution: `(σ_x ⊗ I)² = I`. -/
theorem spinXFirstCLM_sq : spinXFirstCLM ^ 2 = 1 := by
  dsimp only [spinXFirstCLM]
  have h1 : Matrix.toEuclideanCLM (n := Fin 4) (𝕜 := ℂ) 1 = 1 := map_one _
  rw [← map_pow, ← h1]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sq, twoQubitKron, pauliXMat, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]

/-- `twoQubitHamiltonian J B` is self-adjoint for all real `J, B : ℝ`. -/
theorem isSelfAdjoint_twoQubitHamiltonian (J B : ℝ) :
    IsSelfAdjoint (twoQubitHamiltonian J B) := by
  dsimp only [twoQubitHamiltonian, twoQubitHamiltonianMat]
  rw [IsSelfAdjoint, ← map_star]
  congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.star_apply, twoQubitKron, pauliXMat, pauliYMat, pauliZMat, Matrix.one_apply]

private lemma thermalGibbsOp_eq_star_mul_self (β J B : ℝ) :
    let X := NormedSpace.exp (((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B)
    thermalGibbsOp β J B = star X * X := by
  intro X
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hK_sa : IsSelfAdjoint (((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      (isSelfAdjoint_twoQubitHamiltonian J B).star_eq]
  have hstar : star X = X := by
    dsimp only [X]
    rw [NormedSpace.star_exp, hK_sa.star_eq]
  have hsum : ((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B +
      ((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B =
      ((-β : ℝ) : ℂ) • twoQubitHamiltonian J B := by
    rw [← add_smul (((-β / 2 : ℝ) : ℂ)) (((-β / 2 : ℝ) : ℂ)) (twoQubitHamiltonian J B)]
    congr 1
    push_cast
    ring
  rw [hstar, thermalGibbsOp_def, ← hsum, NormedSpace.exp_add_of_commute (Commute.refl _)]

/-- The unnormalized Gibbs operator `exp(-β H)` is positive (`0 ≤ thermalGibbsOp β J B`) for all
real `β, J, B`. -/
theorem nonneg_thermalGibbsOp (β J B : ℝ) : 0 ≤ thermalGibbsOp β J B := by
  rw [thermalGibbsOp_eq_star_mul_self β J B]
  exact star_mul_self_nonneg _

private lemma thermalGibbsOp_mul_inv (β J B : ℝ) :
    thermalGibbsOp β J B * NormedSpace.exp (((β : ℝ) : ℂ) • twoQubitHamiltonian J B) = 1 := by
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  rw [thermalGibbsOp_def]
  have hcomm : Commute (((-β : ℝ) : ℂ) • twoQubitHamiltonian J B)
      (((β : ℝ) : ℂ) • twoQubitHamiltonian J B) :=
    ((Commute.refl (twoQubitHamiltonian J B)).smul_left _).smul_right _
  have h0 : ((-β : ℝ) : ℂ) • twoQubitHamiltonian J B +
      ((β : ℝ) : ℂ) • twoQubitHamiltonian J B = 0 := by
    have hs : ((-β : ℝ) : ℂ) + ((β : ℝ) : ℂ) = 0 := by push_cast; ring
    rw [← add_smul (((-β : ℝ) : ℂ)) ((β : ℝ) : ℂ) (twoQubitHamiltonian J B), hs, zero_smul]
  rw [← NormedSpace.exp_add_of_commute hcomm, h0, NormedSpace.exp_zero]

/-- The partition function `tr(exp(-β H))` is strictly positive for all `β, J, B : ℝ`. -/
theorem thermalPartitionFn_pos (β J B : ℝ) : 0 < thermalPartitionFn β J B := by
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  set X := NormedSpace.exp (((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B)
  have hfactor : thermalGibbsOp β J B = star X * X := thermalGibbsOp_eq_star_mul_self β J B
  have hterm_eq : ∀ i : Fin 4,
      RCLike.re ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
        thermalGibbsOp β J B (EuclideanSpace.single i (1 : ℂ))⟫_ℂ =
        ‖X (EuclideanSpace.single i (1 : ℂ))‖ ^ 2 := fun i ↦ by
    rw [hfactor, mul_def, comp_apply, star_eq_adjoint, adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [thermalPartitionFn_def]
  simp_rw [hterm_eq]
  have hXinv : NormedSpace.exp (((β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B) * X = 1 := by
    dsimp only [X]
    have hcomm : Commute (((β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B)
        (((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B) :=
      ((Commute.refl (twoQubitHamiltonian J B)).smul_left _).smul_right _
    have h0 : ((β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B +
        ((-β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B = 0 := by
      have hs : ((β / 2 : ℝ) : ℂ) + ((-β / 2 : ℝ) : ℂ) = 0 := by push_cast; ring
      rw [← add_smul (((β / 2 : ℝ) : ℂ)) (((-β / 2 : ℝ) : ℂ)) (twoQubitHamiltonian J B), hs,
        zero_smul]
    rw [← NormedSpace.exp_add_of_commute hcomm, h0, NormedSpace.exp_zero]
  let e₀ : EuclideanSpace ℂ (Fin 4) := EuclideanSpace.single 0 (1 : ℂ)
  have hXe0_ne : X e₀ ≠ 0 := fun h0 ↦ by
    have h1 := congrArg
      (fun v : EuclideanSpace ℂ (Fin 4) ↦
        (NormedSpace.exp (((β / 2 : ℝ) : ℂ) • twoQubitHamiltonian J B)) v) h0
    rw [map_zero, ← comp_apply, ← mul_def, hXinv, one_apply_eq_self] at h1
    have hcoord := congrArg (fun v : EuclideanSpace ℂ (Fin 4) ↦ v 0) h1
    simp [e₀] at hcoord
  have h0_pos : 0 < ‖X e₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hXe0_ne)
  exact lt_of_lt_of_le h0_pos
    (Finset.single_le_sum (fun i _ ↦ sq_nonneg ‖X (EuclideanSpace.single i (1 : ℂ))‖)
      (Finset.mem_univ (0 : Fin 4)))

/-- The thermal equilibrium density operator `ρ(β, J, B) = exp(-β H) / tr(exp(-β H))` is
positive semidefinite (`0 ≤ thermalDensity β J B`) for all `β, J, B : ℝ`. -/
theorem nonneg_thermalDensity (β J B : ℝ) : 0 ≤ thermalDensity β J B := by
  rw [thermalDensity_def]
  have hinv_pos : 0 < (thermalPartitionFn β J B)⁻¹ := inv_pos.mpr (thermalPartitionFn_pos β J B)
  have hnonneg := nonneg_thermalGibbsOp β J B
  rw [nonneg_iff_isPositive, isPositive_def'] at hnonneg ⊢
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, hnonneg.1.star_eq]
  · rw [reApplyInnerSelf, smul_apply, inner_smul_left, Complex.conj_ofReal,
      show RCLike.re ((((thermalPartitionFn β J B)⁻¹ : ℝ) : ℂ) *
        ⟪thermalGibbsOp β J B x, x⟫_ℂ) =
        (thermalPartitionFn β J B)⁻¹ * RCLike.re ⟪thermalGibbsOp β J B x, x⟫_ℂ from
        RCLike.re_ofReal_mul _ _]
    exact mul_nonneg hinv_pos.le (hnonneg.2 x)

/-- Every bounded operator `T` on `EuclideanSpace ℂ (Fin 4)` admits a `thermalDensity β J B`-adjoint
for all `β, J, B : ℝ`. -/
theorem hasSemiAdjoint_thermalDensity (β J B : ℝ)
    (T : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :
    (thermalDensity β J B).HasSemiAdjoint T := by
  have hZ_pos : 0 < thermalPartitionFn β J B := thermalPartitionFn_pos β J B
  rw [hasSemiAdjoint_def]
  rintro _ ⟨x, rfl⟩
  refine ⟨((thermalPartitionFn β J B : ℝ) : ℂ) •
      NormedSpace.exp (((β : ℝ) : ℂ) • twoQubitHamiltonian J B)
      (T.adjoint (thermalDensity β J B x)), ?_⟩
  simp only [coe_coe, comp_apply]
  rw [thermalDensity_def, smul_apply, map_smul, smul_smul, ← Complex.ofReal_mul,
    inv_mul_cancel₀ hZ_pos.ne', Complex.ofReal_one, one_smul,
    ← comp_apply, ← mul_def, thermalGibbsOp_mul_inv β J B, one_apply_eq_self]

/-- At infinite temperature (`β = 0`), `thermalDensity 0 J B` equals
`maxMixedDensity = (1 / 4) I`. -/
theorem thermalDensity_zero (J B : ℝ) : thermalDensity 0 J B = maxMixedDensity := by
  have hg0 : thermalGibbsOp 0 J B = 1 := by
    have h0 : (((-(0 : ℝ) : ℝ) : ℂ) • twoQubitHamiltonian J B) = 0 := by ext v; simp
    rw [thermalGibbsOp_def, h0, NormedSpace.exp_zero]
  have hp0 : thermalPartitionFn 0 J B = 4 := by
    rw [thermalPartitionFn_def, hg0, Fin.sum_univ_four]
    simp only [one_apply_eq_self, EuclideanSpace.inner_single_right, PiLp.single_apply,
      Fin.isValue, ↓reduceIte, RCLike.re_to_complex]
    norm_num
  rw [thermalDensity_def, hg0, hp0, maxMixedDensity_def]
  norm_num

/-- High-temperature limit (`β → 0`): `thermalDensity β J B` converges to `maxMixedDensity` in
operator norm for all `J, B : ℝ`. -/
theorem tendsto_thermalDensity_zero (J B : ℝ) :
    Filter.Tendsto (fun β : ℝ ↦ thermalDensity β J B) (nhds 0) (nhds maxMixedDensity) := by
  let _ : NormedAlgebra ℚ (EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) :=
    NormedAlgebra.restrictScalars ℚ ℝ _
  have hgibbs : Filter.Tendsto (fun β : ℝ ↦ thermalGibbsOp β J B) (nhds 0) (nhds 1) := by
    have hcont : Continuous (fun β : ℝ ↦
        NormedSpace.exp (((-β : ℝ) : ℂ) • twoQubitHamiltonian J B)) :=
      NormedSpace.exp_continuous.comp
        ((Complex.continuous_ofReal.comp continuous_neg).smul continuous_const)
    have h0 : NormedSpace.exp (((-(0 : ℝ) : ℝ) : ℂ) • twoQubitHamiltonian J B) = 1 := by
      have hz : (((-(0 : ℝ) : ℝ) : ℂ) • twoQubitHamiltonian J B) = 0 := by ext v; simp
      rw [hz, NormedSpace.exp_zero]
    simpa only [thermalGibbsOp_def, h0] using hcont.tendsto 0
  have hcoord : ∀ i : Fin 4, Filter.Tendsto
      (fun β : ℝ ↦ RCLike.re
        ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
          thermalGibbsOp β J B (EuclideanSpace.single i (1 : ℂ))⟫_ℂ)
      (nhds 0) (nhds 1) := fun i ↦ by
    have hi : Continuous (fun L : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4) ↦
        RCLike.re ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
          L (EuclideanSpace.single i (1 : ℂ))⟫_ℂ) :=
      Complex.continuous_re.comp
        (continuous_const.inner (continuous_id.clm_apply continuous_const))
    have h1 : RCLike.re ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
        (1 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4))
          (EuclideanSpace.single i (1 : ℂ))⟫_ℂ = 1 := by
      simp
    simpa only [Function.comp_def, h1] using (hi.tendsto 1).comp hgibbs
  have hpart : Filter.Tendsto (fun β : ℝ ↦ thermalPartitionFn β J B) (nhds 0) (nhds 4) := by
    have hsum : Filter.Tendsto
        (fun β : ℝ ↦ ∑ i : Fin 4, RCLike.re
          ⟪(EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin 4)),
            thermalGibbsOp β J B (EuclideanSpace.single i (1 : ℂ))⟫_ℂ)
        (nhds 0) (nhds ((1 : ℝ) + 1 + 1 + 1)) := by
      simp_rw [Fin.sum_univ_four]
      exact (((hcoord 0).add (hcoord 1)).add (hcoord 2)).add (hcoord 3)
    have h4 : (1 : ℝ) + 1 + 1 + 1 = 4 := by norm_num
    simpa only [thermalPartitionFn_def, h4] using hsum
  have hinv : Filter.Tendsto
      (fun β : ℝ ↦ (((thermalPartitionFn β J B : ℝ)⁻¹ : ℝ) : ℂ))
      (nhds 0) (nhds ((1 / 4 : ℝ) : ℂ)) := by
    have h1 := Complex.continuous_ofReal.continuousAt.tendsto.comp
      (hpart.inv₀ (by norm_num : (4 : ℝ) ≠ 0))
    have hinv4 : (((4 : ℝ)⁻¹ : ℝ) : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    simpa only [Function.comp_def, hinv4] using h1
  simpa only [thermalDensity_def, maxMixedDensity_def] using hinv.smul hgibbs

/-- Specialization of Theorem 3.1 (`semiNumericalRadius_pow_four_le_add_mul`) at `α = 1 / 2`,
`β = 1` to `spinXFirstCLM` (`MOHD-2.tex`, line 969). -/
theorem semiNumericalRadius_pow_four_spinXFirst_le
    {ρ : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)}
    (hρ : 0 ≤ ρ) (hS : ρ.HasSemiAdjoint spinXFirstCLM) :
    ρ.semiNumericalRadius spinXFirstCLM ^ 4 ≤
      (19 / 128) * ρ.deformedOpSeminorm
        (ρ.semiAdjoint spinXFirstCLM ∘L spinXFirstCLM +
          spinXFirstCLM ∘L ρ.semiAdjoint spinXFirstCLM) ^ 2 +
      (13 / 64) * ρ.deformedOpSeminorm
        (ρ.semiAdjoint spinXFirstCLM ∘L spinXFirstCLM +
          spinXFirstCLM ∘L ρ.semiAdjoint spinXFirstCLM) *
        ρ.semiNumericalRadius (spinXFirstCLM ^ 2) := by
  have h := semiNumericalRadius_pow_four_le_add_mul hρ hS (α := 1 / 2) (β := 1)
    (by norm_num) (by norm_num)
  have hc1 : ((2 * (1 : ℝ) + 1) * (1 + (1 / 2 : ℝ) ^ 2) + 2 * (1 / 2 : ℝ)) /
      (16 * (1 + (1 : ℝ))) = 19 / 128 := by norm_num
  have hc2 : (1 - (1 / 2 : ℝ)) * (2 + (1 + (1 / 2 : ℝ)) * (1 + 2 * (1 : ℝ))) /
      (8 * (1 + (1 : ℝ))) = 13 / 64 := by norm_num
  rwa [hc1, hc2] at h

section PositiveScalarInvariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma nonneg_pos_smul_one [CompleteSpace H] {c : ℝ} (hc : 0 ≤ c) :
    0 ≤ ((c : ℂ) • (1 : H →L[ℂ] H)) := by
  rw [nonneg_iff_isPositive, isPositive_def']
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal, star_one]
  · simp only [reApplyInnerSelf, smul_apply, one_apply_eq_self, inner_smul_left,
      Complex.conj_ofReal, inner_self_eq_norm_sq_to_K]
    rw [show (RCLike.ofReal ‖x‖ : ℂ) = ((‖x‖ : ℝ) : ℂ) from rfl,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      show ∀ r : ℝ, RCLike.re (r : ℂ) = r from fun _ ↦ rfl]
    exact mul_nonneg hc (sq_nonneg _)

private lemma hasSemiAdjoint_pos_smul_one [CompleteSpace H] (c : ℝ) (T : H →L[ℂ] H) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).HasSemiAdjoint T := by
  rintro _ ⟨x, rfl⟩
  exact ⟨T.adjoint x, by simp⟩

private lemma deformedNorm_pos_smul_one {c : ℝ} (hc : 0 ≤ c) (x : H) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).deformedNorm x = Real.sqrt c * ‖x‖ := by
  rw [deformedNorm_def, deformedInner_apply, smul_apply, one_apply_eq_self,
    inner_smul_right, inner_self_eq_norm_sq_to_K,
    show (RCLike.ofReal ‖x‖ : ℂ) = ((‖x‖ : ℝ) : ℂ) from rfl,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    show ∀ r : ℝ, RCLike.re (r : ℂ) = r from fun _ ↦ rfl,
    Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg x)]

/-- Scale invariance of `deformedOpSeminorm` under positive scalar multiples of the identity:
`‖T‖_{c I} = ‖T‖` for all `c > 0`. -/
theorem deformedOpSeminorm_pos_smul_one {c : ℝ} (hc : 0 < c) (T : H →L[ℂ] H) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).deformedOpSeminorm T = ‖T‖ := by
  set A : H →L[ℂ] H := (c : ℂ) • (1 : H →L[ℂ] H)
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hmem : ‖T‖ ∈ { C : ℝ | 0 ≤ C ∧ ∀ x : H, A.deformedNorm (T x) ≤ C * A.deformedNorm x } :=
    ⟨norm_nonneg T, fun x ↦ by
      rw [deformedNorm_pos_smul_one hc.le, deformedNorm_pos_smul_one hc.le]
      calc Real.sqrt c * ‖T x‖ ≤ Real.sqrt c * (‖T‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (T.le_opNorm x) hs.le
        _ = ‖T‖ * (Real.sqrt c * ‖x‖) := by ring⟩
  refine le_antisymm (csInf_le ⟨0, fun _ hC ↦ hC.1⟩ hmem)
    (le_csInf ⟨‖T‖, hmem⟩ fun C ⟨hC0, hC⟩ ↦ T.opNorm_le_bound hC0 fun x ↦ ?_)
  have hx := hC x
  rw [deformedNorm_pos_smul_one hc.le, deformedNorm_pos_smul_one hc.le,
    show C * (Real.sqrt c * ‖x‖) = Real.sqrt c * (C * ‖x‖) by ring] at hx
  exact (mul_le_mul_iff_right₀ hs).mp hx

/-- Scale invariance of `semiNumericalRadius` under positive scalar multiples of the identity:
`w_{c I}(T) = w(T)` for all `c > 0`. -/
theorem semiNumericalRadius_pos_smul_one {c : ℝ} (hc : 0 < c) (T : H →L[ℂ] H) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).semiNumericalRadius T = T.numericalRadius := by
  set A : H →L[ℂ] H := (c : ℂ) • (1 : H →L[ℂ] H)
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hrange : A.semiNumericalRange T = T.numericalRange := by
    ext z
    simp only [mem_semiNumericalRange_iff, mem_numericalRange_iff]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [deformedNorm_pos_smul_one hc.le] at hx
      refine ⟨(Real.sqrt c : ℂ) • x,
        by rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.le], ?_⟩
      simp only [A, smul_apply, one_apply_eq_self, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← sq]
      rw [← Complex.ofReal_pow, Real.sq_sqrt hc.le]
    · rintro ⟨u, hu, rfl⟩
      refine ⟨(((Real.sqrt c)⁻¹ : ℝ) : ℂ) • u, ?_, ?_⟩
      · rw [deformedNorm_pos_smul_one hc.le, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr hs.le), hu, mul_one, mul_inv_cancel₀ hs.ne']
      · simp only [A, smul_apply, one_apply_eq_self, map_smul, inner_smul_left,
          inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul]
        have hsq : (Real.sqrt c)⁻¹ * c * (Real.sqrt c)⁻¹ = 1 := by
          have hmul : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
          field_simp [hs.ne']; nlinarith
        rw [hsq, Complex.ofReal_one, one_mul]
  rw [semiNumericalRadius_def, hrange, numericalRadius_def]

/-- Scale invariance of `semiAdjoint` under positive scalar multiples of the identity:
`T^{\sharp_{c I}} = T†` for all `c > 0`. -/
theorem semiAdjoint_pos_smul_one [CompleteSpace H] {c : ℝ} (hc : 0 < c) (T : H →L[ℂ] H) :
    ((c : ℂ) • (1 : H →L[ℂ] H)).semiAdjoint T = T.adjoint := by
  set A : H →L[ℂ] H := (c : ℂ) • (1 : H →L[ℂ] H)
  refine ((eq_rightFactorThru_iff (hasSemiAdjoint_pos_smul_one c T)).mpr ⟨?_, ?_⟩).symm
  · ext x; simp
  · rintro _ ⟨x, rfl⟩
    refine (Submodule.mem_orthogonal' _ _).mpr fun y hy ↦ ?_
    have hy0 : y = 0 := by
      have hAy := congrArg (fun v : H ↦ (((c : ℂ)⁻¹)) • v) (hy : A y = 0)
      simpa [A, smul_smul, hc.ne'] using hAy
    rw [hy0, inner_zero_right]

end PositiveScalarInvariance

/-- `maxMixedDensity = (1 / 4) I` is positive semidefinite. -/
theorem nonneg_maxMixedDensity : 0 ≤ maxMixedDensity :=
  nonneg_pos_smul_one (by norm_num)

/-- `spinXFirstCLM` admits a `maxMixedDensity`-adjoint. -/
theorem hasSemiAdjoint_maxMixedDensity_spinXFirst :
    maxMixedDensity.HasSemiAdjoint spinXFirstCLM :=
  hasSemiAdjoint_pos_smul_one (1 / 4) spinXFirstCLM

/-- At `ρ = (1 / 4) I`, `(σ_x ⊗ I)^{\sharp_ρ} = σ_x ⊗ I` (`MOHD-2.tex`, line 975). -/
theorem semiAdjoint_maxMixedDensity_spinXFirst :
    maxMixedDensity.semiAdjoint spinXFirstCLM = spinXFirstCLM := by
  rw [maxMixedDensity_def, semiAdjoint_pos_smul_one (by norm_num),
    isSelfAdjoint_spinXFirstCLM.adjoint_eq]

private lemma opNorm_spinXFirstCLM : ‖spinXFirstCLM‖ = 1 := by
  have hsq : ‖spinXFirstCLM‖ * ‖spinXFirstCLM‖ = 1 := by
    rw [← norm_adjoint_comp_self spinXFirstCLM, isSelfAdjoint_spinXFirstCLM.adjoint_eq,
      ← mul_def, ← sq, spinXFirstCLM_sq, norm_one]
  nlinarith [norm_nonneg spinXFirstCLM]

/-- Exact high-temperature Gram seminorm `‖S^{\sharp_ρ} S + S S^{\sharp_ρ}‖_ρ = 2 ≠ 1 / 2`
(`MOHD-2.tex`, line 976). -/
theorem deformedOpSeminorm_maxMixedDensity_spinXFirst_gram :
    maxMixedDensity.deformedOpSeminorm
      (maxMixedDensity.semiAdjoint spinXFirstCLM ∘L spinXFirstCLM +
        spinXFirstCLM ∘L maxMixedDensity.semiAdjoint spinXFirstCLM) = 2 := by
  rw [semiAdjoint_maxMixedDensity_spinXFirst, ← mul_def, ← sq, spinXFirstCLM_sq,
    show (1 : EuclideanSpace ℂ (Fin 4) →L[ℂ] EuclideanSpace ℂ (Fin 4)) + 1 = (2 : ℂ) • 1 by
      ext x; simp [two_smul],
    maxMixedDensity_def, deformedOpSeminorm_pos_smul_one (by norm_num), norm_smul, norm_one,
    mul_one]
  norm_num

theorem deformedOpSeminorm_maxMixedDensity_spinXFirst_gram_ne :
    maxMixedDensity.deformedOpSeminorm
      (maxMixedDensity.semiAdjoint spinXFirstCLM ∘L spinXFirstCLM +
        spinXFirstCLM ∘L maxMixedDensity.semiAdjoint spinXFirstCLM) ≠ 1 / 2 := by
  rw [deformedOpSeminorm_maxMixedDensity_spinXFirst_gram]; norm_num

/-- Exact high-temperature squared observable numerical radius `w_ρ(S²) = 1 ≠ 1 / 4`
(`MOHD-2.tex`, line 977). -/
theorem semiNumericalRadius_maxMixedDensity_spinXFirst_sq :
    maxMixedDensity.semiNumericalRadius (spinXFirstCLM ^ 2) = 1 := by
  rw [spinXFirstCLM_sq, maxMixedDensity_def, semiNumericalRadius_pos_smul_one (by norm_num),
    numericalRadius_one]

theorem semiNumericalRadius_maxMixedDensity_spinXFirst_sq_ne :
    maxMixedDensity.semiNumericalRadius (spinXFirstCLM ^ 2) ≠ 1 / 4 := by
  rw [semiNumericalRadius_maxMixedDensity_spinXFirst_sq]; norm_num

/-- Exact high-temperature numerical radius `w_ρ(σ_x ⊗ I) = 1`, with Theorem 3.1 holding with
equality `1^4 ≤ (19 / 128) · 2^2 + (13 / 64) · 2 · 1 = 1` and refuting lines 982 and 994. -/
theorem semiNumericalRadius_maxMixedDensity_spinXFirst :
    maxMixedDensity.semiNumericalRadius spinXFirstCLM = 1 := by
  rw [maxMixedDensity_def, semiNumericalRadius_pos_smul_one (by norm_num),
    isSelfAdjoint_spinXFirstCLM.numericalRadius_eq_opNorm, opNorm_spinXFirstCLM]

theorem not_semiNumericalRadius_maxMixedDensity_spinXFirst_le_paper :
    ¬ (maxMixedDensity.semiNumericalRadius spinXFirstCLM ≤ (41 / 100 : ℝ)) := by
  rw [semiNumericalRadius_maxMixedDensity_spinXFirst]; norm_num

theorem not_semiNumericalRadius_maxMixedDensity_spinXFirst_le_half :
    ¬ (maxMixedDensity.semiNumericalRadius spinXFirstCLM ≤ (1 / 2 : ℝ)) := by
  rw [semiNumericalRadius_maxMixedDensity_spinXFirst]; norm_num

end TwoQubitSpinSystems

end Papers.arxiv_2507_05398
