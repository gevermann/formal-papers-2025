module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shih-Yu Chang, "Generalized Double Operator Integrals: Finite Dimensions", arXiv:2503.16239v1,
https://arxiv.org/abs/2503.16239. Original paper copyright (c) 2025 Shih-Yu Chang, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Invariants
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Eigenspace.Semisimple

/-!
# Canonical Spectral Decomposition, Nilpotency Bounds, and Holomorphic Matrix Calculus

This module establishes the spectral foundation for Generalized Double Operator Integrals (GDOIs)
on complex finite-dimensional matrices `Matrix ι ι ℂ`:
1. Canonical spectral decomposition of `X : Matrix ι ι ℂ` into spectral projectors
   `spectralProj X lam`, semisimple part `semisimplePart X`, nilpotent part `nilpotentPart X`, and
   spectral nilpotent components `spectralNilp X lam`, plus the Hermitian specialization.
2. Cayley–Hamilton bounds on `nilpotencyClass A` for square complex matrices.
3. Complex partial derivatives `bivarPartialDeriv`, `trivarPartialDeriv` for analytic functions
   and the single-variable holomorphic matrix functional calculus `matrixFun f X`.

## Main declarations

* `Papers.arxiv_2503_16239.eigFinset`, `Papers.arxiv_2503_16239.spectralProj`,
  `Papers.arxiv_2503_16239.semisimplePart`,
  `Papers.arxiv_2503_16239.nilpotentPart`, `Papers.arxiv_2503_16239.spectralNilp`: canonical
  spectral decomposition of `X`.
* `Papers.arxiv_2503_16239.nilpotencyClass_le_card`,
  `Papers.arxiv_2503_16239.nilpotencyClass_spectralNilp_le_card`: Cayley–Hamilton bounds on
  `nilpotencyClass` by `Fintype.card ι`.
* `Papers.arxiv_2503_16239.bivarPartialDeriv`, `Papers.arxiv_2503_16239.trivarPartialDeriv`:
  iterated partial derivatives
  of bivariate and trivariate complex functions.
* `Papers.arxiv_2503_16239.matrixFun`: single-variable holomorphic functional calculus on `Matrix
  ι ι ℂ`.

## Source correspondence

* `SpecialCase_and_DOI_v6.tex` (`arXiv:2503.16239v1`):
  - `eq0:  conv DOI def`, `eq0:  GDOI def`, `eq:X1 decomp p and n parts`,
    `eq:X2 decomp p and n parts`: `Papers.arxiv_2503_16239.eigFinset`,
    `Papers.arxiv_2503_16239.spectralProj`,
    `Papers.arxiv_2503_16239.semisimplePart`, `Papers.arxiv_2503_16239.nilpotentPart`,
    `Papers.arxiv_2503_16239.spectralNilp`,
    `Papers.arxiv_2503_16239.eq_sum_spectralProj_add_sum_spectralNilp`,
    `Papers.arxiv_2503_16239.nilpotencyClass_spectralNilp_le_card`.
  - `eq0-1: lma: GDOI linear homomorphism`, `eq1-1: lma: GDOI linear homomorphism`,
    `eq1-2: lma: GDOI linear homomorphism`: `Papers.arxiv_2503_16239.bivarPartialDeriv`,
    `Papers.arxiv_2503_16239.bivarPartialDeriv_add`,
    `Papers.arxiv_2503_16239.bivarPartialDeriv_mul_div_factorial`.
  - `eq3-1:thm:pert formula diff DOI`, `eq3-2:thm:pert formula diff DOI`:
    `Papers.arxiv_2503_16239.matrixFun`, `Papers.arxiv_2503_16239.matrixFun_mul`,
    `Papers.arxiv_2503_16239.matrixFun_eq_tsum`,
    `Papers.arxiv_2503_16239.matrixFun_eq_of_isHermitian`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_16239

open Complex Filter Finset Matrix PaperLib Topology
open scoped ENNReal NNReal

section SpectralDecomp

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The finite set of eigenvalues of `X : Matrix ι ι ℂ`. -/
noncomputable def eigFinset (X : Matrix ι ι ℂ) : Finset ℂ :=
  (Module.End.finite_hasEigenvalue X.toLin').toFinset

theorem eigFinset_def (X : Matrix ι ι ℂ) :
    eigFinset X = (Module.End.finite_hasEigenvalue X.toLin').toFinset := rfl

theorem mem_eigFinset_iff_hasEigenvalue {X : Matrix ι ι ℂ} {lam : ℂ} :
    lam ∈ eigFinset X ↔ Module.End.HasEigenvalue X.toLin' lam := by
  rw [eigFinset_def, Set.Finite.mem_toFinset]; rfl

/-- A scalar `lam` lies in `eigFinset X` if and only if it belongs to `spectrum ℂ X`. -/
theorem mem_eigFinset_iff {X : Matrix ι ι ℂ} {lam : ℂ} :
    lam ∈ eigFinset X ↔ lam ∈ spectrum ℂ X := by
  rw [mem_eigFinset_iff_hasEigenvalue, Module.End.hasEigenvalue_iff_mem_spectrum,
    Matrix.spectrum_toLin']

/-- Over a nonempty index type, `eigFinset X` is nonempty. -/
theorem eigFinset_nonempty [Nonempty ι] (X : Matrix ι ι ℂ) : (eigFinset X).Nonempty := by
  obtain ⟨lam, hlam⟩ := Module.End.exists_eigenvalue X.toLin'
  exact ⟨lam, mem_eigFinset_iff_hasEigenvalue.mpr hlam⟩

/-- Over an empty index type, `eigFinset X` is empty. -/
theorem eigFinset_eq_empty_of_isEmpty [IsEmpty ι] (X : Matrix ι ι ℂ) : eigFinset X = ∅ := by
  ext lam; simp only [mem_eigFinset_iff_hasEigenvalue, notMem_empty, iff_false]
  exact fun h ↦ (isEmpty_iff.mp ‹IsEmpty ι›) h.nonempty.some

/-- Canonical spectral projector of `X : Matrix ι ι ℂ` onto the generalized `lam`-eigenspace. -/
noncomputable def spectralProj (X : Matrix ι ι ℂ) (lam : ℂ) : Matrix ι ι ℂ :=
  LinearMap.toMatrix' (Module.End.spectralProj X.toLin'
    (Module.End.iSup_maxGenEigenspace_eq_top X.toLin') lam)

theorem spectralProj_def (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralProj X lam = LinearMap.toMatrix' (Module.End.spectralProj X.toLin'
      (Module.End.iSup_maxGenEigenspace_eq_top X.toLin') lam) := rfl

private lemma toLin'_spectralProj (X : Matrix ι ι ℂ) (lam : ℂ) :
    (spectralProj X lam).toLin' =
      Module.End.spectralProj X.toLin' (Module.End.iSup_maxGenEigenspace_eq_top X.toLin') lam := by
  rw [spectralProj_def, Matrix.toLin'_toMatrix']

/-- Canonical semisimple part of `X : Matrix ι ι ℂ`. -/
noncomputable def semisimplePart (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam ∈ eigFinset X, lam • spectralProj X lam

theorem semisimplePart_def (X : Matrix ι ι ℂ) :
    semisimplePart X = ∑ lam ∈ eigFinset X, lam • spectralProj X lam := rfl

/-- Canonical nilpotent part of `X : Matrix ι ι ℂ`. -/
noncomputable def nilpotentPart (X : Matrix ι ι ℂ) : Matrix ι ι ℂ := X - semisimplePart X

theorem nilpotentPart_def (X : Matrix ι ι ℂ) : nilpotentPart X = X - semisimplePart X := rfl

/-- Spectral nilpotent component of `X` at eigenvalue `lam`. -/
noncomputable def spectralNilp (X : Matrix ι ι ℂ) (lam : ℂ) : Matrix ι ι ℂ :=
  spectralProj X lam * nilpotentPart X

theorem spectralNilp_def (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralNilp X lam = spectralProj X lam * nilpotentPart X := rfl

/-- `semisimplePart X` is the matrix of `Module.End.semisimplePart X.toLin'`. -/
theorem semisimplePart_eq_toMatrix' (X : Matrix ι ι ℂ) :
    semisimplePart X = LinearMap.toMatrix' (Module.End.semisimplePart X.toLin') := by
  rw [semisimplePart_def, Module.End.semisimplePart_eq_sum_smul_spectralProj X.toLin'
    (Module.End.iSup_maxGenEigenspace_eq_top X.toLin'), map_sum]
  exact Finset.sum_congr rfl fun lam _ ↦ by rw [map_smul, spectralProj_def]

/-- `nilpotentPart X` is the matrix of `Module.End.nilpotentPart X.toLin'`. -/
theorem nilpotentPart_eq_toMatrix' (X : Matrix ι ι ℂ) :
    nilpotentPart X = LinearMap.toMatrix' (Module.End.nilpotentPart X.toLin') := by
  rw [nilpotentPart_def, semisimplePart_eq_toMatrix',
    ← Module.End.sub_semisimplePart_eq_nilpotentPart X.toLin', map_sub, LinearMap.toMatrix'_toLin']

private lemma toLin'_semisimplePart (X : Matrix ι ι ℂ) :
    (semisimplePart X).toLin' = Module.End.semisimplePart X.toLin' := by
  rw [semisimplePart_eq_toMatrix', Matrix.toLin'_toMatrix']

private lemma toLin'_nilpotentPart (X : Matrix ι ι ℂ) :
    (nilpotentPart X).toLin' = Module.End.nilpotentPart X.toLin' := by
  rw [nilpotentPart_eq_toMatrix', Matrix.toLin'_toMatrix']

private lemma toLin'_inj :
    Function.Injective (Matrix.toLin' : Matrix ι ι ℂ → Module.End ℂ (ι → ℂ)) :=
  Matrix.toLinAlgEquiv'.injective

private lemma commute_of_toLin' {A B : Matrix ι ι ℂ}
    (h : Commute (A.toLin' : Module.End ℂ (ι → ℂ)) B.toLin') : Commute A B := by
  rw [commute_iff_eq]; apply toLin'_inj
  simpa only [Matrix.toLin'_mul, ← Module.End.mul_eq_comp] using h.eq

/-- If `lam ∉ eigFinset X`, then `spectralProj X lam = 0`. -/
theorem spectralProj_eq_zero_of_not_mem {X : Matrix ι ι ℂ} {lam : ℂ}
    (hlam : lam ∉ eigFinset X) : spectralProj X lam = 0 := by
  rw [spectralProj_def, Module.End.spectralProj_eq_zero_of_not_hasEigenvalue _
    (fun h ↦ hlam (mem_eigFinset_iff_hasEigenvalue.mpr h)), map_zero]

@[simp, grind =]
theorem spectralProj_eq_zero_iff (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralProj X lam = 0 ↔ lam ∉ eigFinset X := by
  rw [mem_eigFinset_iff_hasEigenvalue, ← Module.End.spectralProj_eq_zero_iff X.toLin'
    (Module.End.iSup_maxGenEigenspace_eq_top X.toLin') lam, ← toLin'_spectralProj]
  exact ⟨fun h ↦ by rw [h, map_zero], fun h ↦ toLin'_inj (by rw [h, map_zero])⟩

theorem spectralProj_ne_zero_iff (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralProj X lam ≠ 0 ↔ lam ∈ eigFinset X := by rw [ne_eq, spectralProj_eq_zero_iff, not_not]

@[simp, grind =]
theorem spectralProj_mul_self (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralProj X lam * spectralProj X lam = spectralProj X lam := by
  apply toLin'_inj; rw [Matrix.toLin'_mul, ← Module.End.mul_eq_comp, toLin'_spectralProj,
    Module.End.spectralProj_mul_self]

/-- Distinct spectral projectors are mutually orthogonal. -/
theorem spectralProj_mul_of_ne {X : Matrix ι ι ℂ} {lam mu : ℂ} (hne : lam ≠ mu) :
    spectralProj X lam * spectralProj X mu = 0 := by
  apply toLin'_inj; rw [Matrix.toLin'_mul, ← Module.End.mul_eq_comp, toLin'_spectralProj,
    toLin'_spectralProj, Module.End.spectralProj_mul_spectralProj_of_ne _ _ hne, map_zero]

/-- Product of two spectral projectors of `X`. -/
theorem spectralProj_mul_spectralProj (X : Matrix ι ι ℂ) (lam mu : ℂ) :
    spectralProj X lam * spectralProj X mu = if lam = mu then spectralProj X lam else 0 := by
  rcases eq_or_ne lam mu with rfl | hne <;> simp [spectralProj_mul_of_ne, *]

@[simp, grind =]
theorem sum_spectralProj (X : Matrix ι ι ℂ) : ∑ lam ∈ eigFinset X, spectralProj X lam = 1 := by
  apply toLin'_inj; rw [map_sum, Matrix.toLin'_one, ← Module.End.one_eq_id]
  simp_rw [toLin'_spectralProj, eigFinset_def]
  exact Module.End.sum_spectralProj X.toLin' (Module.End.iSup_maxGenEigenspace_eq_top X.toLin')

/-- `X` commutes with every spectral projector `spectralProj X lam`. -/
theorem commute_self_spectralProj (X : Matrix ι ι ℂ) (lam : ℂ) : Commute X (spectralProj X lam) :=
  commute_of_toLin' (by rw [toLin'_spectralProj]; exact Module.End.commute_self_spectralProj _ _ _)

/-- `X` commutes with `semisimplePart X`. -/
theorem commute_self_semisimplePart (X : Matrix ι ι ℂ) : Commute X (semisimplePart X) :=
  commute_of_toLin' (by rw [toLin'_semisimplePart]; exact Module.End.commute_self_semisimplePart _)

/-- `X` commutes with `nilpotentPart X`. -/
theorem commute_self_nilpotentPart (X : Matrix ι ι ℂ) : Commute X (nilpotentPart X) :=
  commute_of_toLin' (by rw [toLin'_nilpotentPart]; exact Module.End.commute_self_nilpotentPart _)

/-- `nilpotentPart X` commutes with every spectral projector `spectralProj X lam`. -/
theorem commute_nilpotentPart_spectralProj (X : Matrix ι ι ℂ) (lam : ℂ) :
    Commute (nilpotentPart X) (spectralProj X lam) :=
  commute_of_toLin' (by rw [toLin'_nilpotentPart, toLin'_spectralProj]; exact
    Module.End.commute_nilpotentPart_of_commute (Module.End.commute_self_spectralProj _ _ _))

/-- `semisimplePart X` and `nilpotentPart X` commute. -/
theorem commute_semisimplePart_nilpotentPart (X : Matrix ι ι ℂ) :
    Commute (semisimplePart X) (nilpotentPart X) :=
  commute_of_toLin' (by rw [toLin'_semisimplePart, toLin'_nilpotentPart]; exact
    (Module.End.commute_nilpotentPart_semisimplePart X.toLin').symm)

/-- Spectral projectors of `X` commute with one another. -/
theorem commute_spectralProj_spectralProj (X : Matrix ι ι ℂ) (lam mu : ℂ) :
    Commute (spectralProj X lam) (spectralProj X mu) := by
  rw [commute_iff_eq, spectralProj_mul_spectralProj, spectralProj_mul_spectralProj]
  split_ifs <;> simp_all [eq_comm]

/-- Every `spectralNilp X lam` commutes with every `spectralProj X mu`. -/
theorem commute_spectralNilp_spectralProj (X : Matrix ι ι ℂ) (lam mu : ℂ) :
    Commute (spectralNilp X lam) (spectralProj X mu) := by
  rw [spectralNilp_def]
  exact (commute_spectralProj_spectralProj X lam mu).mul_left
    (commute_nilpotentPart_spectralProj X mu)

/-- `spectralNilp X lam` commutes with `spectralNilp X mu`. -/
theorem commute_spectralNilp_spectralNilp (X : Matrix ι ι ℂ) (lam mu : ℂ) :
    Commute (spectralNilp X lam) (spectralNilp X mu) := by
  rw [spectralNilp_def, spectralNilp_def]
  exact ((commute_spectralProj_spectralProj X lam mu).mul_right
    (commute_nilpotentPart_spectralProj X lam).symm).mul_left
    ((commute_nilpotentPart_spectralProj X mu).mul_right (Commute.refl _))

@[simp, grind =]
theorem spectralProj_mul_spectralNilp (X : Matrix ι ι ℂ) (mu lam : ℂ) :
    spectralProj X mu * spectralNilp X lam = if mu = lam then spectralNilp X lam else 0 := by
  rw [spectralNilp_def, ← mul_assoc, spectralProj_mul_spectralProj]
  split_ifs with h <;> simp [*, ← spectralNilp_def]

@[simp, grind =]
theorem spectralNilp_mul_spectralProj (X : Matrix ι ι ℂ) (lam mu : ℂ) :
    spectralNilp X lam * spectralProj X mu = if lam = mu then spectralNilp X lam else 0 := by
  rw [(commute_spectralNilp_spectralProj X lam mu).eq, spectralProj_mul_spectralNilp]
  simp only [eq_comm]

/-- `spectralNilp X lam` vanishes outside `eigFinset X`. -/
theorem spectralNilp_eq_zero_of_not_mem {X : Matrix ι ι ℂ} {lam : ℂ}
    (hlam : lam ∉ eigFinset X) : spectralNilp X lam = 0 := by
  rw [spectralNilp_def, spectralProj_eq_zero_of_not_mem hlam, zero_mul]

/-- Spectral nilpotent components for distinct eigenvalues multiply to zero. -/
theorem spectralNilp_mul_spectralNilp_of_ne {X : Matrix ι ι ℂ} {lam mu : ℂ} (hne : lam ≠ mu) :
    spectralNilp X lam * spectralNilp X mu = 0 := by
  rw [spectralNilp_def, spectralNilp_def, ← mul_assoc,
    mul_assoc (spectralProj X lam) (nilpotentPart X) (spectralProj X mu),
    (commute_nilpotentPart_spectralProj X mu).eq, ← mul_assoc,
    spectralProj_mul_of_ne hne, zero_mul, zero_mul]

/-- Multiplying `spectralProj X mu` on the left by a positive power of `spectralNilp X lam`. -/
theorem spectralProj_mul_spectralNilp_pow {X : Matrix ι ι ℂ} (mu lam : ℂ) {q : ℕ} (hq : q ≠ 0) :
    spectralProj X mu * (spectralNilp X lam) ^ q =
      if mu = lam then (spectralNilp X lam) ^ q else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  rw [pow_succ', ← mul_assoc, spectralProj_mul_spectralNilp]; split_ifs <;> simp [← pow_succ']

/-- Multiplying `spectralProj X mu` on the right by a positive power of `spectralNilp X lam`. -/
theorem spectralNilp_pow_mul_spectralProj {X : Matrix ι ι ℂ} (lam mu : ℂ) {q : ℕ} (hq : q ≠ 0) :
    (spectralNilp X lam) ^ q * spectralProj X mu =
      if lam = mu then (spectralNilp X lam) ^ q else 0 := by
  rw [((commute_spectralNilp_spectralProj X lam mu).pow_left q).eq,
    spectralProj_mul_spectralNilp_pow mu lam hq]
  simp only [eq_comm]

/-- Positive powers of spectral nilpotent components for distinct eigenvalues multiply to zero. -/
theorem spectralNilp_pow_mul_spectralNilp_pow_of_ne {X : Matrix ι ι ℂ} {lam mu : ℂ}
    {q₁ q₂ : ℕ} (hq₁ : q₁ ≠ 0) (hq₂ : q₂ ≠ 0) (hne : lam ≠ mu) :
    (spectralNilp X lam) ^ q₁ * (spectralNilp X mu) ^ q₂ = 0 := by
  obtain ⟨k₁, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq₁
  obtain ⟨k₂, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq₂
  rw [pow_succ, pow_succ', mul_assoc, ← mul_assoc (spectralNilp X lam),
    spectralNilp_mul_spectralNilp_of_ne hne, zero_mul, mul_zero]

@[simp, grind =]
theorem sum_spectralNilp (X : Matrix ι ι ℂ) :
    ∑ lam ∈ eigFinset X, spectralNilp X lam = nilpotentPart X := by
  simp_rw [spectralNilp_def, ← Finset.sum_mul, sum_spectralProj, one_mul]

/-- Canonical additive Jordan–Chevalley decomposition of `X`. -/
theorem eq_semisimplePart_add_nilpotentPart (X : Matrix ι ι ℂ) :
    X = semisimplePart X + nilpotentPart X := by rw [nilpotentPart_def, add_sub_cancel]

/-- Spectral decomposition of `X` into scalar spectral projectors and spectral nilpotents. -/
theorem eq_sum_spectralProj_add_sum_spectralNilp (X : Matrix ι ι ℂ) :
    X = (∑ lam ∈ eigFinset X, lam • spectralProj X lam) +
      ∑ lam ∈ eigFinset X, spectralNilp X lam := by
  rw [← semisimplePart_def, sum_spectralNilp, ← eq_semisimplePart_add_nilpotentPart]

@[simp, grind ←]
theorem isNilpotent_nilpotentPart (X : Matrix ι ι ℂ) : IsNilpotent (nilpotentPart X) := by
  obtain ⟨k, hk⟩ := Module.End.isNilpotent_nilpotentPart X.toLin'
  exact ⟨k, toLin'_inj (by rw [Matrix.toLin'_pow, toLin'_nilpotentPart, hk, map_zero])⟩

@[simp, grind ←]
theorem isNilpotent_spectralNilp (X : Matrix ι ι ℂ) (lam : ℂ) :
    IsNilpotent (spectralNilp X lam) := by
  rw [spectralNilp_def]
  exact (commute_nilpotentPart_spectralProj X lam).symm.isNilpotent_mul_left
    (isNilpotent_nilpotentPart X)

private lemma semisimplePart_mul_spectralProj (X : Matrix ι ι ℂ) (lam : ℂ) :
    semisimplePart X * spectralProj X lam = lam • spectralProj X lam := by
  rw [semisimplePart_def, Finset.sum_mul]
  by_cases hlam : lam ∈ eigFinset X
  · rw [Finset.sum_eq_single_of_mem lam hlam (fun mu _ hne ↦ by
      rw [smul_mul_assoc, spectralProj_mul_of_ne hne, smul_zero]), smul_mul_assoc,
      spectralProj_mul_self]
  · simp [spectralProj_eq_zero_of_not_mem hlam]

/-- Characterization of `spectralNilp X lam` as `(X - lam • 1) * spectralProj X lam`. -/
theorem spectralNilp_eq_sub_smul_mul_spectralProj (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralNilp X lam = (X - lam • (1 : Matrix ι ι ℂ)) * spectralProj X lam := by
  rw [sub_mul, smul_mul_assoc, one_mul]; conv_lhs =>
    rw [spectralNilp_def, (commute_nilpotentPart_spectralProj X lam).symm.eq,
      nilpotentPart_def, sub_mul, semisimplePart_mul_spectralProj]

/-- Action of `X` on the right of `spectralProj X lam`. -/
theorem mul_spectralProj_eq (X : Matrix ι ι ℂ) (lam : ℂ) :
    X * spectralProj X lam = lam • spectralProj X lam + spectralNilp X lam := by
  rw [spectralNilp_eq_sub_smul_mul_spectralProj, sub_mul, smul_mul_assoc, one_mul, add_sub_cancel]

/-- Action of `X` on the left of `spectralProj X lam`. -/
theorem spectralProj_mul_eq (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralProj X lam * X = lam • spectralProj X lam + spectralNilp X lam := by
  rw [← (commute_self_spectralProj X lam).eq, mul_spectralProj_eq]

private lemma isHermitian_spectralProj_formula {X : Matrix ι ι ℂ} (hX : X.IsHermitian) (lam : ℂ) :
    spectralProj X lam = (hX.eigenvectorUnitary : Matrix ι ι ℂ) *
      diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = lam then 1 else 0) *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ) := by
  let U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  let P : ℂ → Matrix ι ι ℂ := fun mu ↦
    U * diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = mu then 1 else 0) * star U
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hX.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hX.eigenvectorUnitary
  have hXspec : X = U * diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.spectral_theorem
  have he : (P lam).toLin' = Module.End.spectralProj X.toLin'
      (Module.End.iSup_maxGenEigenspace_eq_top X.toLin') lam := by
    refine Module.End.eq_spectralProj_of_sum_eq_one_of_range_le _ (fun mu ↦ (P mu).toLin')
      ?_ ?_ ?_ lam
    · intro mu hmu
      have hspec : mu ∉ spectrum ℂ X := by
        rwa [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum]
      have hnot : ∀ i : ι, (hX.eigenvalues i : ℂ) ≠ mu := fun i hi ↦
        hspec (hX.spectrum_eq_image_range ▸ ⟨hX.eigenvalues i, ⟨i, rfl⟩, hi⟩)
      simp [P, hnot]
    · simp only [P, ← map_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      have hdiag : ∑ mu ∈ (Module.End.finite_hasEigenvalue X.toLin').toFinset,
          diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = mu then (1 : ℂ) else 0) = 1 := by
        ext i j; simp only [Matrix.sum_apply, ← diagonal_one, diagonal_apply]
        split_ifs with hij
        · subst hij
          have hmem : (hX.eigenvalues i : ℂ) ∈
              (Module.End.finite_hasEigenvalue X.toLin').toFinset := by
            rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
              Module.End.hasEigenvalue_iff_mem_spectrum, Matrix.spectrum_toLin',
              hX.spectrum_eq_image_range]
            exact ⟨hX.eigenvalues i, ⟨i, rfl⟩, rfl⟩
          rw [Finset.sum_eq_single_of_mem _ hmem] <;> simp (config := { contextual := true })
            [eq_comm]
        · simp
      rw [hdiag, mul_one, hU1, Matrix.toLin'_one, ← Module.End.one_eq_id]
    · rintro mu _ ⟨v, rfl⟩
      refine Module.End.eigenspace_le_maxGenEigenspace (Module.End.mem_eigenspace_iff.mpr ?_)
      have hDM : diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) *
          diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = mu then (1 : ℂ) else 0) =
          mu • diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = mu then (1 : ℂ) else 0) := by
        rw [diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext i; split_ifs with h <;> simp [h]
      have hmul : X * P mu = mu • P mu := by
        conv_lhs => rw [hXspec]
        calc U * diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * star U * P mu
            = U * (diagonal (fun i ↦ (hX.eigenvalues i : ℂ)) * ((star U * U) *
                diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = mu then 1 else 0))) * star U := by
              simp only [P, mul_assoc]
          _ = mu • P mu := by rw [hU2, one_mul, hDM, mul_smul_comm, smul_mul_assoc]
      have hlin := congrArg Matrix.toLin' hmul
      rw [Matrix.toLin'_mul, map_smul] at hlin; exact LinearMap.congr_fun hlin v
  rw [spectralProj_def, ← he, LinearMap.toMatrix'_toLin']

/-- For a Hermitian matrix `X`, every spectral projector `spectralProj X lam` is Hermitian. -/
theorem isHermitian_spectralProj_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (lam : ℂ) : (spectralProj X lam).IsHermitian := by
  rw [isHermitian_spectralProj_formula hX lam, IsHermitian]
  let D : Matrix ι ι ℂ := diagonal (fun i ↦ if (hX.eigenvalues i : ℂ) = lam then 1 else 0)
  have hD : Dᴴ = D := by
    rw [diagonal_conjTranspose]; congr 1; ext i
    by_cases h : (hX.eigenvalues i : ℂ) = lam <;> simp [h]
  change ((hX.eigenvectorUnitary : Matrix ι ι ℂ) * D *
      star (hX.eigenvectorUnitary : Matrix ι ι ℂ))ᴴ =
    (hX.eigenvectorUnitary : Matrix ι ι ℂ) * D * star (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  rw [conjTranspose_mul, conjTranspose_mul, hD]
  simp_rw [← Matrix.star_eq_conjTranspose, star_star, mul_assoc]

/-- For a Hermitian matrix `X`, `nilpotentPart X = 0`. -/
theorem nilpotentPart_eq_zero_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    nilpotentPart X = 0 := by
  let U : Matrix ι ι ℂ := (hX.eigenvectorUnitary : Matrix ι ι ℂ)
  let D : Matrix ι ι ℂ := diagonal (fun i ↦ (hX.eigenvalues i : ℂ))
  let eU : (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) := Matrix.toLin'OfInv
    (Unitary.coe_star_mul_self hX.eigenvectorUnitary)
    (Unitary.coe_mul_star_self hX.eigenvectorUnitary)
  have hconj : X.toLin' = eU.conjAlgEquiv ℂ D.toLin' := by
    have hXspec : X = U * D * star U := by
      simpa [U, D, Unitary.conjStarAlgAut_apply, Function.comp_def] using hX.spectral_theorem
    refine LinearMap.ext fun v ↦ funext fun i ↦ ?_
    simpa [eU, LinearEquiv.conjAlgEquiv_apply, Matrix.toLin'_apply, Matrix.toLin'OfInv,
      Matrix.mulVec_mulVec, mul_assoc] using congrFun (congrArg (fun M ↦ M *ᵥ v) hXspec) i
  have hD_ss : Module.End.IsSemisimple (D.toLin' : Module.End ℂ (ι → ℂ)) :=
    TauCeti.isSemisimple_of_iSup_eigenspace_eq_top (Matrix.iSup_eigenspace_toLin'_diagonal_eq_top _)
  have hX_ss : Module.End.IsSemisimple (X.toLin' : Module.End ℂ (ι → ℂ)) := by
    have heq := (PaperLib.LinearEquiv.isAdditiveJordanDecomposition_conj_iff eU (f := D.toLin')
      (n := 0) (s := D.toLin')).mpr
      (Module.End.IsAdditiveJordanDecomposition.of_isSemisimple hD_ss)
    rw [map_zero, ← hconj] at heq; exact heq.isSemisimple
  rw [nilpotentPart_eq_toMatrix', Module.End.nilpotentPart_eq_zero_of_isSemisimple hX_ss, map_zero]

/-- For a Hermitian matrix `X`, `spectralNilp X lam = 0`. -/
theorem spectralNilp_eq_zero_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian)
    (lam : ℂ) : spectralNilp X lam = 0 := by
  rw [spectralNilp_def, nilpotentPart_eq_zero_of_isHermitian hX, mul_zero]

/-- For a Hermitian matrix `X`, `semisimplePart X = X`. -/
theorem semisimplePart_eq_self_of_isHermitian {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    semisimplePart X = X := by
  have h := eq_semisimplePart_add_nilpotentPart X
  rw [nilpotentPart_eq_zero_of_isHermitian hX, add_zero] at h; exact h.symm

@[simp, grind =]
theorem eigFinset_semisimplePart (X : Matrix ι ι ℂ) :
    eigFinset (semisimplePart X) = eigFinset X := by
  ext lam
  rw [mem_eigFinset_iff_hasEigenvalue, mem_eigFinset_iff_hasEigenvalue, toLin'_semisimplePart]
  exact (Module.End.isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
    X.toLin').hasEigenvalue_iff lam |>.symm

@[simp, grind =]
theorem spectralProj_semisimplePart (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralProj (semisimplePart X) lam = spectralProj X lam := by
  apply toLin'_inj; rw [toLin'_spectralProj]; symm
  refine Module.End.eq_spectralProj_of_sum_eq_one_of_range_le _
    (fun mu ↦ (spectralProj X mu).toLin') ?_ ?_ ?_ lam
  · intro mu hmu
    have hnot : mu ∉ eigFinset X := fun hm ↦
      hmu (mem_eigFinset_iff_hasEigenvalue.mp ((eigFinset_semisimplePart X).symm ▸ hm))
    rw [spectralProj_eq_zero_of_not_mem hnot, map_zero]
  · simp_rw [← map_sum, ← eigFinset_def, eigFinset_semisimplePart X, sum_spectralProj,
      Matrix.toLin'_one, ← Module.End.one_eq_id]
  · intro mu; rw [toLin'_spectralProj, Module.End.range_spectralProj, toLin'_semisimplePart,
      (Module.End.isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
        X.toLin').maxGenEigenspace_eq_eigenspace mu]
    exact Module.End.eigenspace_le_maxGenEigenspace

@[simp, grind =]
theorem nilpotentPart_semisimplePart (X : Matrix ι ι ℂ) : nilpotentPart (semisimplePart X) = 0 := by
  rw [nilpotentPart_eq_toMatrix', toLin'_semisimplePart, Module.End.nilpotentPart_semisimplePart,
    map_zero]

@[simp, grind =]
theorem spectralNilp_semisimplePart (X : Matrix ι ι ℂ) (lam : ℂ) :
    spectralNilp (semisimplePart X) lam = 0 := by
  rw [spectralNilp_def, nilpotentPart_semisimplePart, mul_zero]

@[simp, grind =]
theorem nilpotentPart_nilpotentPart (X : Matrix ι ι ℂ) :
    nilpotentPart (nilpotentPart X) = nilpotentPart X := by
  rw [nilpotentPart_eq_toMatrix', toLin'_nilpotentPart, Module.End.nilpotentPart_nilpotentPart,
    ← nilpotentPart_eq_toMatrix']

@[simp, grind =]
theorem semisimplePart_nilpotentPart (X : Matrix ι ι ℂ) :
    semisimplePart (nilpotentPart X) = 0 := by
  rw [semisimplePart_eq_toMatrix', toLin'_nilpotentPart, Module.End.semisimplePart_nilpotentPart,
    map_zero]

/-- A matrix `A : Matrix ι ι ℂ` is nilpotent if and only if `0` is its only possible eigenvalue. -/
theorem isNilpotent_iff_eigFinset_subset_zero (A : Matrix ι ι ℂ) :
    IsNilpotent A ↔ ∀ lam ∈ eigFinset A, lam = 0 := by
  constructor
  · intro ⟨k, hk⟩ lam hlam
    obtain ⟨v, hAv, hv⟩ := (mem_eigFinset_iff_hasEigenvalue.mp hlam).exists_hasEigenvector
    have hpow : ∀ m : ℕ, (A.toLin' ^ m) v = lam ^ m • v := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
          Module.End.mem_eigenspace_iff.mp hAv, smul_smul, pow_succ', mul_comm]
    have h0 : (A.toLin' ^ k) v = 0 := by
      rw [← Matrix.toLin'_pow, hk, map_zero, LinearMap.zero_apply]
    rw [hpow k] at h0; exact eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hv)
  · intro h0
    have hss : semisimplePart A = 0 := by
      rw [semisimplePart_def]
      exact Finset.sum_eq_zero fun lam hlam ↦ by rw [h0 lam hlam, zero_smul]
    have hss_lin : Module.End.semisimplePart A.toLin' = 0 := by
      rw [← toLin'_semisimplePart, hss, map_zero]
    obtain ⟨k, hk⟩ := Module.End.semisimplePart_eq_zero_iff.mp hss_lin
    exact ⟨k, toLin'_inj (by rw [Matrix.toLin'_pow, hk, map_zero])⟩

/-- A matrix `A : Matrix ι ι ℂ` is nilpotent if and only if it has no nonzero eigenvalues. -/
theorem isNilpotent_iff_card_nonzero_eig_eq_zero (A : Matrix ι ι ℂ) :
    IsNilpotent A ↔ ((eigFinset A).filter (· ≠ 0)).card = 0 := by
  rw [isNilpotent_iff_eigFinset_subset_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; simp

/-- Every eigenvalue of `nilpotentPart X` is `0`. -/
theorem eigFinset_nilpotentPart_subset_zero (X : Matrix ι ι ℂ) :
    ∀ lam ∈ eigFinset (nilpotentPart X), lam = 0 :=
  (isNilpotent_iff_eigFinset_subset_zero (nilpotentPart X)).mp (isNilpotent_nilpotentPart X)

/-- Over a nonempty index type, the `0`-spectral projector of `nilpotentPart X` is `1`. -/
theorem spectralProj_nilpotentPart_zero [Nonempty ι] (X : Matrix ι ι ℂ) :
    spectralProj (nilpotentPart X) 0 = 1 := by
  have heig : eigFinset (nilpotentPart X) = {0} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨by obtain ⟨lam, hlam⟩ := eigFinset_nonempty (nilpotentPart X)
        rwa [eigFinset_nilpotentPart_subset_zero X lam hlam] at hlam,
      eigFinset_nilpotentPart_subset_zero X⟩
  simpa [heig] using sum_spectralProj (nilpotentPart X)

/-- Over a nonempty index type, `spectralNilp (nilpotentPart X) 0 = nilpotentPart X`. -/
theorem spectralNilp_nilpotentPart_zero [Nonempty ι] (X : Matrix ι ι ℂ) :
    spectralNilp (nilpotentPart X) 0 = nilpotentPart X := by
  rw [spectralNilp_def, spectralProj_nilpotentPart_zero, one_mul, nilpotentPart_nilpotentPart]

end SpectralDecomp

section NilpotencyClass

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- By Cayley–Hamilton, every nilpotent matrix `A : Matrix ι ι ℂ` satisfies
`A ^ Fintype.card ι = 0`. -/
theorem pow_card_eq_zero_of_isNilpotent {A : Matrix ι ι ℂ} (hA : IsNilpotent A) :
    A ^ Fintype.card ι = 0 := by
  have hlin : IsNilpotent A.toLin' := hA.map Matrix.toLinAlgEquiv'
  have hcp : A.toLin'.charpoly = Polynomial.X ^ Fintype.card ι := by
    rw [hlin.charpoly_eq_X_pow_finrank, Module.finrank_fintype_fun_eq_card]
  have haev : A.toLin' ^ Fintype.card ι = 0 := by
    simpa [hcp, map_pow] using LinearMap.aeval_self_charpoly A.toLin'
  exact toLin'_inj (by simpa [Matrix.toLin'_pow] using haev)

/-- The nilpotency class of any nilpotent matrix `A : Matrix ι ι ℂ` is at most
`Fintype.card ι`. -/
theorem nilpotencyClass_le_card {A : Matrix ι ι ℂ} (hA : IsNilpotent A) :
    nilpotencyClass A ≤ Fintype.card ι :=
  Nat.sInf_le (pow_card_eq_zero_of_isNilpotent hA)

/-- The nilpotency class of `spectralNilp X lam` is at most `Fintype.card ι`. -/
theorem nilpotencyClass_spectralNilp_le_card (X : Matrix ι ι ℂ) (lam : ℂ) :
    nilpotencyClass (spectralNilp X lam) ≤ Fintype.card ι :=
  nilpotencyClass_le_card (isNilpotent_spectralNilp X lam)

/-- Any power `q ≥ nilpotencyClass (spectralNilp X lam)` annihilates `spectralNilp X lam`. -/
theorem spectralNilp_pow_eq_zero_of_ge (X : Matrix ι ι ℂ) (lam : ℂ) {q : ℕ}
    (hq : nilpotencyClass (spectralNilp X lam) ≤ q) : (spectralNilp X lam) ^ q = 0 :=
  pow_eq_zero_of_le hq (pow_nilpotencyClass (isNilpotent_spectralNilp X lam))

/-- Over a nonempty index type, `1 ≤ nilpotencyClass (spectralNilp X lam)`. -/
theorem one_le_nilpotencyClass_spectralNilp [Nonempty ι] (X : Matrix ι ι ℂ) (lam : ℂ) :
    1 ≤ nilpotencyClass (spectralNilp X lam) :=
  pos_nilpotencyClass_iff.mpr (isNilpotent_spectralNilp X lam)

/-- Over a nonempty index type, every Hermitian matrix has
`nilpotencyClass (spectralNilp X lam) = 1`. -/
theorem nilpotencyClass_spectralNilp_eq_one_of_isHermitian [Nonempty ι] {X : Matrix ι ι ℂ}
    (hX : X.IsHermitian) (lam : ℂ) : nilpotencyClass (spectralNilp X lam) = 1 := by
  rw [spectralNilp_eq_zero_of_isHermitian hX lam, nilpotencyClass_zero]

end NilpotencyClass

section PartialDerivs

/-- Iterated complex partial derivative `∂_{z₁}^{q₁} ∂_{z₂}^{q₂} β(z₁, z₂)`. -/
noncomputable def bivarPartialDeriv (q₁ q₂ : ℕ) (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) : ℂ :=
  iteratedDeriv q₁ (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) z₁

theorem bivarPartialDeriv_def (q₁ q₂ : ℕ) (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ β z₁ z₂ =
      iteratedDeriv q₁ (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) z₁ := rfl

/-- Iterated complex partial derivative `∂_{z₁}^{q₁} ∂_{z₂}^{q₂} ∂_{z₃}^{q₃} β(z₁, z₂, z₃)`. -/
noncomputable def trivarPartialDeriv (q₁ q₂ q₃ : ℕ) (β : ℂ × ℂ × ℂ → ℂ) (z₁ z₂ z₃ : ℂ) : ℂ :=
  iteratedDeriv q₁
    (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦ β (w₁, w₂, w₃)) z₃) z₂) z₁

theorem trivarPartialDeriv_def (q₁ q₂ q₃ : ℕ) (β : ℂ × ℂ × ℂ → ℂ) (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ =
      iteratedDeriv q₁ (fun w₁ ↦
        iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦ β (w₁, w₂, w₃)) z₃) z₂) z₁ := rfl

@[simp, grind =]
theorem bivarPartialDeriv_zero_right (q₁ : ℕ) (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ 0 β z₁ z₂ = iteratedDeriv q₁ (fun w₁ ↦ β (w₁, z₂)) z₁ := by
  simp [bivarPartialDeriv_def]

@[simp, grind =]
theorem bivarPartialDeriv_zero_left (q₂ : ℕ) (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv 0 q₂ β z₁ z₂ = iteratedDeriv q₂ (fun w₂ ↦ β (z₁, w₂)) z₂ := by
  simp [bivarPartialDeriv_def]

@[grind =]
theorem bivarPartialDeriv_zero_zero (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv 0 0 β z₁ z₂ = β (z₁, z₂) := by simp

private lemma analyticAt_deriv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : E → ℂ} {x₀ : E} (hβ : AnalyticAt ℂ β x₀) (v : E) :
    AnalyticAt ℂ (fun p ↦ deriv (fun t : ℂ ↦ β (p + t • v)) 0) x₀ := by
  obtain ⟨r, hr, hU⟩ := hβ.exists_ball_analyticOnNhd
  have hev : (fun p ↦ deriv (fun t : ℂ ↦ β (p + t • v)) 0) =ᶠ[𝓝 x₀]
      fun p ↦ fderiv ℂ β p v := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr] with p hp
    have hline : HasDerivAt (fun t : ℂ ↦ p + t • v) v (0 : ℂ) := by
      simpa only [zero_add, one_smul] using
        (hasDerivAt_const (0 : ℂ) p).fun_add ((hasDerivAt_id' (0 : ℂ)).smul_const v)
    have hf : HasFDerivAt β (fderiv ℂ β p) (p + (0 : ℂ) • v) := by
      simpa only [zero_smul, add_zero] using (hU p hp).differentiableAt.hasFDerivAt
    exact (hf.comp_hasDerivAt (0 : ℂ) hline).deriv
  exact (((ContinuousLinearMap.apply ℂ ℂ v : (E →L[ℂ] ℂ) →L[ℂ] ℂ).analyticAt
    (fderiv ℂ β x₀)).comp hβ.fderiv).congr hev.symm

private lemma analyticAt_iteratedDeriv_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {β : E → ℂ} {x₀ : E} (hβ : AnalyticAt ℂ β x₀) (v : E) (q : ℕ) :
    AnalyticAt ℂ (fun p ↦ iteratedDeriv q (fun t : ℂ ↦ β (p + t • v)) 0) x₀ := by
  induction q generalizing β with
  | zero => simpa using hβ
  | succ q ih =>
    refine (ih (analyticAt_deriv_dir hβ v)).congr ?_
    filter_upwards [hβ.eventually_analyticAt] with p _
    rw [iteratedDeriv_succ']; congr 1; ext t
    have ht : (fun u ↦ β (p + (t + u) • v)) = fun u ↦ β ((p + t • v) + u • v) := by
      ext u; rw [add_smul, add_assoc]
    have hs : deriv (fun u ↦ β (p + (t + u) • v)) 0 = deriv (fun s ↦ β (p + s • v)) t := by
      simpa only [add_zero] using (deriv_comp_const_add (fun s ↦ β (p + s • v)) t) (x := 0)
    exact (congrArg (fun g : ℂ → ℂ ↦ deriv g 0) ht).symm.trans hs

private lemma analyticAt_bivar_snd_slice {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (q₂ : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (p.1, w₂)) p.2) (z₁, z₂) := by
  refine (analyticAt_iteratedDeriv_dir hβ (0, 1) q₂).congr (Filter.Eventually.of_forall fun p ↦ ?_)
  have hfun : (fun t : ℂ ↦ β (p + t • ((0 : ℂ), (1 : ℂ)))) =
      fun t : ℂ ↦ β (p.1, p.2 + t) := by ext t; congr 1; ext <;> simp
  change iteratedDeriv q₂ (fun t : ℂ ↦ β (p + t • ((0 : ℂ), (1 : ℂ)))) 0 = _
  rw [hfun]; simpa only [add_zero] using
    congrFun (iteratedDeriv_comp_const_add q₂ (fun w₂ ↦ β (p.1, w₂)) p.2) 0

/-- If `β` is jointly analytic at `(z₁, z₂)`, then `w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂`
is analytic at `z₁`. -/
theorem analyticAt_iteratedDeriv_snd {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (q₂ : ℕ) :
    AnalyticAt ℂ (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) z₁ :=
  (analyticAt_bivar_snd_slice hβ q₂).comp₂ analyticAt_id analyticAt_const

/-- If `β` is jointly analytic at `(z₁, z₂)`, then `bivarPartialDeriv q₁ q₂ β` is jointly analytic
at `(z₁, z₂)`. -/
theorem analyticAt_bivarPartialDeriv {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (q₁ q₂ : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ bivarPartialDeriv q₁ q₂ β p.1 p.2) (z₁, z₂) := by
  refine (analyticAt_iteratedDeriv_dir (analyticAt_bivar_snd_slice hβ q₂) (1, 0) q₁).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hfun : (fun t : ℂ ↦ iteratedDeriv q₂ (fun w₂ ↦ β ((p + t • ((1 : ℂ), (0 : ℂ))).1, w₂))
      (p + t • ((1 : ℂ), (0 : ℂ))).2) =
      fun t : ℂ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (p.1 + t, w₂)) p.2 := by ext t; congr 1 <;> simp
  change iteratedDeriv q₁ (fun t : ℂ ↦ iteratedDeriv q₂ (fun w₂ ↦
    β ((p + t • ((1 : ℂ), (0 : ℂ))).1, w₂)) (p + t • ((1 : ℂ), (0 : ℂ))).2) 0 = _
  rw [hfun]; simpa only [add_zero, bivarPartialDeriv_def] using congrFun
    (iteratedDeriv_comp_const_add q₁ (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) p.2) p.1) 0

private lemma deriv_fst_deriv_snd_eq {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ} (hβ : AnalyticAt ℂ β (z₁, z₂)) :
    deriv (fun w₁ ↦ deriv (fun w₂ ↦ β (w₁, w₂)) z₂) z₁ =
      deriv (fun w₂ ↦ deriv (fun w₁ ↦ β (w₁, w₂)) z₁) z₂ := by
  obtain ⟨r, hr, hU⟩ := hβ.exists_ball_analyticOnNhd
  have h₁ : (fun w₁ ↦ deriv (fun w₂ ↦ β (w₁, w₂)) z₂) =ᶠ[𝓝 z₁]
      fun w₁ ↦ fderiv ℂ β (w₁, z₂) (0, 1) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (z₁, z₂) hr)] with w₁ hw₁
    exact ((hU (w₁, z₂) hw₁).differentiableAt.hasFDerivAt.comp_hasDerivAt z₂
      (HasDerivAt.prodMk (hasDerivAt_const z₂ w₁) (hasDerivAt_id' z₂))).deriv
  have h₂ : (fun w₂ ↦ deriv (fun w₁ ↦ β (w₁, w₂)) z₁) =ᶠ[𝓝 z₂]
      fun w₂ ↦ fderiv ℂ β (z₁, w₂) (1, 0) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds (z₁, z₂) hr)] with w₂ hw₂
    exact ((hU (z₁, w₂) hw₂).differentiableAt.hasFDerivAt.comp_hasDerivAt z₁
      (HasDerivAt.prodMk (hasDerivAt_id' z₁) (hasDerivAt_const z₁ w₂))).deriv
  rw [h₁.deriv_eq, h₂.deriv_eq]
  have hf1 : HasDerivAt (fun w₁ ↦ fderiv ℂ β (w₁, z₂) (0, 1))
      (fderiv ℂ (fderiv ℂ β) (z₁, z₂) (1, 0) (0, 1)) z₁ :=
    (ContinuousLinearMap.apply ℂ ℂ (0, 1) : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
      z₁ (hβ.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt z₁
        (HasDerivAt.prodMk (hasDerivAt_id' z₁) (hasDerivAt_const z₁ z₂)))
  have hf2 : HasDerivAt (fun w₂ ↦ fderiv ℂ β (z₁, w₂) (1, 0))
      (fderiv ℂ (fderiv ℂ β) (z₁, z₂) (0, 1) (1, 0)) z₂ :=
    (ContinuousLinearMap.apply ℂ ℂ (1, 0) : ((ℂ × ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt
      z₂ (hβ.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt z₂
        (HasDerivAt.prodMk (hasDerivAt_const z₂ z₁) (hasDerivAt_id' z₂)))
  rw [hf1.deriv, hf2.deriv]; exact (hβ.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) _ _

private lemma deriv_fst_iteratedDeriv_snd {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (q₂ : ℕ) :
    deriv (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂)) z₂) z₁ =
      iteratedDeriv q₂ (fun w₂ ↦ deriv (fun w₁ ↦ β (w₁, w₂)) z₁) z₂ := by
  induction q₂ generalizing β with
  | zero => simp
  | succ q₂ ih =>
    let β' : ℂ × ℂ → ℂ := fun p ↦ deriv (fun u ↦ β (p.1, u)) p.2
    have hβ' : AnalyticAt ℂ β' (z₁, z₂) := (analyticAt_bivar_snd_slice hβ 1).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [β'])
    have hstep : (fun w₁ ↦ iteratedDeriv (q₂ + 1) (fun w₂ ↦ β (w₁, w₂)) z₂) =
        fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β' (w₁, w₂)) z₂ := by ext w₁; rw [iteratedDeriv_succ']
    rw [hstep, ih hβ']
    have hev : (fun w₂ ↦ deriv (fun w₁ ↦ β' (w₁, w₂)) z₁) =ᶠ[𝓝 z₂]
        fun w₂ ↦ deriv (fun u ↦ deriv (fun w₁ ↦ β (w₁, u)) z₁) w₂ := by
      filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
        hβ.eventually_analyticAt] with w₂ hw₂
      exact deriv_fst_deriv_snd_eq hw₂
    rw [hev.iteratedDeriv_eq q₂, iteratedDeriv_succ']

/-- Mixed complex partial derivatives of a jointly analytic function commute. -/
theorem bivarPartialDeriv_comm {q₁ q₂ : ℕ} {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) :
    bivarPartialDeriv q₁ q₂ β z₁ z₂ =
      iteratedDeriv q₂ (fun w₂ ↦ iteratedDeriv q₁ (fun w₁ ↦ β (w₁, w₂)) z₁) z₂ := by
  induction q₁ generalizing β with
  | zero => simp
  | succ q₁ ih =>
    let β₁ : ℂ × ℂ → ℂ := fun p ↦ deriv (fun u ↦ β (u, p.2)) p.1
    have hβ₁ : AnalyticAt ℂ β₁ (z₁, z₂) :=
      ((analyticAt_bivar_snd_slice (hβ.comp₂ analyticAt_snd analyticAt_fst) 1).comp₂
        analyticAt_snd analyticAt_fst).congr (Filter.Eventually.of_forall fun p ↦ by simp [β₁])
    rw [bivarPartialDeriv_def, iteratedDeriv_succ']
    have hev : (fun w₁ ↦ deriv (fun u ↦ iteratedDeriv q₂ (fun w₂ ↦ β (u, w₂)) z₂) w₁) =ᶠ[𝓝 z₁]
        fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β₁ (w₁, w₂)) z₂ := by
      filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
        hβ.eventually_analyticAt] with w₁ hw₁
      exact deriv_fst_iteratedDeriv_snd hw₁ q₂
    rw [hev.iteratedDeriv_eq q₁, ← bivarPartialDeriv_def, ih hβ₁]
    congr 1; ext w₂; rw [iteratedDeriv_succ']

private lemma eventually_analyticAt_snd_slice {β : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) : ∀ᶠ w₁ in 𝓝 z₁, AnalyticAt ℂ (fun w₂ ↦ β (w₁, w₂)) z₂ := by
  filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
    hβ.eventually_analyticAt] with w₁ hw₁
  exact hw₁.curry_right

/-- Bivariate partial differentiation commutes with constant scalar multiplication. -/
theorem bivarPartialDeriv_const_mul (q₁ q₂ : ℕ) (c : ℂ) (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ c * β p) z₁ z₂ = c * bivarPartialDeriv q₁ q₂ β z₁ z₂ := by
  simp [bivarPartialDeriv_def]

/-- Bivariate partial differentiation commutes with scalar multiplication. -/
theorem bivarPartialDeriv_smul (q₁ q₂ : ℕ) (c : ℂ) (β : ℂ × ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ (c • β) z₁ z₂ = c • bivarPartialDeriv q₁ q₂ β z₁ z₂ :=
  bivarPartialDeriv_const_mul q₁ q₂ c β z₁ z₂

/-- Additivity of `bivarPartialDeriv` for analytic functions. -/
theorem bivarPartialDeriv_add {q₁ q₂ : ℕ} {β₁ β₂ : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (h₁ : AnalyticAt ℂ β₁ (z₁, z₂)) (h₂ : AnalyticAt ℂ β₂ (z₁, z₂)) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ β₁ p + β₂ p) z₁ z₂ =
      bivarPartialDeriv q₁ q₂ β₁ z₁ z₂ + bivarPartialDeriv q₁ q₂ β₂ z₁ z₂ := by
  have hev : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β₁ (w₁, w₂) + β₂ (w₁, w₂)) z₂) =ᶠ[𝓝 z₁]
      fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β₁ (w₁, w₂)) z₂ +
        iteratedDeriv q₂ (fun w₂ ↦ β₂ (w₁, w₂)) z₂ := by
    filter_upwards [eventually_analyticAt_snd_slice h₁,
      eventually_analyticAt_snd_slice h₂] with w₁ hw₁ hw₂
    exact iteratedDeriv_fun_add hw₁.contDiffAt hw₂.contDiffAt
  rw [bivarPartialDeriv_def, hev.iteratedDeriv_eq q₁, iteratedDeriv_fun_add
    (analyticAt_iteratedDeriv_snd h₁ q₂).contDiffAt
    (analyticAt_iteratedDeriv_snd h₂ q₂).contDiffAt]; rfl

/-- Subtraction of `bivarPartialDeriv` for analytic functions. -/
theorem bivarPartialDeriv_sub {q₁ q₂ : ℕ} {β₁ β₂ : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (h₁ : AnalyticAt ℂ β₁ (z₁, z₂)) (h₂ : AnalyticAt ℂ β₂ (z₁, z₂)) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ β₁ p - β₂ p) z₁ z₂ =
      bivarPartialDeriv q₁ q₂ β₁ z₁ z₂ - bivarPartialDeriv q₁ q₂ β₂ z₁ z₂ := by
  have heq : (fun p ↦ β₁ p - β₂ p) = fun p ↦ β₁ p + (-1 : ℂ) * β₂ p := by ext p; ring
  have hm : AnalyticAt ℂ (fun p ↦ (-1 : ℂ) * β₂ p) (z₁, z₂) := analyticAt_const.mul h₂
  rw [heq, bivarPartialDeriv_add h₁ hm, bivarPartialDeriv_const_mul]; ring

/-- Linearity of `bivarPartialDeriv` for linear combinations of analytic functions. -/
theorem bivarPartialDeriv_linear_comb {q₁ q₂ : ℕ} {c₁ c₂ : ℂ} {β₁ β₂ : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (h₁ : AnalyticAt ℂ β₁ (z₁, z₂)) (h₂ : AnalyticAt ℂ β₂ (z₁, z₂)) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ c₁ * β₁ p + c₂ * β₂ p) z₁ z₂ =
      c₁ * bivarPartialDeriv q₁ q₂ β₁ z₁ z₂ + c₂ * bivarPartialDeriv q₁ q₂ β₂ z₁ z₂ := by
  have hm₁ : AnalyticAt ℂ (fun p ↦ c₁ * β₁ p) (z₁, z₂) := analyticAt_const.mul h₁
  have hm₂ : AnalyticAt ℂ (fun p ↦ c₂ * β₂ p) (z₁, z₂) := analyticAt_const.mul h₂
  rw [bivarPartialDeriv_add hm₁ hm₂, bivarPartialDeriv_const_mul, bivarPartialDeriv_const_mul]

/-- Bivariate Leibniz rule for `bivarPartialDeriv`. -/
theorem bivarPartialDeriv_mul {q₁ q₂ : ℕ} {β γ : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (hγ : AnalyticAt ℂ γ (z₁, z₂)) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ β p * γ p) z₁ z₂ =
      ∑ k₁ ∈ Finset.range (q₁ + 1), ∑ k₂ ∈ Finset.range (q₂ + 1),
        (q₁.choose k₁ : ℂ) * (q₂.choose k₂ : ℂ) *
          bivarPartialDeriv k₁ k₂ β z₁ z₂ * bivarPartialDeriv (q₁ - k₁) (q₂ - k₂) γ z₁ z₂ := by
  have hev : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦ β (w₁, w₂) * γ (w₁, w₂)) z₂) =ᶠ[𝓝 z₁]
      fun w₁ ↦ ∑ k₂ ∈ Finset.range (q₂ + 1),
        (q₂.choose k₂ : ℂ) * iteratedDeriv k₂ (fun w₂ ↦ β (w₁, w₂)) z₂ *
          iteratedDeriv (q₂ - k₂) (fun w₂ ↦ γ (w₁, w₂)) z₂ := by
    filter_upwards [eventually_analyticAt_snd_slice hβ,
      eventually_analyticAt_snd_slice hγ] with w₁ hwβ hwγ
    exact iteratedDeriv_fun_mul hwβ.contDiffAt hwγ.contDiffAt
  rw [bivarPartialDeriv_def, hev.iteratedDeriv_eq q₁,
    iteratedDeriv_fun_sum (f := fun k₂ w₁ ↦ (q₂.choose k₂ : ℂ) *
      iteratedDeriv k₂ (fun w₂ ↦ β (w₁, w₂)) z₂ *
      iteratedDeriv (q₂ - k₂) (fun w₂ ↦ γ (w₁, w₂)) z₂) fun k₂ _ ↦
        ((analyticAt_const.mul (analyticAt_iteratedDeriv_snd hβ k₂)).mul
          (analyticAt_iteratedDeriv_snd hγ (q₂ - k₂))).contDiffAt, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k₂ _ ↦ ?_; simp_rw [mul_assoc]
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul
    (analyticAt_iteratedDeriv_snd hβ k₂).contDiffAt
    (analyticAt_iteratedDeriv_snd hγ (q₂ - k₂)).contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k₁ _ ↦ ?_; simp only [bivarPartialDeriv_def]; ring

private lemma choose_div_factorial_eq {q k : ℕ} (hk : k ≤ q) :
    (q.choose k : ℂ) / (q.factorial : ℂ) = 1 / ((k.factorial : ℂ) * ((q - k).factorial : ℂ)) := by
  have hc : (q.choose k : ℂ) * (k.factorial : ℂ) * ((q - k).factorial : ℂ) =
      (q.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have h1 : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  have h2 : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have h3 : ((q - k).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (q - k))
  field_simp; rw [← hc]

/-- Divided-by-factorial bivariate Leibniz rule for `bivarPartialDeriv`. -/
theorem bivarPartialDeriv_mul_div_factorial {q₁ q₂ : ℕ} {β γ : ℂ × ℂ → ℂ} {z₁ z₂ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂)) (hγ : AnalyticAt ℂ γ (z₁, z₂)) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ β p * γ p) z₁ z₂ /
        ((q₁.factorial : ℂ) * (q₂.factorial : ℂ)) =
      ∑ k₁ ∈ Finset.range (q₁ + 1), ∑ k₂ ∈ Finset.range (q₂ + 1),
        (bivarPartialDeriv k₁ k₂ β z₁ z₂ / ((k₁.factorial : ℂ) * (k₂.factorial : ℂ))) *
          (bivarPartialDeriv (q₁ - k₁) (q₂ - k₂) γ z₁ z₂ /
            (((q₁ - k₁).factorial : ℂ) * ((q₂ - k₂).factorial : ℂ))) := by
  rw [bivarPartialDeriv_mul hβ hγ, Finset.sum_div]
  refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_; rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k₂ hk₂ ↦ ?_
  have hc1 := choose_div_factorial_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₁))
  have hc2 := choose_div_factorial_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₂))
  calc
    (q₁.choose k₁ : ℂ) * (q₂.choose k₂ : ℂ) * bivarPartialDeriv k₁ k₂ β z₁ z₂ *
        bivarPartialDeriv (q₁ - k₁) (q₂ - k₂) γ z₁ z₂ /
          ((q₁.factorial : ℂ) * (q₂.factorial : ℂ))
      = ((q₁.choose k₁ : ℂ) / (q₁.factorial : ℂ)) * ((q₂.choose k₂ : ℂ) / (q₂.factorial : ℂ)) *
          bivarPartialDeriv k₁ k₂ β z₁ z₂ *
          bivarPartialDeriv (q₁ - k₁) (q₂ - k₂) γ z₁ z₂ := by ring
    _ = _ := by rw [hc1, hc2]; ring

/-- Bivariate partial derivatives of a function depending only on the first coordinate. -/
theorem bivarPartialDeriv_comp_fst (q₁ q₂ : ℕ) (f : ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ f p.1) z₁ z₂ =
      if q₂ = 0 then iteratedDeriv q₁ f z₁ else 0 := by
  split_ifs with h <;> simp [bivarPartialDeriv_def, iteratedDeriv_const, h]

/-- Bivariate partial derivatives of a function depending only on the second coordinate. -/
theorem bivarPartialDeriv_comp_snd (q₁ q₂ : ℕ) (f : ℂ → ℂ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ (fun p ↦ f p.2) z₁ z₂ =
      if q₁ = 0 then iteratedDeriv q₂ f z₂ else 0 := by
  split_ifs with h <;> simp [bivarPartialDeriv_def, iteratedDeriv_const, h]

/-- Bivariate partial derivatives of `Prod.fst`. -/
theorem bivarPartialDeriv_fst (q₁ q₂ : ℕ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ Prod.fst z₁ z₂ =
      if q₂ = 0 then (if q₁ = 0 then z₁ else if q₁ = 1 then 1 else 0) else 0 := by
  change bivarPartialDeriv q₁ q₂ (fun p ↦ id p.1) z₁ z₂ = _
  rw [bivarPartialDeriv_comp_fst]; simp [iteratedDeriv_id]

/-- Bivariate partial derivatives of `Prod.snd`. -/
theorem bivarPartialDeriv_snd (q₁ q₂ : ℕ) (z₁ z₂ : ℂ) :
    bivarPartialDeriv q₁ q₂ Prod.snd z₁ z₂ =
      if q₁ = 0 then (if q₂ = 0 then z₂ else if q₂ = 1 then 1 else 0) else 0 := by
  change bivarPartialDeriv q₁ q₂ (fun p ↦ id p.2) z₁ z₂ = _
  rw [bivarPartialDeriv_comp_snd]; simp [iteratedDeriv_id]

@[simp, grind =]
theorem trivarPartialDeriv_zero_zero_zero (β : ℂ × ℂ × ℂ → ℂ) (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv 0 0 0 β z₁ z₂ z₃ = β (z₁, z₂, z₃) := by simp [trivarPartialDeriv_def]

/-- Reduction of `trivarPartialDeriv` to `bivarPartialDeriv` of the third-variable slice. -/
theorem trivarPartialDeriv_eq_bivarPartialDeriv (q₁ q₂ q₃ : ℕ) (β : ℂ × ℂ × ℂ → ℂ)
    (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ =
      bivarPartialDeriv q₁ q₂ (fun p ↦ iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) z₁ z₂ :=
  rfl

private lemma analyticAt_trivar_trd_slice {β : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂, z₃)) (q₃ : ℕ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) (z₁, z₂) := by
  have han := analyticAt_iteratedDeriv_dir hβ (0, 0, 1) q₃
  have hmap : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (p.1, p.2, z₃)) (z₁, z₂) :=
    analyticAt_fst.prod (analyticAt_snd.prod analyticAt_const)
  refine (han.comp (f := fun p : ℂ × ℂ ↦ (p.1, p.2, z₃)) hmap).congr
    (Filter.Eventually.of_forall fun p ↦ ?_)
  have hfun : (fun t : ℂ ↦ β ((p.1, p.2, z₃) + t • ((0 : ℂ), (0 : ℂ), (1 : ℂ)))) =
      fun t : ℂ ↦ β (p.1, p.2, z₃ + t) := by ext t; congr 1; ext <;> simp
  change iteratedDeriv q₃ (fun t : ℂ ↦ β ((p.1, p.2, z₃) + t • ((0 : ℂ), (0 : ℂ), (1 : ℂ)))) 0 = _
  rw [hfun]; simpa only [add_zero] using
    congrFun (iteratedDeriv_comp_const_add q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) 0

/-- Trivariate partial differentiation commutes with constant scalar multiplication. -/
theorem trivarPartialDeriv_const_mul (q₁ q₂ q₃ : ℕ) (c : ℂ) (β : ℂ × ℂ × ℂ → ℂ)
    (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ c * β p) z₁ z₂ z₃ =
      c * trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ := by simp [trivarPartialDeriv_def]

/-- Trivariate partial differentiation commutes with scalar multiplication. -/
theorem trivarPartialDeriv_smul (q₁ q₂ q₃ : ℕ) (c : ℂ) (β : ℂ × ℂ × ℂ → ℂ) (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv q₁ q₂ q₃ (c • β) z₁ z₂ z₃ =
      c • trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ :=
  trivarPartialDeriv_const_mul q₁ q₂ q₃ c β z₁ z₂ z₃

/-- Additivity of `trivarPartialDeriv` for analytic functions. -/
theorem trivarPartialDeriv_add {q₁ q₂ q₃ : ℕ} {β₁ β₂ : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (h₁ : AnalyticAt ℂ β₁ (z₁, z₂, z₃)) (h₂ : AnalyticAt ℂ β₂ (z₁, z₂, z₃)) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ β₁ p + β₂ p) z₁ z₂ z₃ =
      trivarPartialDeriv q₁ q₂ q₃ β₁ z₁ z₂ z₃ + trivarPartialDeriv q₁ q₂ q₃ β₂ z₁ z₂ z₃ := by
  obtain ⟨r₁, hr₁, hU₁⟩ := h₁.exists_ball_analyticOnNhd
  obtain ⟨r₂, hr₂, hU₂⟩ := h₂.exists_ball_analyticOnNhd
  let r := min r₁ r₂; have hr : 0 < r := lt_min hr₁ hr₂
  have hev : (fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦
        iteratedDeriv q₃ (fun w₃ ↦ β₁ (w₁, w₂, w₃) + β₂ (w₁, w₂, w₃)) z₃) z₂) =ᶠ[𝓝 z₁]
      fun w₁ ↦ iteratedDeriv q₂ (fun w₂ ↦
        iteratedDeriv q₃ (fun w₃ ↦ β₁ (w₁, w₂, w₃)) z₃ +
          iteratedDeriv q₃ (fun w₃ ↦ β₂ (w₁, w₂, w₃)) z₃) z₂ := by
    filter_upwards [Metric.ball_mem_nhds z₁ hr] with w₁ hw₁
    have hslice : (fun w₂ ↦
        iteratedDeriv q₃ (fun w₃ ↦ β₁ (w₁, w₂, w₃) + β₂ (w₁, w₂, w₃)) z₃) =ᶠ[𝓝 z₂]
        fun w₂ ↦ iteratedDeriv q₃ (fun w₃ ↦ β₁ (w₁, w₂, w₃)) z₃ +
          iteratedDeriv q₃ (fun w₃ ↦ β₂ (w₁, w₂, w₃)) z₃ := by
      filter_upwards [Metric.ball_mem_nhds z₂ hr] with w₂ hw₂
      have hpt : (w₁, w₂, z₃) ∈ Metric.ball (z₁, z₂, z₃) r := by
        simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hw₁ hw₂ ⊢
        exact ⟨hw₁, hw₂, by simpa using hr⟩
      exact iteratedDeriv_fun_add
        ((hU₁ _ (Metric.ball_subset_ball (min_le_left r₁ r₂) hpt)).comp₂ analyticAt_const
          (analyticAt_const.prod analyticAt_id)).contDiffAt
        ((hU₂ _ (Metric.ball_subset_ball (min_le_right r₁ r₂) hpt)).comp₂ analyticAt_const
          (analyticAt_const.prod analyticAt_id)).contDiffAt
    exact hslice.iteratedDeriv_eq q₂
  rw [trivarPartialDeriv_def, hev.iteratedDeriv_eq q₁]
  exact bivarPartialDeriv_add
    (analyticAt_trivar_trd_slice h₁ q₃) (analyticAt_trivar_trd_slice h₂ q₃)

/-- Subtraction of `trivarPartialDeriv` for analytic functions. -/
theorem trivarPartialDeriv_sub {q₁ q₂ q₃ : ℕ} {β₁ β₂ : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (h₁ : AnalyticAt ℂ β₁ (z₁, z₂, z₃)) (h₂ : AnalyticAt ℂ β₂ (z₁, z₂, z₃)) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ β₁ p - β₂ p) z₁ z₂ z₃ =
      trivarPartialDeriv q₁ q₂ q₃ β₁ z₁ z₂ z₃ - trivarPartialDeriv q₁ q₂ q₃ β₂ z₁ z₂ z₃ := by
  have heq : (fun p ↦ β₁ p - β₂ p) = fun p ↦ β₁ p + (-1 : ℂ) * β₂ p := by ext p; ring
  have hm : AnalyticAt ℂ (fun p ↦ (-1 : ℂ) * β₂ p) (z₁, z₂, z₃) := analyticAt_const.mul h₂
  rw [heq, trivarPartialDeriv_add h₁ hm, trivarPartialDeriv_const_mul]; ring

private lemma sum_choose_linear_weight (q : ℕ) (z : ℂ) (g : ℕ → ℂ) :
    (∑ k ∈ Finset.range (q + 1),
      (q.choose k : ℂ) * (if k = 0 then z else if k = 1 then 1 else 0) * g (q - k)) =
      z * g q + if q = 0 then 0 else (q : ℂ) * g (q - 1) := by
  rcases q with _ | _ | n
  · simp
  · simp [Finset.sum_range_succ']; ring
  · rw [Finset.sum_range_succ', Finset.sum_range_succ']; simp; ring

/-- Trivariate Leibniz formula for multiplication by the first coordinate `p.1`. -/
theorem trivarPartialDeriv_mul_fst {q₁ q₂ q₃ : ℕ} {β : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂, z₃)) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.1 * β p) z₁ z₂ z₃ =
      z₁ * trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ +
        if q₁ = 0 then 0 else (q₁ : ℂ) * trivarPartialDeriv (q₁ - 1) q₂ q₃ β z₁ z₂ z₃ := by
  have hcongr : trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.1 * β p) z₁ z₂ z₃ =
      bivarPartialDeriv q₁ q₂
        (fun p ↦ p.1 * iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) z₁ z₂ := by
    simp [trivarPartialDeriv_def, bivarPartialDeriv_def]
  rw [hcongr, bivarPartialDeriv_mul analyticAt_fst (analyticAt_trivar_trd_slice hβ q₃)]
  have hsum₂ : ∀ k₁ ∈ Finset.range (q₁ + 1),
      (∑ k₂ ∈ Finset.range (q₂ + 1),
        (q₁.choose k₁ : ℂ) * (q₂.choose k₂ : ℂ) * bivarPartialDeriv k₁ k₂ Prod.fst z₁ z₂ *
          bivarPartialDeriv (q₁ - k₁) (q₂ - k₂)
            (fun p ↦ iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) z₁ z₂) =
      (q₁.choose k₁ : ℂ) * (if k₁ = 0 then z₁ else if k₁ = 1 then 1 else 0) *
        trivarPartialDeriv (q₁ - k₁) q₂ q₃ β z₁ z₂ z₃ := fun k₁ _ ↦ by
    rw [Finset.sum_eq_single 0]
    · simp [bivarPartialDeriv_fst, trivarPartialDeriv_eq_bivarPartialDeriv]
    · intro k₂ _ hk₂; simp [bivarPartialDeriv_fst, hk₂]
    · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ q₂)) h0
  rw [Finset.sum_congr rfl hsum₂]
  exact sum_choose_linear_weight q₁ z₁ (fun k ↦ trivarPartialDeriv k q₂ q₃ β z₁ z₂ z₃)

/-- Trivariate Leibniz formula for multiplication by the second coordinate `p.2.1`. -/
theorem trivarPartialDeriv_mul_snd {q₁ q₂ q₃ : ℕ} {β : ℂ × ℂ × ℂ → ℂ} {z₁ z₂ z₃ : ℂ}
    (hβ : AnalyticAt ℂ β (z₁, z₂, z₃)) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.2.1 * β p) z₁ z₂ z₃ =
      z₂ * trivarPartialDeriv q₁ q₂ q₃ β z₁ z₂ z₃ +
        if q₂ = 0 then 0 else (q₂ : ℂ) * trivarPartialDeriv q₁ (q₂ - 1) q₃ β z₁ z₂ z₃ := by
  have hcongr : trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ p.2.1 * β p) z₁ z₂ z₃ =
      bivarPartialDeriv q₁ q₂
        (fun p ↦ p.2 * iteratedDeriv q₃ (fun w₃ ↦ β (p.1, p.2, w₃)) z₃) z₁ z₂ := by
    simp [trivarPartialDeriv_def, bivarPartialDeriv_def]
  rw [hcongr, bivarPartialDeriv_mul analyticAt_snd (analyticAt_trivar_trd_slice hβ q₃),
    Finset.sum_eq_single 0]
  · simp_rw [bivarPartialDeriv_snd, ite_true, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    exact sum_choose_linear_weight q₂ z₂ (fun k ↦ trivarPartialDeriv q₁ k q₃ β z₁ z₂ z₃)
  · intro k₁ _ hk₁; simp [bivarPartialDeriv_snd, hk₁]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ q₁)) h0

/-- Trivariate partial derivative of a function independent of the second variable. -/
theorem trivarPartialDeriv_of_indep_snd (q₁ q₂ q₃ : ℕ) (γ : ℂ × ℂ → ℂ) (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.1, p.2.2)) z₁ z₂ z₃ =
      if q₂ = 0 then bivarPartialDeriv q₁ q₃ γ z₁ z₃ else 0 := by
  split_ifs with h <;> simp [trivarPartialDeriv_def, bivarPartialDeriv_def, iteratedDeriv_const, h]

/-- Trivariate partial derivative of a function independent of the first variable. -/
theorem trivarPartialDeriv_of_indep_fst (q₁ q₂ q₃ : ℕ) (γ : ℂ × ℂ → ℂ) (z₁ z₂ z₃ : ℂ) :
    trivarPartialDeriv q₁ q₂ q₃ (fun p ↦ γ (p.2.1, p.2.2)) z₁ z₂ z₃ =
      if q₁ = 0 then bivarPartialDeriv q₂ q₃ γ z₂ z₃ else 0 := by
  split_ifs with h <;> simp [trivarPartialDeriv_def, bivarPartialDeriv_def, iteratedDeriv_const, h]

end PartialDerivs

section MatrixFun

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Single-variable holomorphic matrix functional calculus `f(X)` defined via the canonical
spectral decomposition of `X : Matrix ι ι ℂ`. -/
noncomputable def matrixFun (f : ℂ → ℂ) (X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ lam ∈ eigFinset X, ∑ q ∈ Finset.range (nilpotencyClass (spectralNilp X lam)),
    (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralProj X lam * (spectralNilp X lam) ^ q)

theorem matrixFun_def (f : ℂ → ℂ) (X : Matrix ι ι ℂ) :
    matrixFun f X = ∑ lam ∈ eigFinset X,
      ∑ q ∈ Finset.range (nilpotencyClass (spectralNilp X lam)),
        (iteratedDeriv q f lam / (q.factorial : ℂ)) •
          (spectralProj X lam * (spectralNilp X lam) ^ q) := rfl

/-- Extending the inner summation range in `matrixFun f X` to any `M lam ≥ nilpotencyClass` leaves
the value unchanged. -/
theorem matrixFun_eq_sum_of_le (f : ℂ → ℂ) (X : Matrix ι ι ℂ) {M : ℂ → ℕ}
    (hM : ∀ lam ∈ eigFinset X, nilpotencyClass (spectralNilp X lam) ≤ M lam) :
    matrixFun f X = ∑ lam ∈ eigFinset X, ∑ q ∈ Finset.range (M lam),
      (iteratedDeriv q f lam / (q.factorial : ℂ)) •
        (spectralProj X lam * (spectralNilp X lam) ^ q) := by
  rw [matrixFun_def]
  refine Finset.sum_congr rfl fun lam hlam ↦ Finset.sum_subset (Finset.range_mono (hM lam hlam))
    fun q _ hqn ↦ ?_
  rw [spectralNilp_pow_eq_zero_of_ge X lam (not_lt.mp (Finset.mem_range.not.mp hqn)),
    mul_zero, smul_zero]

/-- Splitting `matrixFun f X` into its semisimple (`q = 0`) and nilpotent (`q ≥ 1`) sums. -/
theorem matrixFun_eq_split (f : ℂ → ℂ) (X : Matrix ι ι ℂ) :
    matrixFun f X = (∑ lam ∈ eigFinset X, f lam • spectralProj X lam) +
      ∑ lam ∈ eigFinset X, ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)),
        (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X lam) ^ q := by
  by_cases hne : IsEmpty ι
  · simp [matrixFun_def, eigFinset_eq_empty_of_isEmpty]
  · have hnon : Nonempty ι := not_isEmpty_iff.mp hne
    rw [matrixFun_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (one_le_nilpotencyClass_spectralNilp X lam)]
    simp only [iteratedDeriv_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one]
    congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [spectralProj_mul_spectralNilp_pow lam lam (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1),
      ite_eq_left rfl]

@[simp]
theorem matrixFun_const (c : ℂ) (X : Matrix ι ι ℂ) :
    matrixFun (fun _ ↦ c) X = c • (1 : Matrix ι ι ℂ) := by
  rw [matrixFun_eq_split]
  have h0 : (∑ lam ∈ eigFinset X, ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)),
      (iteratedDeriv q (fun _ ↦ c) lam / (q.factorial : ℂ)) • (spectralNilp X lam) ^ q) = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun q hq ↦ by
      simp [iteratedDeriv_const, Nat.ne_of_gt (Finset.mem_Ico.mp hq).1]
  rw [h0, add_zero, ← Finset.smul_sum, sum_spectralProj]

@[simp, grind =]
theorem matrixFun_id (X : Matrix ι ι ℂ) : matrixFun id X = X := by
  rw [matrixFun_eq_sum_of_le id X (M := fun _ ↦ Fintype.card ι + 2)
    (fun lam _ ↦ (nilpotencyClass_spectralNilp_le_card X lam).trans (Nat.le_add_right _ 2))]
  have hsum : ∀ lam ∈ eigFinset X,
      (∑ q ∈ Finset.range (Fintype.card ι + 2),
        (iteratedDeriv q id lam / (q.factorial : ℂ)) •
          (spectralProj X lam * (spectralNilp X lam) ^ q)) =
      lam • spectralProj X lam + spectralNilp X lam := fun lam _ ↦ by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have h0 : ∑ k ∈ Finset.range (Fintype.card ι),
        (iteratedDeriv (k + 1 + 1) id lam / ((k + 1 + 1).factorial : ℂ)) •
          (spectralProj X lam * (spectralNilp X lam) ^ (k + 1 + 1)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by simp [iteratedDeriv_id]
    rw [h0]; simp [iteratedDeriv_one, add_comm]
  rw [Finset.sum_congr rfl hsum, Finset.sum_add_distrib, ← eq_sum_spectralProj_add_sum_spectralNilp]

/-- Scaling property of `matrixFun`. -/
theorem matrixFun_smul (c : ℂ) (f : ℂ → ℂ) (X : Matrix ι ι ℂ) :
    matrixFun (fun z ↦ c * f z) X = c • matrixFun f X := by
  simp [matrixFun_def, Finset.smul_sum, div_eq_mul_inv, mul_assoc, smul_smul]

/-- Additivity of `matrixFun` for functions analytic on the spectrum of `X`. -/
theorem matrixFun_add {f g : ℂ → ℂ} {X : Matrix ι ι ℂ}
    (hf : ∀ lam ∈ eigFinset X, AnalyticAt ℂ f lam)
    (hg : ∀ lam ∈ eigFinset X, AnalyticAt ℂ g lam) :
    matrixFun (fun z ↦ f z + g z) X = matrixFun f X + matrixFun g X := by
  simp only [matrixFun_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun lam hlam ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [iteratedDeriv_fun_add (hf lam hlam).contDiffAt (hg lam hlam).contDiffAt, add_div, add_smul]

/-- Linearity with respect to subtraction for `matrixFun`. -/
theorem matrixFun_sub {f g : ℂ → ℂ} {X : Matrix ι ι ℂ}
    (hf : ∀ lam ∈ eigFinset X, AnalyticAt ℂ f lam)
    (hg : ∀ lam ∈ eigFinset X, AnalyticAt ℂ g lam) :
    matrixFun (fun z ↦ f z - g z) X = matrixFun f X - matrixFun g X := by
  have heq : (fun z ↦ f z - g z) = fun z ↦ f z + (-1 : ℂ) * g z := by ext z; ring
  have hm : ∀ lam ∈ eigFinset X, AnalyticAt ℂ (fun z ↦ (-1 : ℂ) * g z) lam :=
    fun lam hlam ↦ analyticAt_const.mul (hg lam hlam)
  rw [heq, matrixFun_add hf hm, matrixFun_smul]; simp [sub_eq_add_neg]

private lemma spectralTerm_mul_same (X : Matrix ι ι ℂ) (lam : ℂ) (q₁ q₂ : ℕ) :
    (spectralProj X lam * (spectralNilp X lam) ^ q₁) *
      (spectralProj X lam * (spectralNilp X lam) ^ q₂) =
    spectralProj X lam * (spectralNilp X lam) ^ (q₁ + q₂) := by
  have hcomm : (spectralNilp X lam) ^ q₁ * spectralProj X lam =
      spectralProj X lam * (spectralNilp X lam) ^ q₁ :=
    ((commute_spectralNilp_spectralProj X lam lam).pow_left q₁).eq
  rw [mul_assoc (spectralProj X lam), ← mul_assoc ((spectralNilp X lam) ^ q₁), hcomm,
    mul_assoc (spectralProj X lam), ← mul_assoc (spectralProj X lam), spectralProj_mul_self,
    pow_add]

private lemma spectralTerm_mul_ne (X : Matrix ι ι ℂ) {lam mu : ℂ} (hne : lam ≠ mu)
    (q₁ q₂ : ℕ) :
    (spectralProj X lam * (spectralNilp X lam) ^ q₁) *
      (spectralProj X mu * (spectralNilp X mu) ^ q₂) = 0 := by
  have hcomm : (spectralNilp X lam) ^ q₁ * spectralProj X mu =
      spectralProj X mu * (spectralNilp X lam) ^ q₁ :=
    ((commute_spectralNilp_spectralProj X lam mu).pow_left q₁).eq
  rw [mul_assoc (spectralProj X lam), ← mul_assoc ((spectralNilp X lam) ^ q₁), hcomm,
    mul_assoc (spectralProj X mu), ← mul_assoc (spectralProj X lam),
    spectralProj_mul_of_ne hne, zero_mul]

/-- Multiplicativity of `matrixFun` for functions analytic on the spectrum of `X`. -/
theorem matrixFun_mul {f g : ℂ → ℂ} {X : Matrix ι ι ℂ}
    (hf : ∀ lam ∈ eigFinset X, AnalyticAt ℂ f lam)
    (hg : ∀ lam ∈ eigFinset X, AnalyticAt ℂ g lam) :
    matrixFun (fun z ↦ f z * g z) X = matrixFun f X * matrixFun g X := by
  rw [matrixFun_def, matrixFun_def, matrixFun_def, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun lam hlam ↦ ?_).symm
  let m := nilpotencyClass (spectralNilp X lam)
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem lam hlam]
  · rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum, smul_mul_smul_comm, spectralTerm_mul_same]
    rw [← Finset.sum_product', ← Finset.sum_filter_add_sum_filter_not
      (Finset.range m ×ˢ Finset.range m) (fun p : ℕ × ℕ ↦ m ≤ p.1 + p.2)]
    have hsub : ∑ p ∈ (Finset.range m ×ˢ Finset.range m).filter (fun p : ℕ × ℕ ↦ m ≤ p.1 + p.2),
        ((iteratedDeriv p.1 f lam / (p.1.factorial : ℂ)) *
          (iteratedDeriv p.2 g lam / (p.2.factorial : ℂ))) •
          (spectralProj X lam * (spectralNilp X lam) ^ (p.1 + p.2)) = 0 :=
      Finset.sum_eq_zero fun p hp ↦ by
        rw [spectralNilp_pow_eq_zero_of_ge X lam (Finset.mem_filter.mp hp).2, mul_zero, smul_zero]
    rw [hsub, zero_add]
    have hrhs : ∑ q ∈ Finset.range m,
        (iteratedDeriv q (fun z ↦ f z * g z) lam / (q.factorial : ℂ)) •
          (spectralProj X lam * (spectralNilp X lam) ^ q) =
        ∑ q ∈ Finset.range m, ∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f lam / (k.factorial : ℂ)) *
            (iteratedDeriv (q - k) g lam / ((q - k).factorial : ℂ))) •
              (spectralProj X lam * (spectralNilp X lam) ^ q) := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [iteratedDeriv_fun_mul (hf lam hlam).contDiffAt (hg lam hlam).contDiffAt,
        Finset.sum_div, Finset.sum_smul]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hc := choose_div_factorial_eq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      congr 1
      calc (q.choose k : ℂ) * iteratedDeriv k f lam * iteratedDeriv (q - k) g lam /
            (q.factorial : ℂ)
          = ((q.choose k : ℂ) / (q.factorial : ℂ)) * iteratedDeriv k f lam *
              iteratedDeriv (q - k) g lam := by ring
        _ = _ := by rw [hc]; ring
    have hsig : ∑ q ∈ Finset.range m, ∑ k ∈ Finset.range (q + 1),
          ((iteratedDeriv k f lam / (k.factorial : ℂ)) *
            (iteratedDeriv (q - k) g lam / ((q - k).factorial : ℂ))) •
              (spectralProj X lam * (spectralNilp X lam) ^ q) =
        ∑ x ∈ (Finset.range m).sigma (fun q ↦ Finset.range (q + 1)),
          ((iteratedDeriv x.2 f lam / (x.2.factorial : ℂ)) *
            (iteratedDeriv (x.1 - x.2) g lam / ((x.1 - x.2).factorial : ℂ))) •
              (spectralProj X lam * (spectralNilp X lam) ^ x.1) :=
      Finset.sum_sigma' (Finset.range m) (fun q ↦ Finset.range (q + 1)) fun q k ↦
        ((iteratedDeriv k f lam / (k.factorial : ℂ)) *
          (iteratedDeriv (q - k) g lam / ((q - k).factorial : ℂ))) •
            (spectralProj X lam * (spectralNilp X lam) ^ q)
    rw [hrhs, hsig]; symm
    refine Finset.sum_nbij' (fun x ↦ (x.2, x.1 - x.2)) (fun p ↦ ⟨p.1 + p.2, p.1⟩)
      (fun x hx ↦ ?_) (fun p hp ↦ ?_) (fun x hx ↦ ?_) (fun p _ ↦ ?_) (fun x hx ↦ ?_)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hx
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_le] at hp
      simp only [Finset.mem_sigma, Finset.mem_range]; exact ⟨hp.2, by omega⟩
    · simp only [Finset.mem_sigma, Finset.mem_range] at hx
      rcases x with ⟨q, k⟩; dsimp only at hx
      simp only [Sigma.ext_iff, heq_eq_eq, and_true]; omega
    · exact Prod.ext rfl (Nat.add_sub_cancel_left _ _)
    · simp only [Finset.mem_sigma, Finset.mem_range] at hx
      have hadd : x.2 + (x.1 - x.2) = x.1 := by omega
      rw [hadd]
  · intro mu _ hne
    rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun q₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun q₂ _ ↦ ?_
    rw [smul_mul_smul_comm, spectralTerm_mul_ne X hne.symm q₁ q₂, smul_zero]

/-- Monomial identity `matrixFun (fun z ↦ z ^ k) X = X ^ k`. -/
@[simp]
theorem matrixFun_pow (k : ℕ) (X : Matrix ι ι ℂ) :
    matrixFun (fun z ↦ z ^ k) X = X ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hmul : (fun z : ℂ ↦ z ^ (k + 1)) = fun z ↦ z ^ k * id z := by ext z; rw [pow_succ]; rfl
    rw [hmul, matrixFun_mul (f := fun z ↦ z ^ k) (g := id)
      (fun _ _ ↦ analyticAt_id.pow k) (fun _ _ ↦ analyticAt_id), ih, matrixFun_id, pow_succ]

private lemma pow_eq_sum_spectral (k : ℕ) (X : Matrix ι ι ℂ) :
    X ^ k = ∑ lam ∈ eigFinset X, ∑ q ∈ Finset.range (nilpotencyClass (spectralNilp X lam)),
      ((k.choose q : ℂ) * lam ^ (k - q)) • (spectralProj X lam * (spectralNilp X lam) ^ q) := by
  rw [← matrixFun_pow k X, matrixFun_def]
  refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  have hdesc : (k.descFactorial q : ℂ) = (q.factorial : ℂ) * (k.choose q : ℂ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k q
  have hfq : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
  rw [iteratedDeriv_pow k q, hdesc]; congr 1; field_simp

private lemma hasSum_changeOrigin_scalar {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    {R : ℝ≥0∞} (hp : HasFPowerSeriesOnBall f p 0 R) {lam : ℂ}
    (hlam : (‖lam‖₊ : ℝ≥0∞) < R) (q : ℕ) :
    HasSum (fun k : ℕ ↦ (p k (fun _ ↦ 1)) * (k.choose q : ℂ) * lam ^ (k - q))
      (iteratedDeriv q f lam / (q.factorial : ℂ)) := by
  have hrad : (‖lam‖₊ : ℝ≥0∞) < p.radius := lt_of_lt_of_le hlam hp.r_le
  have hpos : 0 < p.radius := lt_of_le_of_lt zero_le hrad
  have hball : lam ∈ Metric.eball (0 : ℂ) p.radius := by
    simpa [Metric.mem_eball, edist_zero_right, eNorm_eq_nnNorm] using hrad
  have hsum_eval : HasSum (fun l : ℕ ↦ p.changeOriginSeries q l (fun _ ↦ lam) (fun _ ↦ 1))
      (p.changeOrigin lam q (fun _ ↦ 1)) :=
    ContinuousMultilinearMap.hasSum_eval
      (by simpa using (p.hasFPowerSeriesOnBall_changeOrigin q hpos).hasSum hball) (fun _ ↦ (1 : ℂ))
  have hval : p.changeOrigin lam q (fun _ ↦ 1) = iteratedDeriv q f lam / (q.factorial : ℂ) := by
    have hfac := (hp.changeOrigin hlam).factorial_smul (1 : ℂ) q
    rw [zero_add, ← iteratedDeriv_eq_iteratedFDeriv, nsmul_eq_mul] at hfac
    have hfq : (q.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    exact eq_div_of_mul_eq hfq ((mul_comm _ _).trans hfac)
  have hterm : ∀ l : ℕ,
      p.changeOriginSeries q l (fun _ ↦ lam) (fun _ ↦ 1) =
        (p (q + l) (fun _ ↦ 1)) * ((q + l).choose q : ℂ) * lam ^ l := by
    intro l; rw [FormalMultilinearSeries.changeOriginSeries, sum_apply, sum_apply]
    have hct : ∀ s : { s : Finset (Fin (q + l)) // s.card = l },
        p.changeOriginSeriesTerm q l s s.2 (fun _ ↦ lam) (fun _ ↦ 1) =
          lam ^ l * p (q + l) (fun _ ↦ 1) := fun s ↦ by
      rw [FormalMultilinearSeries.changeOriginSeriesTerm_apply]
      have hpw : (s.1.piecewise (fun _ ↦ lam) (fun _ ↦ (1 : ℂ))) =
          fun i ↦ (s.1.piecewise (fun _ ↦ lam) (fun _ ↦ (1 : ℂ)) i) • (1 : ℂ) := by ext i; simp
      rw [hpw, (p (q + l)).map_smul_univ]
      have hprod : (∏ i : Fin (q + l), s.1.piecewise (fun _ ↦ lam) (fun _ ↦ (1 : ℂ)) i) =
          lam ^ l := by
        rw [Finset.prod_piecewise, Finset.prod_const, Finset.prod_const_one, mul_one,
          Finset.univ_inter, s.2]
      rw [hprod, smul_eq_mul]
    simp_rw [hct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : Fintype.card { s : Finset (Fin (q + l)) // s.card = l } = (q + l).choose l := by
      rw [Fintype.card_of_subtype (Finset.powersetCard l Finset.univ)
        (fun s ↦ by simp [Finset.mem_powersetCard]), Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin]
    rw [hcard, ← Nat.choose_symm (Nat.le_add_left l q), Nat.add_sub_cancel]; ring
  simp_rw [hterm] at hsum_eval; rw [hval] at hsum_eval
  let a : ℕ → ℂ := fun k ↦ (p k (fun _ ↦ 1)) * (k.choose q : ℂ) * lam ^ (k - q)
  have hshift : HasSum (fun l ↦ a (l + q)) (iteratedDeriv q f lam / (q.factorial : ℂ)) := by
    simpa [a, add_comm, Nat.add_sub_cancel] using hsum_eval
  have hzero : ∑ i ∈ Finset.range q, a i = 0 := Finset.sum_eq_zero fun k hk ↦ by
    simp [a, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
  simpa only [hzero, zero_add] using hshift.sum_range_add

/-- Convergent power-series representation of `matrixFun f X`. -/
theorem hasSum_matrixFun_tsum {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 R) (X : Matrix ι ι ℂ)
    (hR : ∀ lam ∈ eigFinset X, (‖lam‖₊ : ℝ≥0∞) < R) :
    HasSum (fun k : ℕ ↦ (p k (fun _ ↦ 1)) • X ^ k) (matrixFun f X) := by
  have hterm : ∀ lam ∈ eigFinset X, ∀ q ∈ Finset.range (nilpotencyClass (spectralNilp X lam)),
      HasSum (fun k : ℕ ↦ ((p k (fun _ ↦ 1)) * (k.choose q : ℂ) * lam ^ (k - q)) •
          (spectralProj X lam * (spectralNilp X lam) ^ q))
        ((iteratedDeriv q f lam / (q.factorial : ℂ)) •
          (spectralProj X lam * (spectralNilp X lam) ^ q)) := fun lam hlam q _ ↦
    (hasSum_changeOrigin_scalar hp (hR lam hlam) q).smul_const _
  have hsum := hasSum_sum fun lam hlam ↦ hasSum_sum fun q hq ↦ hterm lam hlam q hq
  rw [← matrixFun_def] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [pow_eq_sum_spectral k X, Finset.smul_sum]
  refine Finset.sum_congr rfl fun lam _ ↦ ?_; rw [Finset.smul_sum]
  exact Finset.sum_congr rfl fun q _ ↦ by rw [smul_smul, mul_assoc]

/-- On the open disc of convergence of a power series `p` for `f`, `matrixFun f X` equals the
convergent matrix power series `∑' k, (p k (fun _ ↦ 1)) • X ^ k`. -/
theorem matrixFun_eq_tsum {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} {R : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 R) (X : Matrix ι ι ℂ)
    (hR : ∀ lam ∈ eigFinset X, (‖lam‖₊ : ℝ≥0∞) < R) :
    matrixFun f X = ∑' k : ℕ, (p k (fun _ ↦ 1)) • X ^ k :=
  (hasSum_matrixFun_tsum hp X hR).tsum_eq.symm

/-- For a Hermitian matrix `X`, `matrixFun f X` reduces to the spectral projector sum
`∑ lam ∈ eigFinset X, f lam • spectralProj X lam`. -/
theorem matrixFun_eq_of_isHermitian (f : ℂ → ℂ) {X : Matrix ι ι ℂ} (hX : X.IsHermitian) :
    matrixFun f X = ∑ lam ∈ eigFinset X, f lam • spectralProj X lam := by
  rw [matrixFun_eq_split]
  have h0 : (∑ lam ∈ eigFinset X, ∑ q ∈ Finset.Ico 1 (nilpotencyClass (spectralNilp X lam)),
      (iteratedDeriv q f lam / (q.factorial : ℂ)) • (spectralNilp X lam) ^ q) = 0 :=
    Finset.sum_eq_zero fun lam _ ↦ Finset.sum_eq_zero fun q hq ↦ by
      rw [spectralNilp_eq_zero_of_isHermitian hX lam,
        zero_pow (Nat.ne_of_gt (Finset.mem_Ico.mp hq).1), smul_zero]
  rw [h0, add_zero]

end MatrixFun

end Papers.arxiv_2503_16239
