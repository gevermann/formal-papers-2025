module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Vidya Sagar, Shikha Patel, and Shayan Srinivasa
Garani, "Decoding Algorithms for Two-dimensional Constacyclic Codes over $\mathbb{F}_q$",
arXiv:2505.06201 (v1), https://arxiv.org/abs/2505.06201. Original paper copyright (c) 2025 the
author(s), licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2505_06201/README.md.
-/

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Papers.arxiv_2505_06201.Defs

/-!
# Polynomial Constacyclicity, Common Zero Sets, and FFFT Transforms

This module formalizes the bivariate modular reduction $\{f(x, y)\}_\Omega$, the equivalence between
polynomial and shift constacyclicity (Definition 5 and Definition 6), ideal bases and quotient
submodules (Definition 7), common zero (CZ) and essential common zero (ECZ) sets (Definition 8 and
Remark 1), $(\lambda_1, \lambda_2)$-constacyclic 2-D convolution, and the 1-D / 2-D constacyclic
finite field Fourier transform definitions and spectral nulls (Definitions 9 and 10) from
`arXiv:2505.06201v1`.

## Main declarations

* `Papers.arxiv_2505_06201.reduceBivarMod`,
  `Papers.arxiv_2505_06201.reduceBivarMod_X0_mul_arrayToMvPoly`,
  `Papers.arxiv_2505_06201.reduceBivarMod_X1_mul_arrayToMvPoly`,
  `Papers.arxiv_2505_06201.IsPolyConstacyclicCode2D`, and
  `Papers.arxiv_2505_06201.isPolyConstacyclicCode2D_iff`: bivariate modular reduction
  $\{f(x, y)\}_\Omega \bmod (x^M - \lambda_1, y^N - \lambda_2)$ and Definition 5 $\leftrightarrow$
  Definition 6.
* `Papers.arxiv_2505_06201.constacyclicIdeal2D`,
  `Papers.arxiv_2505_06201.codeToQuotientSubmodule`, and
  `Papers.arxiv_2505_06201.IsIdealBasis2D`: defining ideal
  $\langle x^M - \lambda_1, y^N - \lambda_2 \rangle$, quotient image, and Definition 7.
* `Papers.arxiv_2505_06201.constacyclicConv2D` and `Papers.arxiv_2505_06201.cyclicConv2D`:
  2-D $(\lambda_1, \lambda_2)$-constacyclic and cyclic convolutions.
* `Papers.arxiv_2505_06201.commonRootGrid`, `Papers.arxiv_2505_06201.IsQConjugate`,
  `Papers.arxiv_2505_06201.conjugatePointOrbit`, `Papers.arxiv_2505_06201.commonZeroSet`, and
  `Papers.arxiv_2505_06201.IsEssentialCommonZeroSet`: root grid $V_\circ$, $q$-conjugacy, CZ set
  $V_c$, and ECZ set $\widehat{V}_c$ (Definition 8 and Remark 1).
* `Papers.arxiv_2505_06201.ffft1D`, `Papers.arxiv_2505_06201.iffft1D`,
  `Papers.arxiv_2505_06201.ffft2D`, `Papers.arxiv_2505_06201.iffft2D`,
  `Papers.arxiv_2505_06201.IsArraySpectralNull`, and
  `Papers.arxiv_2505_06201.codeSpectralNullSet`: 1-D and 2-D FFFT/IFFFT and spectral nulls
  (Definitions 9 and 10).

## Source correspondence

* Section 2, Definition 5 (lines 158–163): `reduceBivarMod`, `IsPolyConstacyclicCode2D`,
  `isPolyConstacyclicCode2D_iff`.
* Section 2, lines 189–193 & Definition 7: `constacyclicIdeal2D`, `codeToQuotientSubmodule`,
  `IsIdealBasis2D`.
* Section 2, Eqs. (4)–(5), Definition 8 & Remark 1 (lines 196–218): `commonRootGrid`,
  `IsQConjugate`, `conjugatePointOrbit`, `commonZeroSet`, `IsEssentialCommonZeroSet`,
  `not_isQConjugate_fst_of_isEssentialCommonZeroSet`.
* Section 3, Definition 9 (`\label{Def_1}`, lines 352–362): `ffft1D`, `iffft1D`.
* Section 4, Eqs. `\eqref{2DFFFT}`–`\eqref{vectorTime}` & Definition 10 (lines 406–437, 628–630):
  `ffft2D`, `iffft2D`, `IsArraySpectralNull`, `codeSpectralNullSet`.

## Formalization notes

None in this module.
-/

public section

namespace Papers.arxiv_2505_06201

/-! ### Modular Reduction $\{f(x, y)\}_\Omega$, Definition 5, and Quotient Ideals (Def 7) -/

section PolyModAndIdeals

/-- Modular reduction $\{f(x, y)\}_\Omega$ (Definition 5, line 161), sending $f \in R[x, y]$ to the
`M × N` array representing $f(x, y) \bmod (x^M - \mu_1, y^N - \mu_2)$. -/
noncomputable def reduceBivarMod {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) : MvPolynomial (Fin 2) R →ₗ[R] Matrix (Fin M) (Fin N) R :=
  (Finsupp.linearCombination R fun d : Fin 2 →₀ ℕ ↦
    Matrix.single (⟨d 0 % M, Nat.mod_lt _ (NeZero.pos M)⟩ : Fin M)
      (⟨d 1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)
      ((μ₁ : R) ^ (d 0 / M) * (μ₂ : R) ^ (d 1 / N))).comp
    (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp, grind =]
theorem reduceBivarMod_monomial {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) (d : Fin 2 →₀ ℕ) (r : R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.monomial d r) =
      r • Matrix.single (⟨d 0 % M, Nat.mod_lt _ (NeZero.pos M)⟩ : Fin M)
        (⟨d 1 % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N)
        ((μ₁ : R) ^ (d 0 / M) * (μ₂ : R) ^ (d 1 / N)) := by
  exact Finsupp.linearCombination_single R r d

/-- Reducing `arrayToMvPoly c` modulo $(x^M - \mu_1, y^N - \mu_2)$ recovers `c`. -/
theorem reduceBivarMod_arrayToMvPoly {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (c : Matrix (Fin M) (Fin N) R) :
    reduceBivarMod μ₁ μ₂ (arrayToMvPoly c) = c := by
  classical
  have hterm : ∀ (i' : Fin M) (j' : Fin N),
      MvPolynomial.C (c i' j') * MvPolynomial.X (0 : Fin 2) ^ (i' : ℕ) *
          MvPolynomial.X 1 ^ (j' : ℕ) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (i' : ℕ) + Finsupp.single (1 : Fin 2) (j' : ℕ))
          (c i' j') := by
    intro i' j'
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, mul_one]
  rw [arrayToMvPoly_apply]
  simp only [hterm, map_sum, reduceBivarMod_monomial]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp [Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
        Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt, Nat.div_eq_of_lt i.isLt,
        Nat.div_eq_of_lt j.isLt]
    · intro j' _ hj'
      have hj_ne : (j' : ℕ) % N ≠ (j : ℕ) := by
        rw [Nat.mod_eq_of_lt j'.isLt]; exact fun h ↦ hj' (Fin.ext h)
      simp [Fin.ext_iff, Finsupp.single_eq_of_ne h01.symm, hj_ne]
    · exact fun h ↦ absurd (Finset.mem_univ j) h
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hi_ne : (i' : ℕ) % M ≠ (i : ℕ) := by
      rw [Nat.mod_eq_of_lt i'.isLt]; exact fun h ↦ hi' (Fin.ext h)
    simp [Fin.ext_iff, Finsupp.single_eq_of_ne h01, hi_ne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

private lemma constacyclicShift_sum_single {R : Type*} [CommSemiring R] {L : ℕ} [NeZero L]
    (μ : Rˣ) (v : Fin L → R) (idx : Fin L) :
    (∑ k : Fin L,
      if ((k : ℕ) + 1) % L = (idx : ℕ) then v k * (μ : R) ^ (((k : ℕ) + 1) / L) else 0) =
      TauCeti.constacyclicShift R L μ v idx := by
  classical
  set k₀ : Fin L := (TauCeti.cyclicShiftPerm L).symm idx
  have hk₀_mod : ((k₀ : ℕ) + 1) % L = (idx : ℕ) := by
    have h := congrArg Fin.val (Equiv.apply_symm_apply (TauCeti.cyclicShiftPerm L) idx)
    rwa [TauCeti.cyclicShiftPerm_apply_val] at h
  rw [Finset.sum_eq_single k₀]
  · simp only [hk₀_mod, ↓reduceIte, TauCeti.constacyclicShift_apply]
    have hk₀_lt : (k₀ : ℕ) < L := k₀.isLt
    have hpos : 0 < L := NeZero.pos L
    split_ifs with h0
    · have hk₀_eq : (k₀ : ℕ) + 1 = L := by
        have hm : ((k₀ : ℕ) + 1) % L = 0 := hk₀_mod.trans h0
        rcases Nat.dvd_of_mod_eq_zero hm with ⟨q, hq⟩
        have hq0 : q ≠ 0 := by
          intro hq0
          rw [hq0, mul_zero] at hq
          omega
        have hq_lt : q < 2 := by nlinarith
        have hq1 : q = 1 := by omega
        rw [hq1, mul_one] at hq
        exact hq
      rw [hk₀_eq, Nat.div_self hpos, pow_one]
    · have hk₀_lt2 : (k₀ : ℕ) + 1 < L := by
        by_contra! hge
        have hk₀_eq : (k₀ : ℕ) + 1 = L := by omega
        rw [hk₀_eq, Nat.mod_self] at hk₀_mod
        exact h0 hk₀_mod.symm
      rw [Nat.div_eq_of_lt hk₀_lt2, pow_zero, mul_one]
  · intro k _ hk
    have hne : ((k : ℕ) + 1) % L ≠ (idx : ℕ) := by
      intro hmod
      apply hk
      have hperm : TauCeti.cyclicShiftPerm L k = idx := by
        ext; rw [TauCeti.cyclicShiftPerm_apply_val]; exact hmod
      have hsym : (TauCeti.cyclicShiftPerm L).symm (TauCeti.cyclicShiftPerm L k) = k :=
        Equiv.symm_apply_apply _ k
      rw [hperm] at hsym
      exact hsym.symm
    simp [hne]
  · exact fun h ↦ absurd (Finset.mem_univ k₀) h

/-- Multiplying $c(x, y)$ by $x$ and reducing modulo $(x^M - \mu_1, y^N - \mu_2)$ coincides with
`colConstacyclicShift R M N μ₁ c`. -/
theorem reduceBivarMod_X0_mul_arrayToMvPoly {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (c : Matrix (Fin M) (Fin N) R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 0 * arrayToMvPoly c) =
      colConstacyclicShift R M N μ₁ c := by
  classical
  have hterm : ∀ (i' : Fin M) (j' : Fin N),
      MvPolynomial.X (0 : Fin 2) *
          (MvPolynomial.C (c i' j') * MvPolynomial.X 0 ^ (i' : ℕ) *
            MvPolynomial.X 1 ^ (j' : ℕ)) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) ((i' : ℕ) + 1) + Finsupp.single (1 : Fin 2) (j' : ℕ))
          (c i' j') := by
    intro i' j'
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul, mul_one]
    congr 2
    ext k; fin_cases k <;> simp [Nat.add_comm]
  rw [arrayToMvPoly_apply, Finset.mul_sum]
  simp only [Finset.mul_sum, hterm, map_sum, reduceBivarMod_monomial]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, colConstacyclicShift_apply,
    Matrix.single_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Finset.sum_comm, Finset.sum_eq_single j]
  · convert constacyclicShift_sum_single μ₁ (fun k ↦ c k j) i using 2 with i'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h01.symm, add_zero, zero_add, Nat.mod_eq_of_lt j.isLt,
      Nat.div_eq_of_lt j.isLt, pow_zero, mul_one, Fin.ext_iff, and_true]
    split_ifs <;> ring
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun i' _ ↦ ?_
    have hj_ne : (j' : ℕ) % N ≠ (j : ℕ) := by
      rw [Nat.mod_eq_of_lt j'.isLt]; exact fun h ↦ hj' (Fin.ext h)
    simp [Fin.ext_iff, Finsupp.single_eq_of_ne h01.symm, hj_ne]
  · exact fun h ↦ absurd (Finset.mem_univ j) h

/-- Multiplying $c(x, y)$ by $y$ and reducing modulo $(x^M - \mu_1, y^N - \mu_2)$ coincides with
`rowConstacyclicShift R M N μ₂ c`. -/
theorem reduceBivarMod_X1_mul_arrayToMvPoly {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (c : Matrix (Fin M) (Fin N) R) :
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 1 * arrayToMvPoly c) =
      rowConstacyclicShift R M N μ₂ c := by
  classical
  have hterm : ∀ (i' : Fin M) (j' : Fin N),
      MvPolynomial.X (1 : Fin 2) *
          (MvPolynomial.C (c i' j') * MvPolynomial.X 0 ^ (i' : ℕ) *
            MvPolynomial.X 1 ^ (j' : ℕ)) =
        MvPolynomial.monomial
          (Finsupp.single (0 : Fin 2) (i' : ℕ) + Finsupp.single (1 : Fin 2) ((j' : ℕ) + 1))
          (c i' j') := by
    intro i' j'
    rw [MvPolynomial.C_mul_X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
      one_mul, mul_one]
    congr 2
    ext k; fin_cases k <;> simp [Nat.add_comm]
  rw [arrayToMvPoly_apply, Finset.mul_sum]
  simp only [Finset.mul_sum, hterm, map_sum, reduceBivarMod_monomial]
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, rowConstacyclicShift_apply,
    Matrix.single_apply]
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  rw [Finset.sum_eq_single i]
  · convert constacyclicShift_sum_single μ₂ (c i) j using 2 with j'
    simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01,
      Finsupp.single_eq_of_ne h01.symm, add_zero, zero_add, Nat.mod_eq_of_lt i.isLt,
      Nat.div_eq_of_lt i.isLt, pow_zero, one_mul, Fin.ext_iff, true_and]
    split_ifs <;> ring
  · intro i' _ hi'
    refine Finset.sum_eq_zero fun j' _ ↦ ?_
    have hi_ne : (i' : ℕ) % M ≠ (i : ℕ) := by
      rw [Nat.mod_eq_of_lt i'.isLt]; exact fun h ↦ hi' (Fin.ext h)
    simp [Fin.ext_iff, Finsupp.single_eq_of_ne h01, hi_ne]
  · exact fun h ↦ absurd (Finset.mem_univ i) h

/-- Definition 5 (lines 158–163): polynomial formulation of a 2-D `(μ₁, μ₂)`-constacyclic code. -/
def IsPolyConstacyclicCode2D {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) : Prop :=
  ∀ c ∈ C,
    reduceBivarMod μ₁ μ₂ (MvPolynomial.X 0 * arrayToMvPoly c) ∈ C ∧
      reduceBivarMod μ₁ μ₂ (MvPolynomial.X 1 * arrayToMvPoly c) ∈ C

/-- Equivalence of Definition 5 (polynomial modular shift) and Definition 6 (column and row
constacyclic shifts). -/
theorem isPolyConstacyclicCode2D_iff {R : Type*} [CommSemiring R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    IsPolyConstacyclicCode2D μ₁ μ₂ C ↔ IsConstacyclicCode2D μ₁ μ₂ C := by
  rw [isConstacyclicCode2D_iff, isColConstacyclicCode_iff, isRowConstacyclicCode_iff]
  simp only [IsPolyConstacyclicCode2D, reduceBivarMod_X0_mul_arrayToMvPoly,
    reduceBivarMod_X1_mul_arrayToMvPoly]
  exact ⟨fun h ↦ ⟨fun c hc ↦ (h c hc).1, fun c hc ↦ (h c hc).2⟩,
    fun ⟨h₁, h₂⟩ c hc ↦ ⟨h₁ c hc, h₂ c hc⟩⟩

/-- Defining ideal $\langle x^M - \mu_1, y^N - \mu_2 \rangle \subseteq R[x, y]$ (line 190). -/
noncomputable def constacyclicIdeal2D {R : Type*} [CommRing R] (M N : ℕ) (μ₁ μ₂ : Rˣ) :
    Ideal (MvPolynomial (Fin 2) R) :=
  Ideal.span {MvPolynomial.X 0 ^ M - MvPolynomial.C (μ₁ : R),
    MvPolynomial.X 1 ^ N - MvPolynomial.C (μ₂ : R)}

theorem constacyclicIdeal2D_def {R : Type*} [CommRing R] (M N : ℕ) (μ₁ μ₂ : Rˣ) :
    constacyclicIdeal2D M N μ₁ μ₂ =
      Ideal.span {MvPolynomial.X 0 ^ M - MvPolynomial.C (μ₁ : R),
        MvPolynomial.X 1 ^ N - MvPolynomial.C (μ₂ : R)} := by
  rfl

/-- Preimage submodule in $R[x, y]$ corresponding to a 2-D linear code `C` under
`reduceBivarMod μ₁ μ₂`. -/
noncomputable def codePreimageSubmodule2D {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    Submodule R (MvPolynomial (Fin 2) R) :=
  C.comap (reduceBivarMod μ₁ μ₂)

theorem codePreimageSubmodule2D_def {R : Type*} [CommRing R] {M N : ℕ}
    [NeZero M] [NeZero N] (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    codePreimageSubmodule2D μ₁ μ₂ C = C.comap (reduceBivarMod μ₁ μ₂) := by
  rfl

/-- Image of a 2-D linear code `C` in $R[x, y] / \langle x^M - \mu_1, y^N - \mu_2 \rangle$
(lines 189–190). -/
noncomputable def codeToQuotientSubmodule {R : Type*} [CommRing R] {M N : ℕ}
    (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    Submodule R (MvPolynomial (Fin 2) R ⧸ constacyclicIdeal2D M N μ₁ μ₂) :=
  C.map ((Ideal.Quotient.mkₐ R (constacyclicIdeal2D M N μ₁ μ₂)).toLinearMap.comp arrayToMvPoly)

theorem codeToQuotientSubmodule_def {R : Type*} [CommRing R] {M N : ℕ}
    (μ₁ μ₂ : Rˣ) (C : TwoDimLinearCode R M N) :
    codeToQuotientSubmodule μ₁ μ₂ C =
      C.map ((Ideal.Quotient.mkₐ R (constacyclicIdeal2D M N μ₁ μ₂)).toLinearMap.comp
        arrayToMvPoly) := by
  rfl

/-- Definition 7 (lines 191–193): `B ⊆ C` is an ideal basis of a 2-D `(μ₁, μ₂)`-constacyclic code
`C` if `C` is `(μ₁, μ₂)`-constacyclic, `B ⊆ C`, and `C` is the smallest `(μ₁, μ₂)`-constacyclic
code containing `B`. -/
def IsIdealBasis2D {R : Type*} [Semiring R] {M N : ℕ} (μ₁ μ₂ : Rˣ)
    (C : TwoDimLinearCode R M N) (B : Set (Matrix (Fin M) (Fin N) R)) : Prop :=
  IsConstacyclicCode2D μ₁ μ₂ C ∧ B ⊆ C ∧
    ∀ D : TwoDimLinearCode R M N, IsConstacyclicCode2D μ₁ μ₂ D → B ⊆ D → C ≤ D

@[simp, grind =]
theorem isIdealBasis2D_iff {R : Type*} [Semiring R] {M N : ℕ} {μ₁ μ₂ : Rˣ}
    {C : TwoDimLinearCode R M N} {B : Set (Matrix (Fin M) (Fin N) R)} :
    IsIdealBasis2D μ₁ μ₂ C B ↔
      IsConstacyclicCode2D μ₁ μ₂ C ∧ B ⊆ C ∧
        ∀ D : TwoDimLinearCode R M N, IsConstacyclicCode2D μ₁ μ₂ D → B ⊆ D → C ≤ D := by
  rfl

/-- 2-D `(μ₁, μ₂)`-constacyclic convolution of `a, b : Matrix (Fin M) (Fin N) R`, corresponding to
polynomial multiplication modulo $(x^M - \mu_1, y^N - \mu_2)$. -/
def constacyclicConv2D {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : R) (a b : Matrix (Fin M) (Fin N) R) : Matrix (Fin M) (Fin N) R :=
  Matrix.of fun i j ↦
    ∑ i' : Fin M, ∑ j' : Fin N,
      (if (i : ℕ) < (i' : ℕ) then μ₁ else 1) *
        (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) *
        a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
          ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
        b i' j'

@[simp, grind =]
theorem constacyclicConv2D_apply {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (μ₁ μ₂ : R) (a b : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    constacyclicConv2D μ₁ μ₂ a b i j =
      ∑ i' : Fin M, ∑ j' : Fin N,
        (if (i : ℕ) < (i' : ℕ) then μ₁ else 1) *
          (if (j : ℕ) < (j' : ℕ) then μ₂ else 1) *
          a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
            ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
          b i' j' := by
  rfl

/-- Standard 2-D cyclic convolution (`μ₁ = 1`, `μ₂ = 1`, Theorem 6(2), line 571). -/
def cyclicConv2D {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (a b : Matrix (Fin M) (Fin N) R) : Matrix (Fin M) (Fin N) R :=
  Matrix.of fun i j ↦
    ∑ i' : Fin M, ∑ j' : Fin N,
      a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
        ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
      b i' j'

@[simp, grind =]
theorem cyclicConv2D_apply {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (a b : Matrix (Fin M) (Fin N) R) (i : Fin M) (j : Fin N) :
    cyclicConv2D a b i j =
      ∑ i' : Fin M, ∑ j' : Fin N,
        a ⟨((i : ℕ) + M - (i' : ℕ)) % M, Nat.mod_lt _ (NeZero.pos M)⟩
          ⟨((j : ℕ) + N - (j' : ℕ)) % N, Nat.mod_lt _ (NeZero.pos N)⟩ *
        b i' j' := by
  rfl

@[simp, grind =]
theorem constacyclicConv2D_one_one {R : Type*} [CommSemiring R] {M N : ℕ} [NeZero M] [NeZero N]
    (a b : Matrix (Fin M) (Fin N) R) :
    constacyclicConv2D (1 : R) (1 : R) a b = cyclicConv2D a b := by
  ext i j
  simp [constacyclicConv2D_apply, cyclicConv2D_apply]

end PolyModAndIdeals

/-! ### Common Root Grid $V_\circ$, $q$-Conjugacy, CZ Set $V_c$, and ECZ Set $\widehat{V}_c$ -/

section CommonZeroSet

/-- Eq. (4) (line 197): the root grid
$V_\circ = \{(a, b) \in E \times E \mid a^M = \mu_1 \wedge b^N = \mu_2\}$. -/
def commonRootGrid {F : Type*} [CommSemiring F] (E : Type*) [CommSemiring E] [Algebra F E]
    (M N : ℕ) (μ₁ μ₂ : F) : Set (E × E) :=
  {p : E × E | p.1 ^ M = algebraMap F E μ₁ ∧ p.2 ^ N = algebraMap F E μ₂}

@[simp, grind =]
theorem mem_commonRootGrid_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {p : E × E} :
    p ∈ commonRootGrid E M N μ₁ μ₂ ↔
      p.1 ^ M = algebraMap F E μ₁ ∧ p.2 ^ N = algebraMap F E μ₂ := by
  rfl

/-- Two distinct elements `ξ₁, ξ₂ : E` are conjugate with respect to $\mathbb{F}_{q^m}$ (taking
$q_{\mathrm{eff}} = q^m$) if `ξ₁ ≠ ξ₂` and `ξ₁ = ξ₂ ^ (q_eff ^ k)` for some `k > 0` (line 203). -/
def IsQConjugate {E : Type*} [Monoid E] (q_eff : ℕ) (ξ₁ ξ₂ : E) : Prop :=
  ξ₁ ≠ ξ₂ ∧ ∃ k : ℕ, 0 < k ∧ ξ₁ = ξ₂ ^ (q_eff ^ k)

@[simp, grind =]
theorem isQConjugate_iff {E : Type*} [Monoid E] {q_eff : ℕ} {ξ₁ ξ₂ : E} :
    IsQConjugate q_eff ξ₁ ξ₂ ↔ ξ₁ ≠ ξ₂ ∧ ∃ k : ℕ, 0 < k ∧ ξ₁ = ξ₂ ^ (q_eff ^ k) := by
  rfl

/-- The diagonal Frobenius conjugate point set $\{(a^{q^i}, b^{q^i}) \mid i \in \mathbb{N}\}$
(line 203). -/
def conjugatePointOrbit {E : Type*} [Monoid E] (q : ℕ) (p : E × E) : Set (E × E) :=
  {r : E × E | ∃ i : ℕ, r = (p.1 ^ (q ^ i), p.2 ^ (q ^ i))}

@[simp, grind =]
theorem mem_conjugatePointOrbit_iff {E : Type*} [Monoid E] {q : ℕ} {p r : E × E} :
    r ∈ conjugatePointOrbit q p ↔ ∃ i : ℕ, r = (p.1 ^ (q ^ i), p.2 ^ (q ^ i)) := by
  rfl

/-- Definition 8 (lines 213–215): the common zero (CZ) set $V_c = V_\circ \cap V_1$ of `C`. -/
def commonZeroSet {F : Type*} [CommSemiring F] (E : Type*) [CommSemiring E] [Algebra F E]
    {M N : ℕ} (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N) : Set (E × E) :=
  {p ∈ commonRootGrid E M N μ₁ μ₂ | ∀ c ∈ C, evalArray c p.1 p.2 = 0}

@[simp, grind =]
theorem mem_commonZeroSet_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {p : E × E} :
    p ∈ commonZeroSet E μ₁ μ₂ C ↔
      (p.1 ^ M = algebraMap F E μ₁ ∧ p.2 ^ N = algebraMap F E μ₂) ∧
        ∀ c ∈ C, evalArray c p.1 p.2 = 0 := by
  rfl

/-- Definition 8 (lines 203–215): `VcHat` is an essential common zero (ECZ) set $\widehat{V}_c$ of
`C` if `VcHat ⊆ V_c`, the `q`-conjugate orbits of `VcHat` partition `V_c`, and first components of
points in `VcHat` are never distinct `q`-conjugates. -/
def IsEssentialCommonZeroSet {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} (q : ℕ) (μ₁ μ₂ : F) (C : TwoDimLinearCode F M N) (VcHat : Set (E × E)) : Prop :=
  VcHat ⊆ commonZeroSet E μ₁ μ₂ C ∧
    (⋃ p ∈ VcHat, conjugatePointOrbit q p) = commonZeroSet E μ₁ μ₂ C ∧
    VcHat.PairwiseDisjoint (conjugatePointOrbit q) ∧
    ∀ p₁ ∈ VcHat, ∀ p₂ ∈ VcHat, ¬ IsQConjugate q p₁.1 p₂.1

@[simp, grind =]
theorem isEssentialCommonZeroSet_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {q : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {VcHat : Set (E × E)} :
    IsEssentialCommonZeroSet q μ₁ μ₂ C VcHat ↔
      VcHat ⊆ commonZeroSet E μ₁ μ₂ C ∧
        (⋃ p ∈ VcHat, conjugatePointOrbit q p) = commonZeroSet E μ₁ μ₂ C ∧
        VcHat.PairwiseDisjoint (conjugatePointOrbit q) ∧
        ∀ p₁ ∈ VcHat, ∀ p₂ ∈ VcHat, ¬ IsQConjugate q p₁.1 p₂.1 := by
  rfl

/-- Remark 1 (lines 216–218): for any `p₁, p₂ ∈ VcHat` in an ECZ set, their first components are
not `q`-conjugates (`¬ IsQConjugate q p₁.1 p₂.1`), though `p₁.1 = p₂.1` is permitted. -/
theorem not_isQConjugate_fst_of_isEssentialCommonZeroSet
    {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {q : ℕ} {μ₁ μ₂ : F} {C : TwoDimLinearCode F M N} {VcHat : Set (E × E)}
    (hHat : IsEssentialCommonZeroSet q μ₁ μ₂ C VcHat)
    {p₁ p₂ : E × E} (hp₁ : p₁ ∈ VcHat) (hp₂ : p₂ ∈ VcHat) :
    ¬ IsQConjugate q p₁.1 p₂.1 :=
  hHat.2.2.2 p₁ hp₁ p₂ hp₂

end CommonZeroSet

/-! ### 1-D and 2-D Finite Field Fourier Transforms and Spectral Nulls (Defs 9 & 10) -/

section FFFTDefs

/-- Definition 9 (`\label{Def_1}`, lines 352–362): the 1-D constacyclic finite field Fourier
transform `ffft1D γ ξ a : Fin M → E` mapping `a : Fin M → F` to
$A_j = \sum_{i=0}^{M-1} a_i (\gamma \xi^j)^i$. -/
def ffft1D {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M : ℕ}
    (γ ξ : E) (a : Fin M → F) : Fin M → E :=
  fun j ↦ ∑ i : Fin M, algebraMap F E (a i) * (γ * ξ ^ (j : ℕ)) ^ (i : ℕ)

theorem ffft1D_def {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M : ℕ}
    (γ ξ : E) (a : Fin M → F) :
    ffft1D γ ξ a =
      fun (j : Fin M) ↦ ∑ i : Fin M, algebraMap F E (a i) * (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) := by
  rfl

@[simp, grind =]
theorem ffft1D_apply {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M : ℕ}
    (γ ξ : E) (a : Fin M → F) (j : Fin M) :
    ffft1D γ ξ a j = ∑ i : Fin M, algebraMap F E (a i) * (γ * ξ ^ (j : ℕ)) ^ (i : ℕ) := by
  rfl

/-- Inverse 1-D constacyclic finite field Fourier transform (Lemma 2, line 368):
$a_i = (M \gamma^i)^{-1} \sum_{j=0}^{M-1} \xi^{-ij} A_j$. -/
def iffft1D {E : Type*} [Field E] {M : ℕ} (γ ξ : E) (A : Fin M → E) : Fin M → E :=
  fun i ↦ ((M : E) * γ ^ (i : ℕ))⁻¹ * ∑ j : Fin M, (ξ ^ ((i : ℕ) * (j : ℕ)))⁻¹ * A j

@[simp, grind =]
theorem iffft1D_apply {E : Type*} [Field E] {M : ℕ} (γ ξ : E) (A : Fin M → E) (i : Fin M) :
    iffft1D γ ξ A i =
      ((M : E) * γ ^ (i : ℕ))⁻¹ * ∑ j : Fin M, (ξ ^ ((i : ℕ) * (j : ℕ)))⁻¹ * A j := by
  rfl

/-- Section 4.1, Eqs. `\eqref{2DFFFT}`–`\eqref{vectorFreq}` (lines 408–422): the 2-D constacyclic
finite field Fourier transform mapping `c : Matrix (Fin M) (Fin N) F` to
`C : Matrix (Fin M) (Fin N) E`. -/
def ffft2D {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (c : Matrix (Fin M) (Fin N) F) : Matrix (Fin M) (Fin N) E :=
  Matrix.of fun θ φ ↦
    ∑ i : Fin M, ∑ j : Fin N,
      algebraMap F E (c i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ)

theorem ffft2D_def {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (c : Matrix (Fin M) (Fin N) F) :
    ffft2D γ β ζ₁ ζ₂ c =
      Matrix.of fun (θ : Fin M) (φ : Fin N) ↦
        ∑ i : Fin M, ∑ j : Fin N,
          algebraMap F E (c i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) := by
  rfl

@[simp, grind =]
theorem ffft2D_apply {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (c : Matrix (Fin M) (Fin N) F) (θ : Fin M) (φ : Fin N) :
    ffft2D γ β ζ₁ ζ₂ c θ φ =
      ∑ i : Fin M, ∑ j : Fin N,
        algebraMap F E (c i j) * (γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ) * (β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ) := by
  rfl

/-- The 2-D FFFT of the zero array is the zero array. -/
theorem ffft2D_zero {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) :
    ffft2D γ β ζ₁ ζ₂ (0 : Matrix (Fin M) (Fin N) F) = 0 := by
  ext θ φ
  simp [ffft2D_apply]

/-- The 2-D FFFT is additive (`FFFT(c + e) = FFFT(c) + FFFT(e)`, Eq. (28), line 1239). -/
theorem ffft2D_add {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (c₁ c₂ : Matrix (Fin M) (Fin N) F) :
    ffft2D γ β ζ₁ ζ₂ (c₁ + c₂) = ffft2D γ β ζ₁ ζ₂ c₁ + ffft2D γ β ζ₁ ζ₂ c₂ := by
  ext θ φ
  simp [ffft2D_apply, map_add, add_mul, Finset.sum_add_distrib]

/-- Section 4.1, Eq. `\eqref{vectorTime}` (lines 431–437): inverse 2-D constacyclic finite field
Fourier transform `iffft2D γ β ζ₁ ζ₂ C`. -/
def iffft2D {E : Type*} [Field E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (C : Matrix (Fin M) (Fin N) E) : Matrix (Fin M) (Fin N) E :=
  Matrix.of fun i j ↦
    ((M : E) * (N : E))⁻¹ *
      ∑ θ : Fin M, ∑ φ : Fin N,
        C θ φ * ((γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ))⁻¹ * ((β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ))⁻¹

@[simp, grind =]
theorem iffft2D_apply {E : Type*} [Field E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (C : Matrix (Fin M) (Fin N) E) (i : Fin M) (j : Fin N) :
    iffft2D γ β ζ₁ ζ₂ C i j =
      ((M : E) * (N : E))⁻¹ *
        ∑ θ : Fin M, ∑ φ : Fin N,
          C θ φ * ((γ * ζ₁ ^ (θ : ℕ)) ^ (i : ℕ))⁻¹ * ((β * ζ₂ ^ (φ : ℕ)) ^ (j : ℕ))⁻¹ := by
  rfl

/-- Definition 10 (lines 628–630): coordinate `(θ, φ)` is a spectral null of `c` if
`ffft2D γ β ζ₁ ζ₂ c θ φ = 0`. -/
def IsArraySpectralNull {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (c : Matrix (Fin M) (Fin N) F) (θ : Fin M) (φ : Fin N) : Prop :=
  ffft2D γ β ζ₁ ζ₂ c θ φ = 0

@[simp, grind =]
theorem isArraySpectralNull_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {γ β ζ₁ ζ₂ : E} {c : Matrix (Fin M) (Fin N) F} {θ : Fin M} {φ : Fin N} :
    IsArraySpectralNull γ β ζ₁ ζ₂ c θ φ ↔ ffft2D γ β ζ₁ ζ₂ c θ φ = 0 := by
  rfl

/-- Definition 10 & Section 5.4 (`\widetilde{\mathbb{E}}`, lines 628–630, 1248–1251): common
spectral null coordinates `(θ, φ)` of a 2-D linear code `C`. -/
def codeSpectralNullSet {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E] {M N : ℕ}
    (γ β ζ₁ ζ₂ : E) (C : TwoDimLinearCode F M N) : Set (Fin M × Fin N) :=
  {p : Fin M × Fin N | ∀ c ∈ C, ffft2D γ β ζ₁ ζ₂ c p.1 p.2 = 0}

@[simp, grind =]
theorem mem_codeSpectralNullSet_iff {F E : Type*} [CommSemiring F] [CommSemiring E] [Algebra F E]
    {M N : ℕ} {γ β ζ₁ ζ₂ : E} {C : TwoDimLinearCode F M N} {p : Fin M × Fin N} :
    p ∈ codeSpectralNullSet γ β ζ₁ ζ₂ C ↔ ∀ c ∈ C, ffft2D γ β ζ₁ ζ₂ c p.1 p.2 = 0 := by
  rfl

end FFFTDefs

end Papers.arxiv_2505_06201
end
