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

public import PaperLib.Analysis.NormedSpace.PadicHilbert
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# $p$-adic Hilbert Spaces and Orthonormal Bases

This module formalizes the foundational $p$-adic Hilbert space definitions, finite-dimensional
orthonormal basis theory, operator counterexamples, and unitary characterization from Section 2 of
K. Mahesh Krishna, *p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`, source
`P-ADIC_GHOBBER-JAMING.tex`), built directly on the canonical
non-Archimedean inner-product and Hilbert-space carriers in
`PaperLib.Analysis.NormedSpace.PadicHilbert` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18913.padicPi_isPadicHilbertSpace`,
  `Papers.arxiv_2506_18913.pi_isPadicHilbertSpace`: canonical links showing that Kalisch's
  coordinate spaces `Fin d → ℚ_[p]` and `ι → K` satisfy `NormedSpace.IsPadicHilbertSpace`.
* `Papers.arxiv_2506_18913.IsPadicOrthonormalBasis`: predicate characterizing a basis
  `τ : Module.Basis ι K X` of a `NormedSpace.PadicInnerProductSpace K X` with `‖τ j‖ ≤ 1`,
  `padicInner K (τ j) (τ j) = 1`, and `padicInner K (τ j) (τ k) = 0` for `j ≠ k`, together with
  `_def`/`_iff` unfolding API, `norm_eq_one`, `repr_apply`, `fourier_expansion`, `parseval_norm`,
  `parseval_inner`, `norm_sum_smul`, `isPadicOrthonormalBasis_piBasisFun`, and `unitaryEquiv`.
* `Papers.arxiv_2506_18913.IsPadicLinearIsometry`,
  `Papers.arxiv_2506_18913.IsPadicPreservesInner`,
  `Papers.arxiv_2506_18913.IsPadicUnitary`: linear isometries, inner-product preserving linear
  maps, and unitary linear isometric equivalences, together with concrete counterexamples on
  `Fin 2 → ℚ_[5]` (`exists_padicIsometry_not_preservesInner` and
  `exists_padicPreservesInner_not_isometry`) showing that neither property implies the other.
* `Papers.arxiv_2506_18913.isPadicOrthonormalBasis_iff_exists_unitary`: characterization of all
  $p$-adic orthonormal bases as unitary images of a fixed orthonormal basis.

## Source correspondence

- Definition 2.1 (`\label{PADICDEF}`, lines 155--163): realized via
  `NormedSpace.IsPadicInnerProduct`, `NormedSpace.IsPadicHilbertSpace`, and
  `NormedSpace.PadicInnerProductSpace`.
- Example 2.2 (`\label{E}`, lines 165--175): realized via `NormedSpace.isPadicHilbertSpace_padicPi`
  and `NormedSpace.isPadicHilbertSpace_pi` (`padicPi_isPadicHilbertSpace`,
  `pi_isPadicHilbertSpace`).
- Definition 2.3 (`\label{PONB}`, lines 177--183): `IsPadicOrthonormalBasis`.
- Remark (lines 184--188): `IsPadicOrthonormalBasis.norm_eq_one`.
- Properties (i)--(iv) (lines 189--207): `IsPadicOrthonormalBasis.fourier_expansion`,
  `IsPadicOrthonormalBasis.parseval_norm`, `IsPadicOrthonormalBasis.parseval_inner`, and
  `IsPadicOrthonormalBasis.norm_sum_smul`.
- Non-equivalence of isometry and inner-product preservation (lines 208--215):
  `IsPadicLinearIsometry`, `IsPadicPreservesInner`, `IsPadicUnitary`,
  `exists_padicIsometry_not_preservesInner`, and `exists_padicPreservesInner_not_isometry`.
- Theorem 2.4 (lines 217--238): `IsPadicOrthonormalBasis.unitaryEquiv` and
  `isPadicOrthonormalBasis_iff_exists_unitary`.

## Formalization Notes

In Definition 2.1 (`\label{PADICDEF}`, item (iii), line 160), the source text displays
`\langle \alpha x + y, z \rangle = \alpha \langle x, y \rangle + \langle y, z \rangle`, with a
typographical `y` in place of `z` in the first right-hand term; we use the intended bilinear axiom
`NormedSpace.IsPadicInnerProduct` (`α * B x z + B y z`).
-/

public section

namespace Papers.arxiv_2506_18913

open scoped NNReal

/-! ### Canonical finite-dimensional $p$-adic Hilbert space models -/

/-- For any prime `p` and dimension `d`, Kalisch's coordinate space `Fin d → ℚ_[p]` equipped with
the supremum norm is a $p$-adic Hilbert space. -/
theorem padicPi_isPadicHilbertSpace (p d : ℕ) [Fact p.Prime] :
    NormedSpace.IsPadicHilbertSpace ℚ_[p] (Fin d → ℚ_[p]) :=
  NormedSpace.isPadicHilbertSpace_padicPi p d

/-- Over any complete ultrametric normed field `K` and finite index type `ι`, the coordinate space
`ι → K` equipped with the supremum norm is a $p$-adic Hilbert space. -/
theorem pi_isPadicHilbertSpace (K ι : Type*) [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [Fintype ι] :
    NormedSpace.IsPadicHilbertSpace K (ι → K) :=
  NormedSpace.isPadicHilbertSpace_pi K ι

/-! ### $p$-adic orthonormal bases and basic properties -/

section PadicInnerHelpers

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

private theorem padicInner_symm (x y : X) :
    NormedSpace.padicInner K x y = NormedSpace.padicInner K y x :=
  NormedSpace.PadicInnerProductSpace.padicInner_symm x y

private theorem padicInner_add_left (x y z : X) :
    NormedSpace.padicInner K (x + y) z =
      NormedSpace.padicInner K x z + NormedSpace.padicInner K y z :=
  NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner.add_left x y z

private theorem padicInner_smul_left (c : K) (x y : X) :
    NormedSpace.padicInner K (c • x) y = c * NormedSpace.padicInner K x y :=
  NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner.smul_left c x y

private theorem padicInner_sum_left {κ : Type*} (s : Finset κ) (f : κ → X) (y : X) :
    NormedSpace.padicInner K (∑ i ∈ s, f i) y =
      ∑ i ∈ s, NormedSpace.padicInner K (f i) y :=
  NormedSpace.PadicInnerProductSpace.isPadicInnerProduct_padicInner.sum_left s f y

private theorem padicInner_pi_eq {K' ι' : Type*} [NormedField K'] [IsUltrametricDist K']
    [Fintype ι'] (a b : ι' → K') :
    NormedSpace.padicInner K' a b = NormedSpace.piPadicInner a b :=
  NormedSpace.padicInner_pi_apply a b

end PadicInnerHelpers

/-- An algebraic basis `τ : Module.Basis ι K X` of a non-Archimedean inner product space `X`
over `K` is a **$p$-adic orthonormal basis** if every basis vector satisfies `‖τ j‖ ≤ 1`,
`padicInner K (τ j) (τ j) = 1`, and `padicInner K (τ j) (τ k) = 0` for `j ≠ k`. -/
def IsPadicOrthonormalBasis (K : Type*) {X ι : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (τ : Module.Basis ι K X) : Prop :=
  (∀ j : ι, ‖τ j‖ ≤ 1) ∧
  (∀ j : ι, NormedSpace.padicInner K (τ j) (τ j) = 1) ∧
  (∀ ⦃j k : ι⦄, j ≠ k → NormedSpace.padicInner K (τ j) (τ k) = 0)

section OrthonormalBasisAPI

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Equivalence unfolding `IsPadicOrthonormalBasis` into its norm bound and orthogonality
clauses. -/
@[simp]
theorem isPadicOrthonormalBasis_iff (τ : Module.Basis ι K X) :
    IsPadicOrthonormalBasis K τ ↔
      (∀ j : ι, ‖τ j‖ ≤ 1) ∧
      (∀ j : ι, NormedSpace.padicInner K (τ j) (τ j) = 1) ∧
      (∀ ⦃j k : ι⦄, j ≠ k → NormedSpace.padicInner K (τ j) (τ k) = 0) :=
  Iff.rfl

/-- Equivalence characterizing `IsPadicOrthonormalBasis` using Kronecker delta. -/
theorem isPadicOrthonormalBasis_iff_ite [DecidableEq ι] (τ : Module.Basis ι K X) :
    IsPadicOrthonormalBasis K τ ↔
      (∀ j : ι, ‖τ j‖ ≤ 1) ∧
        ∀ j k : ι, NormedSpace.padicInner K (τ j) (τ k) = if j = k then 1 else 0 := by
  refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, fun j k ↦ ?_⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
  · split_ifs with hjk
    · subst hjk; exact h2 j
    · exact h3 hjk
  · simpa using h2 j j
  · simpa [hjk] using h2 j k

/-- Definitional characterization of `IsPadicOrthonormalBasis` using Kronecker delta. -/
theorem isPadicOrthonormalBasis_def [DecidableEq ι] (τ : Module.Basis ι K X) :
    IsPadicOrthonormalBasis K τ =
      ((∀ j : ι, ‖τ j‖ ≤ 1) ∧
        ∀ j k : ι, NormedSpace.padicInner K (τ j) (τ k) = if j = k then 1 else 0) :=
  propext (isPadicOrthonormalBasis_iff_ite τ)

namespace IsPadicOrthonormalBasis

variable {τ : Module.Basis ι K X}

/-- Every vector in a $p$-adic orthonormal basis has norm at most `1`. -/
theorem norm_le_one (hτ : IsPadicOrthonormalBasis K τ) (j : ι) : ‖τ j‖ ≤ 1 := hτ.1 j

/-- Self inner product of a $p$-adic orthonormal basis vector equals `1`. -/
theorem inner_self (hτ : IsPadicOrthonormalBasis K τ) (j : ι) :
    NormedSpace.padicInner K (τ j) (τ j) = 1 := hτ.2.1 j

/-- Distinct vectors of a $p$-adic orthonormal basis are orthogonal with respect to `padicInner`. -/
theorem inner_ne (hτ : IsPadicOrthonormalBasis K τ) {j k : ι} (hjk : j ≠ k) :
    NormedSpace.padicInner K (τ j) (τ k) = 0 := hτ.2.2 hjk

/-- Kronecker-delta inner product formula for a $p$-adic orthonormal basis. -/
theorem inner_eq_ite [DecidableEq ι] (hτ : IsPadicOrthonormalBasis K τ) (j k : ι) :
    NormedSpace.padicInner K (τ j) (τ k) = if j = k then 1 else 0 := by
  split_ifs with hjk
  · subst hjk; exact hτ.inner_self j
  · exact hτ.inner_ne hjk

/-- Every vector in a $p$-adic orthonormal basis has norm equal to `1`. -/
theorem norm_eq_one (hτ : IsPadicOrthonormalBasis K τ) (j : ι) : ‖τ j‖ = 1 := by
  have h1 : (1 : ℝ) ≤ ‖τ j‖ * ‖τ j‖ := by
    have hself : ‖NormedSpace.padicInner K (τ j) (τ j)‖ ≤ ‖τ j‖ * ‖τ j‖ :=
      NormedSpace.PadicInnerProductSpace.norm_padicInner_le (τ j) (τ j)
    rw [hτ.inner_self j, norm_one] at hself
    exact hself
  exact le_antisymm (hτ.norm_le_one j)
    (h1.trans (mul_le_of_le_one_left (norm_nonneg (τ j)) (hτ.norm_le_one j)))

/-- Coordinates of a vector `x` in a $p$-adic orthonormal basis `τ` coincide with
`padicInner K x (τ j)`. -/
theorem repr_apply (hτ : IsPadicOrthonormalBasis K τ) (x : X) (j : ι) :
    τ.repr x j = NormedSpace.padicInner K x (τ j) := by
  calc
    τ.repr x j = τ.repr x j * NormedSpace.padicInner K (τ j) (τ j) := by
      rw [hτ.inner_self j, mul_one]
    _ = (τ.repr x).sum fun i c ↦ c * NormedSpace.padicInner K (τ i) (τ j) := by
      symm
      exact Finsupp.sum_eq_single j
        (fun i _ hij ↦ by rw [hτ.inner_ne hij, mul_zero])
        (fun _ ↦ zero_mul _)
    _ = NormedSpace.padicInner K ((τ.repr x).sum fun i c ↦ c • τ i) (τ j) := by
      rw [Finsupp.sum, Finsupp.sum, padicInner_sum_left]
      exact Finset.sum_congr rfl fun i _ ↦ (padicInner_smul_left _ _ _).symm
    _ = NormedSpace.padicInner K x (τ j) := by
      rw [← Finsupp.linearCombination_apply K (τ.repr x), τ.linearCombination_repr x]

section Finite

variable [Fintype ι]

/-- **$p$-adic Fourier expansion**: every vector `x : X` decomposes as
`∑ j : ι, padicInner K x (τ j) • τ j`. -/
theorem fourier_expansion (hτ : IsPadicOrthonormalBasis K τ) (x : X) :
    x = ∑ j : ι, NormedSpace.padicInner K x (τ j) • τ j := by
  calc
    x = ∑ j : ι, τ.repr x j • τ j := (τ.sum_repr x).symm
    _ = ∑ j : ι, NormedSpace.padicInner K x (τ j) • τ j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [hτ.repr_apply x j]

/-- Left inner product of a linear combination in a $p$-adic orthonormal basis `τ` with `τ k`
extracts the `k`-th coefficient. -/
theorem inner_sum_smul_left (hτ : IsPadicOrthonormalBasis K τ) (a : ι → K) (k : ι) :
    NormedSpace.padicInner K (∑ j : ι, a j • τ j) (τ k) = a k := by
  classical
  rw [padicInner_sum_left]
  refine (Fintype.sum_eq_single k fun j hjk ↦ ?_).trans ?_
  · rw [padicInner_smul_left, hτ.inner_ne hjk, mul_zero]
  · rw [padicInner_smul_left, hτ.inner_self k, mul_one]

/-- Right inner product of `τ k` with a linear combination in a $p$-adic orthonormal basis `τ`
extracts the `k`-th coefficient. -/
theorem inner_sum_smul_right (hτ : IsPadicOrthonormalBasis K τ) (k : ι) (a : ι → K) :
    NormedSpace.padicInner K (τ k) (∑ j : ι, a j • τ j) = a k := by
  rw [padicInner_symm, hτ.inner_sum_smul_left]

/-- **Norm of linear combinations**: in a $p$-adic orthonormal basis, `‖∑ j : ι, a j • τ j‖`
equals the supremum of the coefficient norms `‖a j‖₊`. -/
theorem norm_sum_smul (hτ : IsPadicOrthonormalBasis K τ) (a : ι → K) :
    ‖∑ j : ι, a j • τ j‖ = ((Finset.univ.sup fun j : ι ↦ ‖a j‖₊ : ℝ≥0) : ℝ) := by
  have hle : ‖∑ j : ι, a j • τ j‖₊ ≤ Finset.univ.sup fun j : ι ↦ ‖a j‖₊ := by
    refine (Finset.nnNorm_sum_le_sup_nnNorm Finset.univ fun j : ι ↦ a j • τ j).trans ?_
    refine Finset.sup_le fun j hj ↦ ?_
    have hj_le : ‖a j • τ j‖₊ ≤ ‖a j‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg (a j)) (hτ.norm_le_one j)
    exact hj_le.trans (Finset.le_sup (f := fun j : ι ↦ ‖a j‖₊) hj)
  have hge : (Finset.univ.sup fun j : ι ↦ ‖a j‖₊) ≤ ‖∑ j : ι, a j • τ j‖₊ := by
    refine Finset.sup_le fun k _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm, ← hτ.inner_sum_smul_left a k]
    have hcs := NormedSpace.PadicInnerProductSpace.norm_padicInner_le (K := K)
      (∑ j : ι, a j • τ j) (τ k)
    exact hcs.trans (mul_le_of_le_one_right (norm_nonneg _) (hτ.norm_le_one k))
  rw [← coe_nnNorm]
  exact congrArg ((↑) : ℝ≥0 → ℝ) (le_antisymm hle hge)

/-- Nonempty `Finset.sup'` form of the norm identity for linear combinations in a $p$-adic
orthonormal basis. -/
theorem norm_sum_smul_sup' [Nonempty ι] (hτ : IsPadicOrthonormalBasis K τ) (a : ι → K) :
    ‖∑ j : ι, a j • τ j‖ = Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖a j‖ := by
  rw [hτ.norm_sum_smul a]
  refine le_antisymm ?_ ?_
  · obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.univ.exists_mem_eq_sup' Finset.univ_nonempty
      fun j : ι ↦ ‖a j‖₊
    rw [← Finset.sup'_eq_sup Finset.univ_nonempty, hj₀eq]
    exact Finset.le_sup' (fun j : ι ↦ ‖a j‖) hj₀
  · refine Finset.sup'_le Finset.univ_nonempty _ fun j hj ↦ ?_
    exact_mod_cast Finset.le_sup (f := fun j : ι ↦ ‖a j‖₊) hj

/-- **$p$-adic Parseval formula for the norm**: `‖x‖` equals the supremum of
`‖padicInner K x (τ j)‖₊` over `j : ι`. -/
theorem parseval_norm (hτ : IsPadicOrthonormalBasis K τ) (x : X) :
    ‖x‖ = ((Finset.univ.sup fun j : ι ↦ ‖NormedSpace.padicInner K x (τ j)‖₊ : ℝ≥0) : ℝ) := by
  calc
    ‖x‖ = ‖∑ j : ι, NormedSpace.padicInner K x (τ j) • τ j‖ := by
      rw [← hτ.fourier_expansion x]
    _ = ((Finset.univ.sup fun j : ι ↦ ‖NormedSpace.padicInner K x (τ j)‖₊ : ℝ≥0) : ℝ) :=
      hτ.norm_sum_smul _

/-- Nonempty `Finset.sup'` form of the $p$-adic Parseval formula for the norm. -/
theorem parseval_norm_sup' [Nonempty ι] (hτ : IsPadicOrthonormalBasis K τ) (x : X) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty
      fun j : ι ↦ ‖NormedSpace.padicInner K x (τ j)‖ := by
  calc
    ‖x‖ = ‖∑ j : ι, NormedSpace.padicInner K x (τ j) • τ j‖ := by
      rw [← hτ.fourier_expansion x]
    _ = Finset.univ.sup' Finset.univ_nonempty
        fun j : ι ↦ ‖NormedSpace.padicInner K x (τ j)‖ :=
      hτ.norm_sum_smul_sup' _

/-- **$p$-adic Parseval formula for the inner product**:
`padicInner K x y = ∑ j : ι, padicInner K x (τ j) * padicInner K (τ j) y`. -/
theorem parseval_inner (hτ : IsPadicOrthonormalBasis K τ) (x y : X) :
    NormedSpace.padicInner K x y =
      ∑ j : ι, NormedSpace.padicInner K x (τ j) * NormedSpace.padicInner K (τ j) y := by
  calc
    NormedSpace.padicInner K x y =
        NormedSpace.padicInner K (∑ j : ι, NormedSpace.padicInner K x (τ j) • τ j) y := by
      rw [← hτ.fourier_expansion x]
    _ = ∑ j : ι, NormedSpace.padicInner K x (τ j) * NormedSpace.padicInner K (τ j) y := by
      rw [padicInner_sum_left]
      exact Finset.sum_congr rfl fun j _ ↦ padicInner_smul_left _ _ _

end Finite

end IsPadicOrthonormalBasis

end OrthonormalBasisAPI

/-- The canonical coordinate basis `Pi.basisFun K ι` on the coordinate space `ι → K` is a $p$-adic
orthonormal basis. -/
theorem isPadicOrthonormalBasis_piBasisFun (K ι : Type*) [NormedField K] [IsUltrametricDist K]
    [Fintype ι] :
    IsPadicOrthonormalBasis K (Pi.basisFun K ι) := by
  classical
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · rw [Pi.basisFun_apply]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
    by_cases hij : i = j
    · subst hij; simp
    · simp [Pi.single_eq_of_ne hij]
  · simp only [padicInner_pi_eq, Pi.basisFun_apply, NormedSpace.piPadicInner_single_left,
      Pi.single_eq_same, mul_one]
  · simp only [padicInner_pi_eq, Pi.basisFun_apply, NormedSpace.piPadicInner_single_left,
      Pi.single_eq_of_ne hjk, one_mul]

/-- Specialization of `isPadicOrthonormalBasis_piBasisFun` to Kalisch's $p$-adic coordinate space
`Fin d → ℚ_[p]`. -/
theorem isPadicOrthonormalBasis_piBasisFun_padic (p d : ℕ) [Fact p.Prime] :
    IsPadicOrthonormalBasis ℚ_[p] (Pi.basisFun ℚ_[p] (Fin d)) :=
  isPadicOrthonormalBasis_piBasisFun ℚ_[p] (Fin d)

/-! ### Linear isometries, inner-product preserving operators, and unitaries -/

/-- A `K`-linear operator `T : X →ₗ[K] X` is a **linear isometry** if `‖T x‖ = ‖x‖` for every
`x : X`. -/
def IsPadicLinearIsometry (K : Type*) {X : Type*} [Semiring K]
    [SeminormedAddCommGroup X] [Module K X] (T : X →ₗ[K] X) : Prop :=
  ∀ x : X, ‖T x‖ = ‖x‖

/-- Equivalence unfolding `IsPadicLinearIsometry`. -/
@[simp]
theorem isPadicLinearIsometry_iff {K X : Type*} [Semiring K]
    [SeminormedAddCommGroup X] [Module K X] (T : X →ₗ[K] X) :
    IsPadicLinearIsometry K T ↔ ∀ x : X, ‖T x‖ = ‖x‖ :=
  Iff.rfl

/-- Definitional unfolding equality for `IsPadicLinearIsometry`. -/
theorem isPadicLinearIsometry_def (K : Type*) {X : Type*} [Semiring K]
    [SeminormedAddCommGroup X] [Module K X] (T : X →ₗ[K] X) :
    IsPadicLinearIsometry K T = (∀ x : X, ‖T x‖ = ‖x‖) :=
  propext (isPadicLinearIsometry_iff T)

/-- A `K`-linear operator `T : X →ₗ[K] X` **preserves the $p$-adic inner product** if
`padicInner K (T x) (T y) = padicInner K x y` for all `x, y : X`. -/
def IsPadicPreservesInner (K : Type*) {X : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (T : X →ₗ[K] X) : Prop :=
  ∀ x y : X, NormedSpace.padicInner K (T x) (T y) = NormedSpace.padicInner K x y

/-- An invertible linear isometry `T : X ≃ₗᵢ[K] X` is **$p$-adic unitary** if
`padicInner K (T x) (T y) = padicInner K x y` for all `x, y : X`. -/
def IsPadicUnitary (K : Type*) {X : Type*} [NormedField K] [IsUltrametricDist K]
    [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
    [NormedSpace.PadicInnerProductSpace K X] (T : X ≃ₗᵢ[K] X) : Prop :=
  ∀ x y : X, NormedSpace.padicInner K (T x) (T y) = NormedSpace.padicInner K x y

section InnerOperators

variable {K X : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

/-- Equivalence unfolding `IsPadicPreservesInner`. -/
@[simp]
theorem isPadicPreservesInner_iff (T : X →ₗ[K] X) :
    IsPadicPreservesInner K T ↔
      ∀ x y : X, NormedSpace.padicInner K (T x) (T y) = NormedSpace.padicInner K x y :=
  Iff.rfl

/-- Definitional unfolding equality for `IsPadicPreservesInner`. -/
theorem isPadicPreservesInner_def (T : X →ₗ[K] X) :
    IsPadicPreservesInner K T =
      (∀ x y : X, NormedSpace.padicInner K (T x) (T y) = NormedSpace.padicInner K x y) :=
  propext (isPadicPreservesInner_iff T)

/-- Equivalence unfolding `IsPadicUnitary`. -/
@[simp]
theorem isPadicUnitary_iff (T : X ≃ₗᵢ[K] X) :
    IsPadicUnitary K T ↔
      ∀ x y : X, NormedSpace.padicInner K (T x) (T y) = NormedSpace.padicInner K x y :=
  Iff.rfl

/-- Definitional unfolding equality for `IsPadicUnitary`. -/
theorem isPadicUnitary_def (T : X ≃ₗᵢ[K] X) :
    IsPadicUnitary K T =
      (∀ x y : X, NormedSpace.padicInner K (T x) (T y) = NormedSpace.padicInner K x y) :=
  propext (isPadicUnitary_iff T)

/-- Every $p$-adic unitary equivalence defines a linear isometry on `X`. -/
theorem IsPadicUnitary.toLinearIsometry {V : X ≃ₗᵢ[K] X} (_ : IsPadicUnitary K V) :
    IsPadicLinearIsometry K V.toLinearEquiv.toLinearMap :=
  fun x ↦ V.norm_map x

/-- Every $p$-adic unitary equivalence preserves `padicInner` as a linear map. -/
theorem IsPadicUnitary.preservesInner {V : X ≃ₗᵢ[K] X} (hV : IsPadicUnitary K V) :
    IsPadicPreservesInner K V.toLinearEquiv.toLinearMap :=
  fun x y ↦ hV x y

/-- The inverse of a $p$-adic unitary equivalence is $p$-adic unitary. -/
theorem IsPadicUnitary.symm {V : X ≃ₗᵢ[K] X} (hV : IsPadicUnitary K V) :
    IsPadicUnitary K V.symm := by
  intro x y
  calc
    NormedSpace.padicInner K (V.symm x) (V.symm y)
      = NormedSpace.padicInner K (V (V.symm x)) (V (V.symm y)) := (hV (V.symm x) (V.symm y)).symm
    _ = NormedSpace.padicInner K x y := by simp

end InnerOperators

/-! ### Non-equivalence of isometries and inner-product preservation on `Fin 2 → ℚ_[5]` -/

section Counterexamples

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

private noncomputable def lin2 (a b c d : ℚ_[5]) :
    (Fin 2 → ℚ_[5]) →ₗ[ℚ_[5]] (Fin 2 → ℚ_[5]) where
  toFun x := ![a * x 0 + b * x 1, c * x 0 + d * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' r x := by ext i; fin_cases i <;> simp [smul_eq_mul] <;> ring

private theorem lin2_isometry_shear : IsPadicLinearIsometry ℚ_[5] (lin2 1 1 0 1) := by
  intro x
  refine le_antisymm ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i ↦ ?_
    fin_cases i
    · dsimp [lin2]
      simpa using (IsUltrametricDist.norm_add_le_max (x 0) (x 1)).trans
        (max_le (norm_le_pi_norm x 0) (norm_le_pi_norm x 1))
    · simpa [lin2] using norm_le_pi_norm x 1
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg (lin2 1 1 0 1 x))).mpr fun i ↦ ?_
    fin_cases i
    · dsimp
      have h0 : x 0 = lin2 1 1 0 1 x 0 + -(lin2 1 1 0 1 x 1) := by simp [lin2]
      rw [h0]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
      rw [norm_neg]
      exact max_le (norm_le_pi_norm (lin2 1 1 0 1 x) 0) (norm_le_pi_norm (lin2 1 1 0 1 x) 1)
    · simpa [lin2] using norm_le_pi_norm (lin2 1 1 0 1 x) 1

private theorem lin2_shear_not_preservesInner : ¬ IsPadicPreservesInner ℚ_[5] (lin2 1 1 0 1) := by
  intro h
  have h01 := h ![1, 0] ![0, 1]
  have h1 : NormedSpace.padicInner ℚ_[5] (lin2 1 1 0 1 ![1, 0]) (lin2 1 1 0 1 ![0, 1]) = 1 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
    simp [lin2]
  have h0 : NormedSpace.padicInner ℚ_[5] (![1, 0] : Fin 2 → ℚ_[5]) ![0, 1] = 0 := by
    rw [padicInner_pi_eq, NormedSpace.piPadicInner_def, Fin.sum_univ_two]
    simp
  rw [h1, h0] at h01
  exact one_ne_zero h01

/-- On `Fin 2 → ℚ_[5]`, an invertible linear isometry need not preserve the $p$-adic inner
product: the shear `(x₀, x₁) ↦ (x₀ + x₁, x₁)` is a bijective linear isometry mapping orthogonal
basis vectors to vectors of inner product `1`. -/
theorem exists_padicIsometry_not_preservesInner :
    ∃ T : (Fin 2 → ℚ_[5]) →ₗ[ℚ_[5]] (Fin 2 → ℚ_[5]),
      Function.Bijective T ∧ IsPadicLinearIsometry ℚ_[5] T ∧ ¬ IsPadicPreservesInner ℚ_[5] T := by
  refine ⟨lin2 1 1 0 1, Function.bijective_iff_has_inverse.mpr ⟨lin2 1 (-1) 0 1, ?_, ?_⟩,
    lin2_isometry_shear, lin2_shear_not_preservesInner⟩
  · intro x; ext i; fin_cases i <;> simp [lin2]
  · intro y; ext i; fin_cases i <;> simp [lin2]

/-- On `Fin 2 → ℚ_[5]`, an invertible linear isometry `LinearIsometryEquiv` need not be
$p$-adic unitary. -/
theorem exists_linearIsometryEquiv_not_padicUnitary :
    ∃ V : (Fin 2 → ℚ_[5]) ≃ₗᵢ[ℚ_[5]] (Fin 2 → ℚ_[5]), ¬ IsPadicUnitary ℚ_[5] V := by
  let e : (Fin 2 → ℚ_[5]) ≃ₗ[ℚ_[5]] (Fin 2 → ℚ_[5]) :=
    LinearEquiv.ofLinearMap (lin2 1 1 0 1) (lin2 1 (-1) 0 1)
      (LinearMap.ext fun y ↦ by ext i; fin_cases i <;> simp [lin2])
      (LinearMap.ext fun x ↦ by ext i; fin_cases i <;> simp [lin2])
  refine ⟨{ e with norm_map' := lin2_isometry_shear }, fun hV ↦ ?_⟩
  exact lin2_shear_not_preservesInner fun x y ↦ hV x y

private theorem lin2_rot_not_isometry :
    ¬ IsPadicLinearIsometry ℚ_[5] (lin2 (-(3 : ℚ_[5]) / 5) (-(4 : ℚ_[5]) / 5)
      ((4 : ℚ_[5]) / 5) (-(3 : ℚ_[5]) / 5)) := by
  intro h
  have hnorm := h ![1, 0]
  have h1 : ‖(![1, 0] : Fin 2 → ℚ_[5])‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ ?_
      fin_cases i <;> simp
    · simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℚ_[5]) 0
  have h5 : ‖(5 : ℚ_[5])‖ = (5 : ℝ)⁻¹ := by simpa using Padic.norm_p (p := 5)
  have h3 : ‖(3 : ℚ_[5])‖ = 1 := by
    change ‖((3 : ℕ) : ℚ_[5])‖ = 1
    rw [Padic.norm_natCast_eq_one_iff]
    decide
  have hcoord : ‖lin2 (-(3 : ℚ_[5]) / 5) (-(4 : ℚ_[5]) / 5) ((4 : ℚ_[5]) / 5)
      (-(3 : ℚ_[5]) / 5) ![1, 0] 0‖ = 5 := by
    simp only [lin2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_one, mul_zero, add_zero]
    rw [norm_div, norm_neg, h3, h5]
    norm_num
  have hle : (5 : ℝ) ≤ 1 := by
    calc
      (5 : ℝ) = ‖lin2 (-(3 : ℚ_[5]) / 5) (-(4 : ℚ_[5]) / 5) ((4 : ℚ_[5]) / 5)
          (-(3 : ℚ_[5]) / 5) ![1, 0] 0‖ := hcoord.symm
      _ ≤ ‖lin2 (-(3 : ℚ_[5]) / 5) (-(4 : ℚ_[5]) / 5) ((4 : ℚ_[5]) / 5)
          (-(3 : ℚ_[5]) / 5) ![1, 0]‖ := norm_le_pi_norm _ 0
      _ = ‖(![1, 0] : Fin 2 → ℚ_[5])‖ := hnorm
      _ = 1 := h1
  norm_num at hle

/-- On `Fin 2 → ℚ_[5]`, an invertible linear operator preserving the $p$-adic inner product need
not be an isometry: the orthogonal rotation by `((-3/5, -4/5), (4/5, -3/5))` preserves
`padicInner` and is bijective, yet sends `(1, 0)` of norm `1` to `(-3/5, 4/5)` of norm `5`. -/
theorem exists_padicPreservesInner_not_isometry :
    ∃ T : (Fin 2 → ℚ_[5]) →ₗ[ℚ_[5]] (Fin 2 → ℚ_[5]),
      Function.Bijective T ∧ IsPadicPreservesInner ℚ_[5] T ∧ ¬ IsPadicLinearIsometry ℚ_[5] T := by
  let rot := lin2 (-(3 : ℚ_[5]) / 5) (-(4 : ℚ_[5]) / 5) ((4 : ℚ_[5]) / 5) (-(3 : ℚ_[5]) / 5)
  let rotInv := lin2 (-(3 : ℚ_[5]) / 5) ((4 : ℚ_[5]) / 5) (-(4 : ℚ_[5]) / 5) (-(3 : ℚ_[5]) / 5)
  refine ⟨rot, Function.bijective_iff_has_inverse.mpr ⟨rotInv, fun x ↦ ?_, fun y ↦ ?_⟩,
    fun x y ↦ ?_, lin2_rot_not_isometry⟩
  · ext i; fin_cases i <;> simp [rot, rotInv, lin2] <;> ring
  · ext i; fin_cases i <;> simp [rot, rotInv, lin2] <;> ring
  · rw [padicInner_pi_eq, padicInner_pi_eq, NormedSpace.piPadicInner_def,
      NormedSpace.piPadicInner_def, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rot, lin2, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring

end Counterexamples

/-! ### Unitary characterization of $p$-adic orthonormal bases -/

section UnitaryCharacterization

variable {K X ι : Type*} [NormedField K] [IsUltrametricDist K]
  [NormedAddCommGroup X] [IsUltrametricDist X] [NormedSpace K X]
  [NormedSpace.PadicInnerProductSpace K X]

namespace IsPadicOrthonormalBasis

variable [Fintype ι]

/-- Given two $p$-adic orthonormal bases `τ` and `ω` indexed by `ι`, construct the canonical
unitary equivalence `τ.unitaryEquiv hτ hω : X ≃ₗᵢ[K] X` sending `x` to
`∑ j : ι, padicInner K x (τ j) • ω j` and `τ j` to `ω j`. -/
@[expose] noncomputable def unitaryEquiv {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω) : X ≃ₗᵢ[K] X where
  toFun x := ∑ j : ι, NormedSpace.padicInner K x (τ j) • ω j
  invFun x := ∑ j : ι, NormedSpace.padicInner K x (ω j) • τ j
  map_add' x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [padicInner_add_left, add_smul]
  map_smul' c x := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [padicInner_smul_left, smul_smul]
  left_inv x := by
    calc
      (∑ k : ι, NormedSpace.padicInner K
          (∑ j : ι, NormedSpace.padicInner K x (τ j) • ω j) (ω k) • τ k)
        = ∑ k : ι, NormedSpace.padicInner K x (τ k) • τ k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hω.inner_sum_smul_left]
      _ = x := (hτ.fourier_expansion x).symm
  right_inv x := by
    calc
      (∑ k : ι, NormedSpace.padicInner K
          (∑ j : ι, NormedSpace.padicInner K x (ω j) • τ j) (τ k) • ω k)
        = ∑ k : ι, NormedSpace.padicInner K x (ω k) • ω k :=
          Finset.sum_congr rfl fun k _ ↦ by rw [hτ.inner_sum_smul_left]
      _ = x := (hω.fourier_expansion x).symm
  norm_map' x := by
    dsimp
    rw [hω.norm_sum_smul, hτ.parseval_norm]

/-- Coordinate formula for the change-of-basis operator `unitaryEquiv`. -/
@[simp]
theorem unitaryEquiv_apply {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (x : X) :
    hτ.unitaryEquiv hω x = ∑ j : ι, NormedSpace.padicInner K x (τ j) • ω j :=
  rfl

/-- Coordinate formula for the inverse change-of-basis operator `(unitaryEquiv).symm`. -/
@[simp]
theorem unitaryEquiv_symm_apply {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (x : X) :
    (hτ.unitaryEquiv hω).symm x = ∑ j : ι, NormedSpace.padicInner K x (ω j) • τ j :=
  rfl

/-- `hτ.unitaryEquiv hω` sends each basis vector `τ j` to `ω j`. -/
theorem unitaryEquiv_basis {τ ω : Module.Basis ι K X} (hτ : IsPadicOrthonormalBasis K τ)
    (hω : IsPadicOrthonormalBasis K ω) (j : ι) :
    hτ.unitaryEquiv hω (τ j) = ω j := by
  classical
  rw [unitaryEquiv_apply]
  refine (Fintype.sum_eq_single j fun k hkj ↦ ?_).trans ?_
  · rw [hτ.inner_ne hkj.symm, zero_smul]
  · rw [hτ.inner_self j, one_smul]

/-- The change-of-basis operator `hτ.unitaryEquiv hω` is $p$-adic unitary. -/
theorem isPadicUnitary_unitaryEquiv {τ ω : Module.Basis ι K X}
    (hτ : IsPadicOrthonormalBasis K τ) (hω : IsPadicOrthonormalBasis K ω) :
    IsPadicUnitary K (hτ.unitaryEquiv hω) := by
  intro x y
  rw [unitaryEquiv_apply, unitaryEquiv_apply, padicInner_sum_left]
  calc
    (∑ j : ι, NormedSpace.padicInner K
        (NormedSpace.padicInner K x (τ j) • ω j)
        (∑ k : ι, NormedSpace.padicInner K y (τ k) • ω k))
      = ∑ j : ι, NormedSpace.padicInner K x (τ j) *
          NormedSpace.padicInner K (ω j) (∑ k : ι, NormedSpace.padicInner K y (τ k) • ω k) :=
        Finset.sum_congr rfl fun j _ ↦ padicInner_smul_left _ _ _
    _ = ∑ j : ι, NormedSpace.padicInner K x (τ j) * NormedSpace.padicInner K (τ j) y :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [hω.inner_sum_smul_right, padicInner_symm y (τ j)]
    _ = NormedSpace.padicInner K x y := (hτ.parseval_inner x y).symm

end IsPadicOrthonormalBasis

/-- **Unitary characterization of $p$-adic orthonormal bases**: given a $p$-adic orthonormal
basis `τ : Module.Basis ι K X`, an indexed family `ω : ι → X` forms a $p$-adic orthonormal basis
of `X` if and only if there exists a $p$-adic unitary equivalence `V : X ≃ₗᵢ[K] X` such that
`ω j = V (τ j)` for all `j : ι`. -/
theorem isPadicOrthonormalBasis_iff_exists_unitary [Finite ι] (τ : Module.Basis ι K X)
    (hτ : IsPadicOrthonormalBasis K τ) (ω : ι → X) :
    (∃ b : Module.Basis ι K X, (∀ j : ι, b j = ω j) ∧ IsPadicOrthonormalBasis K b) ↔
      ∃ V : X ≃ₗᵢ[K] X, IsPadicUnitary K V ∧ ∀ j : ι, ω j = V (τ j) := by
  let _ := Fintype.ofFinite ι
  constructor
  · rintro ⟨b, hbeq, hb⟩
    refine ⟨hτ.unitaryEquiv hb, hτ.isPadicUnitary_unitaryEquiv hb, fun j ↦ ?_⟩
    rw [hτ.unitaryEquiv_basis hb j, hbeq j]
  · rintro ⟨V, hV, hω⟩
    refine ⟨τ.map V.toLinearEquiv, fun j ↦ ?_, ?_⟩
    · rw [Module.Basis.map_apply]; exact (hω j).symm
    · refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
      · rw [Module.Basis.map_apply]
        change ‖V (τ j)‖ ≤ 1
        rw [V.norm_map]; exact hτ.norm_le_one j
      · rw [Module.Basis.map_apply]
        change NormedSpace.padicInner K (V (τ j)) (V (τ j)) = 1
        rw [hV (τ j) (τ j), hτ.inner_self j]
      · rw [Module.Basis.map_apply, Module.Basis.map_apply]
        change NormedSpace.padicInner K (V (τ j)) (V (τ k)) = 0
        rw [hV (τ j) (τ k), hτ.inner_ne hjk]

end UnitaryCharacterization

end Papers.arxiv_2506_18913
