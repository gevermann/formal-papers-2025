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

public import PaperLib.Analysis.NormedSpace.Auerbach
public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.StdBasis

/-!
# Orthonormal Bases for Non-Archimedean Banach Spaces

This module formalizes Section 3 (preliminary definitions and structural results on orthonormal
bases in finite-dimensional non-Archimedean normed and Banach spaces) from K. Mahesh Krishna,
*p-adic Ghobber-Jaming Uncertainty Principle* (`arXiv:2506.18913`), built on top of canonical
`Mathlib` ultrametric normed spaces and `PaperLib.Analysis.NormedSpace.Auerbach`, under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_18913.IsDualOrthonormalBasis`: predicate characterizing a dual-pair
  orthonormal basis `(f, τ)` of coordinate functionals `f : ι → StrongDual K X` and basis
  vectors `τ : ι → X` satisfying `‖τ j‖ ≤ 1` and `‖f j‖ ≤ 1`.
* `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.basis`: the induced `Module.Basis ι K X` with
  `basis_apply` and `basis_repr_apply`.
* `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.norm_vec_eq_one`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.norm_dual_eq_one`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.toIsAuerbachSystem`: unit-norm identities and
  bridge to `NormedSpace.IsAuerbachSystem`.
* `Papers.arxiv_2506_18913.isDualOrthonormalBasis_pi`,
  `Papers.arxiv_2506_18913.isDualOrthonormalBasis_padicPi`: canonical orthonormal bases on
  `ι → K` and `Fin d → ℚ_[p]`.
* `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.basis_expansion`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.parseval_norm`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.dual_expansion`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.linearMap_expansion`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.linearMap_continuous`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.dual_parseval_norm`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.norm_sum_vec`,
  `Papers.arxiv_2506_18913.IsDualOrthonormalBasis.norm_sum_dual`: non-Archimedean basis and
  dual expansions and Parseval norm identities.
* `Papers.arxiv_2506_18913.IsDualOrthonormalBasis` (classification theorem
  `isDualOrthonormalBasis_iff_exists_linearIsometryEquiv`): characterization of all orthonormal
  bases via invertible linear isometries.
-/

public section

namespace Papers.arxiv_2506_18913

open Finset
open scoped NNReal

section Definition

/-- A pair `(f, τ)` of continuous linear functionals `f : ι → StrongDual K X` and vectors
`τ : ι → X` is an orthonormal basis for the normed space `X` over `K` if `τ` is a `K`-basis
for `X`, `f` consists of the biorthogonal coordinate functionals of `τ`, and every `τ j` and `f j`
has norm at most `1`. -/
def IsDualOrthonormalBasis (K : Type*) {X ι : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup X] [NormedSpace K X] (f : ι → StrongDual K X) (τ : ι → X) : Prop :=
  LinearIndependent K τ ∧ Submodule.span K (Set.range τ) = ⊤ ∧
    (∀ j, f j (τ j) = 1) ∧ (∀ ⦃j k⦄, j ≠ k → f j (τ k) = 0) ∧
    (∀ j, ‖τ j‖ ≤ 1) ∧ (∀ j, ‖f j‖ ≤ 1)

variable {K X ι : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup X] [NormedSpace K X]

/-- Kronecker-delta characterization of `IsDualOrthonormalBasis` under decidable index
equality. -/
theorem isDualOrthonormalBasis_def [DecidableEq ι] {f : ι → StrongDual K X} {τ : ι → X} :
    IsDualOrthonormalBasis K f τ ↔
      LinearIndependent K τ ∧ Submodule.span K (Set.range τ) = ⊤ ∧
        (∀ j k, f j (τ k) = if j = k then 1 else 0) ∧
        (∀ j, ‖τ j‖ ≤ 1) ∧ (∀ j, ‖f j‖ ≤ 1) := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hdiag, hoff, hτ, hf⟩
    refine ⟨fun j k ↦ ?_, hτ, hf⟩
    split_ifs with hjk
    · exact hjk ▸ hdiag j
    · exact hoff hjk
  · rintro ⟨hδ, hτ, hf⟩
    refine ⟨fun j ↦ by simpa using hδ j j, fun j k hjk ↦ by simpa [hjk] using hδ j k, hτ, hf⟩

/-- Definitional unfolding equivalence for `IsDualOrthonormalBasis`. -/
@[simp, grind =]
theorem isDualOrthonormalBasis_iff {f : ι → StrongDual K X} {τ : ι → X} :
    IsDualOrthonormalBasis K f τ ↔
      LinearIndependent K τ ∧ Submodule.span K (Set.range τ) = ⊤ ∧
        (∀ j, f j (τ j) = 1) ∧ (∀ ⦃j k⦄, j ≠ k → f j (τ k) = 0) ∧
        (∀ j, ‖τ j‖ ≤ 1) ∧ (∀ j, ‖f j‖ ≤ 1) :=
  Iff.rfl

namespace IsDualOrthonormalBasis

variable {f : ι → StrongDual K X} {τ : ι → X}

/-- The vector family `τ` of an orthonormal basis is `K`-linearly independent. -/
theorem linearIndependent (h : IsDualOrthonormalBasis K f τ) : LinearIndependent K τ :=
  h.1

/-- The vector family `τ` of an orthonormal basis spans `X`. -/
theorem span_eq (h : IsDualOrthonormalBasis K f τ) : Submodule.span K (Set.range τ) = ⊤ :=
  h.2.1

/-- Diagonal pairing `f j (τ j) = 1` for an orthonormal basis. -/
theorem apply_self (h : IsDualOrthonormalBasis K f τ) (j : ι) : f j (τ j) = 1 :=
  h.2.2.1 j

/-- Off-diagonal pairing `f j (τ k) = 0` for `j ≠ k` in an orthonormal basis. -/
theorem apply_ne (h : IsDualOrthonormalBasis K f τ) ⦃j k : ι⦄ (hjk : j ≠ k) : f j (τ k) = 0 :=
  h.2.2.2.1 hjk

/-- Kronecker-delta pairing formula `f j (τ k) = if j = k then 1 else 0` for an orthonormal
basis. -/
theorem apply_eq_ite [DecidableEq ι] (h : IsDualOrthonormalBasis K f τ) (j k : ι) :
    f j (τ k) = if j = k then 1 else 0 :=
  (isDualOrthonormalBasis_def.1 h).2.2.1 j k

/-- Upper unit-ball norm bound `‖τ j‖ ≤ 1` for vectors in an orthonormal basis. -/
theorem norm_vec_le_one (h : IsDualOrthonormalBasis K f τ) (j : ι) : ‖τ j‖ ≤ 1 :=
  h.2.2.2.2.1 j

/-- Upper unit-ball operator-norm bound `‖f j‖ ≤ 1` for functionals in an orthonormal basis. -/
theorem norm_dual_le_one (h : IsDualOrthonormalBasis K f τ) (j : ι) : ‖f j‖ ≤ 1 :=
  h.2.2.2.2.2 j

/-- The algebraic `Module.Basis ι K X` constructed from an orthonormal basis `(f, τ)`. -/
noncomputable def basis (h : IsDualOrthonormalBasis K f τ) : Module.Basis ι K X :=
  Module.Basis.mk h.linearIndependent h.span_eq.ge

/-- The `j`-th basis vector of `h.basis` is `τ j`. -/
@[simp, grind =]
theorem basis_apply (h : IsDualOrthonormalBasis K f τ) (j : ι) : h.basis j = τ j :=
  Module.Basis.mk_apply h.linearIndependent h.span_eq.ge j

/-- The `j`-th coordinate of `x` with respect to `h.basis` is `f j x`. -/
@[simp, grind =]
theorem basis_repr_apply (h : IsDualOrthonormalBasis K f τ) (x : X) (j : ι) :
    h.basis.repr x j = f j x := by
  classical
  have hx : (h.basis.repr x).sum (fun k c ↦ c • τ k) = x := by
    simpa only [Finsupp.linearCombination_apply, h.basis_apply] using
      h.basis.linearCombination_repr x
  calc
    h.basis.repr x j =
        ∑ k ∈ (h.basis.repr x).support, h.basis.repr x k * f j (τ k) := by
      rw [Finset.sum_eq_single j]
      · simp [h.apply_self j]
      · intro k _ hkj
        simp [h.apply_ne hkj.symm]
      · intro hj
        simp [Finsupp.notMem_support_iff.1 hj]
    _ = f j ((h.basis.repr x).sum (fun k c ↦ c • τ k)) := by
      simp [Finsupp.sum, map_sum, map_smul, smul_eq_mul]
    _ = f j x := by rw [hx]

/-- The `j`-th coordinate functional of `h.basis` agrees pointwise with `f j`. -/
theorem basis_coord_apply (h : IsDualOrthonormalBasis K f τ) (j : ι) (x : X) :
    h.basis.coord j x = f j x := by
  simp

/-! ### Unit-norm remark and Auerbach bridge -/

/-- Every basis vector `τ j` in an orthonormal basis has exact norm `1`. -/
theorem norm_vec_eq_one (h : IsDualOrthonormalBasis K f τ) (j : ι) : ‖τ j‖ = 1 := by
  refine le_antisymm (h.norm_vec_le_one j) ?_
  have h1 : (1 : ℝ) ≤ ‖f j‖ * ‖τ j‖ := by
    simpa only [h.apply_self j, norm_one] using (f j).le_opNorm (τ j)
  exact h1.trans <| by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (h.norm_dual_le_one j) (norm_nonneg (τ j))

/-- Every coordinate functional `f j` in an orthonormal basis has exact operator norm `1`. -/
theorem norm_dual_eq_one (h : IsDualOrthonormalBasis K f τ) (j : ι) : ‖f j‖ = 1 := by
  refine le_antisymm (h.norm_dual_le_one j) ?_
  have h1 : (1 : ℝ) ≤ ‖f j‖ * ‖τ j‖ := by
    simpa only [h.apply_self j, norm_one] using (f j).le_opNorm (τ j)
  exact h1.trans <| by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (h.norm_vec_le_one j) (norm_nonneg (f j))

/-- Every orthonormal basis `(f, τ)` yields an Auerbach system `(τ, f)` in
`NormedSpace.IsAuerbachSystem`. -/
theorem toIsAuerbachSystem (h : IsDualOrthonormalBasis K f τ) :
    NormedSpace.IsAuerbachSystem K τ f :=
  NormedSpace.isAuerbachSystem_iff.2
    ⟨h.norm_vec_eq_one, h.norm_dual_eq_one, h.apply_self, h.apply_ne⟩

end IsDualOrthonormalBasis

end Definition

section Examples

/-- The canonical coordinate basis `{Pi.single j 1}` and coordinate projections
`{ContinuousLinearMap.proj j}` form an orthonormal basis for the supremum-norm space `ι → K`
over any nontrivially normed field `K`. -/
theorem isDualOrthonormalBasis_pi (K ι : Type*) [NontriviallyNormedField K]
    [Fintype ι] [DecidableEq ι] :
    IsDualOrthonormalBasis K
      (fun j : ι ↦ ContinuousLinearMap.proj (R := K) (φ := fun _ : ι ↦ K) j)
      (fun j : ι ↦ Pi.single j (1 : K)) := by
  rw [isDualOrthonormalBasis_def]
  refine ⟨Pi.linearIndependent_single_one ι K, ?_, ?_, ?_, ?_⟩
  · have hcoe : (⇑(Pi.basisFun K ι) : ι → (ι → K)) = fun j ↦ Pi.single j (1 : K) :=
      funext (Pi.basisFun_apply K ι)
    rw [← hcoe]
    exact (Pi.basisFun K ι).span_eq
  · intro j k
    simp [Pi.single_apply]
  · intro j
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · simp [hij]
  · intro j
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    simpa only [ContinuousLinearMap.proj_apply, one_mul] using norm_le_pi_norm x j

/-- For any prime `p` and dimension `d : ℕ`, the standard basis vectors and coordinate
projections form an orthonormal basis for `Fin d → ℚ_[p]`. -/
theorem isDualOrthonormalBasis_padicPi (p d : ℕ) [Fact p.Prime] :
    IsDualOrthonormalBasis ℚ_[p]
      (fun j : Fin d ↦ ContinuousLinearMap.proj (R := ℚ_[p]) (φ := fun _ : Fin d ↦ ℚ_[p]) j)
      (fun j : Fin d ↦ Pi.single j (1 : ℚ_[p])) :=
  isDualOrthonormalBasis_pi ℚ_[p] (Fin d)

end Examples

namespace IsDualOrthonormalBasis

section Properties

variable {K X ι : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup X] [NormedSpace K X] [Fintype ι]
  {f : ι → StrongDual K X} {τ : ι → X}

/-- Non-Archimedean basis expansion: every `x : X` expands uniquely as `∑ j, f j x • τ j`. -/
theorem basis_expansion (h : IsDualOrthonormalBasis K f τ) (x : X) :
    x = ∑ j : ι, f j x • τ j :=
  (h.toIsAuerbachSystem.sum_apply_smul_eq (h.span_eq.symm ▸ Submodule.mem_top)).symm

/-- Non-Archimedean Parseval norm identity: `‖x‖ = max_j ‖f j x‖` (expressed as a supremum over
`ℝ≥0` to handle both empty and nonempty finite index types uniformly). -/
theorem parseval_norm [IsUltrametricDist X] (h : IsDualOrthonormalBasis K f τ) (x : X) :
    ‖x‖ = ↑(Finset.univ.sup fun j : ι ↦ ‖f j x‖₊) := by
  refine le_antisymm ?_ ?_
  · conv_lhs => rw [h.basis_expansion x]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (NNReal.coe_nonneg _) fun j _ ↦ ?_
    rw [norm_smul, h.norm_vec_eq_one j, mul_one, ← coe_nnNorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun j ↦ ‖f j x‖₊) (Finset.mem_univ j)
  · rw [← coe_nnNorm x]
    refine NNReal.coe_le_coe.2 <| Finset.sup_le fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    exact h.toIsAuerbachSystem.norm_apply_le j x

/-- Non-Archimedean Parseval norm identity using `Finset.sup'` on nonempty finite index types. -/
theorem parseval_norm' [IsUltrametricDist X] [Nonempty ι]
    (h : IsDualOrthonormalBasis K f τ) (x : X) :
    ‖x‖ = Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖f j x‖ := by
  rw [h.parseval_norm x, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun r : ℝ≥0 ↦ (r : ℝ))
    fun a b ↦ NNReal.coe_max a b

/-- Pointwise dual expansion for an arbitrary `K`-linear functional `φ : X →ₗ[K] K`. -/
theorem linearMap_expansion (h : IsDualOrthonormalBasis K f τ) (φ : X →ₗ[K] K) (x : X) :
    φ x = ∑ j : ι, φ (τ j) * f j x := by
  conv_lhs => rw [h.basis_expansion x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul, mul_comm]

/-- Dual basis expansion: every `φ : StrongDual K X` expands as `∑ j, φ (τ j) • f j`. -/
theorem dual_expansion (h : IsDualOrthonormalBasis K f τ) (φ : StrongDual K X) :
    φ = ∑ j : ι, φ (τ j) • f j := by
  ext x
  rw [show φ x = φ.toLinearMap x from rfl, h.linearMap_expansion φ.toLinearMap x]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rfl

/-- Non-Archimedean Parseval norm identity for continuous linear functionals:
`‖φ‖ = max_j ‖φ (τ j)‖`. -/
theorem dual_parseval_norm [IsUltrametricDist K]
    (h : IsDualOrthonormalBasis K f τ) (φ : StrongDual K X) :
    ‖φ‖ = ↑(Finset.univ.sup fun j : ι ↦ ‖φ (τ j)‖₊) := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (NNReal.coe_nonneg _) fun x ↦ ?_
    rw [show φ x = φ.toLinearMap x from rfl, h.linearMap_expansion φ.toLinearMap x]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg x)) fun j _ ↦ ?_
    rw [norm_mul]
    refine mul_le_mul ?_ (h.toIsAuerbachSystem.norm_apply_le j x)
      (norm_nonneg _) (NNReal.coe_nonneg _)
    rw [← coe_nnNorm, NNReal.coe_le_coe]
    exact Finset.le_sup (f := fun j ↦ ‖φ (τ j)‖₊) (Finset.mem_univ j)
  · rw [← coe_nnNorm φ]
    refine NNReal.coe_le_coe.2 <| Finset.sup_le fun j _ ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, coe_nnNorm]
    simpa only [h.norm_vec_eq_one j, mul_one] using φ.le_opNorm (τ j)

/-- Non-Archimedean Parseval norm identity for functionals using `Finset.sup'` on nonempty finite
index types. -/
theorem dual_parseval_norm' [IsUltrametricDist K] [Nonempty ι]
    (h : IsDualOrthonormalBasis K f τ) (φ : StrongDual K X) :
    ‖φ‖ = Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖φ (τ j)‖ := by
  rw [h.dual_parseval_norm φ, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun r : ℝ≥0 ↦ (r : ℝ))
    fun a b ↦ NNReal.coe_max a b

/-- Evaluating a linear combination `∑ j, b j • f j` of dual functionals on `τ k` extracts
`b k`. -/
theorem sum_dual_apply_vec (h : IsDualOrthonormalBasis K f τ) (b : ι → K) (k : ι) :
    (∑ j : ι, b j • f j) (τ k) = b k := by
  classical
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · simp [h.apply_self k]
  · intro j _ hjk
    simp [h.apply_ne hjk]
  · intro hk
    exact False.elim (hk (Finset.mem_univ k))

/-- Isometry from `(ι → K, ‖·‖_∞)` to `X`: `‖∑ j, a j • τ j‖ = max_j ‖a j‖`. -/
theorem norm_sum_vec [IsUltrametricDist X] (h : IsDualOrthonormalBasis K f τ) (a : ι → K) :
    ‖∑ j : ι, a j • τ j‖ = ↑(Finset.univ.sup fun j : ι ↦ ‖a j‖₊) := by
  simpa only [h.toIsAuerbachSystem.apply_fintype_sum_smul] using h.parseval_norm (∑ j, a j • τ j)

/-- `Finset.sup'` version of `norm_sum_vec` for nonempty finite index types. -/
theorem norm_sum_vec' [IsUltrametricDist X] [Nonempty ι]
    (h : IsDualOrthonormalBasis K f τ) (a : ι → K) :
    ‖∑ j : ι, a j • τ j‖ = Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖a j‖ := by
  rw [h.norm_sum_vec a, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun r : ℝ≥0 ↦ (r : ℝ))
    fun u v ↦ NNReal.coe_max u v

/-- Isometry from `(ι → K, ‖·‖_∞)` to `StrongDual K X`: `‖∑ j, b j • f j‖ = max_j ‖b j‖`. -/
theorem norm_sum_dual [IsUltrametricDist K] (h : IsDualOrthonormalBasis K f τ) (b : ι → K) :
    ‖∑ j : ι, b j • f j‖ = ↑(Finset.univ.sup fun j : ι ↦ ‖b j‖₊) := by
  simpa only [h.sum_dual_apply_vec] using h.dual_parseval_norm (∑ j, b j • f j)

/-- `Finset.sup'` version of `norm_sum_dual` for nonempty finite index types. -/
theorem norm_sum_dual' [IsUltrametricDist K] [Nonempty ι]
    (h : IsDualOrthonormalBasis K f τ) (b : ι → K) :
    ‖∑ j : ι, b j • f j‖ = Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦ ‖b j‖ := by
  rw [h.norm_sum_dual b, ← Finset.sup'_eq_sup Finset.univ_nonempty]
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty (fun r : ℝ≥0 ↦ (r : ℝ))
    fun u v ↦ NNReal.coe_max u v

end Properties

section Classification

variable {K X ι : Type*} [NontriviallyNormedField K]
  [NormedAddCommGroup X] [NormedSpace K X] [Finite ι]
  {f : ι → StrongDual K X} {τ : ι → X}

/-- Automatic continuity of every `K`-linear functional `φ : X →ₗ[K] K` on a space admitting a
dual orthonormal basis over a finite index type. -/
theorem linearMap_continuous (h : IsDualOrthonormalBasis K f τ) (φ : X →ₗ[K] K) :
    Continuous φ := by
  have : Fintype ι := Fintype.ofFinite ι
  let Φ : StrongDual K X := ∑ j : ι, φ (τ j) • f j
  have hfun : (φ : X → K) = (Φ : X → K) := by
    ext x
    simpa only [Φ, sum_apply, smul_apply, smul_eq_mul] using h.linearMap_expansion φ x
  rw [hfun]
  exact Φ.continuous

/-- Classification of orthonormal bases: given an orthonormal basis `(f, τ)`, another pair
`(g, ω)` is an orthonormal basis for `X` if and only if there is a surjective `K`-linear isometry
`V : X ≃ₗᵢ[K] X` transporting `τ` to `ω` (`ω j = V (τ j)`) and `f` to `g`
(`g j = (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap`). -/
theorem isDualOrthonormalBasis_iff_exists_linearIsometryEquiv [IsUltrametricDist X]
    (h : IsDualOrthonormalBasis K f τ) (g : ι → StrongDual K X) (ω : ι → X) :
    IsDualOrthonormalBasis K g ω ↔
      ∃ V : X ≃ₗᵢ[K] X,
        (∀ j, g j = (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap) ∧
          ∀ j, ω j = V (τ j) := by
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hg
    let V : X ≃ₗᵢ[K] X :=
      { toFun := fun x ↦ ∑ j : ι, f j x • ω j
        invFun := fun x ↦ ∑ j : ι, g j x • τ j
        map_add' := fun x y ↦ by simp [map_add, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp [map_smul, smul_eq_mul, mul_smul, Finset.smul_sum]
        left_inv := fun x ↦ by
          simp_rw [hg.toIsAuerbachSystem.apply_fintype_sum_smul]
          exact (h.basis_expansion x).symm
        right_inv := fun x ↦ by
          simp_rw [h.toIsAuerbachSystem.apply_fintype_sum_smul]
          exact (hg.basis_expansion x).symm
        norm_map' := fun x ↦ by
          change ‖∑ j : ι, f j x • ω j‖ = ‖x‖
          rw [hg.norm_sum_vec, ← h.parseval_norm x] }
    refine ⟨V, fun j ↦ ?_, fun j ↦ ?_⟩
    · ext x
      change g j x = f j (∑ k : ι, g k x • τ k)
      rw [h.toIsAuerbachSystem.apply_fintype_sum_smul]
    · classical
      change ω j = ∑ k : ι, f k (τ j) • ω k
      rw [Finset.sum_eq_single j]
      · simp [h.apply_self j]
      · intro k _ hkj
        simp [h.apply_ne hkj]
      · intro hj
        exact False.elim (hj (Finset.mem_univ j))
  · rintro ⟨V, hg, hω⟩
    have hA : NormedSpace.IsAuerbachSystem K (fun j ↦ V (τ j))
        (fun j ↦ (f j).comp V.symm.toLinearIsometry.toContinuousLinearMap) :=
      h.toIsAuerbachSystem.map V
    have hω_fun : ω = V.toLinearEquiv ∘ τ := funext hω
    have hrange : Set.range ω = V.toLinearEquiv.toLinearMap '' Set.range τ := by
      ext y
      simp [hω]
    have hspan : Submodule.span K (Set.range ω) = ⊤ := by
      rw [hrange, Submodule.span_image, h.span_eq, Submodule.map_top, LinearEquiv.range]
    have hli : LinearIndependent K ω := by
      rw [hω_fun]
      exact h.linearIndependent.map' V.toLinearEquiv.toLinearMap V.toLinearEquiv.ker
    refine isDualOrthonormalBasis_iff.2 ⟨hli, hspan, ?_, ?_, ?_, ?_⟩
    · intro j
      rw [hg j, hω j]
      exact hA.apply_self j
    · intro j k hjk
      rw [hg j, hω k]
      exact hA.apply_ne hjk
    · intro j
      rw [hω j]
      exact (hA.norm_vec j).le
    · intro j
      rw [hg j]
      exact (hA.norm_dual j).le

end Classification

end IsDualOrthonormalBasis

section Witnesses

/-- Negative witness on `Fin 2 → ℚ_[5]`: the zero pair does not form an orthonormal basis. -/
theorem not_isDualOrthonormalBasis_zero_padicPi :
    have : Fact (Nat.Prime 5) := ⟨by decide⟩
    ¬ IsDualOrthonormalBasis ℚ_[5]
      (0 : Fin 2 → StrongDual ℚ_[5] (Fin 2 → ℚ_[5]))
      (0 : Fin 2 → (Fin 2 → ℚ_[5])) := by
  intro _ h
  have h1 := h.apply_self 0
  simp at h1

end Witnesses

end Papers.arxiv_2506_18913
