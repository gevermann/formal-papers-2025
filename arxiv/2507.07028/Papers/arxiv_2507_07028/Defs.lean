module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajeet Kumar, Rakesh Kumar, Subhamoy Maitra,
   Uddipto Mandal, "On Construction of Approximate Real Mutually Unbiased Bases for an infinite
   class of dimensions $d \not\equiv 0 \bmod 4$", arXiv:2507.07028,
   https://arxiv.org/abs/2507.07028. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Design.Defs
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix
public import Mathlib.LinearAlgebra.UnitaryGroup

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup

/-!
# Definitions and Background for Approximate Real Mutually Unbiased Bases (`arXiv:2507.07028`)

This module formalizes the foundational definitions and structural background of Section 2
(`ch6:pre:ARMUB`) and Definition `ch6:defH` (Section 3.1) of Ajeet Kumar, Rakesh Kumar,
Subhamoy Maitra, and Uddipto Mandal, *On Construction of Approximate Real Mutually Unbiased
Bases for an infinite class of dimensions $d \not\equiv 0 \bmod 4$* (`arXiv:2507.07028`).

## Main definitions

- `AreMutuallyUnbiased`, `IsMUBFamily`: exact mutually unbiased orthonormal bases in `ℂ^d`
  or `ℝ^d` (Definition `ch6:adef1`).
- `IsBetaARMUB`: `β`-Approximate Real Mutually Unbiased Bases in `ℝ^d` (Section 2, Definition 3).
- `innerProductSpectrum`, `IsAPMUB`, `IsAPRMUB`: inner-product spectrum `Δ` and Almost Perfect
  (Real) Mutually Unbiased Bases (Definition `ch6:def:APMUB`).
- `orthonormalBasisOfUnitary`, `unitaryMatrixOfBasis`: equivalence between unitary matrices and
  orthonormal bases of `EuclideanSpace 𝕜 (Fin d)` (Section 2, matrix formulation).
- `ResolvableBlockDesign`: combinatorial resolvable block designs with constant block size `k`,
  `r` parallel classes of `s` blocks, and cross-class intersection parameter `μ`, together with
  a bridge `toIncidenceSystem` to Mathlib's `IncidenceSystem` (Section 2.2).
- `IsEpsHadamard`, `hadamardDeviation`: real `ε`-Hadamard orthogonal matrices of order `k`
  (Definition `ch6:defH`).
- `HadamardConjecture`: the real Hadamard conjecture (every order `4n`, `n ≥ 1`, admits a real
  Hadamard matrix).

## Main results

- `inner_orthonormalBasisOfUnitary`: inner product of columns of two unitary matrices equals the
  corresponding entry of `U₁ᴴ * U₂`.
- `isMUBFamily_map_unitary`: left-multiplication invariance of MUBs (Section 2, mapping `M₀` to
  the identity matrix).
- `isHadamard_of_areMutuallyUnbiased_real`: a pair of real MUBs yields an integer Hadamard matrix.
- `not_exists_real_mub_pair_of_not_four_dvd`: no pair of real MUBs exists in `ℝ^d` when `d > 2`
  and `¬ 4 ∣ d` (Section 1 / Section 2.1).
-/

public section

namespace Papers.arxiv_2507_07028

open scoped ComplexOrder InnerProductSpace Matrix

/-! ### Mutually Unbiased Bases and Approximate Variants -/

section MUBDefs

variable {𝕜 : Type*} [RCLike 𝕜] {d r : ℕ}

/-- Two orthonormal bases `M₁` and `M₂` of `EuclideanSpace 𝕜 (Fin d)` are mutually unbiased
(Definition `ch6:adef1`) if `‖⟪M₁ i, M₂ j⟫_𝕜‖ = 1 / √d` for all `i, j : Fin d`. -/
def AreMutuallyUnbiased
    (M₁ M₂ : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  ∀ i j : Fin d, ‖@inner 𝕜 _ _ (M₁ i) (M₂ j)‖ = 1 / Real.sqrt d

/-- Characterization of `AreMutuallyUnbiased`. -/
theorem areMutuallyUnbiased_iff
    (M₁ M₂ : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) :
    AreMutuallyUnbiased M₁ M₂ ↔
      ∀ i j : Fin d, ‖@inner 𝕜 _ _ (M₁ i) (M₂ j)‖ = 1 / Real.sqrt d :=
  Iff.rfl

/-- Symmetry of mutual unbiasedness. -/
theorem AreMutuallyUnbiased.symm
    {M₁ M₂ : OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))}
    (h : AreMutuallyUnbiased M₁ M₂) : AreMutuallyUnbiased M₂ M₁ := by
  intro i j
  rw [← inner_conj_symm, RCLike.norm_conj]
  exact h j i

/-- A family of `r` orthonormal bases of `EuclideanSpace 𝕜 (Fin d)` forms a set of MUBs of size
`r` (Definition `ch6:adef1`) if every distinct pair is mutually unbiased. -/
def IsMUBFamily
    (M : Fin r → OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  ∀ l m : Fin r, l ≠ m → AreMutuallyUnbiased (M l) (M m)

/-- Characterization of `IsMUBFamily`. -/
theorem isMUBFamily_iff
    (M : Fin r → OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) :
    IsMUBFamily M ↔ ∀ l m : Fin r, l ≠ m → AreMutuallyUnbiased (M l) (M m) :=
  Iff.rfl

/-- A family of `r` orthonormal bases of `ℝ^d` forms a set of `β`-Approximate Real Mutually
Unbiased Bases (`β`-ARMUBs, Section 2, Definition 3) if for every pair of distinct bases
`M l`, `M m`, all inner products satisfy `|⟪M l i, M m j⟫_ℝ| ≤ β / √d`. -/
def IsBetaARMUB (β : ℝ)
    (M : Fin r → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ l m : Fin r, l ≠ m → ∀ i j : Fin d, |@inner ℝ _ _ (M l i) (M m j)| ≤ β / Real.sqrt d

/-- Characterization of `IsBetaARMUB`. -/
theorem isBetaARMUB_iff (β : ℝ)
    (M : Fin r → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) :
    IsBetaARMUB β M ↔
      ∀ l m : Fin r, l ≠ m → ∀ i j : Fin d, |@inner ℝ _ _ (M l i) (M m j)| ≤ β / Real.sqrt d :=
  Iff.rfl

/-- Monotonicity of `IsBetaARMUB` in the approximation parameter `β`. -/
@[gcongr]
theorem IsBetaARMUB.mono {β₁ β₂ : ℝ} (hβ : β₁ ≤ β₂)
    {M : Fin r → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    (hM : IsBetaARMUB β₁ M) : IsBetaARMUB β₂ M := by
  intro l m hlm i j
  exact (hM l m hlm i j).trans (div_le_div_of_nonneg_right hβ (Real.sqrt_nonneg d))

/-- Every exact real MUB family is a `1`-ARMUB family. -/
theorem IsMUBFamily.isBetaARMUB_one
    {M : Fin r → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    (hM : IsMUBFamily M) : IsBetaARMUB 1 M := by
  intro l m hlm i j
  have h := hM l m hlm i j
  simpa [Real.norm_eq_abs] using h.le

/-- The set `Δ` of distinct absolute inner product values attained between vectors belonging to
different orthonormal bases in the family `M` (Section 2, Definition `ch6:def:APMUB`). -/
def innerProductSpectrum
    (M : Fin r → OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) : Set ℝ :=
  {x : ℝ | ∃ l m : Fin r, l ≠ m ∧ ∃ i j : Fin d, ‖@inner 𝕜 _ _ (M l i) (M m j)‖ = x}

/-- Almost Perfect Mutually Unbiased Bases (APMUBs, Definition `ch6:def:APMUB`): the off-basis
inner-product spectrum `Δ` equals `{0, β / √d}` with `β ≤ 2`. -/
def IsAPMUB (β : ℝ)
    (M : Fin r → OrthonormalBasis (Fin d) 𝕜 (EuclideanSpace 𝕜 (Fin d))) : Prop :=
  innerProductSpectrum M = {0, β / Real.sqrt d} ∧ β ≤ 2

/-- Almost Perfect Real Mutually Unbiased Bases (APRMUBs, Definition `ch6:def:APMUB`): real
specialization of `IsAPMUB`. -/
abbrev IsAPRMUB (β : ℝ)
    (M : Fin r → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsAPMUB β M

/-- An APRMUB with parameter `0 ≤ β` is a `β`-ARMUB. -/
theorem IsAPRMUB.isBetaARMUB {β : ℝ} (hβ : 0 ≤ β)
    {M : Fin r → OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    (hM : IsAPRMUB β M) : IsBetaARMUB β M := by
  intro l m hlm i j
  have hmem : ‖@inner ℝ _ _ (M l i) (M m j)‖ ∈ innerProductSpectrum M :=
    ⟨l, m, hlm, i, j, rfl⟩
  rw [hM.1] at hmem
  rcases hmem with h0 | hval
  · rw [Real.norm_eq_abs] at h0
    rw [h0]
    positivity
  · rw [Real.norm_eq_abs] at hval
    exact hval.le

end MUBDefs

/-! ### Unitary Matrix Formulation and Real MUB Nonexistence -/

section UnitaryCorrespondence

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The linear isometry equivalence on `EuclideanSpace 𝕜 ι` induced by a unitary matrix
`U ∈ Matrix.unitaryGroup ι 𝕜`. -/
noncomputable def unitaryToLinearIsometryEquiv (U : Matrix.unitaryGroup ι 𝕜) :
    EuclideanSpace 𝕜 ι ≃ₗᵢ[𝕜] EuclideanSpace 𝕜 ι :=
  { toFun := Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (U : Matrix ι ι 𝕜)
    invFun :=
      Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) ((U⁻¹ : Matrix.unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)
    map_add' := fun x y ↦ map_add _ x y
    map_smul' := fun c x ↦ map_smul _ c x
    left_inv := fun v ↦ by
      have h : (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)
          ((U⁻¹ : Matrix.unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)).comp
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (U : Matrix ι ι 𝕜)) =
          ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 ι) := by
        rw [← ContinuousLinearMap.mul_def, ← map_mul, ← Matrix.UnitaryGroup.mul_val,
          inv_mul_cancel, Matrix.UnitaryGroup.one_val, map_one]
        rfl
      exact DFunLike.congr_fun h v
    right_inv := fun v ↦ by
      have h : (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (U : Matrix ι ι 𝕜)).comp
          (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜)
            ((U⁻¹ : Matrix.unitaryGroup ι 𝕜) : Matrix ι ι 𝕜)) =
          ContinuousLinearMap.id 𝕜 (EuclideanSpace 𝕜 ι) := by
        rw [← ContinuousLinearMap.mul_def, ← map_mul, ← Matrix.UnitaryGroup.mul_val,
          mul_inv_cancel, Matrix.UnitaryGroup.one_val, map_one]
        rfl
      exact DFunLike.congr_fun h v
    norm_map' :=
      (Matrix.mem_unitaryGroup_iff_forall_norm_toEuclideanCLM (U : Matrix ι ι 𝕜)).mp U.2 }

/-- The orthonormal basis of `EuclideanSpace 𝕜 ι` formed by the columns of a unitary matrix
`U ∈ Matrix.unitaryGroup ι 𝕜`. -/
noncomputable def orthonormalBasisOfUnitary (U : Matrix.unitaryGroup ι 𝕜) :
    OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι) :=
  (EuclideanSpace.basisFun ι 𝕜).map (unitaryToLinearIsometryEquiv U)

@[simp]
theorem orthonormalBasisOfUnitary_apply (U : Matrix.unitaryGroup ι 𝕜) (j i : ι) :
    orthonormalBasisOfUnitary U j i = (U : Matrix ι ι 𝕜) i j := by
  change (WithLp.ofLp (Matrix.toEuclideanCLM (n := ι) (𝕜 := 𝕜) (U : Matrix ι ι 𝕜)
    (EuclideanSpace.basisFun ι 𝕜 j))) i = (U : Matrix ι ι 𝕜) i j
  rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have h : WithLp.ofLp (EuclideanSpace.basisFun ι 𝕜 j) = Pi.single j (1 : 𝕜) := by
    ext k
    simp [EuclideanSpace.basisFun_apply, Pi.single_apply]
  rw [h]
  simp [Pi.single_apply]

/-- The inner product of column `j₁` of `U₁` and column `j₂` of `U₂` equals `(U₁ᴴ * U₂) j₁ j₂`
(Section 2, unitary matrix formulation of MUBs). -/
theorem inner_orthonormalBasisOfUnitary (U₁ U₂ : Matrix.unitaryGroup ι 𝕜) (j₁ j₂ : ι) :
    @inner 𝕜 _ _ (orthonormalBasisOfUnitary U₁ j₁) (orthonormalBasisOfUnitary U₂ j₂) =
      ((U₁ : Matrix ι ι 𝕜)ᴴ * (U₂ : Matrix ι ι 𝕜)) j₁ j₂ := by
  rw [PiLp.inner_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [orthonormalBasisOfUnitary_apply, orthonormalBasisOfUnitary_apply, Matrix.conjTranspose_apply,
    RCLike.inner_apply, mul_comm]
  rfl

/-- The unitary matrix whose columns are the vectors of an orthonormal basis `b` of
`EuclideanSpace 𝕜 ι`. -/
noncomputable def unitaryMatrixOfBasis (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) :
    Matrix.unitaryGroup ι 𝕜 :=
  ⟨Matrix.of fun i j ↦ b j i,
    (Matrix.mem_unitaryGroup_iff_orthonormal_cols _).mpr <| by
      have h : (fun j : ι ↦ WithLp.toLp 2 (fun i ↦ (Matrix.of fun i j ↦ b j i) i j)) =
          ⇑b := by
        ext j i
        rfl
      rw [h]
      exact b.orthonormal⟩

@[simp]
theorem unitaryMatrixOfBasis_apply (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) (i j : ι) :
    (unitaryMatrixOfBasis b : Matrix ι ι 𝕜) i j = b j i := by rfl

@[simp]
theorem orthonormalBasisOfUnitary_unitaryMatrixOfBasis
    (b : OrthonormalBasis ι 𝕜 (EuclideanSpace 𝕜 ι)) :
    orthonormalBasisOfUnitary (unitaryMatrixOfBasis b) = b := by
  apply OrthonormalBasis.repr_injective
  ext v j
  simp only [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply,
    orthonormalBasisOfUnitary_apply, unitaryMatrixOfBasis_apply]

@[simp]
theorem unitaryMatrixOfBasis_orthonormalBasisOfUnitary (U : Matrix.unitaryGroup ι 𝕜) :
    unitaryMatrixOfBasis (orthonormalBasisOfUnitary U) = U := by
  ext i j
  simp

/-- Unitary left-multiplication preserves mutual unbiasedness (Section 2): multiplying a family
of unitary matrices on the left by `W` leaves all pairwise inner products invariant. -/
theorem areMutuallyUnbiased_mul_left {d : ℕ} (W U₁ U₂ : Matrix.unitaryGroup (Fin d) 𝕜) :
    AreMutuallyUnbiased (orthonormalBasisOfUnitary (W * U₁))
      (orthonormalBasisOfUnitary (W * U₂)) ↔
    AreMutuallyUnbiased (orthonormalBasisOfUnitary U₁)
      (orthonormalBasisOfUnitary U₂) := by
  have hprod : ((W * U₁ : Matrix.unitaryGroup (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜)ᴴ *
      ((W * U₂ : Matrix.unitaryGroup (Fin d) 𝕜) : Matrix (Fin d) (Fin d) 𝕜) =
      (U₁ : Matrix (Fin d) (Fin d) 𝕜)ᴴ * (U₂ : Matrix (Fin d) (Fin d) 𝕜) := by
    simp only [Matrix.UnitaryGroup.mul_val, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hW : (W : Matrix (Fin d) (Fin d) 𝕜)ᴴ * (W : Matrix (Fin d) (Fin d) 𝕜) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.UnitaryGroup.star_mul_self W
    rw [← Matrix.mul_assoc (W : Matrix (Fin d) (Fin d) 𝕜)ᴴ, hW, Matrix.one_mul]
  simp only [AreMutuallyUnbiased, inner_orthonormalBasisOfUnitary, hprod]

/-- Mapping the first basis of a unitary MUB family to the identity matrix by multiplying on the
left by `(M 0)⁻¹` preserves `IsMUBFamily` (Section 2, L161). -/
theorem isMUBFamily_mul_inv_zero {d r : ℕ} (hr : 0 < r)
    (U : Fin r → Matrix.unitaryGroup (Fin d) 𝕜) :
    IsMUBFamily (fun l ↦ orthonormalBasisOfUnitary ((U ⟨0, hr⟩)⁻¹ * U l)) ↔
      IsMUBFamily (fun l ↦ orthonormalBasisOfUnitary (U l)) := by
  simp only [IsMUBFamily, areMutuallyUnbiased_mul_left]

/-- A pair of real mutually unbiased bases in `ℝ^d` yields a `d × d` integer Hadamard matrix
(Section 1 & Section 2). -/
theorem exists_isHadamard_int_of_areMutuallyUnbiased_real {d : ℕ}
    {M₁ M₂ : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))}
    (h : AreMutuallyUnbiased M₁ M₂) :
    ∃ H : Matrix (Fin d) (Fin d) ℤ, H.IsHadamard := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, ⟨fun i ↦ i.elim0, ?_, ?_⟩⟩ <;> ext i <;> exact i.elim0
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
  have hsqrt_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hdpos
  let U₁ := unitaryMatrixOfBasis M₁
  let U₂ := unitaryMatrixOfBasis M₂
  let P : Matrix (Fin d) (Fin d) ℝ := (U₁ : Matrix (Fin d) (Fin d) ℝ)ᴴ *
    (U₂ : Matrix (Fin d) (Fin d) ℝ)
  have hP_entry : ∀ i j, |P i j| = 1 / Real.sqrt d := by
    intro i j
    have hij := h i j
    have h1 := inner_orthonormalBasisOfUnitary U₁ U₂ i j
    rw [orthonormalBasisOfUnitary_unitaryMatrixOfBasis,
      orthonormalBasisOfUnitary_unitaryMatrixOfBasis] at h1
    simpa [P, h1, Real.norm_eq_abs] using hij
  let H : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j ↦ if 0 ≤ P i j then 1 else -1
  have hH_cast : ∀ i j, (H i j : ℝ) = Real.sqrt d * P i j := by
    intro i j
    have habs := hP_entry i j
    by_cases hnonneg : 0 ≤ P i j
    · rw [abs_of_nonneg hnonneg] at habs
      simp only [H, Matrix.of_apply, hnonneg, ↓reduceIte, Int.cast_one]
      rw [habs, mul_one_div_cancel hsqrt_pos.ne']
    · push Not at hnonneg
      rw [abs_of_neg hnonneg] at habs
      have hnot : ¬ 0 ≤ P i j := not_le.mpr hnonneg
      simp only [H, Matrix.of_apply, hnot, ↓reduceIte, Int.cast_neg, Int.cast_one]
      have hPneg : P i j = -(1 / Real.sqrt d) := by linarith
      rw [hPneg, mul_neg, mul_one_div_cancel hsqrt_pos.ne']
  have hP_unit : P ∈ Matrix.unitaryGroup (Fin d) ℝ := by
    have h1 : ((U₁⁻¹ * U₂ : Matrix.unitaryGroup (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ) = P := by
      rw [Matrix.UnitaryGroup.mul_val, Matrix.UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
    rw [← h1]
    exact (U₁⁻¹ * U₂).2
  have hPPt : P * Pᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hP_unit
  have hPtP : Pᴴ * P = 1 := (Matrix.mem_unitaryGroup_iff').mp hP_unit
  refine ⟨H, ⟨fun i j ↦ ?_, ?_, ?_⟩⟩
  · simp only [H, Matrix.of_apply]
    split_ifs <;> simp [Unitary.mem_iff]
  · ext i j
    apply Int.cast_injective (α := ℝ)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Int.cast_ite, Int.cast_one, Int.cast_zero, Fintype.card_fin]
    have hmul : ∑ x : Fin d, (H i x : ℝ) * (H j x : ℝ) =
        (Real.sqrt d * Real.sqrt d) * (P * Pᴴ) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hH_cast i x, hH_cast j x, Matrix.conjTranspose_apply, star_trivial]
      ring
    rw [hmul, hPPt, Real.mul_self_sqrt hdpos.le, Matrix.one_apply]
  · ext i j
    apply Int.cast_injective (α := ℝ)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_natCast,
      Int.cast_ite, Int.cast_one, Int.cast_zero, Fintype.card_fin]
    have hmul : ∑ x : Fin d, (H x i : ℝ) * (H x j : ℝ) =
        (Real.sqrt d * Real.sqrt d) * (Pᴴ * P) i j := by
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [hH_cast x i, hH_cast x j, Matrix.conjTranspose_apply, star_trivial]
      ring
    rw [hmul, hPtP, Real.mul_self_sqrt hdpos.le, Matrix.one_apply]

/-- **Nonexistence of real MUB pairs for `d > 2` not divisible by `4`** (Section 1 & Section 2.1):
there cannot exist even two real mutually unbiased bases in `ℝ^d` when `2 < d` and `¬ 4 ∣ d`. -/
theorem not_exists_real_mub_pair_of_not_four_dvd {d : ℕ} (hd : 2 < d) (h4 : ¬ 4 ∣ d) :
    ¬ ∃ M₁ M₂ : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d)),
        AreMutuallyUnbiased M₁ M₂ := by
  rintro ⟨M₁, M₂, h⟩
  obtain ⟨H, hH⟩ := exists_isHadamard_int_of_areMutuallyUnbiased_real h
  have hdvd := hH.four_dvd_card (by simpa using hd)
  exact h4 (by simpa using hdvd)

end UnitaryCorrespondence

/-! ### Resolvable Block Designs (Section 2.2) -/

section ResolvableBlockDesigns

/-- A finite Resolvable Block Design (RBD, Section 2.2) on a finite ground set `X` with `r`
parallel classes, `s` blocks per parallel class, constant block size `k`, and maximum cross-class
block intersection bound `μ`. Each block `block l i` is given as an injective listing `Fin k → X`
(corresponding to the paper's ordered blocks `b_{i,1}^l, …, b_{i,k}^l`), with blocks within each
parallel class pairwise disjoint and covering `X`. -/
@[ext]
structure ResolvableBlockDesign (X : Type*) [Fintype X] [DecidableEq X] (r s k μ : ℕ) where
  /-- The ordered elements of the `i`-th block in the `l`-th parallel class. -/
  elem : Fin r → Fin s → Fin k → X
  /-- Elements within a single block are distinct (so each block has cardinality `k`). -/
  elem_injective : ∀ l i, Function.Injective (elem l i)
  /-- Distinct blocks in the same parallel class are disjoint. -/
  disjoint_in_class : ∀ l i₁ i₂, i₁ ≠ i₂ →
    Disjoint (Finset.univ.image (elem l i₁)) (Finset.univ.image (elem l i₂))
  /-- The blocks in each parallel class cover the entire ground set `X`. -/
  cover_class : ∀ l (x : X), ∃ i j, elem l i j = x
  /-- Any two blocks from distinct parallel classes share at most `μ` elements. -/
  inter_card_le : ∀ l₁ l₂, l₁ ≠ l₂ → ∀ i₁ i₂,
    ((Finset.univ.image (elem l₁ i₁)) ∩ (Finset.univ.image (elem l₂ i₂))).card ≤ μ

namespace ResolvableBlockDesign

variable {X : Type*} [Fintype X] [DecidableEq X] {r s k μ : ℕ}

/-- The underlying finite set of elements in the `i`-th block of the `l`-th parallel class. -/
def blockFinset (D : ResolvableBlockDesign X r s k μ) (l : Fin r) (i : Fin s) : Finset X :=
  Finset.univ.image (D.elem l i)

/-- Every block of a constant-block-size RBD has cardinality `k`. -/
@[simp]
theorem card_blockFinset (D : ResolvableBlockDesign X r s k μ) (l : Fin r) (i : Fin s) :
    (D.blockFinset l i).card = k := by
  rw [blockFinset, Finset.card_image_of_injective _ (D.elem_injective l i), Finset.card_fin]

/-- For each parallel class `l`, the map `(i, j) ↦ D.elem l i j` is a bijection
`Fin s × Fin k ≃ X`. -/
noncomputable def classEquiv (D : ResolvableBlockDesign X r s k μ) (l : Fin r) :
    Fin s × Fin k ≃ X :=
  Equiv.ofBijective (fun p ↦ D.elem l p.1 p.2)
    ⟨by
      rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
      by_cases hi : i₁ = i₂
      · subst hi
        have hj := D.elem_injective l i₁ h
        exact Prod.ext rfl hj
      · exfalso
        have hdisj := D.disjoint_in_class l i₁ i₂ hi
        have hmem₁ : D.elem l i₁ j₁ ∈ Finset.univ.image (D.elem l i₁) :=
          Finset.mem_image_of_mem _ (Finset.mem_univ j₁)
        have hmem₂ : D.elem l i₁ j₁ ∈ Finset.univ.image (D.elem l i₂) := by
          dsimp only at h
          rw [h]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j₂)
        exact Finset.disjoint_left.mp hdisj hmem₁ hmem₂,
     fun x ↦ let ⟨i, j, hij⟩ := D.cover_class l x; ⟨(i, j), hij⟩⟩

@[simp]
theorem classEquiv_apply (D : ResolvableBlockDesign X r s k μ) (l : Fin r) (i : Fin s)
    (j : Fin k) : D.classEquiv l (i, j) = D.elem l i j := by rfl

/-- When there is at least one parallel class (`0 < r`), the ground set has cardinality
`Fintype.card X = s * k`. -/
theorem card_eq_mul (D : ResolvableBlockDesign X r s k μ) (hr : 0 < r) :
    Fintype.card X = s * k := by
  have h := Fintype.card_congr (D.classEquiv ⟨0, hr⟩)
  simpa [Fintype.card_prod, Fintype.card_fin] using h.symm

/-- View a `ResolvableBlockDesign` as a Mathlib `IncidenceSystem` indexed by `(Fin r × Fin s)`. -/
def toIncidenceSystem (D : ResolvableBlockDesign X r s k μ) :
    IncidenceSystem X (Fin r × Fin s) where
  carrier := Set.univ
  blockSet := Set.univ
  block p := (D.blockFinset p.1 p.2 : Set X)
  block_subset _ := Set.subset_univ _

/-- The underlying `IncidenceSystem` of a `ResolvableBlockDesign` is `k`-uniform. -/
theorem isUniform_toIncidenceSystem (D : ResolvableBlockDesign X r s k μ) :
    D.toIncidenceSystem.IsUniform k where
  uniform _ := by
    simp [toIncidenceSystem, Set.ncard_coe_finset]

end ResolvableBlockDesign

end ResolvableBlockDesigns

/-! ### `ε`-Hadamard Matrices (Definition `ch6:defH`) and Hadamard Conjecture -/

section EpsHadamard

/-- The exact Hadamard deviation `ε = max_{i,j} |√k · |O i j| - 1|` of a `k × k` real matrix `O`
(Definition `ch6:defH`), set to `0` when `k = 0`. -/
noncomputable def hadamardDeviation {k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  if h : (Finset.univ : Finset (Fin k × Fin k)).Nonempty then
    Finset.sup' Finset.univ h fun p ↦ |Real.sqrt k * |O p.1 p.2| - 1|
  else 0

/-- `hadamardDeviation O` is always nonnegative. -/
theorem hadamardDeviation_nonneg {k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ hadamardDeviation O := by
  unfold hadamardDeviation
  split_ifs with h
  · obtain ⟨p, hp⟩ := h
    exact (abs_nonneg _).trans (Finset.le_sup' (fun q : Fin k × Fin k ↦
      |Real.sqrt k * |O q.1 q.2| - 1|) hp)
  · exact le_rfl

/-- Every entry deviation is bounded by `hadamardDeviation O`. -/
theorem abs_sqrt_mul_abs_sub_one_le_hadamardDeviation {k : ℕ}
    (O : Matrix (Fin k) (Fin k) ℝ) (i j : Fin k) :
    |Real.sqrt k * |O i j| - 1| ≤ hadamardDeviation O := by
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty := ⟨(i, j), Finset.mem_univ _⟩
  simp only [hadamardDeviation, hne, ↓reduceDIte]
  exact Finset.le_sup' (fun p : Fin k × Fin k ↦ |Real.sqrt k * |O p.1 p.2| - 1|)
    (Finset.mem_univ (i, j))

/-- `hadamardDeviation O ≤ ε` whenever `0 < k` and every entry satisfies
`|√k · |O i j| - 1| ≤ ε`. -/
theorem hadamardDeviation_le_iff {k : ℕ} (hk : 0 < k) (O : Matrix (Fin k) (Fin k) ℝ) {ε : ℝ} :
    hadamardDeviation O ≤ ε ↔ ∀ i j : Fin k, |Real.sqrt k * |O i j| - 1| ≤ ε := by
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  simp only [hadamardDeviation, hne, ↓reduceDIte, Finset.sup'_le_iff, Finset.mem_univ,
    forall_true_left, Prod.forall]

/-- `hadamardDeviation O < ε` whenever `0 < k` and every entry satisfies
`|√k · |O i j| - 1| < ε`. -/
theorem hadamardDeviation_lt_iff {k : ℕ} (hk : 0 < k) (O : Matrix (Fin k) (Fin k) ℝ) {ε : ℝ} :
    hadamardDeviation O < ε ↔ ∀ i j : Fin k, |Real.sqrt k * |O i j| - 1| < ε := by
  have hne : (Finset.univ : Finset (Fin k × Fin k)).Nonempty :=
    ⟨(⟨0, hk⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  simp only [hadamardDeviation, hne, ↓reduceDIte, Finset.sup'_lt_iff, Finset.mem_univ,
    forall_true_left, Prod.forall]

/-- A real orthogonal matrix `O` of order `k` is an `ε`-Hadamard matrix (Definition `ch6:defH`)
with deviation bound `ε` if `O ∈ O(k)` and every entry satisfies `|√k · |O i j| - 1| ≤ ε`
(equivalently `(1 - ε) / √k ≤ |O i j| ≤ (1 + ε) / √k`). -/
def IsEpsHadamard {k : ℕ} (O : Matrix (Fin k) (Fin k) ℝ) (ε : ℝ) : Prop :=
  O ∈ Matrix.orthogonalGroup (Fin k) ℝ ∧
    ∀ i j : Fin k, |Real.sqrt k * |O i j| - 1| ≤ ε

/-- An `ε`-Hadamard matrix is orthogonal. -/
theorem IsEpsHadamard.mem_orthogonalGroup {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hO : IsEpsHadamard O ε) : O ∈ Matrix.orthogonalGroup (Fin k) ℝ := hO.1

/-- Entrywise deviation bound of an `ε`-Hadamard matrix. -/
theorem IsEpsHadamard.abs_sqrt_mul_abs_sub_one_le {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hO : IsEpsHadamard O ε) (i j : Fin k) : |Real.sqrt k * |O i j| - 1| ≤ ε := hO.2 i j

/-- Upper entry bound `(1 + ε) / √k` for an `ε`-Hadamard matrix of positive order `k`. -/
theorem IsEpsHadamard.abs_entry_le {k : ℕ} (hk : 0 < k) {O : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hO : IsEpsHadamard O ε) (i j : Fin k) :
    |O i j| ≤ (1 + ε) / Real.sqrt k := by
  have hpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  rw [le_div_iff₀ hpos, mul_comm]
  have h := (abs_le.mp (hO.2 i j)).2
  linarith

/-- Lower entry bound `(1 - ε) / √k` for an `ε`-Hadamard matrix of positive order `k`. -/
theorem IsEpsHadamard.le_abs_entry {k : ℕ} (hk : 0 < k) {O : Matrix (Fin k) (Fin k) ℝ} {ε : ℝ}
    (hO : IsEpsHadamard O ε) (i j : Fin k) :
    (1 - ε) / Real.sqrt k ≤ |O i j| := by
  have hpos : 0 < Real.sqrt k := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk)
  rw [div_le_iff₀ hpos, mul_comm]
  have h := (abs_le.mp (hO.2 i j)).1
  linarith

/-- Monotonicity of `IsEpsHadamard` in `ε`. -/
@[gcongr]
theorem IsEpsHadamard.mono {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hO : IsEpsHadamard O ε₁) : IsEpsHadamard O ε₂ :=
  ⟨hO.1, fun i j ↦ (hO.2 i j).trans hε⟩

/-- Every real orthogonal matrix `O` of order `k` is an `ε`-Hadamard matrix with its exact
deviation `ε = hadamardDeviation O`. -/
theorem isEpsHadamard_hadamardDeviation {k : ℕ} {O : Matrix (Fin k) (Fin k) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    IsEpsHadamard O (hadamardDeviation O) :=
  ⟨hO, abs_sqrt_mul_abs_sub_one_le_hadamardDeviation O⟩

/-- Scaled real Hadamard matrix `((√n)⁻¹) • H` is orthogonal and `0`-Hadamard. -/
theorem isEpsHadamard_zero_of_isHadamard {n : ℕ} (hn : 0 < n)
    {H : Matrix (Fin n) (Fin n) ℤ} (hH : H.IsHadamard) :
    IsEpsHadamard ((Real.sqrt n)⁻¹ • H.map (Int.cast : ℤ → ℝ)) 0 := by
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hpm : ∀ i j, H i j = 1 ∨ H i j = -1 := fun i j ↦
    Unitary.mem_iff_eq_one_or_eq_neg_one.mp (hH.apply_mem i j)
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_orthogonalGroup_iff]
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.map_apply,
      smul_eq_mul, Matrix.one_apply]
    have hmul : ∑ x : Fin n, (Real.sqrt n)⁻¹ * (H i x : ℝ) * ((Real.sqrt n)⁻¹ * (H j x : ℝ)) =
        (n : ℝ)⁻¹ * ((H * Hᴴ) i j : ℤ) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Int.cast_sum,
        Int.cast_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsq : (Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹ = (n : ℝ)⁻¹ := by
        rw [← mul_inv, Real.mul_self_sqrt hnpos.le]
      calc (Real.sqrt n)⁻¹ * (H i x : ℝ) * ((Real.sqrt n)⁻¹ * (H j x : ℝ))
          = ((Real.sqrt n)⁻¹ * (Real.sqrt n)⁻¹) * ((H i x : ℝ) * (H j x : ℝ)) := by ring
        _ = (n : ℝ)⁻¹ * ((H i x : ℝ) * (H j x : ℝ)) := by rw [hsq]
    rw [hmul, hH.mul_conjTranspose]
    simp only [Matrix.smul_apply, Matrix.one_apply, Fintype.card_fin, smul_eq_mul]
    split_ifs <;> simp [hnpos.ne']
  · intro i j
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rcases hpm i j with h1 | h1
    · rw [h1, Int.cast_one, mul_one, abs_of_pos (inv_pos.mpr hsqrt_pos),
        mul_inv_cancel₀ hsqrt_pos.ne', sub_self, abs_zero]
    · rw [h1, Int.cast_neg, Int.cast_one, mul_neg_one, abs_neg,
        abs_of_pos (inv_pos.mpr hsqrt_pos), mul_inv_cancel₀ hsqrt_pos.ne', sub_self, abs_zero]

/-- The **Real Hadamard Conjecture**: for every positive integer `n`, there exists a real
`4n × 4n` Hadamard matrix (i.e., an integer `{±1}`-matrix satisfying `H * Hᵀ = 4n • I`). -/
def HadamardConjecture : Prop :=
  ∀ n : ℕ, 0 < n → ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard

/-- Equivalence characterizing `HadamardConjecture`. -/
theorem hadamardConjecture_iff :
    HadamardConjecture ↔
      ∀ n : ℕ, 0 < n → ∃ H : Matrix (Fin (4 * n)) (Fin (4 * n)) ℤ, H.IsHadamard :=
  Iff.rfl

end EpsHadamard

end Papers.arxiv_2507_07028
