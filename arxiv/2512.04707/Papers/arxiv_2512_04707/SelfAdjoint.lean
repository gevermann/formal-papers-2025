module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qinghai Huo, Guangbin Ren, Irene Sabadini,
   "Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition",
   arXiv:2512.04707 (v1), https://arxiv.org/abs/2512.04707. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2512_04707.Adjoint
public import Papers.arxiv_2512_04707.Polarization
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Para-Linear Self-Adjoint Operators and Strong Eigenpairs

This module formalizes Section 7 and Subsections 8.1, 8.2, and the strong-eigenvector
orthogonality results of Subsection 8.3 of Qinghai Huo, Guangbin Ren, and Irene Sabadini,
*Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition* (`arXiv:2512.04707v1`),
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».IsParaSelfAdjoint`, `isParaSelfAdjoint_iff_real_isSymmetric`,
  `isParaSelfAdjoint_iff_isSelfAdjoint`: self-adjointness `T^* = T` for bounded right para-linear
  operators on a complete Hilbert `𝕆`-bimodule and its equivalence with real Hilbert-space
  symmetry.
- `Papers.«arxiv-2512.04707».isParaSelfAdjoint_iff_sliceCone_real`: slice-cone characterization
  establishing that `T` is self-adjoint if and only if `⟨T z, z⟩ ∈ Re 𝕆` for all `z ∈ ℂ(H)`.
- `Papers.«arxiv-2512.04707».isRightOctLinear_selfAdjoint_tfae`, `paraSelfAdjoint_octLinear_tfae`:
  equivalences characterizing self-adjointness of right `𝕆`-linear operators and right
  `𝕆`-linearity of para-linear self-adjoint operators via global reality of `⟨T x, x⟩`.
- `Papers.«arxiv-2512.04707».skewSwapOp`, `isParaSelfAdjoint_skewSwapOp`,
  `not_isRightOctLinear_skewSwapOp`, `skewSwapOp_quadForm_not_mem_reSubmodule`: explicit bounded
  para-linear self-adjoint operator on `𝕆^2` that is not right `𝕆`-linear and has a non-real
  quadratic-form value outside the slice cone.
- `Papers.«arxiv-2512.04707».IsStrongEigenpair`, `IsStrongEigenvector`, `IsStrongEigenvalue`,
  `strongEigenvalue_mem_reSubmodule`: strong eigenpairs `T z = z ◃ μ` (`z ∈ ℂ(H) \ {0}`) and
  reality of strong eigenvalues of para-linear self-adjoint operators.
- `Papers.«arxiv-2512.04707».hermitianMat2Op`, `isParaSelfAdjoint_hermitianMat2Op`,
  `isStrongEigenpair_hermitianMat2Op_plus`, `isStrongEigenpair_hermitianMat2Op_minus`: the `2 × 2`
  octonionic Hermitian matrix operator on `𝕆^2` and its explicit real strong eigenvalues and slice
  eigenvectors.
- `Papers.«arxiv-2512.04707».octInnerAssoc_eq_zero_of_mem_sliceCone_ortho`,
  `eigenpair_tripleAssoc_eq_zero`, `eigenpair_octInner_eq_zero`, `eigenpair_octInnerAssoc_eq_zero`:
  vanishing of `[z₂, T, z₁]`, `⟨z₁, z₂⟩`, and `B_p(z₁, z₂)` for strong eigenvectors associated
  with distinct strong eigenvalues of a para-linear self-adjoint operator.

## Source correspondence

- Section 7 (`251103Oselfadjoint.tex:1379-1517`, `\label{sec:selfadjoint}`):
  - Definition 7.1 & Remark 7.2 (`:1385-1390`, `\label{def:selfadjoint}`): `IsParaSelfAdjoint`,
    `isParaSelfAdjoint_iff_real_isSymmetric`, `isParaSelfAdjoint_iff_real_inner_eq`,
    `isParaSelfAdjoint_iff_isSelfAdjoint`.
  - Lemma 7.3 (`:1394-1407`, `\label{lem:Olinear_equiv}`): `isRightOctLinear_selfAdjoint_tfae`.
  - Lemma 7.4 (`:1411-1430`, `\label{lem:para_linear_equiv}`): `paraSelfAdjoint_octLinear_tfae`.
  - Remark 7.5 (`:1432-1434`, `\label{rem:nonlinear_exist}`):
    `exists_quadForm_not_real_of_not_isRightOctLinear`, `skewSwapOp`.
  - Theorem 7.6 (`:1439-1510`, `\label{thm:slice_cone_char}`):
    `isParaSelfAdjoint_iff_sliceCone_real`, `isParaSelfAdjoint_iff_sliceCone_octIm_eq_zero`,
    `isParaSelfAdjoint_iff_sliceCone_star_eq_self`.
- Section 8 (`251103Oselfadjoint.tex:1520-1577, 1607-1677`):
  - Definition 8.1 (`:1528-1533`): `IsStrongEigenpair`, `IsStrongEigenvector`,
    `IsStrongEigenvalue`.
  - Example 8.3 (`:1547-1556`): `hermitianMat2Op`, `isParaSelfAdjoint_hermitianMat2Op`,
    `sliceUnitOfOct`, `hermitianMat2Op_mem_sliceSubspace`,
    `isStrongEigenpair_hermitianMat2Op_plus`, `isStrongEigenpair_hermitianMat2Op_minus`.
  - Corollary 8.4 (`:1565-1576`, `\label{StrongEigen}`): `strongEigenvalue_mem_reSubmodule`,
    `exists_real_of_isStrongEigenpair`.
  - Theorem 8.7 (`:1607-1677`, `\label{thm:eigen-orthogonality}`):
    `octInnerAssoc_eq_zero_of_mem_sliceCone_ortho`, `eigenpair_tripleAssoc_eq_zero`,
    `eigenpair_octInner_eq_zero`, `eigenpair_octInnerAssoc_eq_zero`, `eigenpair_orthogonality`,
    `eigenpair_unit_orthonormal`.

## Source discrepancies (`arXiv:2512.04707v1`)

- In Theorem 8.7(3) (`251103Oselfadjoint.tex:1608,1612`), the hypotheses assume only
  `z_k ∈ ℂ(H) \ {0}` without unit norm `‖z_k‖ = 1`, whereas conclusion (3) states that `{z_1, z_2}`
  is weak associative *orthonormal* (`⟨z_j, z_k⟩ = δ_{jk}`) rather than weak associative
  *orthogonal* (`⟨z_1, z_2⟩ = 0` and `B_p(z_1, z_2) = 0`). On `H = 𝕆^2` with `T = diag(1, -1)`,
  `z_1 = (2, 0)` and `z_2 = (0, 2)` satisfy all hypotheses with `λ_1 = 1 ≠ -1 = λ_2` while
  `⟨z_1, z_1⟩ = 4 ≠ 1` (`eigenpair_unnormalized_not_unit_counterexample`); unit-norm
  normalization `(‖z_1‖⁻¹ • z_1, ‖z_2‖⁻¹ • z_2)` restores weak associative orthonormality
  (`IsStrongEigenpair.norm_inv_smul`, `eigenpair_unit_orthonormal`).
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace

/-! ### Characterizations of Real Octonions `reSubmodule DivisionOctonionReal` -/

/-- An octonion `p ∈ 𝕆` belongs to `reSubmodule DivisionOctonionReal` if and only if
`p = octRe p • 1`. -/
theorem mem_reSubmodule_oct_iff_eq_octRe_smul_one {p : DivisionOctonionReal} :
    p ∈ reSubmodule DivisionOctonionReal ↔ p = octRe p • (1 : DivisionOctonionReal) := by
  rw [mem_reSubmodule_iff_reProj_eq, reProj_oct_eq]
  exact eq_comm

/-- An octonion `p ∈ 𝕆` belongs to `reSubmodule DivisionOctonionReal` if and only if `p = r • 1`
for some `r ∈ ℝ`. -/
theorem mem_reSubmodule_oct_iff_exists_smul_one {p : DivisionOctonionReal} :
    p ∈ reSubmodule DivisionOctonionReal ↔ ∃ r : ℝ, p = r • (1 : DivisionOctonionReal) := by
  refine ⟨fun hp ↦ ⟨octRe p, mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hp⟩, ?_⟩
  rintro ⟨r, rfl⟩
  exact Submodule.smul_mem _ r one_mem_reSubmodule_oct

/-- An octonion `p ∈ 𝕆` belongs to `reSubmodule DivisionOctonionReal` if and only if its
imaginary part vanishes. -/
theorem mem_reSubmodule_oct_iff_octIm_eq_zero {p : DivisionOctonionReal} :
    p ∈ reSubmodule DivisionOctonionReal ↔ octIm p = 0 := by
  rw [mem_reSubmodule_oct_iff_eq_octRe_smul_one, octIm_eq_zero_iff]

/-- An octonion `p ∈ 𝕆` belongs to `reSubmodule DivisionOctonionReal` if and only if `star p = p`.
-/
theorem mem_reSubmodule_oct_iff_star_eq_self {p : DivisionOctonionReal} :
    p ∈ reSubmodule DivisionOctonionReal ↔ star p = p := by
  rw [mem_reSubmodule_oct_iff_eq_octRe_smul_one]
  refine ⟨fun hp ↦ by rw [hp, CayleyDickson.star_smul, star_one], fun hp ↦ ?_⟩
  have h := add_star_eq_two_octRe p
  rw [hp, ← two_smul ℝ p, mul_smul] at h
  exact smul_right_injective DivisionOctonionReal two_ne_zero h

private theorem mul_comm_of_mem_reSubmodule_oct {p : DivisionOctonionReal}
    (hp : p ∈ reSubmodule DivisionOctonionReal) (q : DivisionOctonionReal) :
    p * q = q * p := by
  rw [mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hp, smul_mul_assoc, one_mul, mul_smul_comm,
    mul_one]

private theorem mul_assoc_mid_of_mem_reSubmodule_oct {m : DivisionOctonionReal}
    (hm : m ∈ reSubmodule DivisionOctonionReal) (a b : DivisionOctonionReal) :
    (a * m) * b = a * (m * b) := by
  rw [mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hm, mul_smul_comm, mul_one, smul_mul_assoc,
    smul_mul_assoc, one_mul, mul_smul_comm]

/-! ### Para-Linear Self-Adjoint Operators and Real Hilbert-Space Symmetry -/

section SelfAdjoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

/-- A bounded right para-linear operator `T` on a complete Hilbert `𝕆`-bimodule `H` is
self-adjoint if `T.adjoint = T`. -/
def IsParaSelfAdjoint (T : ContinuousRightParaLinearMap H H) : Prop := T.adjoint = T

theorem isParaSelfAdjoint_def (T : ContinuousRightParaLinearMap H H) :
    IsParaSelfAdjoint T ↔ T.adjoint = T := Iff.rfl

@[simp] theorem isParaSelfAdjoint_iff {T : ContinuousRightParaLinearMap H H} :
    IsParaSelfAdjoint T ↔ T.adjoint = T := Iff.rfl

theorem IsParaSelfAdjoint.adjoint_eq {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) : T.adjoint = T := hT

/-- `IsParaSelfAdjoint T` is equivalent to `paraAdjoint T.toContinuousLinearMap =
T.toContinuousLinearMap`. -/
theorem isParaSelfAdjoint_iff_paraAdjoint_eq {T : ContinuousRightParaLinearMap H H} :
    IsParaSelfAdjoint T ↔ paraAdjoint T.toContinuousLinearMap = T.toContinuousLinearMap := by
  rw [isParaSelfAdjoint_iff, ← ContinuousRightParaLinearMap.toContinuousLinearMap_injective.eq_iff,
    ContinuousRightParaLinearMap.toContinuousLinearMap_adjoint]

/-- Because `paraAdjoint` coincides with the real Hilbert-space adjoint, `IsParaSelfAdjoint T` is
equivalent to Mathlib's `IsSelfAdjoint T.toContinuousLinearMap`. -/
theorem isParaSelfAdjoint_iff_isSelfAdjoint {T : ContinuousRightParaLinearMap H H} :
    IsParaSelfAdjoint T ↔ IsSelfAdjoint T.toContinuousLinearMap := by
  rw [isParaSelfAdjoint_iff_paraAdjoint_eq, paraAdjoint_eq_adjoint]; rfl

/-- Para-linear self-adjointness is equivalent to symmetry with respect to the underlying real
inner product `⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ`. -/
theorem isParaSelfAdjoint_iff_real_inner_eq {T : ContinuousRightParaLinearMap H H} :
    IsParaSelfAdjoint T ↔ ∀ x y : H, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := by
  rw [isParaSelfAdjoint_iff]
  refine ⟨fun hT x y ↦ by rw [← T.real_inner_adjoint_right x y, hT], fun h ↦ ?_⟩
  refine ContinuousRightParaLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ ?_
  rw [T.real_inner_adjoint_right, h x y]

/-- Para-linear self-adjointness is equivalent to `LinearMap.IsSymmetric` of the underlying real
linear operator. -/
theorem isParaSelfAdjoint_iff_real_isSymmetric {T : ContinuousRightParaLinearMap H H} :
    IsParaSelfAdjoint T ↔ (T.toContinuousLinearMap : H →ₗ[ℝ] H).IsSymmetric :=
  isParaSelfAdjoint_iff_real_inner_eq

theorem isParaSelfAdjoint_id : IsParaSelfAdjoint (ContinuousRightParaLinearMap.id H) :=
  ContinuousRightParaLinearMap.adjoint_id

theorem isParaSelfAdjoint_zero : IsParaSelfAdjoint (0 : ContinuousRightParaLinearMap H H) :=
  map_zero ContinuousRightParaLinearMap.adjoint

theorem IsParaSelfAdjoint.add {S T : ContinuousRightParaLinearMap H H}
    (hS : IsParaSelfAdjoint S) (hT : IsParaSelfAdjoint T) : IsParaSelfAdjoint (S + T) := by
  rw [isParaSelfAdjoint_iff, map_add, hS.adjoint_eq, hT.adjoint_eq]

theorem IsParaSelfAdjoint.neg {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) : IsParaSelfAdjoint (-T) := by
  rw [isParaSelfAdjoint_iff, map_neg, hT.adjoint_eq]

theorem IsParaSelfAdjoint.sub {S T : ContinuousRightParaLinearMap H H}
    (hS : IsParaSelfAdjoint S) (hT : IsParaSelfAdjoint T) : IsParaSelfAdjoint (S - T) := by
  rw [isParaSelfAdjoint_iff, map_sub, hS.adjoint_eq, hT.adjoint_eq]

theorem IsParaSelfAdjoint.smul (r : ℝ) {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) : IsParaSelfAdjoint (r • T) := by
  rw [isParaSelfAdjoint_iff, map_smul, hT.adjoint_eq]

/-! ### Slice-Cone Characterization of Para-Linear Self-Adjointness -/

/-- If `T` is para-linear self-adjoint and `u ∈ Re H`, then `⟨T u, u⟩ ∈ Re 𝕆`. -/
theorem IsParaSelfAdjoint.octInner_mem_reSubmodule_of_mem_reSubmodule
    {T : ContinuousRightParaLinearMap H H} (hT : IsParaSelfAdjoint T)
    {u : H} (hu : u ∈ reSubmodule H) :
    octInner (T u) u ∈ reSubmodule DivisionOctonionReal := by
  rw [mem_reSubmodule_oct_iff_star_eq_self, star_octInner]
  have hvan := octInner_paraAdjoint_of_vanishing T u u (Or.inr (Or.inl hu))
  rwa [← ContinuousRightParaLinearMap.adjoint_apply, hT.adjoint_eq] at hvan

/-- Slice-cone characterization of self-adjointness: a bounded right para-linear operator `T` on
`H` is self-adjoint if and only if `⟨T z, z⟩ ∈ Re 𝕆` for every `z ∈ sliceCone H`. -/
theorem isParaSelfAdjoint_iff_sliceCone_real (T : ContinuousRightParaLinearMap H H) :
    IsParaSelfAdjoint T ↔
      ∀ z ∈ sliceCone H, octInner (T z) z ∈ reSubmodule DivisionOctonionReal := by
  constructor
  · intro hT z hz
    rcases mem_sliceCone_iff.mp hz with ⟨J, hJ, hzJ⟩
    have hJ_norm : ‖J‖ = 1 := (mem_unitImaginarySphere_iff.mp hJ).2
    rcases mem_sliceSubspace_iff_octSMulRight.mp hzJ with ⟨u, hu, v, hv, rfl⟩
    have hu_re : octInner (T u) u ∈ reSubmodule DivisionOctonionReal :=
      hT.octInner_mem_reSubmodule_of_mem_reSubmodule hu
    have hv_re : octInner (T v) v ∈ reSubmodule DivisionOctonionReal :=
      hT.octInner_mem_reSubmodule_of_mem_reSubmodule hv
    have hvJ_re : octInner (T (v ◃ J)) (v ◃ J) ∈ reSubmodule DivisionOctonionReal := by
      have hsesq := sesquilinearForm_octSMulRight_of_mem_reSubmodule
        T.toRightParaLinearMap hv hv J J
      simp only [sesquilinearForm_apply,
        ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply] at hsesq
      rw [hsesq, mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hv_re, mul_smul_comm, mul_one,
        smul_mul_assoc, CayleyDickson.star_mul_self, ← CayleyDickson.norm_sq_eq_normSq, hJ_norm,
        one_pow, one_smul, ← mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hv_re]
      exact hv_re
    have hcross_re :
        octInner (T u) (v ◃ J) + octInner (T (v ◃ J)) u ∈
          reSubmodule DivisionOctonionReal := by
      have h1 : octInner (T u) (v ◃ J) = octInner (T u) v * J :=
        octInner_octSMulRight_right_of_mem_reSubmodule hv (T u) J
      have hTvJ : T (v ◃ J) = T v ◃ J := by
        simpa only [T.coe_toRightParaLinearMap_apply] using
          T.toRightParaLinearMap.map_octSMulRight_of_mem_reSubmodule hv J
      have hTvu : octInner (T v) u = star (octInner (T u) v) := by
        have hvan := octInner_paraAdjoint_of_vanishing T v u (Or.inr (Or.inl hv))
        rw [← ContinuousRightParaLinearMap.adjoint_apply, hT.adjoint_eq] at hvan
        rw [← hvan, star_octInner]
      have h2 : octInner (T (v ◃ J)) u = star (octInner (T u) v * J) := by
        rw [hTvJ, octInner_octSMulRight_left_of_mem_reSubmodule_right hu (T v) J, hTvu, star_mul]
      rw [h1, h2, add_star_eq_two_octRe]
      exact Submodule.smul_mem _ _ one_mem_reSubmodule_oct
    have hexpand : octInner (T (u + v ◃ J)) (u + v ◃ J) =
        octInner (T u) u + (octInner (T u) (v ◃ J) + octInner (T (v ◃ J)) u) +
          octInner (T (v ◃ J)) (v ◃ J) := by
      rw [map_add T, map_add octInner, LinearMap.add_apply, map_add, map_add]
      abel
    rw [hexpand]
    exact add_mem (add_mem hu_re hcross_re) hvJ_re
  · intro hQ
    set S := T.toRightParaLinearMap
    have hm_re : ∀ {u v : H}, u ∈ reSubmodule H → v ∈ reSubmodule H →
        polarSym S u v ∈ reSubmodule DivisionOctonionReal := by
      intro u v hu hv
      rw [polarSym_def, quadForm_apply, quadForm_apply,
        T.coe_toRightParaLinearMap_apply, T.coe_toRightParaLinearMap_apply]
      exact Submodule.smul_mem _ _ (sub_mem
        (hQ (u + v) (reSubmodule_subset_sliceCone (add_mem hu hv)))
        (hQ (u - v) (reSubmodule_subset_sliceCone (sub_mem hu hv))))
    have hm_slice : ∀ {u v : H} {J : DivisionOctonionReal},
        u ∈ reSubmodule H → v ∈ reSubmodule H → J ∈ unitImaginarySphere →
        polarSym S u (v ◃ J) ∈ reSubmodule DivisionOctonionReal := by
      intro u v J hu hv hJ
      rw [polarSym_def, quadForm_apply, quadForm_apply,
        T.coe_toRightParaLinearMap_apply, T.coe_toRightParaLinearMap_apply]
      exact Submodule.smul_mem _ _ (sub_mem
        (hQ (u + v ◃ J) (add_octSMulRight_mem_sliceCone hu hv hJ))
        (hQ (u - v ◃ J) (sub_octSMulRight_mem_sliceCone hu hv hJ)))
    have hm_swap : ∀ {u v : H} {J : DivisionOctonionReal},
        u ∈ reSubmodule H → v ∈ reSubmodule H → J ∈ unitImaginarySphere →
        polarSym S v (u ◃ J) = -polarSym S u (v ◃ J) := by
      intro u v J hu hv hJ
      have hcomm := polarSym_octSMulRight_add_swap S hu hv hJ
      rw [mul_comm_of_mem_reSubmodule_oct (hm_re hu hv) J, sub_self, add_comm] at hcomm
      exact add_eq_zero_iff_eq_neg.mp hcomm
    have hBC : ∀ {u v : H}, u ∈ reSubmodule H → v ∈ reSubmodule H →
        ∀ {i j : Fin 7}, i ≠ j → polarC S i j u v = polarB S i j u v := by
      intro u v hu hv i j hij
      rw [polarB_def, polarC_def]
      exact (mul_assoc_mid_of_mem_reSubmodule_oct
        (hm_slice hu hv (star_octBasis_succ_mul_mem_unitImaginarySphere hij)) _ _).symm
    have hstarA : ∀ {u v : H}, u ∈ reSubmodule H → v ∈ reSubmodule H →
        ∀ i j : Fin 7, star (polarA S i j v u) = polarA S i j u v := by
      intro u v hu hv i j
      have hJi : star (octBasis i.succ) ∈ unitImaginarySphere :=
        star_mem_unitImaginarySphere (octBasis_succ_mem_unitImaginarySphere i)
      have hJj : star (octBasis j.succ) ∈ unitImaginarySphere :=
        star_mem_unitImaginarySphere (octBasis_succ_mem_unitImaginarySphere j)
      set mi := polarSym S u (v ◃ star (octBasis i.succ))
      set mj := polarSym S u (v ◃ star (octBasis j.succ))
      have hmi : mi ∈ reSubmodule DivisionOctonionReal := hm_slice hu hv hJi
      have hmj : mj ∈ reSubmodule DivisionOctonionReal := hm_slice hu hv hJj
      have hti : star (octBasis i.succ * -mi) = octBasis i.succ * mi := by
        rw [mul_neg, star_neg, star_mul, mem_reSubmodule_oct_iff_star_eq_self.mp hmi,
          star_octBasis_succ, mul_neg, neg_neg, mul_comm_of_mem_reSubmodule_oct hmi]
      have htj : star (-mj * octBasis j.succ) = mj * octBasis j.succ := by
        rw [neg_mul, star_neg, star_mul, star_octBasis_succ,
          mem_reSubmodule_oct_iff_star_eq_self.mp hmj, neg_mul, neg_neg,
          mul_comm_of_mem_reSubmodule_oct hmj]
      rw [polarA_def, polarA_def, polarSym_comm S v u, hm_swap hu hv hJi, hm_swap hu hv hJj,
        star_add, star_add, mem_reSubmodule_oct_iff_star_eq_self.mp (hm_re hu hv), hti, htj]
    have hstarB : ∀ {u v : H}, u ∈ reSubmodule H → v ∈ reSubmodule H →
        ∀ {i j : Fin 7}, i ≠ j → star (polarB S i j v u) = polarB S i j u v := by
      intro u v hu hv i j hij
      set J := star (octBasis i.succ * octBasis j.succ)
      have hJ : J ∈ unitImaginarySphere := star_octBasis_succ_mul_mem_unitImaginarySphere hij
      have hm := hm_slice hu hv hJ
      rw [polarB_def, polarB_def, hm_swap hu hv hJ,
        mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hm, mul_neg, neg_mul, star_neg,
        mul_smul_comm, mul_one, smul_mul_assoc, CayleyDickson.star_smul,
        star_octBasis_succ_mul_eq_neg hij, smul_neg, neg_neg]
    rw [isParaSelfAdjoint_iff]
    apply ContinuousRightParaLinearMap.toRightParaLinearMap_injective
    apply RightParaLinearMap.ext_reSubmodule
    intro y hy
    rw [ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
      ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply, ← sub_eq_zero,
      eq_zero_iff_octInner_left_eq_zero_on_reSubmodule]
    intro x hx
    rw [map_sub, sub_eq_zero]
    have hadj : octInner x (T.adjoint y) = octInner (S x) y := by
      rw [ContinuousRightParaLinearMap.adjoint_apply,
        octInner_paraAdjoint_of_vanishing T x y (Or.inr (Or.inl hx)),
        ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply]
    have hpol_xy := octonionic_polarization S hx hy
    have hpol_yx := congr_arg star (octonionic_polarization S hy hx)
    rw [star_octInner, ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply] at hpol_yx
    rw [hadj, hpol_xy, hpol_yx, star_sub, star_sub, CayleyDickson.star_smul,
      CayleyDickson.star_smul, CayleyDickson.star_smul, star_sum, star_sum,
      polarSym_comm S y x, mem_reSubmodule_oct_iff_star_eq_self.mp (hm_re hx hy)]
    congr 2
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hBC hy hx hij, hBC hx hy hij, star_add, star_add, CayleyDickson.star_smul,
        hstarA hx hy i j, hstarB hx hy hij]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [star_sum]
      exact Finset.sum_congr rfl fun j _ ↦ (hstarA hx hy i j).symm

/-- Imaginary-part formulation of the slice-cone self-adjointness criterion. -/
theorem isParaSelfAdjoint_iff_sliceCone_octIm_eq_zero (T : ContinuousRightParaLinearMap H H) :
    IsParaSelfAdjoint T ↔ ∀ z ∈ sliceCone H, octIm (octInner (T z) z) = 0 := by
  rw [isParaSelfAdjoint_iff_sliceCone_real]
  exact forall₂_congr fun _ _ ↦ mem_reSubmodule_oct_iff_octIm_eq_zero

/-- Self-conjugacy formulation of the slice-cone self-adjointness criterion. -/
theorem isParaSelfAdjoint_iff_sliceCone_star_eq_self (T : ContinuousRightParaLinearMap H H) :
    IsParaSelfAdjoint T ↔ ∀ z ∈ sliceCone H, star (octInner (T z) z) = octInner (T z) z := by
  rw [isParaSelfAdjoint_iff_sliceCone_real]
  exact forall₂_congr fun _ _ ↦ mem_reSubmodule_oct_iff_star_eq_self

/-! ### Characterizations for `𝕆`-Linear Operators and Global Quadratic Reality -/

/-- For a bounded right `𝕆`-linear operator `T`, self-adjointness, `𝕆`-inner-product symmetry
`⟨T x, y⟩ = ⟨x, T y⟩`, and global reality `⟨T x, x⟩ ∈ Re 𝕆` are equivalent. -/
theorem isRightOctLinear_selfAdjoint_tfae {T : ContinuousRightParaLinearMap H H}
    (hT : IsRightOctLinear T.toContinuousLinearMap.toLinearMap) :
    List.TFAE
      [IsParaSelfAdjoint T,
       ∀ x y : H, octInner (T x) y = octInner x (T y),
       ∀ x : H, octInner (T x) x ∈ reSubmodule DivisionOctonionReal] := by
  tfae_have 1 → 2 := by
    intro hsa x y
    have hvan := octInner_paraAdjoint_of_vanishing T x y (Or.inl hT)
    rwa [← ContinuousRightParaLinearMap.adjoint_apply, hsa.adjoint_eq, eq_comm] at hvan
  tfae_have 2 → 3 := fun hsymm x ↦ by
    rw [mem_reSubmodule_oct_iff_star_eq_self, star_octInner, hsymm x x]
  tfae_have 3 → 1 := fun hreal ↦
    (isParaSelfAdjoint_iff_sliceCone_real T).mpr fun z _ ↦ hreal z
  tfae_finish

theorem isParaSelfAdjoint_iff_octInner_eq_of_isRightOctLinear
    {T : ContinuousRightParaLinearMap H H}
    (hT : IsRightOctLinear T.toContinuousLinearMap.toLinearMap) :
    IsParaSelfAdjoint T ↔ ∀ x y : H, octInner (T x) y = octInner x (T y) :=
  (isRightOctLinear_selfAdjoint_tfae hT).out 1 2

theorem isParaSelfAdjoint_iff_octInner_self_real_of_isRightOctLinear
    {T : ContinuousRightParaLinearMap H H}
    (hT : IsRightOctLinear T.toContinuousLinearMap.toLinearMap) :
    IsParaSelfAdjoint T ↔ ∀ x : H, octInner (T x) x ∈ reSubmodule DivisionOctonionReal :=
  (isRightOctLinear_selfAdjoint_tfae hT).out 1 3

private theorem real_inner_octBasis_succ_tripleAssoc
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [RightOctModule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
    [PreHilbertRightOctModule H₂]
    (j : Fin 7) (y : H₂) (L : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    ⟪octBasis j.succ, tripleAssoc y L x⟫_ℝ =
      ⟪y, secondRightAssoc (octBasis j.succ) L x⟫_ℝ := by
  rw [tripleAssoc_eq_sum, inner_sum]
  have hterm : ∀ i : Fin 7,
      ⟪octBasis j.succ, ⟪y, secondRightAssoc (octBasis i.succ) L x⟫_ℝ • octBasis i.succ⟫_ℝ =
        if i = j then ⟪y, secondRightAssoc (octBasis i.succ) L x⟫_ℝ else 0 := fun i ↦ by
    rw [real_inner_smul_right, inner_octBasis]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : j.succ ≠ i.succ := fun h ↦ hij (Fin.succ_inj.mp h).symm
      simp [hij, hne]
  simp [hterm]

/-- For any `q ∈ 𝕆`, `⟪q, tripleAssoc y L x⟫_ℝ = ⟪y, secondRightAssoc q L x⟫_ℝ`. -/
theorem real_inner_tripleAssoc
    {H₁ H₂ : Type*} [AddCommGroup H₁] [Module ℝ H₁] [RightOctModule H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [RightOctModule H₂]
    [PreHilbertRightOctModule H₂]
    (q : DivisionOctonionReal) (y : H₂) (L : H₁ →ₗ[ℝ] H₂) (x : H₁) :
    ⟪q, tripleAssoc y L x⟫_ℝ = ⟪y, secondRightAssoc q L x⟫_ℝ := by
  let B : DivisionOctonionReal →ₗ[ℝ] H₂ :=
    { toFun p := secondRightAssoc p L x
      map_add' p₁ p₂ := secondRightAssoc_add_left p₁ p₂ L x
      map_smul' r p := secondRightAssoc_smul_left r p L x }
  have hB : secondRightAssoc q L x =
      ∑ i : Fin 7, ⟪q, octBasis i.succ⟫_ℝ • secondRightAssoc (octBasis i.succ) L x := by
    calc secondRightAssoc q L x
        = B q := rfl
      _ = B (∑ k : Fin 8, octRe (q * star (octBasis k)) • octBasis k) :=
            congr_arg B (oct_eq_sum_octBasis q)
      _ = ∑ k : Fin 8, octRe (q * star (octBasis k)) • secondRightAssoc (octBasis k) L x := by
            rw [map_sum]
            exact Finset.sum_congr rfl fun k _ ↦ B.map_smul _ _
      _ = ∑ i : Fin 7, ⟪q, octBasis i.succ⟫_ℝ • secondRightAssoc (octBasis i.succ) L x := by
            rw [Fin.sum_univ_succ, octBasis_zero, secondRightAssoc_one, smul_zero, zero_add]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [← real_inner_oct_eq]
  conv_lhs => rw [oct_eq_sum_octBasis q]
  rw [Fin.sum_univ_succ, octBasis_zero, star_one, mul_one, inner_add_left, real_inner_smul_left,
    ← octRe_eq_real_inner_one, octRe_tripleAssoc, mul_zero, zero_add, sum_inner, hB, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, ← real_inner_oct_eq,
    real_inner_octBasis_succ_tripleAssoc]

/-- For a para-linear self-adjoint operator `T`, global `𝕆`-inner-product symmetry
`⟨T x, y⟩ = ⟨x, T y⟩`, global reality `⟨T x, x⟩ ∈ Re 𝕆` on all of `H`, and right `𝕆`-linearity of
`T` are equivalent. -/
theorem paraSelfAdjoint_octLinear_tfae {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) :
    List.TFAE
      [∀ x y : H, octInner (T x) y = octInner x (T y),
       ∀ x : H, octInner (T x) x ∈ reSubmodule DivisionOctonionReal,
       IsRightOctLinear T.toContinuousLinearMap.toLinearMap] := by
  tfae_have 3 → 1 := fun hlin ↦
    (isParaSelfAdjoint_iff_octInner_eq_of_isRightOctLinear hlin).mp hT
  tfae_have 1 → 2 := fun hsymm x ↦ by
    rw [mem_reSubmodule_oct_iff_star_eq_self, star_octInner, hsymm x x]
  tfae_have 2 → 3 := by
    intro hreal
    set L := T.toContinuousLinearMap.toLinearMap
    have hdiag : ∀ x : H, tripleAssoc x L x = 0 := fun x ↦ by
      have hadj := T.octInner_adjoint_right x x
      rw [hT.adjoint_eq, ← star_octInner,
        mem_reSubmodule_oct_iff_star_eq_self.mp (hreal x)] at hadj
      exact sub_eq_self.mp hadj.symm
    have hsymm_assoc : ∀ x y : H, tripleAssoc x L y = tripleAssoc y L x := fun x y ↦ by
      have hs := tripleAssoc_symm T.toContinuousLinearMap y x
      rwa [isParaSelfAdjoint_iff_paraAdjoint_eq.mp hT] at hs
    have hall : ∀ x y : H, tripleAssoc y L x = 0 := fun x y ↦ by
      have hxy := hdiag (x + y)
      rw [tripleAssoc_add_left, tripleAssoc_add_right, tripleAssoc_add_right,
        hdiag x, hdiag y, zero_add, add_zero, hsymm_assoc x y, ← two_smul ℝ] at hxy
      exact (smul_eq_zero.mp hxy).resolve_left two_ne_zero
    rw [isRightOctLinear_iff_secondRightAssoc_eq_zero]
    intro p x
    refine ext_inner_left ℝ fun y ↦ ?_
    rw [inner_zero_right, ← real_inner_tripleAssoc p y L x, hall x y, inner_zero_right]
  tfae_finish

theorem octInner_eq_iff_isRightOctLinear_of_isParaSelfAdjoint
    {T : ContinuousRightParaLinearMap H H} (hT : IsParaSelfAdjoint T) :
    (∀ x y : H, octInner (T x) y = octInner x (T y)) ↔
      IsRightOctLinear T.toContinuousLinearMap.toLinearMap :=
  (paraSelfAdjoint_octLinear_tfae hT).out 1 3

theorem octInner_self_real_iff_isRightOctLinear_of_isParaSelfAdjoint
    {T : ContinuousRightParaLinearMap H H} (hT : IsParaSelfAdjoint T) :
    (∀ x : H, octInner (T x) x ∈ reSubmodule DivisionOctonionReal) ↔
      IsRightOctLinear T.toContinuousLinearMap.toLinearMap :=
  (paraSelfAdjoint_octLinear_tfae hT).out 2 3

/-- Every para-linear self-adjoint operator `T` that is not right `𝕆`-linear admits a vector
`x ∈ H` whose quadratic form `⟨T x, x⟩` is not real. -/
theorem exists_quadForm_not_real_of_not_isRightOctLinear
    {T : ContinuousRightParaLinearMap H H} (hT : IsParaSelfAdjoint T)
    (hnot : ¬ IsRightOctLinear T.toContinuousLinearMap.toLinearMap) :
    ∃ x : H, octInner (T x) x ∉ reSubmodule DivisionOctonionReal := by
  by_contra! hall
  exact hnot ((octInner_self_real_iff_isRightOctLinear_of_isParaSelfAdjoint hT).mp hall)

end SelfAdjoint

/-! ### Strong Eigenpairs and Reality of Strong Eigenvalues -/

section StrongEigenpairs

section NormedDefs

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [OctBimodule H]

/-- A pair `(z, μ) ∈ H × 𝕆` is a strong eigenpair of `T` if `z` is a nonzero slice paravector
(`z ∈ sliceCone H`, `z ≠ 0`) satisfying `T z = z ◃ μ`. -/
def IsStrongEigenpair (T : ContinuousRightParaLinearMap H H) (z : H)
    (μ : DivisionOctonionReal) : Prop :=
  z ∈ sliceCone H ∧ z ≠ 0 ∧ T z = z ◃ μ

theorem isStrongEigenpair_def (T : ContinuousRightParaLinearMap H H) (z : H)
    (μ : DivisionOctonionReal) :
    IsStrongEigenpair T z μ ↔ z ∈ sliceCone H ∧ z ≠ 0 ∧ T z = z ◃ μ := Iff.rfl

@[simp]
theorem isStrongEigenpair_iff {T : ContinuousRightParaLinearMap H H} {z : H}
    {μ : DivisionOctonionReal} :
    IsStrongEigenpair T z μ ↔ z ∈ sliceCone H ∧ z ≠ 0 ∧ T z = z ◃ μ := Iff.rfl

/-- A vector `z ∈ H` is a strong eigenvector of `T` if `IsStrongEigenpair T z μ` holds for some
`μ ∈ 𝕆`. -/
def IsStrongEigenvector (T : ContinuousRightParaLinearMap H H) (z : H) : Prop :=
  ∃ μ : DivisionOctonionReal, IsStrongEigenpair T z μ

theorem isStrongEigenvector_def (T : ContinuousRightParaLinearMap H H) (z : H) :
    IsStrongEigenvector T z ↔ ∃ μ : DivisionOctonionReal, IsStrongEigenpair T z μ := Iff.rfl

@[simp]
theorem isStrongEigenvector_iff {T : ContinuousRightParaLinearMap H H} {z : H} :
    IsStrongEigenvector T z ↔ ∃ μ : DivisionOctonionReal, IsStrongEigenpair T z μ := Iff.rfl

/-- An octonion `μ ∈ 𝕆` is a strong eigenvalue of `T` if `IsStrongEigenpair T z μ` holds for some
`z ∈ H`. -/
def IsStrongEigenvalue (T : ContinuousRightParaLinearMap H H)
    (μ : DivisionOctonionReal) : Prop :=
  ∃ z : H, IsStrongEigenpair T z μ

theorem isStrongEigenvalue_def (T : ContinuousRightParaLinearMap H H)
    (μ : DivisionOctonionReal) :
    IsStrongEigenvalue T μ ↔ ∃ z : H, IsStrongEigenpair T z μ := Iff.rfl

@[simp]
theorem isStrongEigenvalue_iff {T : ContinuousRightParaLinearMap H H}
    {μ : DivisionOctonionReal} :
    IsStrongEigenvalue T μ ↔ ∃ z : H, IsStrongEigenpair T z μ := Iff.rfl

section Projections
variable {T : ContinuousRightParaLinearMap H H} {z : H} {μ : DivisionOctonionReal}

theorem IsStrongEigenpair.mem_sliceCone (h : IsStrongEigenpair T z μ) : z ∈ sliceCone H := h.1
theorem IsStrongEigenpair.ne_zero (h : IsStrongEigenpair T z μ) : z ≠ 0 := h.2.1
theorem IsStrongEigenpair.map_eq (h : IsStrongEigenpair T z μ) : T z = z ◃ μ := h.2.2

theorem IsStrongEigenpair.isStrongEigenvector (h : IsStrongEigenpair T z μ) :
    IsStrongEigenvector T z := ⟨μ, h⟩

theorem IsStrongEigenpair.isStrongEigenvalue (h : IsStrongEigenpair T z μ) :
    IsStrongEigenvalue T μ := ⟨z, h⟩

/-- Scaling a strong eigenvector by any nonzero real scalar preserves the strong eigenpair. -/
theorem IsStrongEigenpair.smul (h : IsStrongEigenpair T z μ) {r : ℝ} (hr : r ≠ 0) :
    IsStrongEigenpair T (r • z) μ :=
  ⟨smul_mem_sliceCone r h.1, smul_ne_zero hr h.2.1,
    by rw [map_smul, h.2.2, octSMulRight_smul_left]⟩

/-- Unit-norm normalization `‖z‖⁻¹ • z` of any strong eigenvector `z` is a unit strong eigenvector
associated with the same strong eigenvalue `μ`. -/
theorem IsStrongEigenpair.norm_inv_smul (h : IsStrongEigenpair T z μ) :
    IsStrongEigenpair T (‖z‖⁻¹ • z) μ ∧ ‖‖z‖⁻¹ • z‖ = 1 := by
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h.ne_zero
  refine ⟨h.smul (inv_ne_zero hnorm), ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ hnorm]

end Projections

end NormedDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- A strong eigenvector determines its strong eigenvalue uniquely. -/
theorem IsStrongEigenpair.eigenvalue_unique {T : ContinuousRightParaLinearMap H H} {z : H}
    {μ₁ μ₂ : DivisionOctonionReal} (h₁ : IsStrongEigenpair T z μ₁)
    (h₂ : IsStrongEigenpair T z μ₂) :
    μ₁ = μ₂ := by
  have hsub : z ◃ (μ₁ - μ₂) = 0 := by
    rw [octSMulRight_sub_right, ← h₁.map_eq, ← h₂.map_eq, sub_self]
  have hnorm := congr_arg norm hsub
  rw [norm_octSMulRight, norm_zero, mul_eq_zero] at hnorm
  exact sub_eq_zero.mp (norm_eq_zero.mp (hnorm.resolve_left (norm_ne_zero_iff.mpr h₁.ne_zero)))

section CompleteSpace

variable [CompleteSpace H]

/-- Every strong eigenvalue `μ` of a para-linear self-adjoint operator `T` is real
(`μ ∈ reSubmodule DivisionOctonionReal`). -/
theorem strongEigenvalue_mem_reSubmodule {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z : H} {μ : DivisionOctonionReal}
    (hz : IsStrongEigenpair T z μ) :
    μ ∈ reSubmodule DivisionOctonionReal := by
  have hQ : octInner (T z) z ∈ reSubmodule DivisionOctonionReal :=
    (isParaSelfAdjoint_iff_sliceCone_real T).mp hT z hz.mem_sliceCone
  have heval : octInner (T z) z = (‖z‖ ^ 2) • star μ := by
    rw [hz.map_eq, octInner_octSMulRight_left, octInnerAssoc_self, sub_zero, octInner_self,
      mul_smul_comm, mul_one]
  rw [heval] at hQ
  have hpos : (‖z‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz.ne_zero)
  have hstar_mem : star μ ∈ reSubmodule DivisionOctonionReal := by
    have hsmul := Submodule.smul_mem (reSubmodule DivisionOctonionReal) (‖z‖ ^ 2)⁻¹ hQ
    rwa [inv_smul_smul₀ hpos] at hsmul
  have hstar_eq := mem_reSubmodule_oct_iff_star_eq_self.mp hstar_mem
  rw [star_star] at hstar_eq
  exact mem_reSubmodule_oct_iff_star_eq_self.mpr hstar_eq.symm

/-- Every strong eigenvalue `μ` of a para-linear self-adjoint operator satisfies `octIm μ = 0`. -/
theorem strongEigenvalue_octIm_eq_zero {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z : H} {μ : DivisionOctonionReal}
    (hz : IsStrongEigenpair T z μ) :
    octIm μ = 0 :=
  mem_reSubmodule_oct_iff_octIm_eq_zero.mp (strongEigenvalue_mem_reSubmodule hT hz)

/-- Explicit real-scalar action of a para-linear self-adjoint operator on a strong eigenpair:
`μ = octRe μ • 1` and `T z = octRe μ • z`. -/
theorem strongEigenvalue_eq_octRe_smul_one {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z : H} {μ : DivisionOctonionReal}
    (hz : IsStrongEigenpair T z μ) :
    μ = octRe μ • (1 : DivisionOctonionReal) ∧ T z = octRe μ • z := by
  have hμ := mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp (strongEigenvalue_mem_reSubmodule hT hz)
  refine ⟨hμ, ?_⟩
  calc T z = z ◃ μ := hz.map_eq
    _ = z ◃ (octRe μ • (1 : DivisionOctonionReal)) := congr_arg (z ◃ ·) hμ
    _ = octRe μ • z := by rw [octSMulRight_smul_right, octSMulRight_one]

/-- Existential real-scalar form of strong eigenvalue reality for para-linear self-adjoint
operators. -/
theorem exists_real_of_isStrongEigenpair {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z : H} {μ : DivisionOctonionReal}
    (hz : IsStrongEigenpair T z μ) :
    ∃ r : ℝ, μ = r • (1 : DivisionOctonionReal) ∧ T z = r • z :=
  ⟨octRe μ, strongEigenvalue_eq_octRe_smul_one hT hz⟩

/-- Every `IsStrongEigenvalue` of a para-linear self-adjoint operator lies in `Re 𝕆`. -/
theorem IsStrongEigenvalue.mem_reSubmodule {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {μ : DivisionOctonionReal} (hμ : IsStrongEigenvalue T μ) :
    μ ∈ reSubmodule DivisionOctonionReal := by
  rcases hμ with ⟨z, hz⟩
  exact strongEigenvalue_mem_reSubmodule hT hz

end CompleteSpace

end StrongEigenpairs

/-! ### Explicit Operators on `𝕆^2`: Non-`𝕆`-Linear Witness and `2 × 2` Hermitian Matrix -/

section MatrixOperatorsOnOctSpace2

private theorem piLp2_reProj_apply {ι : Type*}
    (y : PiLp 2 fun _ : ι ↦ DivisionOctonionReal) (i : ι) :
    reProj y i = octRe (y i) • (1 : DivisionOctonionReal) := by
  have h : reProj y i = reProj (y i) := by
    rw [reProj_eq_formula y, reProj_eq_formula (y i), WithLp.ofLp_sub, Pi.sub_apply,
      WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
      Finset.sum_apply]
    refine congr_arg₂ _ rfl (congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ ?_))
    rw [piLp2_octSMulRight_apply, piLp2_octSMulLeft_apply, octSMulRight_oct_apply,
      octSMulLeft_oct_apply]
  rw [h, reProj_oct_eq]

private theorem norm_vec2_le (a b : DivisionOctonionReal) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanOctSpace 2)‖ ≤ ‖a‖ + ‖b‖ := by
  have hsq : ‖(WithLp.toLp 2 ![a, b] : EuclideanOctSpace 2)‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [norm_nonneg a, norm_nonneg b]
  exact (abs_le_of_sq_le_sq' hsq (add_nonneg (norm_nonneg a) (norm_nonneg b))).2

private noncomputable def hermitianMat2CLM (t s : ℝ) (p : DivisionOctonionReal) :
    EuclideanOctSpace 2 →L[ℝ] EuclideanOctSpace 2 :=
  LinearMap.mkContinuous
    { toFun x := WithLp.toLp 2 ![t • x 0 + p * x 1, star p * x 0 + s • x 1]
      map_add' x y := PiLp.ext fun i ↦ by fin_cases i <;> simp [smul_add, mul_add] <;> abel
      map_smul' r x := PiLp.ext fun i ↦ by
        fin_cases i <;> simp [smul_add, mul_smul_comm, smul_comm r] }
    (|t| + |s| + 2 * ‖p‖)
    (fun x ↦ by
      have hx0 : ‖x 0‖ ≤ ‖x‖ := PiLp.norm_apply_le x 0
      have hx1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
      have h1 : ‖t • x 0 + p * x 1‖ ≤ |t| * ‖x‖ + ‖p‖ * ‖x‖ := by
        calc ‖t • x 0 + p * x 1‖ ≤ ‖t • x 0‖ + ‖p * x 1‖ := norm_add_le _ _
          _ = |t| * ‖x 0‖ + ‖p‖ * ‖x 1‖ := by
              rw [norm_smul, Real.norm_eq_abs, ← octSMulLeft_oct_apply, norm_octSMulLeft]
          _ ≤ |t| * ‖x‖ + ‖p‖ * ‖x‖ := add_le_add
              (mul_le_mul_of_nonneg_left hx0 (abs_nonneg t))
              (mul_le_mul_of_nonneg_left hx1 (norm_nonneg p))
      have h2 : ‖star p * x 0 + s • x 1‖ ≤ ‖p‖ * ‖x‖ + |s| * ‖x‖ := by
        calc ‖star p * x 0 + s • x 1‖ ≤ ‖star p * x 0‖ + ‖s • x 1‖ := norm_add_le _ _
          _ = ‖p‖ * ‖x 0‖ + |s| * ‖x 1‖ := by
              rw [← octSMulLeft_oct_apply, norm_octSMulLeft, norm_star, norm_smul,
                Real.norm_eq_abs]
          _ ≤ ‖p‖ * ‖x‖ + |s| * ‖x‖ := add_le_add
              (mul_le_mul_of_nonneg_left hx0 (norm_nonneg p))
              (mul_le_mul_of_nonneg_left hx1 (abs_nonneg s))
      calc ‖(WithLp.toLp 2 ![t • x 0 + p * x 1, star p * x 0 + s • x 1] :
              EuclideanOctSpace 2)‖
          ≤ ‖t • x 0 + p * x 1‖ + ‖star p * x 0 + s • x 1‖ := norm_vec2_le _ _
        _ ≤ (|t| + |s| + 2 * ‖p‖) * ‖x‖ := by linarith)

@[simp] private theorem hermitianMat2CLM_apply_zero (t s : ℝ) (p : DivisionOctonionReal)
    (x : EuclideanOctSpace 2) : hermitianMat2CLM t s p x 0 = t • x 0 + p * x 1 := by rfl

@[simp] private theorem hermitianMat2CLM_apply_one (t s : ℝ) (p : DivisionOctonionReal)
    (x : EuclideanOctSpace 2) : hermitianMat2CLM t s p x 1 = star p * x 0 + s • x 1 := by rfl

/-- Bounded right para-linear operator on `EuclideanOctSpace 2` induced by the `2 × 2` octonionic
Hermitian matrix `[[t, p], [star p, s]]` (`t, s ∈ ℝ`, `p ∈ 𝕆`). -/
noncomputable def hermitianMat2Op (t s : ℝ) (p : DivisionOctonionReal) :
    ContinuousRightParaLinearMap (EuclideanOctSpace 2) (EuclideanOctSpace 2) where
  toContinuousLinearMap := hermitianMat2CLM t s p
  paraLinear' := isRightParaLinear_iff.mpr fun q x ↦ PiLp.ext fun i ↦ by
    rw [piLp2_reProj_apply, WithLp.ofLp_zero, Pi.zero_apply, secondRightAssoc_def,
      WithLp.ofLp_sub, Pi.sub_apply, piLp2_octSMulRight_apply, ContinuousLinearMap.coe_coe]
    fin_cases i
    · simp only [Fin.zero_eta, hermitianMat2CLM_apply_zero, piLp2_octSMulRight_apply]
      have hsub : (t • x 0 + p * x 1) * q - (t • (x 0 * q) + p * (x 1 * q)) =
          associator p (x 1) q := by rw [add_mul, smul_mul_assoc, associator_apply]; abel
      rw [hsub, octRe_associator, zero_smul]
    · simp only [Fin.mk_one, hermitianMat2CLM_apply_one, piLp2_octSMulRight_apply]
      have hsub : (star p * x 0 + s • x 1) * q - (star p * (x 0 * q) + s • (x 1 * q)) =
          associator (star p) (x 0) q := by rw [add_mul, smul_mul_assoc, associator_apply]; abel
      rw [hsub, octRe_associator, zero_smul]

theorem hermitianMat2Op_apply (t s : ℝ) (p : DivisionOctonionReal) (x : EuclideanOctSpace 2) :
    hermitianMat2Op t s p x = WithLp.toLp 2 ![t • x 0 + p * x 1, star p * x 0 + s • x 1] := by
  rfl

@[simp] theorem hermitianMat2Op_apply_zero (t s : ℝ) (p : DivisionOctonionReal)
    (x : EuclideanOctSpace 2) : hermitianMat2Op t s p x 0 = t • x 0 + p * x 1 := by rfl

@[simp] theorem hermitianMat2Op_apply_one (t s : ℝ) (p : DivisionOctonionReal)
    (x : EuclideanOctSpace 2) : hermitianMat2Op t s p x 1 = star p * x 0 + s • x 1 := by rfl

/-- Every `2 × 2` octonionic Hermitian matrix operator `hermitianMat2Op t s p` is para-linear
self-adjoint. -/
theorem isParaSelfAdjoint_hermitianMat2Op (t s : ℝ) (p : DivisionOctonionReal) :
    IsParaSelfAdjoint (hermitianMat2Op t s p) := by
  rw [isParaSelfAdjoint_iff_real_inner_eq]
  intro x y
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [hermitianMat2Op_apply_zero, hermitianMat2Op_apply_one,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hp1 : ⟪p * x 1, y 0⟫_ℝ = ⟪x 1, star p * y 0⟫_ℝ := by
    simpa only [octSMulLeft_oct_apply] using (real_inner_octSMulLeft p (x 1) (y 0)).symm
  have hp0 : ⟪star p * x 0, y 1⟫_ℝ = ⟪x 0, p * y 1⟫_ℝ := by
    simpa only [octSMulLeft_oct_apply, star_star] using
      (real_inner_octSMulLeft (star p) (x 0) (y 1)).symm
  linarith

/-- Explicit bounded para-linear self-adjoint operator `(x₀, x₁) ↦ (e₁ * x₁, -(e₁ * x₀))` on
`EuclideanOctSpace 2` (`hermitianMat2Op 0 0 e₁`). -/
noncomputable def skewSwapOp :
    ContinuousRightParaLinearMap (EuclideanOctSpace 2) (EuclideanOctSpace 2) :=
  hermitianMat2Op 0 0 (octBasis 1)

theorem skewSwapOp_def : skewSwapOp = hermitianMat2Op 0 0 (octBasis 1) := by rfl

@[simp] theorem skewSwapOp_apply_zero (x : EuclideanOctSpace 2) :
    skewSwapOp x 0 = octBasis 1 * x 1 := by simp [skewSwapOp_def]

@[simp] theorem skewSwapOp_apply_one (x : EuclideanOctSpace 2) :
    skewSwapOp x 1 = -(octBasis 1 * x 0) := by
  have he1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  rw [skewSwapOp_def, hermitianMat2Op_apply_one, he1, zero_smul, add_zero, neg_mul]

theorem skewSwapOp_apply (x : EuclideanOctSpace 2) :
    skewSwapOp x = WithLp.toLp 2 ![octBasis 1 * x 1, -(octBasis 1 * x 0)] :=
  PiLp.ext fun i ↦ by fin_cases i <;> simp

/-- `skewSwapOp` is para-linear self-adjoint. -/
theorem isParaSelfAdjoint_skewSwapOp : IsParaSelfAdjoint skewSwapOp :=
  isParaSelfAdjoint_hermitianMat2Op 0 0 (octBasis 1)

/-- `skewSwapOp` is not right `𝕆`-linear, witnessed at `(0, e₂)` and `e₄`. -/
theorem not_isRightOctLinear_skewSwapOp :
    ¬ IsRightOctLinear skewSwapOp.toContinuousLinearMap.toLinearMap := by
  rw [isRightOctLinear_iff]
  intro h
  have hv := congr_arg (fun z : EuclideanOctSpace 2 ↦ z 0)
    (h (octBasis 4) (WithLp.toLp 2 ![0, octBasis 2]))
  simp only [ContinuousLinearMap.coe_coe,
    ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply,
    skewSwapOp_apply_zero, piLp2_octSMulRight_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero] at hv
  rcases octBasis_mul_fano with ⟨f123, _, f176, f246, _, f347, _⟩
  have h16 : octBasis 1 * octBasis 6 = -octBasis 7 :=
    (octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) f176).2.1
  rw [f246, h16, f123, f347] at hv
  have h2 : (2 : ℝ) • octBasis 7 = 0 := by
    rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hv.symm
  have hn := congr_arg norm ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  rw [norm_octBasis, norm_zero] at hn
  exact one_ne_zero hn

/-- Explicit vector `w = (e₂, e₄) ∈ 𝕆^2` where `⟨skewSwapOp w, w⟩ = 2 • e₇ ∉ Re 𝕆`. -/
theorem skewSwapOp_quadForm_not_mem_reSubmodule :
    let w : EuclideanOctSpace 2 := WithLp.toLp 2 ![octBasis 2, octBasis 4]
    octInner (skewSwapOp w) w = (2 : ℝ) • octBasis 7 ∧
      octInner (skewSwapOp w) w ∉ reSubmodule DivisionOctonionReal := by
  intro w
  rcases octBasis_mul_fano with ⟨f123, f145, _, _, f257, f347, _⟩
  have h52 : octBasis 5 * octBasis 2 = -octBasis 7 :=
    (octBasis_fano_line_rels (i := 1) (j := 4) (k := 6) f257).1
  have he5 : star (octBasis 5) = -octBasis 5 := star_octBasis_succ 4
  have he3 : star (octBasis 3) = -octBasis 3 := star_octBasis_succ 2
  have hval : octInner (skewSwapOp w) w = (2 : ℝ) • octBasis 7 := by
    rw [octInner_piLp2_apply, Fin.sum_univ_two, skewSwapOp_apply_zero, skewSwapOp_apply_one]
    simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [f145, f123, star_neg, he5, he3, neg_neg, neg_mul, h52, neg_neg, f347, ← two_smul ℝ]
  refine ⟨hval, ?_⟩
  rw [hval, mem_reSubmodule_oct_iff_octIm_eq_zero, octIm_smul,
    show (7 : Fin 8) = (6 : Fin 7).succ from rfl, octIm_octBasis_succ]
  intro h0
  have hn := congr_arg norm ((smul_eq_zero.mp h0).resolve_left two_ne_zero)
  rw [norm_octBasis, norm_zero] at hn
  exact one_ne_zero hn

/-! ### Strong Eigenpairs of the `2 × 2` Octonionic Hermitian Matrix Operator -/

/-- Canonical unit imaginary octonion `J ∈ 𝕊` such that `p ∈ span ℝ {1, J}`: equals
`‖octIm p‖⁻¹ • octIm p` when `octIm p ≠ 0` and `e₁` otherwise. -/
noncomputable def sliceUnitOfOct (p : DivisionOctonionReal) : DivisionOctonionReal := by
  classical exact if octIm p = 0 then octBasis 1 else ‖octIm p‖⁻¹ • octIm p

theorem sliceUnitOfOct_eq_of_octIm_eq_zero {p : DivisionOctonionReal} (h : octIm p = 0) :
    sliceUnitOfOct p = octBasis 1 := by
  classical
  change (if octIm p = 0 then octBasis 1 else ‖octIm p‖⁻¹ • octIm p) = octBasis 1
  simp [h]

theorem sliceUnitOfOct_eq_of_octIm_ne_zero {p : DivisionOctonionReal} (h : octIm p ≠ 0) :
    sliceUnitOfOct p = ‖octIm p‖⁻¹ • octIm p := by
  classical
  change (if octIm p = 0 then octBasis 1 else ‖octIm p‖⁻¹ • octIm p) = ‖octIm p‖⁻¹ • octIm p
  simp [h]

/-- `sliceUnitOfOct p` always belongs to `unitImaginarySphere`. -/
theorem sliceUnitOfOct_mem_unitImaginarySphere (p : DivisionOctonionReal) :
    sliceUnitOfOct p ∈ unitImaginarySphere := by
  classical
  by_cases hIm : octIm p = 0
  · rw [sliceUnitOfOct_eq_of_octIm_eq_zero hIm]
    exact octBasis_succ_mem_unitImaginarySphere 0
  · rw [sliceUnitOfOct_eq_of_octIm_ne_zero hIm, mem_unitImaginarySphere_iff]
    refine ⟨?_, ?_⟩
    · rw [map_smul, octRe_octIm, smul_zero]
    · have hn : ‖octIm p‖ ≠ 0 := norm_ne_zero_iff.mpr hIm
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]

/-- Decomposition `p = octRe p • 1 + ‖octIm p‖ • sliceUnitOfOct p` for every `p ∈ 𝕆`. -/
theorem oct_eq_octRe_add_norm_octIm_sliceUnitOfOct (p : DivisionOctonionReal) :
    p = octRe p • (1 : DivisionOctonionReal) + ‖octIm p‖ • sliceUnitOfOct p := by
  classical
  by_cases hIm : octIm p = 0
  · rw [hIm, norm_zero, zero_smul, add_zero]
    exact octIm_eq_zero_iff.mp hIm
  · have hn : ‖octIm p‖ ≠ 0 := norm_ne_zero_iff.mpr hIm
    rw [sliceUnitOfOct_eq_of_octIm_ne_zero hIm, smul_inv_smul₀ hn]
    exact eq_octRe_add_octIm p

/-- Every `p ∈ 𝕆` belongs to the complex slice `span ℝ {1, sliceUnitOfOct p}`. -/
theorem oct_mem_span_one_sliceUnitOfOct (p : DivisionOctonionReal) :
    p ∈ Submodule.span ℝ ({1, sliceUnitOfOct p} : Set DivisionOctonionReal) := by
  set W := Submodule.span ℝ ({1, sliceUnitOfOct p} : Set DivisionOctonionReal)
  have h1 : (1 : DivisionOctonionReal) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
  have hJ : sliceUnitOfOct p ∈ W :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rw [oct_eq_octRe_add_norm_octIm_sliceUnitOfOct p]
  exact add_mem (W.smul_mem (octRe p) h1) (W.smul_mem ‖octIm p‖ hJ)

private theorem exists_coords_of_mem_span_one {J q : DivisionOctonionReal}
    (hq : q ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal)) :
    ∃ a b : ℝ, q = a • (1 : DivisionOctonionReal) + b • J := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hq
  · intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hxJ
    · exact ⟨1, 0, by simp⟩
    · rw [Set.mem_singleton_iff.mp hxJ]
      exact ⟨0, 1, by simp⟩
  · exact ⟨0, 0, by simp⟩
  · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [add_smul, add_smul]
    abel
  · rintro r _ _ ⟨a, b, rfl⟩
    refine ⟨r * a, r * b, ?_⟩
    rw [smul_add, mul_smul, mul_smul]

/-- Any pair `(u, v) ∈ 𝕆^2` with `u, v ∈ span ℝ {1, J}` lies in
`sliceSubspace (EuclideanOctSpace 2) J`. -/
theorem vec2_mem_sliceSubspace_of_mem_span {J u v : DivisionOctonionReal}
    (hu : u ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal))
    (hv : v ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal)) :
    (WithLp.toLp 2 ![u, v] : EuclideanOctSpace 2) ∈ sliceSubspace (EuclideanOctSpace 2) J := by
  rcases exists_coords_of_mem_span_one hu with ⟨a₀, a₁, rfl⟩
  rcases exists_coords_of_mem_span_one hv with ⟨b₀, b₁, rfl⟩
  rw [mem_sliceSubspace_iff]
  refine ⟨WithLp.toLp 2 ![a₀ • 1, b₀ • 1], ?_, WithLp.toLp 2 ![a₁ • 1, b₁ • 1], ?_, ?_⟩
  · rw [piLp2_mem_reSubmodule_iff]
    intro i
    fin_cases i <;> exact Submodule.smul_mem _ _ one_mem_reSubmodule_oct
  · rw [piLp2_mem_reSubmodule_iff]
    intro i
    fin_cases i <;> exact Submodule.smul_mem _ _ one_mem_reSubmodule_oct
  · refine PiLp.ext fun i ↦ ?_
    fin_cases i <;>
      simp [Matrix.cons_val_zero, Matrix.cons_val_one, mul_smul_comm]

/-- When `J ∈ 𝕊` and `p ∈ span ℝ {1, J}`, the slice subspace
`sliceSubspace (EuclideanOctSpace 2) J` is invariant under `hermitianMat2Op t s p`. -/
theorem hermitianMat2Op_mem_sliceSubspace (t s : ℝ) {J p : DivisionOctonionReal}
    (hJ : J ∈ unitImaginarySphere)
    (hp : p ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal))
    {z : EuclideanOctSpace 2} (hz : z ∈ sliceSubspace (EuclideanOctSpace 2) J) :
    hermitianMat2Op t s p z ∈ sliceSubspace (EuclideanOctSpace 2) J := by
  have h1 : (1 : DivisionOctonionReal) ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have hJ_mem : J ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hmul_closed : ∀ {x y : DivisionOctonionReal},
      x ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) →
      y ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) →
      x * y ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) := by
    intro x y hx hy
    rcases exists_coords_of_mem_span_one hx with ⟨a₁, b₁, rfl⟩
    rcases exists_coords_of_mem_span_one hy with ⟨a₂, b₂, rfl⟩
    have hprod : (a₁ • (1 : DivisionOctonionReal) + b₁ • J) *
        (a₂ • (1 : DivisionOctonionReal) + b₂ • J) =
        (a₁ * a₂ - b₁ * b₂) • (1 : DivisionOctonionReal) + (a₁ * b₂ + b₁ * a₂) • J := by
      rw [add_mul, mul_add, mul_add, smul_mul_assoc, mul_smul_comm, one_mul,
        smul_mul_assoc, mul_smul_comm, one_mul, smul_mul_assoc, mul_smul_comm, mul_one,
        smul_mul_assoc, mul_smul_comm, sq_eq_neg_one_of_mem_unitImaginarySphere hJ,
        smul_smul, smul_smul, smul_smul, smul_smul, smul_neg, sub_smul, add_smul]
      abel
    rw [hprod]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hJ_mem)
  have hstar_p : star p ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) := by
    rcases exists_coords_of_mem_span_one hp with ⟨a, b, rfl⟩
    rw [star_add, CayleyDickson.star_smul, star_one, CayleyDickson.star_smul,
      star_eq_neg_of_mem_unitImaginarySphere hJ, smul_neg]
    exact sub_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hJ_mem)
  rcases mem_sliceSubspace_iff.mp hz with ⟨u, hu, v, hv, rfl⟩
  have hz_coord : ∀ i : Fin 2,
      (u + J ▹ v) i ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) := by
    intro i
    have hui : u i ∈ reSubmodule DivisionOctonionReal :=
      piLp2_mem_reSubmodule_iff.mp hu i
    have hvi : v i ∈ reSubmodule DivisionOctonionReal :=
      piLp2_mem_reSubmodule_iff.mp hv i
    rw [WithLp.ofLp_add, Pi.add_apply, piLp2_octSMulLeft_apply,
      mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hui,
      mem_reSubmodule_oct_iff_eq_octRe_smul_one.mp hvi, mul_smul_comm, mul_one]
    exact add_mem (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ hJ_mem)
  rw [hermitianMat2Op_apply]
  exact vec2_mem_sliceSubspace_of_mem_span
    (add_mem (Submodule.smul_mem _ _ (hz_coord 0)) (hmul_closed hp (hz_coord 1)))
    (add_mem (hmul_closed hstar_p (hz_coord 0)) (Submodule.smul_mem _ _ (hz_coord 1)))

/-- Upper real strong eigenvalue `((t + s) + √((t - s)^2 + 4 ‖p‖^2)) / 2` of
`hermitianMat2Op t s p`. -/
noncomputable def hermitianMat2EigenvalPlus (t s : ℝ) (p : DivisionOctonionReal) : ℝ :=
  ((t + s) + √((t - s) ^ 2 + 4 * ‖p‖ ^ 2)) / 2

theorem hermitianMat2EigenvalPlus_def (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvalPlus t s p = ((t + s) + √((t - s) ^ 2 + 4 * ‖p‖ ^ 2)) / 2 := by rfl

/-- Lower real strong eigenvalue `((t + s) - √((t - s)^2 + 4 ‖p‖^2)) / 2` of
`hermitianMat2Op t s p`. -/
noncomputable def hermitianMat2EigenvalMinus (t s : ℝ) (p : DivisionOctonionReal) : ℝ :=
  ((t + s) - √((t - s) ^ 2 + 4 * ‖p‖ ^ 2)) / 2

theorem hermitianMat2EigenvalMinus_def (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvalMinus t s p = ((t + s) - √((t - s) ^ 2 + 4 * ‖p‖ ^ 2)) / 2 := by rfl

/-- Slice eigenvector `(p, (λ_+ - t) • 1)` associated with `hermitianMat2EigenvalPlus t s p`. -/
noncomputable def hermitianMat2EigenvectorPlus (t s : ℝ) (p : DivisionOctonionReal) :
    EuclideanOctSpace 2 :=
  WithLp.toLp 2 ![p, (hermitianMat2EigenvalPlus t s p - t) • (1 : DivisionOctonionReal)]

theorem hermitianMat2EigenvectorPlus_def (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvectorPlus t s p =
      WithLp.toLp 2 ![p, (hermitianMat2EigenvalPlus t s p - t) • (1 : DivisionOctonionReal)] := by
  rfl

@[simp]
theorem hermitianMat2EigenvectorPlus_apply_zero (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvectorPlus t s p 0 = p := by rfl

@[simp]
theorem hermitianMat2EigenvectorPlus_apply_one (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvectorPlus t s p 1 =
      (hermitianMat2EigenvalPlus t s p - t) • (1 : DivisionOctonionReal) := by rfl

/-- Slice eigenvector `(p, (λ_- - t) • 1)` associated with `hermitianMat2EigenvalMinus t s p`. -/
noncomputable def hermitianMat2EigenvectorMinus (t s : ℝ) (p : DivisionOctonionReal) :
    EuclideanOctSpace 2 :=
  WithLp.toLp 2 ![p, (hermitianMat2EigenvalMinus t s p - t) • (1 : DivisionOctonionReal)]

theorem hermitianMat2EigenvectorMinus_def (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvectorMinus t s p =
      WithLp.toLp 2 ![p, (hermitianMat2EigenvalMinus t s p - t) • (1 : DivisionOctonionReal)] := by
  rfl

@[simp]
theorem hermitianMat2EigenvectorMinus_apply_zero (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvectorMinus t s p 0 = p := by rfl

@[simp]
theorem hermitianMat2EigenvectorMinus_apply_one (t s : ℝ) (p : DivisionOctonionReal) :
    hermitianMat2EigenvectorMinus t s p 1 =
      (hermitianMat2EigenvalMinus t s p - t) • (1 : DivisionOctonionReal) := by rfl

private theorem isStrongEigenpair_hermitianMat2Op_of_quad (t s : ℝ)
    {p J : DivisionOctonionReal} (hp : p ≠ 0) (hJ : J ∈ unitImaginarySphere)
    (hpJ : p ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal)) {r : ℝ}
    (hquad : (r - t) * (r - s) = ‖p‖ ^ 2) :
    let z : EuclideanOctSpace 2 := WithLp.toLp 2 ![p, (r - t) • (1 : DivisionOctonionReal)]
    z ∈ sliceSubspace (EuclideanOctSpace 2) J ∧
      IsStrongEigenpair (hermitianMat2Op t s p) z (r • (1 : DivisionOctonionReal)) := by
  intro z
  have hz_mem : z ∈ sliceSubspace (EuclideanOctSpace 2) J :=
    vec2_mem_sliceSubspace_of_mem_span hpJ
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
  have hz_ne : z ≠ 0 := fun h0 ↦
    hp (by simpa [z, Matrix.cons_val_zero] using congr_arg (fun w : EuclideanOctSpace 2 ↦ w 0) h0)
  refine ⟨hz_mem, sliceSubspace_subset_sliceCone hJ hz_mem, hz_ne, ?_⟩
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · simp only [Fin.zero_eta, hermitianMat2Op_apply_zero, piLp2_octSMulRight_apply, z,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_smul_comm, mul_one, ← add_smul]
    congr 1
    ring
  · simp only [Fin.mk_one, hermitianMat2Op_apply_one, piLp2_octSMulRight_apply, z,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [CayleyDickson.star_mul_self, ← CayleyDickson.norm_sq_eq_normSq, smul_smul, ← add_smul,
      mul_smul_comm, mul_one, smul_smul]
    congr 1
    linear_combination hquad.symm

/-- For `p ≠ 0` and any `J ∈ 𝕊` with `p ∈ span ℝ {1, J}` (in particular `J = sliceUnitOfOct p`),
`hermitianMat2EigenvectorPlus t s p` lies in `sliceSubspace (EuclideanOctSpace 2) J` and forms a
strong eigenpair of `hermitianMat2Op t s p` with real strong eigenvalue
`hermitianMat2EigenvalPlus t s p • 1`. -/
theorem isStrongEigenpair_hermitianMat2Op_plus (t s : ℝ) {p J : DivisionOctonionReal}
    (hp : p ≠ 0) (hJ : J ∈ unitImaginarySphere)
    (hpJ : p ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal)) :
    hermitianMat2EigenvectorPlus t s p ∈ sliceSubspace (EuclideanOctSpace 2) J ∧
      IsStrongEigenpair (hermitianMat2Op t s p) (hermitianMat2EigenvectorPlus t s p)
        (hermitianMat2EigenvalPlus t s p • (1 : DivisionOctonionReal)) := by
  apply isStrongEigenpair_hermitianMat2Op_of_quad t s hp hJ hpJ
  have hΔ : 0 ≤ (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := by positivity
  have hsq : √((t - s) ^ 2 + 4 * ‖p‖ ^ 2) ^ 2 = (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := Real.sq_sqrt hΔ
  dsimp only [hermitianMat2EigenvalPlus]
  nlinarith

/-- For `p ≠ 0` and any `J ∈ 𝕊` with `p ∈ span ℝ {1, J}` (in particular `J = sliceUnitOfOct p`),
`hermitianMat2EigenvectorMinus t s p` lies in `sliceSubspace (EuclideanOctSpace 2) J` and forms a
strong eigenpair of `hermitianMat2Op t s p` with real strong eigenvalue
`hermitianMat2EigenvalMinus t s p • 1`. -/
theorem isStrongEigenpair_hermitianMat2Op_minus (t s : ℝ) {p J : DivisionOctonionReal}
    (hp : p ≠ 0) (hJ : J ∈ unitImaginarySphere)
    (hpJ : p ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal)) :
    hermitianMat2EigenvectorMinus t s p ∈ sliceSubspace (EuclideanOctSpace 2) J ∧
      IsStrongEigenpair (hermitianMat2Op t s p) (hermitianMat2EigenvectorMinus t s p)
        (hermitianMat2EigenvalMinus t s p • (1 : DivisionOctonionReal)) := by
  apply isStrongEigenpair_hermitianMat2Op_of_quad t s hp hJ hpJ
  have hΔ : 0 ≤ (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := by positivity
  have hsq : √((t - s) ^ 2 + 4 * ‖p‖ ^ 2) ^ 2 = (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := Real.sq_sqrt hΔ
  dsimp only [hermitianMat2EigenvalMinus]
  nlinarith

/-- When `p ≠ 0`, the two real strong eigenvalues of `hermitianMat2Op t s p` are strictly
distinct (`λ_- < λ_+`). -/
theorem hermitianMat2EigenvalMinus_lt_plus (t s : ℝ) {p : DivisionOctonionReal} (hp : p ≠ 0) :
    hermitianMat2EigenvalMinus t s p < hermitianMat2EigenvalPlus t s p := by
  have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
  have hΔ_pos : 0 < (t - s) ^ 2 + 4 * ‖p‖ ^ 2 := by positivity
  have hsqrt_pos : 0 < √((t - s) ^ 2 + 4 * ‖p‖ ^ 2) := Real.sqrt_pos.mpr hΔ_pos
  dsimp only [hermitianMat2EigenvalMinus, hermitianMat2EigenvalPlus]
  linarith

end MatrixOperatorsOnOctSpace2

/-! ### Slice Orthogonality and Distinct Strong Eigenvectors -/

section EigenpairOrthogonality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

private theorem octInner_slice_expand {x₁ y₁ x₂ y₂ : H}
    (hx₁ : x₁ ∈ reSubmodule H) (hy₁ : y₁ ∈ reSubmodule H)
    (hx₂ : x₂ ∈ reSubmodule H) (hy₂ : y₂ ∈ reSubmodule H)
    {J₁ J₂ : DivisionOctonionReal} (hJ₁ : J₁ ∈ unitImaginarySphere) :
    octInner (x₁ + y₁ ◃ J₁) (x₂ + y₂ ◃ J₂) =
      ⟪x₁, x₂⟫_ℝ • (1 : DivisionOctonionReal) - ⟪y₁, x₂⟫_ℝ • J₁ +
        ⟪x₁, y₂⟫_ℝ • J₂ - ⟪y₁, y₂⟫_ℝ • (J₁ * J₂) := by
  have ht1 : octInner x₁ x₂ = ⟪x₁, x₂⟫_ℝ • (1 : DivisionOctonionReal) :=
    octInner_eq_real_inner_smul_one hx₁ hx₂
  have ht2 : octInner (y₁ ◃ J₁) x₂ = -(⟪y₁, x₂⟫_ℝ • J₁) := by
    rw [octInner_octSMulRight_left_of_mem_reSubmodule_right hx₂,
      octInner_eq_real_inner_smul_one hy₁ hx₂, star_eq_neg_of_mem_unitImaginarySphere hJ₁,
      mul_smul_comm, mul_one, smul_neg]
  have ht3 : octInner x₁ (y₂ ◃ J₂) = ⟪x₁, y₂⟫_ℝ • J₂ := by
    rw [octInner_octSMulRight_right_of_mem_reSubmodule hy₂,
      octInner_eq_real_inner_smul_one hx₁ hy₂, smul_mul_assoc, one_mul]
  have ht4 : octInner (y₁ ◃ J₁) (y₂ ◃ J₂) = -(⟪y₁, y₂⟫_ℝ • (J₁ * J₂)) := by
    rw [octInner_octSMulRight_of_mem_reSubmodule hy₁ hy₂,
      star_eq_neg_of_mem_unitImaginarySphere hJ₁, neg_mul, smul_neg]
  rw [map_add octInner, LinearMap.add_apply, map_add, map_add, ht1, ht2, ht3, ht4]
  abel

private theorem octInnerAssoc_slice_expand (p : DivisionOctonionReal) {x₁ y₁ x₂ y₂ : H}
    (hx₁ : x₁ ∈ reSubmodule H) (hy₁ : y₁ ∈ reSubmodule H)
    (hx₂ : x₂ ∈ reSubmodule H) (hy₂ : y₂ ∈ reSubmodule H)
    (J₁ J₂ : DivisionOctonionReal) :
    octInnerAssoc p (x₁ + y₁ ◃ J₁) (x₂ + y₂ ◃ J₂) =
      ⟪y₁, y₂⟫_ℝ • associator (star J₁) J₂ p := by
  have hadd_m : ∀ u₁ u₂ v : H,
      octInnerAssoc p (u₁ + u₂) v = octInnerAssoc p u₁ v + octInnerAssoc p u₂ v := fun u₁ u₂ v ↦ by
    rw [octInnerAssoc_eq_secondRightAssoc, map_add, secondRightAssoc_add_map,
      ← octInnerAssoc_eq_secondRightAssoc, ← octInnerAssoc_eq_secondRightAssoc]
  have hadd_r : ∀ u v₁ v₂ : H,
      octInnerAssoc p u (v₁ + v₂) = octInnerAssoc p u v₁ + octInnerAssoc p u v₂ := fun u v₁ v₂ ↦ by
    rw [octInnerAssoc_eq_secondRightAssoc, secondRightAssoc_add_arg,
      ← octInnerAssoc_eq_secondRightAssoc, ← octInnerAssoc_eq_secondRightAssoc]
  rw [hadd_m, hadd_r, hadd_r, octInnerAssoc_eq_zero_of_mem_reSubmodule_left hx₁,
    octInnerAssoc_eq_zero_of_mem_reSubmodule_left hx₁,
    octInnerAssoc_eq_zero_of_mem_reSubmodule_right hx₂]
  simp only [zero_add, add_zero]
  rw [octInnerAssoc_def, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₂ J₂ p),
    octInner_octSMulRight_of_mem_reSubmodule hy₁ hy₂ J₁ J₂,
    octInner_octSMulRight_of_mem_reSubmodule hy₁ hy₂ J₁ (J₂ * p),
    smul_mul_assoc, ← smul_sub, ← associator_apply]

/-- Any two octonionic-orthogonal slice paravectors `z₁, z₂ ∈ sliceCone H` (`⟨z₁, z₂⟩ = 0`)
automatically satisfy `B_p(z₁, z₂) = 0` for all `p ∈ 𝕆`. -/
theorem octInnerAssoc_eq_zero_of_mem_sliceCone_ortho {z₁ z₂ : H}
    (hz₁ : z₁ ∈ sliceCone H) (hz₂ : z₂ ∈ sliceCone H)
    (horth : octInner z₁ z₂ = 0) (p : DivisionOctonionReal) :
    octInnerAssoc p z₁ z₂ = 0 := by
  rcases mem_sliceCone_iff.mp hz₁ with ⟨J₁, hJ₁, hz₁J⟩
  rcases mem_unitImaginarySphere_iff.mp hJ₁ with ⟨hJ₁_re, hJ₁_norm⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hz₁J with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  rcases mem_sliceCone_iff.mp hz₂ with ⟨J₂, hJ₂, hz₂J⟩
  rcases mem_unitImaginarySphere_iff.mp hJ₂ with ⟨hJ₂_re, hJ₂_norm⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hz₂J with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
  rw [octInnerAssoc_slice_expand p hx₁ hy₁ hx₂ hy₂ J₁ J₂,
    star_eq_neg_of_mem_unitImaginarySphere hJ₁]
  by_cases hJ_eq : J₂ = J₁
  · subst hJ_eq
    have hneg : associator (-J₂) J₂ p = -associator J₂ J₂ p := by
      simp only [associator_apply, neg_mul]; abel
    rw [hneg, CayleyDickson.associator_self_left, neg_zero, smul_zero]
  · by_cases hJ_neg : J₂ = -J₁
    · subst hJ_neg
      rw [CayleyDickson.associator_self_left, smul_zero]
    · set c := ⟪J₁, J₂⟫_ℝ
      set w := J₂ - c • J₁
      have hJ₁_sq : ⟪J₁, J₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hJ₁_norm, one_pow]
      have hw_re : octRe w = 0 := by
        rw [map_sub, map_smul, hJ₂_re, hJ₁_re, smul_zero, sub_zero]
      have hw_orth : ⟪J₁, w⟫_ℝ = 0 := by
        rw [inner_sub_right, real_inner_smul_right, hJ₁_sq, mul_one, sub_self]
      have hw_ne : w ≠ 0 := by
        intro hw0
        have hJ₂_eq : J₂ = c • J₁ := sub_eq_zero.mp hw0
        have hnorm : |c| = 1 := by
          have hn := congr_arg norm hJ₂_eq
          rwa [hJ₂_norm, norm_smul, hJ₁_norm, mul_one, Real.norm_eq_abs, eq_comm] at hn
        rcases abs_eq (zero_le_one' ℝ) |>.mp hnorm with hc | hc
        · rw [hc, one_smul] at hJ₂_eq; exact hJ_eq hJ₂_eq
        · rw [hc, neg_one_smul] at hJ₂_eq; exact hJ_neg hJ₂_eq
      have hJw_one : ⟪J₁ * w, (1 : DivisionOctonionReal)⟫_ℝ = 0 := by
        have hadj : ⟪J₁ * w, (1 : DivisionOctonionReal)⟫_ℝ = ⟪w, star J₁ * 1⟫_ℝ := by
          simpa only [octSMulLeft_oct_apply] using (real_inner_octSMulLeft J₁ w 1).symm
        rw [hadj, mul_one, star_eq_neg_of_mem_unitImaginarySphere hJ₁, inner_neg_right,
          real_inner_comm, hw_orth, neg_zero]
      have hJw_J₁ : ⟪J₁ * w, J₁⟫_ℝ = 0 := by
        have hadj : ⟪J₁ * w, J₁⟫_ℝ = ⟪w, star J₁ * J₁⟫_ℝ := by
          simpa only [octSMulLeft_oct_apply] using (real_inner_octSMulLeft J₁ w J₁).symm
        rw [hadj, CayleyDickson.star_mul_self, ← CayleyDickson.norm_sq_eq_normSq, hJ₁_norm,
          one_pow, one_smul, real_inner_comm, ← octRe_eq_real_inner_one, hw_re]
      have hJw_w : ⟪J₁ * w, w⟫_ℝ = 0 := by
        have hadj : ⟪J₁ * w, w⟫_ℝ = ⟪J₁, w * star w⟫_ℝ := by
          simpa only [octSMulRight_oct_apply] using real_inner_octSMulRight J₁ w w
        rw [hadj, CayleyDickson.self_mul_star, ← CayleyDickson.norm_sq_eq_normSq,
          real_inner_smul_right, real_inner_comm, ← octRe_eq_real_inner_one, hJ₁_re, mul_zero]
      have hJw_J₂ : ⟪J₁ * w, J₂⟫_ℝ = 0 := by
        have hJ₂_decomp : J₂ = c • J₁ + w := by simp [w]
        rw [hJ₂_decomp, inner_add_right, real_inner_smul_right, hJw_J₁, hJw_w, mul_zero, add_zero]
      have hJw_J₁J₂ : ⟪J₁ * w, J₁ * J₂⟫_ℝ = ‖w‖ ^ 2 := by
        have hprod : J₁ * J₂ = (-c) • (1 : DivisionOctonionReal) + J₁ * w := by
          have hJ₂_decomp : J₂ = c • J₁ + w := by simp [w]
          conv_lhs => rw [hJ₂_decomp]
          rw [mul_add, mul_smul_comm, sq_eq_neg_one_of_mem_unitImaginarySphere hJ₁,
            smul_neg, neg_smul]
        rw [hprod, inner_add_right, real_inner_smul_right, hJw_one, mul_zero, zero_add,
          real_inner_self_eq_norm_sq, ← octSMulLeft_oct_apply, norm_octSMulLeft, hJ₁_norm, one_mul]
      have hexp := octInner_slice_expand hx₁ hy₁ hx₂ hy₂ (J₂ := J₂) hJ₁
      rw [horth] at hexp
      have hinner := congr_arg (fun z : DivisionOctonionReal ↦ ⟪J₁ * w, z⟫_ℝ) hexp
      simp only [inner_zero_right, inner_sub_right, inner_add_right, real_inner_smul_right,
        hJw_one, hJw_J₁, hJw_J₂, hJw_J₁J₂, mul_zero, sub_zero, zero_add, zero_sub] at hinner
      have hy12 : ⟪y₁, y₂⟫_ℝ = 0 :=
        (mul_eq_zero.mp (neg_eq_zero.mp hinner.symm)).resolve_right
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw_ne))
      rw [hy12, zero_smul]

private theorem associator_mul_rev_zero (a b : DivisionOctonionReal) :
    associator a b (b * a) = 0 := by
  rw [associator_apply, CayleyDickson.moufang_middle, ← CayleyDickson.left_alternative,
    ← associator_apply, CayleyDickson.associator_self_outer]

private theorem real_inner_tripleAssoc_slice_eq_zero (T : ContinuousRightParaLinearMap H H)
    {x₁ y₁ x₂ y₂ : H} (hx₁ : x₁ ∈ reSubmodule H) (hy₁ : y₁ ∈ reSubmodule H)
    (hx₂ : x₂ ∈ reSubmodule H) (hy₂ : y₂ ∈ reSubmodule H)
    (J₁ J₂ : DivisionOctonionReal) (c₀ c₁ c₂ c₃ : ℝ) :
    let q := c₀ • (1 : DivisionOctonionReal) - c₁ • J₁ + c₂ • J₂ - c₃ • (J₁ * J₂)
    ∀ r : ℝ,
      ⟪r • q, tripleAssoc (x₂ + y₂ ◃ J₂) T.toContinuousLinearMap.toLinearMap
        (x₁ + y₁ ◃ J₁)⟫_ℝ = 0 := by
  intro q r
  have htrip :
      tripleAssoc (x₂ + y₂ ◃ J₂) T.toContinuousLinearMap.toLinearMap (x₁ + y₁ ◃ J₁) =
        tripleAssoc (y₂ ◃ J₂) T.toContinuousLinearMap.toLinearMap (y₁ ◃ J₁) := by
    rw [← T.toLinearMap_toRightParaLinearMap, tripleAssoc_add_left, tripleAssoc_add_right,
      tripleAssoc_add_right,
      tripleAssoc_eq_zero_of_mem_reSubmodule_left hx₂ T.toRightParaLinearMap x₁,
      tripleAssoc_eq_zero_of_mem_reSubmodule_left hx₂ T.toRightParaLinearMap (y₁ ◃ J₁),
      tripleAssoc_eq_zero_of_mem_reSubmodule_right (y₂ ◃ J₂) T.toRightParaLinearMap hx₁]
    simp only [zero_add, add_zero]
  have hsec : ∀ p : DivisionOctonionReal,
      secondRightAssoc p T.toContinuousLinearMap.toLinearMap (y₁ ◃ J₁) =
        rightAssoc (T y₁) J₁ p := fun p ↦ by
    rw [secondRightAssoc_def, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₁ J₁ p),
      ContinuousLinearMap.coe_coe, T.coe_toContinuousLinearMap_apply,
      T.coe_toContinuousLinearMap_apply, ← T.coe_toRightParaLinearMap_apply,
      ← T.coe_toRightParaLinearMap_apply (y₁ ◃ (J₁ * p)),
      T.toRightParaLinearMap.map_octSMulRight_of_mem_reSubmodule hy₁ J₁,
      T.toRightParaLinearMap.map_octSMulRight_of_mem_reSubmodule hy₁ (J₁ * p),
      T.coe_toRightParaLinearMap_apply, rightAssoc_def]
  have hrassoc : ∀ p : DivisionOctonionReal,
      rightAssoc (y₂ ◃ J₂) J₁ p = y₂ ◃ associator J₂ J₁ p := fun p ↦ by
    rw [rightAssoc_def, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₂ J₂ J₁),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₂ (J₂ * J₁) p),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hy₂ J₂ (J₁ * p)),
      ← octSMulRight_sub_right, ← associator_apply]
  have hassoc_rq : associator J₂ J₁ (r • q) = 0 := by
    have hlin_add : ∀ a b : DivisionOctonionReal,
        associator J₂ J₁ (a + b) = associator J₂ J₁ a + associator J₂ J₁ b := fun a b ↦ by
      simp only [associator_apply, mul_add]; abel
    have hlin_sub : ∀ a b : DivisionOctonionReal,
        associator J₂ J₁ (a - b) = associator J₂ J₁ a - associator J₂ J₁ b := fun a b ↦ by
      simp only [associator_apply, mul_sub]; abel
    have hlin_smul : ∀ (s : ℝ) (a : DivisionOctonionReal),
        associator J₂ J₁ (s • a) = s • associator J₂ J₁ a := fun s a ↦ by
      simp only [associator_apply, mul_smul_comm, smul_sub]
    have h1 : associator J₂ J₁ 1 = 0 := by simp [associator_apply]
    rw [hlin_smul]
    dsimp only [q]
    rw [hlin_sub, hlin_add, hlin_sub, hlin_smul, hlin_smul, hlin_smul, hlin_smul,
      h1, CayleyDickson.associator_self_right, CayleyDickson.associator_self_outer,
      associator_mul_rev_zero, smul_zero, smul_zero, smul_zero, smul_zero,
      sub_zero, add_zero, sub_zero, smul_zero]
  rw [htrip, real_inner_tripleAssoc, hsec, ← neg_neg ⟪y₂ ◃ J₂, rightAssoc (T y₁) J₁ (r • q)⟫_ℝ,
    ← real_inner_rightAssoc_skew, hrassoc, hassoc_rq, octSMulRight_zero_right, inner_zero_left,
    neg_zero]

section CompleteSpace

variable [CompleteSpace H]

/-- For strong eigenpairs `(z₁, μ₁)` and `(z₂, μ₂)` of a para-linear self-adjoint operator `T`
with distinct strong eigenvalues `μ₁ ≠ μ₂`, the triple associator `[z₂, T, z₁]` vanishes. -/
theorem eigenpair_tripleAssoc_eq_zero {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z₁ z₂ : H} {μ₁ μ₂ : DivisionOctonionReal}
    (hz₁ : IsStrongEigenpair T z₁ μ₁) (hz₂ : IsStrongEigenpair T z₂ μ₂) (hμ : μ₁ ≠ μ₂) :
    tripleAssoc z₂ T.toContinuousLinearMap.toLinearMap z₁ = 0 := by
  rcases exists_real_of_isStrongEigenpair hT hz₁ with ⟨r₁, rfl, hTz₁⟩
  rcases exists_real_of_isStrongEigenpair hT hz₂ with ⟨r₂, rfl, hTz₂⟩
  have hdiff : tripleAssoc z₂ T.toContinuousLinearMap.toLinearMap z₁ =
      (r₁ - r₂) • octInner z₁ z₂ := by
    have hadj := T.octInner_adjoint_right z₁ z₂
    rw [hT.adjoint_eq, hTz₁, hTz₂, map_smul octInner r₁ z₁, LinearMap.smul_apply,
      map_smul (octInner z₁) r₂ z₂] at hadj
    calc tripleAssoc z₂ T.toContinuousLinearMap.toLinearMap z₁
        = r₁ • octInner z₁ z₂ - r₂ • octInner z₁ z₂ +
            (r₂ • octInner z₁ z₂ -
              (r₁ • octInner z₁ z₂ -
                tripleAssoc z₂ T.toContinuousLinearMap.toLinearMap z₁)) := by abel
      _ = (r₁ - r₂) • octInner z₁ z₂ := by
          rw [← hadj, sub_self, add_zero, sub_smul]
  rcases mem_sliceCone_iff.mp hz₁.mem_sliceCone with ⟨J₁, hJ₁, hz₁J⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hz₁J with ⟨x₁, hx₁, y₁, hy₁, rfl⟩
  rcases mem_sliceCone_iff.mp hz₂.mem_sliceCone with ⟨J₂, _, hz₂J⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hz₂J with ⟨x₂, hx₂, y₂, hy₂, rfl⟩
  set w := tripleAssoc (x₂ + y₂ ◃ J₂) T.toContinuousLinearMap.toLinearMap (x₁ + y₁ ◃ J₁)
  have hw_self : ⟪w, w⟫_ℝ = 0 := by
    have hq : w = (r₁ - r₂) •
        (⟪x₁, x₂⟫_ℝ • (1 : DivisionOctonionReal) - ⟪y₁, x₂⟫_ℝ • J₁ +
          ⟪x₁, y₂⟫_ℝ • J₂ - ⟪y₁, y₂⟫_ℝ • (J₁ * J₂)) := by
      rw [hdiff, octInner_slice_expand hx₁ hy₁ hx₂ hy₂ hJ₁]
    have horth := real_inner_tripleAssoc_slice_eq_zero T hx₁ hy₁ hx₂ hy₂ J₁ J₂
      ⟪x₁, x₂⟫_ℝ ⟪y₁, x₂⟫_ℝ ⟪x₁, y₂⟫_ℝ ⟪y₁, y₂⟫_ℝ (r₁ - r₂)
    rwa [← hq] at horth
  exact inner_self_eq_zero.mp hw_self

/-- Strong eigenvectors of a para-linear self-adjoint operator `T` associated with distinct strong
eigenvalues `μ₁ ≠ μ₂` are octonionic-orthogonal (`⟨z₁, z₂⟩ = 0`). -/
theorem eigenpair_octInner_eq_zero {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z₁ z₂ : H} {μ₁ μ₂ : DivisionOctonionReal}
    (hz₁ : IsStrongEigenpair T z₁ μ₁) (hz₂ : IsStrongEigenpair T z₂ μ₂) (hμ : μ₁ ≠ μ₂) :
    octInner z₁ z₂ = 0 := by
  have htrip := eigenpair_tripleAssoc_eq_zero hT hz₁ hz₂ hμ
  rcases exists_real_of_isStrongEigenpair hT hz₁ with ⟨r₁, rfl, hTz₁⟩
  rcases exists_real_of_isStrongEigenpair hT hz₂ with ⟨r₂, rfl, hTz₂⟩
  have hr_ne : r₁ - r₂ ≠ 0 := fun hr ↦ hμ (by rw [sub_eq_zero.mp hr])
  have hadj := T.octInner_adjoint_right z₁ z₂
  rw [hT.adjoint_eq, htrip, sub_zero, hTz₁, hTz₂, map_smul octInner r₁ z₁, LinearMap.smul_apply,
    map_smul (octInner z₁) r₂ z₂] at hadj
  have hsub : (r₁ - r₂) • octInner z₁ z₂ = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact hadj.symm
  exact (smul_eq_zero.mp hsub).resolve_left hr_ne

/-- Strong eigenvectors of a para-linear self-adjoint operator `T` associated with distinct strong
eigenvalues `μ₁ ≠ μ₂` are weakly associative (`B_p(z₁, z₂) = 0` for all `p ∈ 𝕆`). -/
theorem eigenpair_octInnerAssoc_eq_zero {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z₁ z₂ : H} {μ₁ μ₂ : DivisionOctonionReal}
    (hz₁ : IsStrongEigenpair T z₁ μ₁) (hz₂ : IsStrongEigenpair T z₂ μ₂) (hμ : μ₁ ≠ μ₂)
    (p : DivisionOctonionReal) :
    octInnerAssoc p z₁ z₂ = 0 :=
  octInnerAssoc_eq_zero_of_mem_sliceCone_ortho hz₁.mem_sliceCone hz₂.mem_sliceCone
    (eigenpair_octInner_eq_zero hT hz₁ hz₂ hμ) p

/-- Combined strong-eigenvector orthogonality theorem: for distinct strong eigenvalues `μ₁ ≠ μ₂`
of a para-linear self-adjoint operator `T`, `[z₂, T, z₁] = 0`, `⟨z₁, z₂⟩ = 0`, and
`∀ p ∈ 𝕆, B_p(z₁, z₂) = 0`. -/
theorem eigenpair_orthogonality {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z₁ z₂ : H} {μ₁ μ₂ : DivisionOctonionReal}
    (hz₁ : IsStrongEigenpair T z₁ μ₁) (hz₂ : IsStrongEigenpair T z₂ μ₂) (hμ : μ₁ ≠ μ₂) :
    tripleAssoc z₂ T.toContinuousLinearMap.toLinearMap z₁ = 0 ∧
      octInner z₁ z₂ = 0 ∧
      ∀ p : DivisionOctonionReal, octInnerAssoc p z₁ z₂ = 0 :=
  ⟨eigenpair_tripleAssoc_eq_zero hT hz₁ hz₂ hμ,
   eigenpair_octInner_eq_zero hT hz₁ hz₂ hμ,
   eigenpair_octInnerAssoc_eq_zero hT hz₁ hz₂ hμ⟩

/-- Unit-norm strong eigenvectors (`‖z₁‖ = 1`, `‖z₂‖ = 1`) associated with distinct strong
eigenvalues of a para-linear self-adjoint operator form a weak associative orthonormal pair. -/
theorem eigenpair_unit_orthonormal {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z₁ z₂ : H} {μ₁ μ₂ : DivisionOctonionReal}
    (hz₁ : IsStrongEigenpair T z₁ μ₁) (hz₂ : IsStrongEigenpair T z₂ μ₂) (hμ : μ₁ ≠ μ₂)
    (hn₁ : ‖z₁‖ = 1) (hn₂ : ‖z₂‖ = 1) :
    octInner z₁ z₁ = 1 ∧ octInner z₂ z₂ = 1 ∧ octInner z₁ z₂ = 0 ∧ octInner z₂ z₁ = 0 ∧
      ∀ p : DivisionOctonionReal, octInnerAssoc p z₁ z₂ = 0 := by
  have horth := eigenpair_octInner_eq_zero hT hz₁ hz₂ hμ
  refine ⟨?_, ?_, horth, ?_, eigenpair_octInnerAssoc_eq_zero hT hz₁ hz₂ hμ⟩
  · rw [octInner_self, hn₁, one_pow, one_smul]
  · rw [octInner_self, hn₂, one_pow, one_smul]
  · rw [octInner_symm, horth, star_zero]

end CompleteSpace

/-! ### Unnormalized Eigenvector Counterexample (`diag(1, -1)` on `𝕆^2`) -/

/-- On `EuclideanOctSpace 2` with `T = hermitianMat2Op 1 (-1) 0 = diag(1, -1)`, the slice
eigenvectors `z₁ = (2, 0)` and `z₂ = (0, 2)` satisfy `IsStrongEigenpair T z₁ 1` and
`IsStrongEigenpair T z₂ (-1)` with `1 ≠ -1`, while `⟨z₁, z₁⟩ = 4 • 1 ≠ 1` (`‖z₁‖ = 2 ≠ 1`),
confirming that unit-norm normalization is required for weak associative orthonormality as
opposed to weak associative orthogonality. -/
theorem eigenpair_unnormalized_not_unit_counterexample :
    let T := hermitianMat2Op 1 (-1) 0
    let z₁ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(2 : ℝ) • (1 : DivisionOctonionReal), 0]
    let z₂ : EuclideanOctSpace 2 := WithLp.toLp 2 ![0, (2 : ℝ) • (1 : DivisionOctonionReal)]
    IsParaSelfAdjoint T ∧
      IsStrongEigenpair T z₁ 1 ∧
      IsStrongEigenpair T z₂ (-1) ∧
      (1 : DivisionOctonionReal) ≠ -1 ∧
      octInner z₁ z₂ = 0 ∧
      (∀ p : DivisionOctonionReal, octInnerAssoc p z₁ z₂ = 0) ∧
      octInner z₁ z₁ = (4 : ℝ) • (1 : DivisionOctonionReal) ∧
      octInner z₁ z₁ ≠ 1 := by
  intro T z₁ z₂
  have hz₁_re : z₁ ∈ reSubmodule (EuclideanOctSpace 2) := by
    rw [piLp2_mem_reSubmodule_iff]
    intro i
    fin_cases i
    · exact Submodule.smul_mem _ 2 one_mem_reSubmodule_oct
    · exact zero_mem _
  have hz₂_re : z₂ ∈ reSubmodule (EuclideanOctSpace 2) := by
    rw [piLp2_mem_reSubmodule_iff]
    intro i
    fin_cases i
    · exact zero_mem _
    · exact Submodule.smul_mem _ 2 one_mem_reSubmodule_oct
  have h1_ne : (1 : DivisionOctonionReal) ≠ 0 := by
    intro h0
    have hre := congr_arg octRe h0
    rw [octRe_one, map_zero] at hre
    exact one_ne_zero hre
  have hz₁_ne : z₁ ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanOctSpace 2 ↦ w 0) h0
    simp only [z₁, Matrix.cons_val_zero, WithLp.ofLp_zero, Pi.zero_apply] at hc
    exact h1_ne ((smul_eq_zero.mp hc).resolve_left two_ne_zero)
  have hz₂_ne : z₂ ≠ 0 := fun h0 ↦ by
    have hc := congr_arg (fun w : EuclideanOctSpace 2 ↦ w 1) h0
    simp only [z₂, Matrix.cons_val_one, Matrix.cons_val_zero, WithLp.ofLp_zero,
      Pi.zero_apply] at hc
    exact h1_ne ((smul_eq_zero.mp hc).resolve_left two_ne_zero)
  have hp₁ : IsStrongEigenpair T z₁ 1 := by
    refine ⟨reSubmodule_subset_sliceCone hz₁_re, hz₁_ne, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [T, z₁, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hp₂ : IsStrongEigenpair T z₂ (-1) := by
    refine ⟨reSubmodule_subset_sliceCone hz₂_re, hz₂_ne, ?_⟩
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [T, z₂, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hμ_ne : (1 : DivisionOctonionReal) ≠ -1 := by
    intro h
    have hre := congr_arg octRe h
    rw [octRe_one, map_neg, octRe_one] at hre
    linarith
  have hz11 : octInner z₁ z₁ = (4 : ℝ) • (1 : DivisionOctonionReal) := by
    rw [octInner_piLp2_apply, Fin.sum_univ_two]
    simp only [z₁, Matrix.cons_val_zero, Matrix.cons_val_one, star_zero, zero_mul, add_zero,
      CayleyDickson.star_smul, star_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul]
    norm_num
  have hne4 : (4 : ℝ) • (1 : DivisionOctonionReal) ≠ 1 := by
    intro h4
    have hre := congr_arg octRe h4
    rw [octRe_smul_one, octRe_one] at hre
    norm_num at hre
  exact ⟨isParaSelfAdjoint_hermitianMat2Op 1 (-1) 0, hp₁, hp₂, hμ_ne,
    eigenpair_octInner_eq_zero (isParaSelfAdjoint_hermitianMat2Op 1 (-1) 0) hp₁ hp₂ hμ_ne,
    eigenpair_octInnerAssoc_eq_zero (isParaSelfAdjoint_hermitianMat2Op 1 (-1) 0) hp₁ hp₂ hμ_ne,
    hz11, by rw [hz11]; exact hne4⟩

end EigenpairOrthogonality

end Papers.arxiv_2512_04707
