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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2512_04707.BanachAlgebra
public import Papers.arxiv_2512_04707.SelfAdjoint
public import Papers.arxiv_2512_04707.WeakAssocBasis
import TauCeti.Algebra.CayleyDickson.Artin

/-!
# Slice Projection Operators in Octonionic Hilbert Spaces

This module formalizes Section 9 and Equation (10.1) of Qinghai Huo, Guangbin Ren, and Irene
Sabadini, *Octonionic Para-linear Self-Adjoint Operators and Spectral Decomposition*
(`arXiv:2512.04707v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».sliceProj`: the slice projection operator `P_z(x) := z ◃ ⟨z, x⟩`
  associated with a slice paravector `z ∈ sliceCone H`, bundled as a bounded right para-linear
  operator `ContinuousRightParaLinearMap H H` with `‖sliceProj z hz‖ = ‖z‖ ^ 2`.
- `Papers.«arxiv-2512.04707».sliceProj_adjoint`, `sliceProj_regComp_self`,
  `sliceProj_ker_eq`, `sliceProj_range_eq`: Theorem 9.1 establishing para-linearity,
  self-adjointness, regular-composition idempotence (`P_z ⊚ P_z = P_z`), kernel `z^⊥_𝕆`, and
  range `z ◃ 𝕆` for unit slice paravectors `‖z‖ = 1`.
- `Papers.«arxiv-2512.04707».sliceProj_necessity_counterexample`: Remark 9.2 counterexample on
  `EuclideanOctSpace 2` (`z = (e_1, e_2) ∉ sliceCone`) showing that `x ↦ z ◃ ⟨z, x⟩` fails
  right para-linearity off the slice cone.
- `Papers.«arxiv-2512.04707».IsParaSelfAdjoint.regComp_sliceProj_eq`: Theorem 9.3 eigenprojection
  commutation `T ⊚ P_z = P_z ◃ μ = (octRe μ) • P_z` for a strong eigenpair `(z, μ)` of a
  para-linear self-adjoint operator `T`.
- `Papers.«arxiv-2512.04707».sliceProj_regComp_of_octInner_eq_zero`,
  `sliceProj_regComp_orthogonal`: Equation (10.1) orthogonality `P_{z₂} ⊚ P_{z₁} = 0` when
  `z₁, z₂ ∈ sliceCone H` satisfy `⟨z₂, z₁⟩ = 0` (and hence `B_p(z₂, z₁) = 0`).

## Source correspondence (`arXiv:2512.04707v1`)

- Section 9 (`251103Oselfadjoint.tex:1687-1792`, `\label{sec:projections}`):
  - Subsection 9.1 (`:1691-1757`): `sliceProjRaw`, `isRightParaLinear_sliceProjRaw`,
    `sliceProj`, `sliceProj_apply`, `norm_sliceProj_le`, `norm_sliceProj`,
    `norm_sliceProj_of_norm_eq_one`, `isParaSelfAdjoint_sliceProj`, `sliceProj_adjoint`,
    `sliceProj_regComp_self`, `sliceProj_ker_eq`, `sliceProj_range_eq`
    (Theorem 9.1 `\label{thm:projection-properties}`), and `sliceProj_necessity_counterexample`
    (Remark 9.2 `\label{rem:necessity-slice-condition}`).
  - Subsection 9.2 (`:1759-1792`): `IsParaSelfAdjoint.regComp_sliceProj_eq`,
    `IsParaSelfAdjoint.regComp_sliceProj_eq_smul`
    (Theorem 9.3 `\label{thm:projection-commutation}`).
- Section 10.4, Eq. (10.1) (`251103Oselfadjoint.tex:1919-1921`,
  `\label{eq:projection_orthogonality}`): `sliceProj_regComp_of_octInner_eq_zero`,
  `sliceProj_regComp_orthogonal`.
-/

public section

namespace Papers.arxiv_2512_04707

open TauCeti
open scoped InnerProductSpace

/-! ### Subsection 9.1: Definition & Para-Linearity of Slice Projections -/

section SliceProjectionDef

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

private theorem reProj_octSMulRight_assoc_eq_zero {u v : H}
    (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H) (J p : DivisionOctonionReal) (x : H) :
    reProj (((u + v ◃ J) ◃ octInner (u + v ◃ J) x) ◃ p -
      (u + v ◃ J) ◃ octInner (u + v ◃ J) (x ◃ p)) = 0 := by
  have hxp : octInner (u + v ◃ J) (x ◃ p) =
      octInner (u + v ◃ J) x * p - octInnerAssoc p (u + v ◃ J) x :=
    octInner_octSMulRight_right (u + v ◃ J) x p
  set q := octInner (u + v ◃ J) x
  set B := octInnerAssoc p (u + v ◃ J) x
  have hB_re : octRe B = 0 := octRe_octInnerAssoc p (u + v ◃ J) x
  have h1 : ((u + v ◃ J) ◃ q) ◃ p - (u + v ◃ J) ◃ (q * p) = rightAssoc (v ◃ J) q p := by
    rw [octSMulRight_add_left, octSMulRight_add_left, octSMulRight_add_left,
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu q p)]
    calc ((u ◃ (q * p) + (v ◃ J) ◃ q ◃ p) - (u ◃ (q * p) + (v ◃ J) ◃ (q * p)))
        = (v ◃ J) ◃ q ◃ p - (v ◃ J) ◃ (q * p) := by abel
      _ = rightAssoc (v ◃ J) q p := (rightAssoc_def (v ◃ J) q p).symm
  have hdiff : ((u + v ◃ J) ◃ q) ◃ p - (u + v ◃ J) ◃ octInner (u + v ◃ J) (x ◃ p) =
      rightAssoc (v ◃ J) q p + (u + v ◃ J) ◃ B := by
    rw [hxp, octSMulRight_sub_right]
    calc (((u + v ◃ J) ◃ q) ◃ p - ((u + v ◃ J) ◃ (q * p) - (u + v ◃ J) ◃ B))
        = (((u + v ◃ J) ◃ q) ◃ p - (u + v ◃ J) ◃ (q * p)) + (u + v ◃ J) ◃ B := by abel
      _ = rightAssoc (v ◃ J) q p + (u + v ◃ J) ◃ B := by rw [h1]
  have hre1 : reProj (rightAssoc (v ◃ J) q p) = 0 := by
    rw [rightAssoc_def, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J q),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv (J * q) p),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J (q * p)),
      ← octSMulRight_sub_right, ← associator_apply, reProj_octSMulRight_of_mem hv,
      octRe_associator, zero_smul]
  have hre_uB : reProj (u ◃ B) = 0 := by
    rw [reProj_octSMulRight_of_mem hu, hB_re, zero_smul]
  have hB_eq : B = -octInnerAssoc p x (v ◃ J) := by
    dsimp only [B]
    rw [octInnerAssoc_skew p (u + v ◃ J) x, octInnerAssoc_eq_secondRightAssoc,
      secondRightAssoc_add_arg, ← octInnerAssoc_eq_secondRightAssoc,
      ← octInnerAssoc_eq_secondRightAssoc,
      octInnerAssoc_eq_zero_of_mem_reSubmodule_right hu p x, zero_add]
  have hB_in : ⟪J, B⟫_ℝ = 0 := by
    rw [hB_eq, inner_neg_right]
    have hxB : octInnerAssoc p x (v ◃ J) =
        secondRightAssoc p (octInner_bundled x).toLinearMap (v ◃ J) := by
      rw [octInner_bundled_toLinearMap, octInnerAssoc_eq_secondRightAssoc]
    have hsec : secondRightAssoc p (octInner_bundled x).toLinearMap (v ◃ J) =
        associator (octInner x v) J p := by
      rw [secondRightAssoc_def, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J p)]
      have h1 : (octInner_bundled x).toLinearMap (v ◃ J) = octInner x v * J := by
        rw [octInner_bundled_toLinearMap, ← octInner_bundled_apply x (v ◃ J),
          (octInner_bundled x).map_octSMulRight_of_mem_reSubmodule hv J, octInner_bundled_apply,
          octSMulRight_oct_apply]
      have h2 : (octInner_bundled x).toLinearMap (v ◃ (J * p)) = octInner x v * (J * p) := by
        rw [octInner_bundled_toLinearMap, ← octInner_bundled_apply x (v ◃ (J * p)),
          (octInner_bundled x).map_octSMulRight_of_mem_reSubmodule hv (J * p),
          octInner_bundled_apply, octSMulRight_oct_apply]
      rw [h1, h2, associator_apply, octSMulRight_oct_apply]
    have hre_J : octRe (J * associator (octInner x v) J p) = 0 := by
      rw [associator_swap_left, mul_neg, map_neg, neg_eq_zero, associator_apply, mul_sub,
        map_sub, sub_eq_zero]
      calc octRe (J * ((J * octInner x v) * p))
          = octRe ((J * (J * octInner x v)) * p) := (octRe_mul_assoc _ _ _).symm
        _ = octRe (((J * J) * octInner x v) * p) := by rw [CayleyDickson.left_alternative]
        _ = octRe ((J * J) * (octInner x v * p)) := octRe_mul_assoc _ _ _
        _ = octRe (J * (J * (octInner x v * p))) := by rw [CayleyDickson.left_alternative]
    have hstar_a : star (associator (octInner x v) J p) = -associator (octInner x v) J p := by
      rw [star_eq_two_octRe_sub, octRe_associator, mul_zero, zero_smul, zero_sub]
    rw [hxB, hsec, real_inner_oct_eq, hstar_a, mul_neg, map_neg, hre_J, neg_zero, neg_zero]
  have hre_vJB : reProj ((v ◃ J) ◃ B) = 0 := by
    rw [sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J B),
      reProj_octSMulRight_of_mem hv]
    have hreJB : octRe (J * B) = 0 := by
      have hre_star : octRe (J * B) = -⟪J, B⟫_ℝ := by
        calc octRe (J * B) = -octRe (J * (-B)) := by rw [mul_neg, map_neg, neg_neg]
          _ = -octRe (J * star B) := by rw [star_octInnerAssoc]
          _ = -⟪J, B⟫_ℝ := by rw [← real_inner_oct_eq]
      rw [hre_star, hB_in, neg_zero]
    rw [hreJB, zero_smul]
  rw [hdiff, map_add, hre1, zero_add, octSMulRight_add_left, map_add, hre_uB, hre_vJB, zero_add]

/-- Raw `ℝ`-linear slice projection map `x ↦ z ◃ ⟨z, x⟩`. -/
noncomputable def sliceProjRaw (z : H) : H →ₗ[ℝ] H :=
  (RightOctModule.octSMulRight z).comp (octInner z)

theorem sliceProjRaw_apply (z x : H) : sliceProjRaw z x = z ◃ octInner z x := by rfl

/-- Theorem 9.1(1) (`251103Oselfadjoint.tex:1703`, `\label{thm:projection-properties}`):
for every slice paravector `z ∈ sliceCone H`, the map `x ↦ z ◃ ⟨z, x⟩` is right para-linear. -/
theorem isRightParaLinear_sliceProjRaw {z : H} (hz : z ∈ sliceCone H) :
    IsRightParaLinear (sliceProjRaw z) := by
  rcases mem_sliceCone_iff.mp hz with ⟨J, _, hzJ⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hzJ with ⟨u, hu, v, hv, rfl⟩
  rw [isRightParaLinear_iff]
  intro p x
  rw [secondRightAssoc_def, sliceProjRaw_apply, sliceProjRaw_apply]
  exact reProj_octSMulRight_assoc_eq_zero hu hv J p x

/-- Slice projection operator `P_z(x) := z ◃ ⟨z, x⟩` associated with `z ∈ sliceCone H`, bundled
as a bounded right para-linear operator (`ContinuousRightParaLinearMap H H`). -/
noncomputable def sliceProj (z : H) (hz : z ∈ sliceCone H) :
    ContinuousRightParaLinearMap H H where
  toContinuousLinearMap := (sliceProjRaw z).mkContinuous (‖z‖ ^ 2) fun x ↦ by
    rw [sliceProjRaw_apply, norm_octSMulRight, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_octInner_le z x) (norm_nonneg z)
  paraLinear' := isRightParaLinear_sliceProjRaw hz

@[simp] theorem sliceProj_apply (z : H) (hz : z ∈ sliceCone H) (x : H) :
    sliceProj z hz x = z ◃ octInner z x := by rfl

@[simp] theorem toLinearMap_sliceProj (z : H) (hz : z ∈ sliceCone H) :
    (sliceProj z hz).toContinuousLinearMap.toLinearMap = sliceProjRaw z := by
  ext x; rfl

/-- Operator-norm bound `‖sliceProj z hz‖ ≤ ‖z‖ ^ 2`. -/
theorem norm_sliceProj_le (z : H) (hz : z ∈ sliceCone H) : ‖sliceProj z hz‖ ≤ ‖z‖ ^ 2 :=
  (sliceProj z hz).opNorm_le_bound (sq_nonneg ‖z‖) fun x ↦ by
    rw [sliceProj_apply, norm_octSMulRight, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (norm_octInner_le z x) (norm_nonneg z)

/-- Exact operator norm `‖sliceProj z hz‖ = ‖z‖ ^ 2`. -/
@[simp] theorem norm_sliceProj (z : H) (hz : z ∈ sliceCone H) : ‖sliceProj z hz‖ = ‖z‖ ^ 2 := by
  apply le_antisymm (norm_sliceProj_le z hz)
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hle : ‖z‖ ^ 2 * ‖z‖ ≤ ‖sliceProj z hz‖ * ‖z‖ := by
      calc ‖z‖ ^ 2 * ‖z‖ = ‖z ◃ ((‖z‖ ^ 2) • (1 : DivisionOctonionReal))‖ := by
            rw [norm_octSMulRight, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖z‖),
              ← octBasis_zero, norm_octBasis, mul_one, mul_comm]
        _ = ‖sliceProj z hz z‖ := by rw [sliceProj_apply, octInner_self]
        _ ≤ ‖sliceProj z hz‖ * ‖z‖ := (sliceProj z hz).le_opNorm z
    exact le_of_mul_le_mul_right hle hpos

theorem norm_sliceProj_of_norm_eq_one {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1) :
    ‖sliceProj z hz‖ = 1 := by
  rw [norm_sliceProj, hn, one_pow]

@[simp] theorem sliceProj_zero : sliceProj (0 : H) zero_mem_sliceCone = 0 := by
  ext x; simp

theorem sliceProj_apply_of_norm_eq_one {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1) :
    sliceProj z hz z = z := by
  rw [sliceProj_apply, octInner_self, hn, one_pow, one_smul, octSMulRight_one]

/-- On the real line `ℝ ∙ z` spanned by a unit vector `z ∈ sliceCone H`, `sliceProj z hz` matches
Mathlib's real orthogonal projection `(Submodule.span ℝ {z}).starProjection`. -/
theorem sliceProj_apply_mem_span {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1) (r : ℝ) :
    sliceProj z hz (r • z) = (Submodule.span ℝ {z}).starProjection (r • z) := by
  rw [map_smul, sliceProj_apply_of_norm_eq_one hz hn,
    Submodule.starProjection_unit_singleton ℝ hn (r • z), real_inner_smul_right,
    real_inner_self_eq_norm_sq, hn, one_pow, mul_one]

/-- For any unit slice paravector `z ∈ sliceCone H` (`‖z‖ = 1`) and `p ∈ 𝕆`, `P_z(z ◃ p) = z ◃ p`.
-/
theorem sliceProj_apply_octSMulRight {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1)
    (p : DivisionOctonionReal) :
    sliceProj z hz (z ◃ p) = z ◃ p := by
  rw [sliceProj_apply, octInner_octSMulRight_right, octInnerAssoc_self, sub_zero,
    octInner_self, hn, one_pow, one_smul, one_mul]

/-- Theorem 9.1(3) (`251103Oselfadjoint.tex:1705`, `\label{thm:projection-properties}`):
for any unit slice paravector `z ∈ sliceCone H` (`‖z‖ = 1`), `P_z ⊚ P_z = P_z`. -/
@[simp] theorem sliceProj_regComp_self {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1) :
    (sliceProj z hz).regComp (sliceProj z hz) = sliceProj z hz := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
    sliceProj_apply]
  change sliceProj z hz (z ◃ octInner z u) = z ◃ octInner z u
  exact sliceProj_apply_octSMulRight hz hn (octInner z u)

/-- General scaling formula `(sliceProj z hz).regComp (sliceProj z hz) = ‖z‖ ^ 2 • sliceProj z hz`
for any `z ∈ sliceCone H`. -/
theorem sliceProj_regComp_self_eq_smul {z : H} (hz : z ∈ sliceCone H) :
    (sliceProj z hz).regComp (sliceProj z hz) = (‖z‖ ^ 2) • sliceProj z hz := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
    ContinuousRightParaLinearMap.smul_apply, sliceProj_apply, sliceProj_apply,
    octInner_octSMulRight_right, octInnerAssoc_self, sub_zero, octInner_self,
    smul_mul_assoc, one_mul, octSMulRight_smul_right]

/-- Theorem 9.1(4a) (`251103Oselfadjoint.tex:1706`, `\label{thm:projection-properties}`):
the kernel of `sliceProj z hz` for nonzero `z ∈ sliceCone H` equals `{x : H | octInner z x = 0}`. -/
theorem sliceProj_ker_eq {z : H} (hz : z ∈ sliceCone H) (hz0 : z ≠ 0) :
    (LinearMap.ker (sliceProj z hz : H →ₗ[ℝ] H) : Set H) = {x : H | octInner z x = 0} := by
  ext x
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  change sliceProj z hz x = 0 ↔ octInner z x = 0
  rw [sliceProj_apply]
  constructor
  · intro h
    have hn := congr_arg norm h
    rw [norm_octSMulRight, norm_zero, mul_eq_zero] at hn
    exact norm_eq_zero.mp (hn.resolve_left (norm_ne_zero_iff.mpr hz0))
  · intro hx
    rw [hx, octSMulRight_zero_right]

/-- Kernel characterization `x ∈ ker P_z ↔ ∀ p, ⟨x, z ◃ p⟩_ℝ = 0`. -/
theorem mem_sliceProj_ker_iff {z : H} (hz : z ∈ sliceCone H) (hz0 : z ≠ 0) (x : H) :
    x ∈ LinearMap.ker (sliceProj z hz : H →ₗ[ℝ] H) ↔
      ∀ p : DivisionOctonionReal, ⟪x, z ◃ p⟫_ℝ = 0 := by
  have hx : x ∈ LinearMap.ker (sliceProj z hz : H →ₗ[ℝ] H) ↔ octInner z x = 0 := by
    have hs := congrArg (x ∈ ·) (sliceProj_ker_eq hz hz0)
    simpa [SetLike.mem_coe] using hs
  rw [hx, octInner_eq_zero_iff_forall_real_inner_octBasis]
  refine ⟨fun h p ↦ ?_, fun h k ↦ ?_⟩
  · rw [oct_eq_sum_octBasis p, map_sum]
    simp only [octSMulRight_smul_right, inner_sum, real_inner_smul_right]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hk : ⟪x, z ◃ octBasis k⟫_ℝ = 0 := by rw [real_inner_comm]; exact h k
    rw [hk, mul_zero]
  · rw [real_inner_comm]; exact h (octBasis k)

/-- Theorem 9.1(4b) (`251103Oselfadjoint.tex:1706`, `\label{thm:projection-properties}`):
for any unit slice paravector `z ∈ sliceCone H` (`‖z‖ = 1`), the range of `sliceProj z hz` equals
`{y : H | ∃ p : DivisionOctonionReal, y = z ◃ p}`. -/
theorem sliceProj_range_eq {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1) :
    (LinearMap.range (sliceProj z hz : H →ₗ[ℝ] H) : Set H) =
      {y : H | ∃ p : DivisionOctonionReal, y = z ◃ p} := by
  ext y
  rw [SetLike.mem_coe, LinearMap.mem_range]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨octInner z x, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨z ◃ p, sliceProj_apply_octSMulRight hz hn p⟩

/-- Equation (10.1) (`251103Oselfadjoint.tex:1919-1921`, `\label{eq:projection_orthogonality}`):
for any two octonionically orthogonal slice paravectors `z₁, z₂ ∈ sliceCone H`
(`octInner z₂ z₁ = 0`), their slice projections satisfy `P_{z₂} ⊚ P_{z₁} = 0`. -/
theorem sliceProj_regComp_of_octInner_eq_zero {z₁ z₂ : H}
    (hz₁ : z₁ ∈ sliceCone H) (hz₂ : z₂ ∈ sliceCone H) (horth : octInner z₂ z₁ = 0) :
    (sliceProj z₂ hz₂).regComp (sliceProj z₁ hz₁) = 0 := by
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun u hu ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu,
    sliceProj_apply, sliceProj_apply, ContinuousRightParaLinearMap.zero_apply]
  have hassoc : octInnerAssoc (octInner z₁ u) z₂ z₁ = 0 :=
    octInnerAssoc_eq_zero_of_mem_sliceCone_ortho hz₂ hz₁ horth (octInner z₁ u)
  rw [octInner_octSMulRight_right, hassoc, horth, zero_mul, sub_zero, octSMulRight_zero_right]

/-- Symmetric-orthogonality form `⟨z₁, z₂⟩ = 0 → P_{z₂} ⊚ P_{z₁} = 0`. -/
theorem sliceProj_regComp_orthogonal {z₁ z₂ : H}
    (hz₁ : z₁ ∈ sliceCone H) (hz₂ : z₂ ∈ sliceCone H) (horth : octInner z₁ z₂ = 0) :
    (sliceProj z₂ hz₂).regComp (sliceProj z₁ hz₁) = 0 :=
  sliceProj_regComp_of_octInner_eq_zero hz₁ hz₂ (by rw [octInner_symm, horth, star_zero])

end SliceProjectionDef

/-! ### Theorem 9.1(2): Self-Adjointness & `IsStarProjection` -/

section Theorem91

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H] [CompleteSpace H]

/-- Theorem 9.1(2) (`251103Oselfadjoint.tex:1704`, `\label{thm:projection-properties}`):
every slice projection `sliceProj z hz` is para-linear self-adjoint (`(P_z)^* = P_z`). -/
theorem isParaSelfAdjoint_sliceProj (z : H) (hz : z ∈ sliceCone H) :
    IsParaSelfAdjoint (sliceProj z hz) := by
  rw [isParaSelfAdjoint_iff_real_inner_eq]
  intro x y
  rw [sliceProj_apply, sliceProj_apply, real_inner_octSMulRight, real_inner_eq_octRe,
    real_inner_eq_octRe, octRe_octInner_octSMulRight, octRe_octInner_octSMulRight]
  calc octRe (octInner z y * star (octInner z x))
      = octRe (star (octInner z y * star (octInner z x))) := (octRe_star _).symm
    _ = octRe (octInner z x * star (octInner z y)) := by rw [star_mul, star_star]
    _ = octRe (star (octInner z y) * octInner z x) := octRe_mul_comm _ _
    _ = octRe (octInner y z * octInner z x) := by rw [star_octInner]
    _ = octRe (star (octInner y z * octInner z x)) := (octRe_star _).symm
    _ = octRe (star (octInner z x) * star (octInner y z)) := by rw [star_mul]
    _ = octRe (octInner x z * octInner z y) := by rw [star_octInner, star_octInner]

@[simp] theorem sliceProj_adjoint (z : H) (hz : z ∈ sliceCone H) :
    (sliceProj z hz).adjoint = sliceProj z hz :=
  (isParaSelfAdjoint_sliceProj z hz).adjoint_eq

/-- A unit slice projection `sliceProj z hz` (`‖z‖ = 1`) is a star projection in Mathlib's
`IsStarProjection` sense. -/
theorem isStarProjection_sliceProj {z : H} (hz : z ∈ sliceCone H) (hn : ‖z‖ = 1) :
    IsStarProjection (sliceProj z hz).toContinuousLinearMap := by
  rw [ContinuousLinearMap.isStarProjection_iff_isIdempotentElem_and_isStarNormal]
  have hid : IsIdempotentElem (sliceProj z hz).toContinuousLinearMap := by
    rw [isIdempotentElem_iff]
    ext x
    change sliceProj z hz (sliceProj z hz x) = sliceProj z hz x
    rw [sliceProj_apply]
    exact sliceProj_apply_octSMulRight hz hn (octInner z x)
  have hsa : IsSelfAdjoint (sliceProj z hz).toContinuousLinearMap :=
    isParaSelfAdjoint_iff_isSelfAdjoint.mp (isParaSelfAdjoint_sliceProj z hz)
  exact ⟨hid, hsa.isStarNormal⟩

end Theorem91

/-! ### Remark 9.2: Necessity of the Slice Condition `z ∈ sliceCone H` -/

section Remark92

private theorem not_mem_sliceCone_e1_e2 :
    (WithLp.toLp 2 ![octBasis 1, octBasis 2] : EuclideanOctSpace 2) ∉
      sliceCone (EuclideanOctSpace 2) := by
  intro hz
  rcases mem_sliceCone_iff.mp hz with ⟨J, hJ, hzJ⟩
  rcases mem_unitImaginarySphere_iff.mp hJ with ⟨hJ_re, hJ_norm⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hzJ with ⟨u, hu, v, hv, heq⟩
  have hz0 := congr_arg (fun w : EuclideanOctSpace 2 ↦ w 0) heq
  have hz1 := congr_arg (fun w : EuclideanOctSpace 2 ↦ w 1) heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, WithLp.ofLp_add, Pi.add_apply,
    piLp2_octSMulRight_apply] at hz0 hz1
  obtain ⟨r0, hr0⟩ := mem_reSubmodule_oct_iff_exists_smul_one.mp
    (piLp2_mem_reSubmodule_iff.mp hu 0)
  obtain ⟨s0, hs0⟩ := mem_reSubmodule_oct_iff_exists_smul_one.mp
    (piLp2_mem_reSubmodule_iff.mp hv 0)
  obtain ⟨r1, hr1⟩ := mem_reSubmodule_oct_iff_exists_smul_one.mp
    (piLp2_mem_reSubmodule_iff.mp hu 1)
  obtain ⟨s1, hs1⟩ := mem_reSubmodule_oct_iff_exists_smul_one.mp
    (piLp2_mem_reSubmodule_iff.mp hv 1)
  rw [hr0, hs0, smul_mul_assoc, one_mul] at hz0
  rw [hr1, hs1, smul_mul_assoc, one_mul] at hz1
  have hre0 := congr_arg octRe hz0
  have he1_re : octRe (octBasis 1) = 0 := octRe_octBasis_succ 0
  rw [he1_re, map_add, octRe_smul_one, map_smul, hJ_re, smul_zero, add_zero] at hre0
  have hre1 := congr_arg octRe hz1
  have he2_re : octRe (octBasis 2) = 0 := octRe_octBasis_succ 1
  rw [he2_re, map_add, octRe_smul_one, map_smul, hJ_re, smul_zero, add_zero] at hre1
  rw [← hre0, zero_smul, zero_add] at hz0
  rw [← hre1, zero_smul, zero_add] at hz1
  have hs0_ne : s0 ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz0
    have hn := congr_arg norm hz0
    rw [norm_octBasis, norm_zero] at hn
    exact one_ne_zero hn
  have hJ_e1 : J = s0⁻¹ • octBasis 1 := by
    rw [hz0, smul_smul, inv_mul_cancel₀ hs0_ne, one_smul]
  have hs1_ne : s1 ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hz1
    have hn := congr_arg norm hz1
    rw [norm_octBasis, norm_zero] at hn
    exact one_ne_zero hn
  have hJ_e2 : J = s1⁻¹ • octBasis 2 := by
    rw [hz1, smul_smul, inv_mul_cancel₀ hs1_ne, one_smul]
  have heq12 : s0⁻¹ • octBasis 1 = s1⁻¹ • octBasis 2 := hJ_e1.symm.trans hJ_e2
  have hin := congr_arg (fun q : DivisionOctonionReal ↦ ⟪octBasis 1, q⟫_ℝ) heq12
  rw [real_inner_smul_right, real_inner_smul_right, inner_octBasis 1 1, inner_octBasis 1 2] at hin
  simp only [↓reduceIte, mul_one, Fin.reduceEq, mul_zero] at hin
  exact (inv_ne_zero hs0_ne) hin

/-- Remark 9.2 (`251103Oselfadjoint.tex:1754-1757`, `\label{rem:necessity-slice-condition}`):
for `z = (e₁, e₂) ∈ EuclideanOctSpace 2`, `z ∉ sliceCone (EuclideanOctSpace 2)` and the operator
`x ↦ z ◃ ⟨z, x⟩` fails right para-linearity (witnessed at `x = (e₄, 0)` and `p = e₇`). -/
theorem sliceProj_necessity_counterexample :
    let z : EuclideanOctSpace 2 := WithLp.toLp 2 ![octBasis 1, octBasis 2]
    z ∉ sliceCone (EuclideanOctSpace 2) ∧ ¬ IsRightParaLinear (sliceProjRaw z) := by
  intro z
  refine ⟨not_mem_sliceCone_e1_e2, ?_⟩
  rw [isRightParaLinear_iff]
  intro hpara
  have he1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  rcases octBasis_mul_fano with ⟨f123, f145, _, _, f257, f347, _⟩
  have h47 : octBasis 4 * octBasis 7 = octBasis 3 := by
    simpa using (octBasis_fano_line_rels (i := 2) (j := 3) (k := 6) f347).2.2.2.2
  have h13 : octBasis 1 * octBasis 3 = -octBasis 2 := by
    simpa using (octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) f123).2.1
  have h7sq : octBasis 7 * octBasis 7 = -1 := octBasis_succ_sq 6
  have h2sq : octBasis 2 * octBasis 2 = -1 := octBasis_succ_sq 1
  have hval := hpara (octBasis 7) (WithLp.toLp 2 ![octBasis 4, 0])
  have hc1 := congr_arg (fun w : EuclideanOctSpace 2 ↦ w 1) hval
  simp only [WithLp.ofLp_zero, Pi.zero_apply, secondRightAssoc_def, sliceProjRaw_apply,
    piLp2_octSMulRight_apply, octInner_piLp2_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zero, add_zero] at hc1
  have hw_reProj : ∀ (w : EuclideanOctSpace 2) (i : Fin 2),
      reProj w i = octRe (w i) • (1 : DivisionOctonionReal) := fun w i ↦ by
    have hw : reProj w i = reProj (w i) := by
      rw [reProj_eq_formula w, reProj_eq_formula (w i), WithLp.ofLp_sub, Pi.sub_apply,
        WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_smul, Pi.smul_apply, WithLp.ofLp_sum,
        Finset.sum_apply]
      refine congr_arg₂ _ rfl (congr_arg _ (Finset.sum_congr rfl fun _ _ ↦ ?_))
      rw [piLp2_octSMulRight_apply, piLp2_octSMulLeft_apply, octSMulRight_oct_apply,
        octSMulLeft_oct_apply]
    rw [hw, reProj_oct_eq]
  rw [hw_reProj] at hc1
  have hz0 : z 0 = octBasis 1 := by rfl
  have hz1 : z 1 = octBasis 2 := by rfl
  simp only [WithLp.ofLp_sub, Pi.sub_apply, piLp2_octSMulRight_apply] at hc1
  rw [hz0, hz1, zero_mul, mul_zero, add_zero, he1, neg_mul, f145, mul_neg, neg_mul, f257,
    h7sq, h47, neg_mul, h13, mul_neg, mul_neg, h2sq, neg_neg] at hc1
  have hre0 := congr_arg octRe hc1
  rw [octRe_smul_one, map_sub, map_neg, octRe_one, map_zero] at hre0
  norm_num at hre0

end Remark92

/-! ### Subsection 9.2: Theorem 9.3 (Eigenprojection Commutation) -/

section Theorem93

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H]

/-- Auxiliary associator identity for `z ∈ sliceCone H` and any `T ∈ ContinuousRightParaLinearMap`:
for any `q ∈ span ℝ {1, J}` with `z = u + v ◃ J`, `B_q(T, z) = 0`. -/
private theorem secondRightAssoc_slice_eq_zero (T : ContinuousRightParaLinearMap H H)
    {u v : H} (hu : u ∈ reSubmodule H) (hv : v ∈ reSubmodule H)
    {J q : DivisionOctonionReal}
    (hq : q ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal)) :
    secondRightAssoc q T.toContinuousLinearMap.toLinearMap (u + v ◃ J) = 0 := by
  have hq_decomp : ∃ a b : ℝ, q = a • (1 : DivisionOctonionReal) + b • J := by
    refine Submodule.span_induction ?_ ⟨0, 0, by simp⟩ ?_ ?_ hq
    · intro x hx
      rcases Set.mem_insert_iff.mp hx with rfl | hxJ
      · exact ⟨1, 0, by simp⟩
      · rw [Set.mem_singleton_iff.mp hxJ]; exact ⟨0, 1, by simp⟩
    · rintro _ _ _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
      refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩; rw [add_smul, add_smul]; abel
    · rintro r _ _ ⟨a, b, rfl⟩
      refine ⟨r * a, r * b, ?_⟩; rw [smul_add, mul_smul, mul_smul]
  rcases hq_decomp with ⟨a, b, rfl⟩
  rw [secondRightAssoc_add_left, secondRightAssoc_smul_left, secondRightAssoc_one, smul_zero,
    zero_add, secondRightAssoc_smul_left, secondRightAssoc_add_arg,
    ← T.toLinearMap_toRightParaLinearMap,
    T.toRightParaLinearMap.secondRightAssoc_eq_zero_of_mem_reSubmodule hu J, zero_add]
  have hB : secondRightAssoc J T.toRightParaLinearMap.toLinearMap (v ◃ J) = 0 := by
    rw [T.toRightParaLinearMap.secondRightAssoc_eq_sum J (v ◃ J)]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [rightAssoc_def, sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J J),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv (J * J) (octBasis i.succ)),
      sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J (J * octBasis i.succ)),
      ← octSMulRight_sub_right, ← associator_apply, CayleyDickson.associator_self_left,
      octSMulRight_zero_right, map_zero, map_zero, octSMulRight_zero_left]
  rw [hB, smul_zero]

section Theorem93Complete

variable [PreHilbertRightOctModule H] [CompleteSpace H]

/-- Theorem 9.3 (`251103Oselfadjoint.tex:1763-1789`, `\label{thm:projection-commutation}`):
for a para-linear self-adjoint operator `T` and a strong eigenpair `(z, μ)` of `T`
(`hz_cone := hz.mem_sliceCone`), `T ⊚ P_z = P_z ◃ μ`. -/
theorem IsParaSelfAdjoint.regComp_sliceProj_eq {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z : H} {μ : DivisionOctonionReal}
    (hz : IsStrongEigenpair T z μ) :
    T.regComp (sliceProj z hz.mem_sliceCone) = sliceProj z hz.mem_sliceCone ◃ μ := by
  rcases mem_sliceCone_iff.mp hz.mem_sliceCone with ⟨J, hJ, hzJ⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hzJ with ⟨u, hu, v, hv, hzu⟩
  rcases exists_real_of_isStrongEigenpair hT hz with ⟨r, hμ_eq, hTz⟩
  refine ContinuousRightParaLinearMap.ext_reSubmodule fun x hx ↦ ?_
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule T _ hx,
    ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ _ hx,
    sliceProj_apply, hμ_eq, octSMulRight_smul_one]
  have hzx : octInner z x ∈ Submodule.span ℝ ({1, J} : Set DivisionOctonionReal) := by
    rw [hzu, map_add octInner, LinearMap.add_apply, octInner_eq_real_inner_smul_one hu hx,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hx v J,
      octInner_eq_real_inner_smul_one hv hx, star_eq_neg_of_mem_unitImaginarySphere hJ,
      mul_smul_comm, mul_one, smul_neg]
    exact add_mem
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (neg_mem (Submodule.smul_mem _ _
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))))
  have hsec := hzu ▸ secondRightAssoc_slice_eq_zero T hu hv hzx
  rw [secondRightAssoc_def, ContinuousLinearMap.coe_coe,
    ContinuousRightParaLinearMap.coe_toContinuousLinearMap_apply] at hsec
  have hsec_eq : T ((u + v ◃ J) ◃ octInner (u + v ◃ J) x) =
      T (u + v ◃ J) ◃ octInner (u + v ◃ J) x := (sub_eq_zero.mp hsec).symm
  rw [← hzu] at hsec_eq
  rw [hsec_eq, hTz, octSMulRight_smul_left]

/-- Scalar-multiple form of Theorem 9.3: `T ⊚ P_z = octRe μ • P_z`. -/
theorem IsParaSelfAdjoint.regComp_sliceProj_eq_smul {T : ContinuousRightParaLinearMap H H}
    (hT : IsParaSelfAdjoint T) {z : H} {μ : DivisionOctonionReal}
    (hz : IsStrongEigenpair T z μ) :
    T.regComp (sliceProj z hz.mem_sliceCone) = octRe μ • sliceProj z hz.mem_sliceCone := by
  rw [hT.regComp_sliceProj_eq hz]
  have hμ := (strongEigenvalue_eq_octRe_smul_one hT hz).1
  ext x
  rw [ContinuousRightParaLinearMap.octSMulRight_apply]
  have hsec : ∀ p : DivisionOctonionReal, p = octRe μ • (1 : DivisionOctonionReal) →
      secondRightAssoc p (sliceProj z hz.mem_sliceCone).toContinuousLinearMap.toLinearMap x =
        0 := by
    rintro p rfl
    rw [secondRightAssoc_smul_left, secondRightAssoc_one, smul_zero]
  rw [hsec μ hμ, sub_zero, ContinuousRightParaLinearMap.smul_apply]
  have hleft : ∀ p : DivisionOctonionReal, p = octRe μ • (1 : DivisionOctonionReal) →
      sliceProj z hz.mem_sliceCone (p ▹ x) = octRe μ • sliceProj z hz.mem_sliceCone x := by
    rintro p rfl
    rw [octSMulLeft_smul_one, map_smul]
  exact hleft μ hμ

end Theorem93Complete

section Theorem93SliceAssoc

variable [PreHilbertRightOctModule H]

/-- For `z ∈ sliceCone H`, `x ∈ reSubmodule H`, and `p : DivisionOctonionReal`,
`rightAssoc z (octInner z x) p = 0`. -/
theorem rightAssoc_sliceCone_octInner_reSubmodule {z x : H}
    (hz : z ∈ sliceCone H) (hx : x ∈ reSubmodule H) (p : DivisionOctonionReal) :
    rightAssoc z (octInner z x) p = 0 := by
  rcases mem_sliceCone_iff.mp hz with ⟨J, hJ, hzJ⟩
  rcases mem_sliceSubspace_iff_octSMulRight.mp hzJ with ⟨u, hu, v, hv, rfl⟩
  have hin : octInner (u + v ◃ J) x =
      ⟪u, x⟫_ℝ • (1 : DivisionOctonionReal) - ⟪v, x⟫_ℝ • J := by
    rw [map_add octInner, LinearMap.add_apply, octInner_eq_real_inner_smul_one hu hx,
      octInner_octSMulRight_left_of_mem_reSubmodule_right hx v J,
      octInner_eq_real_inner_smul_one hv hx, star_eq_neg_of_mem_unitImaginarySphere hJ,
      mul_smul_comm, mul_one, smul_neg, sub_eq_add_neg]
  set a := ⟪u, x⟫_ℝ • (1 : DivisionOctonionReal) - ⟪v, x⟫_ℝ • J
  have ha : associator J a p = 0 := by
    dsimp only [a]
    simp only [associator_apply, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      ← CayleyDickson.left_alternative]
    abel
  rw [hin, rightAssoc_def, octSMulRight_add_left, octSMulRight_add_left, octSMulRight_add_left,
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hu a p),
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J a),
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv (J * a) p),
    sub_eq_zero.mp (rightAssoc_eq_zero_of_mem_reSubmodule hv J (a * p))]
  calc (u ◃ (a * p) + v ◃ ((J * a) * p)) - (u ◃ (a * p) + v ◃ (J * (a * p)))
      = v ◃ (J * a * p) - v ◃ (J * (a * p)) := by abel
    _ = v ◃ associator J a p := by rw [← octSMulRight_sub_right, ← associator_apply]
    _ = 0 := by rw [ha, octSMulRight_zero_right]

end Theorem93SliceAssoc

end Theorem93

section FamilyOrthogonality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [OctBimodule H] [PreHilbertRightOctModule H]

/-- For `z ∈ sliceCone H`, `x ∈ reSubmodule H`, and `p : DivisionOctonionReal`,
`(sliceProj z hz ◃ p) x = z ◃ (octInner z x * p)`. -/
theorem sliceProj_octSMulRight_apply_of_mem_reSubmodule {z x : H}
    (hz : z ∈ sliceCone H) (hx : x ∈ reSubmodule H) (p : DivisionOctonionReal) :
    (sliceProj z hz ◃ p) x = z ◃ (octInner z x * p) := by
  rw [ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ _ hx,
    sliceProj_apply, ← zero_add (z ◃ (octInner z x * p)),
    ← rightAssoc_sliceCone_octInner_reSubmodule hz hx p, rightAssoc_def, sub_add_cancel]

/-- For any weak associative orthonormal family `v : ι → H` in `sliceCone H`,
`P_{v j} ⊚ P_{v i}` equals `P_{v i}` when `i = j` and `0` when `i ≠ j`. -/
theorem sliceProj_regComp_weakAssocOrthonormal {ι : Type*} [DecidableEq ι] {v : ι → H}
    (hv : IsWeakAssocOrthonormal v) (hslice : ∀ i, v i ∈ sliceCone H) (i j : ι) :
    (sliceProj (v j) (hslice j)).regComp (sliceProj (v i) (hslice i)) =
      if i = j then sliceProj (v i) (hslice i) else 0 := by
  split_ifs with h
  · subst h
    exact sliceProj_regComp_self (hslice i) (hv.isOctOrthonormal.norm_eq_one i)
  · exact sliceProj_regComp_orthogonal (hslice i) (hslice j)
      (hv.isOctOrthonormal.octInner_eq_zero h)

end FamilyOrthogonality

end Papers.arxiv_2512_04707
