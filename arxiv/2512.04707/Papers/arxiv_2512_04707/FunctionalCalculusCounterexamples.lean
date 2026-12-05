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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2512_04707.FunctionalCalculusUniqueness
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Functional Calculus Counterexamples and Section 11 Errata

This module formalizes Subsection 11.5 (Remark 11.4) non-associative counterexamples and Errata
#10–#11 of Qinghai Huo, Guangbin Ren, and Irene Sabadini, *Octonionic Para-linear Self-Adjoint
Operators and Spectral Decomposition* (`arXiv:2512.04707v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.04707».rightFuncCalc_not_homomorphism_witness`: Remark 11.4(1) witness
  showing that `Φ(f * g) ≠ Φ(f) ⊚ Φ(g)` in general (multiplicativity holds only after `reProj`).
- `Papers.«arxiv-2512.04707».leftFuncCalc_non_commuting_without_reProj_witness`: Remark 11.4(1) /
  Theorem 11.2(3) sharpness witness showing that for `f ∈ Re ℛ` and `g ∈ ℛ`, neither
  `Ψ(f * g) = Ψ(f) ⊚ Ψ(g)` nor `Ψ(f) ⊚ Ψ(g) = Ψ(g) ⊚ Ψ(f)` holds without `reProj`.
- `Papers.«arxiv-2512.04707».rightFuncCalc_ne_leftFuncCalc_witness`: Remark 11.4(2) witness
  showing `Φ(f) ≠ Ψ(f)`.
- `Papers.«arxiv-2512.04707».rightFuncCalc_norm_gt_witness`: Remark 11.4(3) witness showing
  `‖f‖ < ‖Φ(f)‖` strictly, explaining why the non-associative factor `8` cannot be reduced to `1`.
- `Papers.«arxiv-2512.04707».not_hasSum_sliceProj_opNorm_kerProj`: **Erratum #10** witness on
  `lp (fun _ : ℕ ↦ 𝕆) 2` showing that `∑ P_{z_α}` fails to converge unconditionally in operator
  norm when `dim H = ∞` (its convergence in Subsection 11.2 is strong/pointwise).
- `Papers.«arxiv-2512.04707».indicator_zero_not_approx_by_polynomial`: **Erratum #11** witness on
  `σ(T) = insert 0 {(n + 1)⁻¹}` showing that discontinuous bounded functions `f ∈ ℛ` cannot be
  uniformly approximated by real polynomials, justifying the eigenspace projection proof of
  Theorem 11.3 in `FunctionalCalculusUniqueness.lean`.

## Source correspondence (`arXiv:2512.04707v1`)

- Subsection 11.5 (`251103Oselfadjoint.tex:2115-2124`, `\label{subsec:discussion}`):
  `rightFuncCalc_not_homomorphism_witness`, `leftFuncCalc_non_commuting_without_reProj_witness`,
  `rightFuncCalc_ne_leftFuncCalc_witness`, `rightFuncCalc_norm_gt_witness`.

## Source discrepancies (`arXiv:2512.04707v1`)

- **Erratum #10 (`251103Oselfadjoint.tex:1965,1974`)**:
  `not_hasSum_sliceProj_opNorm_kerProj` shows that the infinite series for `P_0` and `Φ(f)`
  converge strongly (pointwise in `H`) rather than unconditionally in operator norm.
- **Erratum #11 (`251103Oselfadjoint.tex:2101`)**:
  `indicator_zero_not_approx_by_polynomial` shows that Stone–Weierstrass polynomial approximation
  applies only to `C(σ(T), 𝕆)`, whereas Theorem 11.3 holds for all `f ∈ ℛ` via orthogonal
  spectral eigenspace projections.
-/

public section

namespace Papers.arxiv_2512_04707

open Filter TauCeti
open scoped InnerProductSpace Polynomial Topology

/-! ### Subsection 11.5 (Remark 11.4): Concrete Witnesses on `EuclideanOctSpace 2` -/

section Remark114Witnesses

/-- First basis vector `z₀ = (√2)⁻¹ (1, e₁)` (`λ = 1`) for the `EuclideanOctSpace 2`
Remark 11.4 spectral counterexamples. -/
noncomputable def cexZPos : Unit → EuclideanOctSpace 2 :=
  fun _ ↦ ((√(2 : ℝ))⁻¹ : ℝ) • WithLp.toLp 2 ![(1 : DivisionOctonionReal), octBasis 1]

/-- Kernel basis vector `z_ker = (√2)⁻¹ (1, -e₁)` (`λ = 0`) orthogonal to `cexZPos`. -/
noncomputable def cexZKer : Unit → EuclideanOctSpace 2 :=
  fun _ ↦ ((√(2 : ℝ))⁻¹ : ℝ) • WithLp.toLp 2 ![(1 : DivisionOctonionReal), -octBasis 1]

/-- Eigenvalue map `cexLam () = 1` on `Unit` paired with `cexZPos`. -/
def cexLam : Unit → ℝ := fun _ ↦ 1

theorem cexZPos_mem_sliceCone : ∀ i : Unit, cexZPos i ∈ sliceCone (EuclideanOctSpace 2) := by
  intro _
  have h1 : (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] : EuclideanOctSpace 2) ∈
      reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _
  have h2 : (WithLp.toLp 2 ![(0 : DivisionOctonionReal), 1] : EuclideanOctSpace 2) ∈
      reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact zero_mem _
      · exact one_mem_reSubmodule_oct
  have hJ : octBasis 1 ∈ unitImaginarySphere := octBasis_succ_mem_unitImaginarySphere 0
  have hsplit : cexZPos () =
      ((√(2 : ℝ))⁻¹ : ℝ) • (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] : EuclideanOctSpace 2) +
        (((√(2 : ℝ))⁻¹ : ℝ) •
          (WithLp.toLp 2 ![(0 : DivisionOctonionReal), 1] : EuclideanOctSpace 2)) ◃
          octBasis 1 := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> simp [cexZPos, piLp2_octSMulRight_apply]
  rw [hsplit]
  exact add_octSMulRight_mem_sliceCone (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2) hJ

theorem cexZKer_mem_sliceCone : ∀ α : Unit, cexZKer α ∈ sliceCone (EuclideanOctSpace 2) := by
  intro _
  have h1 : (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] : EuclideanOctSpace 2) ∈
      reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _
  have h2 : (WithLp.toLp 2 ![(0 : DivisionOctonionReal), -1] : EuclideanOctSpace 2) ∈
      reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact zero_mem _
      · exact Submodule.neg_mem _ one_mem_reSubmodule_oct
  have hJ : octBasis 1 ∈ unitImaginarySphere := octBasis_succ_mem_unitImaginarySphere 0
  have hsplit : cexZKer () =
      ((√(2 : ℝ))⁻¹ : ℝ) • (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] : EuclideanOctSpace 2) +
        (((√(2 : ℝ))⁻¹ : ℝ) •
          (WithLp.toLp 2 ![(0 : DivisionOctonionReal), -1] : EuclideanOctSpace 2)) ◃
          octBasis 1 := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> simp [cexZKer, piLp2_octSMulRight_apply, smul_neg]
  rw [hsplit]
  exact add_octSMulRight_mem_sliceCone (Submodule.smul_mem _ _ h1) (Submodule.smul_mem _ _ h2) hJ

private theorem cex_half_inv_sqrt_two : ((√(2 : ℝ))⁻¹ : ℝ) * (√(2 : ℝ))⁻¹ = 2⁻¹ := by
  have hsq : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [mul_inv_cancel₀ (by positivity : √(2 : ℝ) ≠ 0)]

private theorem cex_norm_zPos : ‖cexZPos ()‖ = 1 := by
  rw [norm_eq_sqrt_octRe_octInner, octInner_piLp2_apply, Fin.sum_univ_two]
  have he1 : star (octBasis 1) * octBasis 1 = 1 := by
    have hs : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
    have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
    rw [hs, neg_mul, hsq, neg_neg]
  have hterm0 : (cexZPos ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hterm1 : (cexZPos ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • octBasis 1 := rfl
  rw [hterm0, hterm1, CayleyDickson.star_smul, CayleyDickson.star_smul,
    smul_mul_smul_comm, smul_mul_smul_comm, star_one, one_mul, he1, cex_half_inv_sqrt_two,
    ← two_smul ℝ, smul_smul]
  norm_num [map_add, map_smul, octRe_one]

private theorem cex_norm_zKer : ‖cexZKer ()‖ = 1 := by
  rw [norm_eq_sqrt_octRe_octInner, octInner_piLp2_apply, Fin.sum_univ_two]
  have he1 : star (-octBasis 1) * (-octBasis 1) = 1 := by
    have hs : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
    have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
    rw [star_neg, neg_mul_neg, hs, neg_mul, hsq, neg_neg]
  have hterm0 : (cexZKer ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hterm1 : (cexZKer ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • (-octBasis 1) := rfl
  rw [hterm0, hterm1, CayleyDickson.star_smul, CayleyDickson.star_smul,
    smul_mul_smul_comm, smul_mul_smul_comm, star_one, one_mul, he1, cex_half_inv_sqrt_two,
    ← two_smul ℝ, smul_smul]
  norm_num [map_add, map_smul, octRe_one]

private theorem cex_octInner_zPos_zKer : octInner (cexZPos ()) (cexZKer ()) = 0 := by
  rw [octInner_piLp2_apply, Fin.sum_univ_two]
  have he1 : star (octBasis 1) * (-octBasis 1) = -1 := by
    have hs : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
    have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
    rw [hs, neg_mul_neg, hsq]
  have hp0 : (cexZPos ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hp1 : (cexZPos ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • octBasis 1 := rfl
  have hk0 : (cexZKer ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hk1 : (cexZKer ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • (-octBasis 1) := rfl
  rw [hp0, hp1, hk0, hk1, CayleyDickson.star_smul, CayleyDickson.star_smul,
    smul_mul_smul_comm, smul_mul_smul_comm, star_one, one_mul, he1, smul_neg, add_neg_cancel]

private theorem cex_octInner_zKer_zPos : octInner (cexZKer ()) (cexZPos ()) = 0 := by
  rw [octInner_symm, cex_octInner_zPos_zKer, star_zero]

private theorem cex_zPos_sliceProj_apply (x : EuclideanOctSpace 2) :
    sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) x =
      (2⁻¹ : ℝ) • WithLp.toLp 2
        ![x 0 - octBasis 1 * x 1, octBasis 1 * x 0 + x 1] := by
  have he1_sq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  have he1_star : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  have hp0 : (cexZPos ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hp1 : (cexZPos ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • octBasis 1 := rfl
  have hinn : octInner (cexZPos ()) x =
      ((√(2 : ℝ))⁻¹ : ℝ) • (x 0 - octBasis 1 * x 1) := by
    rw [octInner_piLp2_apply, Fin.sum_univ_two, hp0, hp1, CayleyDickson.star_smul,
      CayleyDickson.star_smul, star_one, he1_star, smul_mul_assoc, smul_mul_assoc, one_mul,
      neg_mul, ← smul_add, ← sub_eq_add_neg]
  rw [sliceProj_apply, hinn]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · rw [Fin.zero_eta, piLp2_octSMulRight_apply, hp0, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.toLp_ofLp]
    simp only [smul_mul_smul_comm, one_mul, Matrix.cons_val_zero, cex_half_inv_sqrt_two]
  · rw [Fin.mk_one, piLp2_octSMulRight_apply, hp1, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.toLp_ofLp]
    rw [smul_mul_smul_comm, mul_sub, ← CayleyDickson.left_alternative, he1_sq, neg_mul, one_mul,
      sub_neg_eq_add, cex_half_inv_sqrt_two]
    simp [Matrix.cons_val_one]

private theorem cex_zKer_sliceProj_apply (x : EuclideanOctSpace 2) :
    sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) x =
      (2⁻¹ : ℝ) • WithLp.toLp 2
        ![x 0 + octBasis 1 * x 1, -octBasis 1 * x 0 + x 1] := by
  have he1_sq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  have he1_star : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  have hk0 : (cexZKer ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hk1 : (cexZKer ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • (-octBasis 1) := rfl
  have hinn : octInner (cexZKer ()) x =
      ((√(2 : ℝ))⁻¹ : ℝ) • (x 0 + octBasis 1 * x 1) := by
    rw [octInner_piLp2_apply, Fin.sum_univ_two, hk0, hk1, CayleyDickson.star_smul,
      CayleyDickson.star_smul, star_one, star_neg, he1_star, neg_neg, smul_mul_assoc,
      smul_mul_assoc, one_mul, ← smul_add]
  rw [sliceProj_apply, hinn]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · rw [Fin.zero_eta, piLp2_octSMulRight_apply, hk0, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.toLp_ofLp]
    simp only [smul_mul_smul_comm, one_mul, Matrix.cons_val_zero, cex_half_inv_sqrt_two]
  · rw [Fin.mk_one, piLp2_octSMulRight_apply, hk1, WithLp.ofLp_smul, Pi.smul_apply,
      WithLp.toLp_ofLp]
    rw [smul_mul_smul_comm, neg_mul, mul_add, ← CayleyDickson.left_alternative, he1_sq,
      neg_mul, one_mul, neg_add, neg_neg, cex_half_inv_sqrt_two]
    simp [Matrix.cons_val_one, neg_mul]

theorem cex_basis_isWeakAssocOrthonormal :
    IsWeakAssocOrthonormal (Sum.elim cexZPos cexZKer) := by
  rw [isWeakAssocOrthonormal_def, isOctOrthonormal_def]
  refine ⟨⟨fun a ↦ ?_, fun a b hab ↦ ?_⟩, fun p a b ↦ ?_⟩
  · cases a with
    | inl i => simpa [Sum.elim] using cex_norm_zPos
    | inr α => simpa [Sum.elim] using cex_norm_zKer
  · cases a with
    | inl i =>
      cases b with
      | inl j => exact absurd (congrArg Sum.inl (Subsingleton.elim i j)) hab
      | inr β => simpa [Sum.elim] using cex_octInner_zPos_zKer
    | inr α =>
      cases b with
      | inl j => simpa [Sum.elim] using cex_octInner_zKer_zPos
      | inr β => exact absurd (congrArg Sum.inr (Subsingleton.elim α β)) hab
  · cases a with
    | inl i =>
      cases b with
      | inl j =>
        rw [Subsingleton.elim i j]
        exact octInnerAssoc_self p (cexZPos j)
      | inr β =>
        exact octInnerAssoc_eq_zero_of_mem_sliceCone_ortho (cexZPos_mem_sliceCone i)
          (cexZKer_mem_sliceCone β) cex_octInner_zPos_zKer p
    | inr α =>
      cases b with
      | inl j =>
        exact octInnerAssoc_eq_zero_of_mem_sliceCone_ortho (cexZKer_mem_sliceCone α)
          (cexZPos_mem_sliceCone j) cex_octInner_zKer_zPos p
      | inr β =>
        rw [Subsingleton.elim α β]
        exact octInnerAssoc_self p (cexZKer β)

theorem cex_basis_isWeakAssocOrthonormalBasis :
    IsWeakAssocOrthonormalBasis (Sum.elim cexZPos cexZKer) := by
  rw [isWeakAssocOrthonormalBasis_iff_forall_octInner_eq_zero]
  refine ⟨cex_basis_isWeakAssocOrthonormal, fun y hy ↦ ?_⟩
  have hy0 : octInner (cexZPos ()) y = 0 := hy (Sum.inl ())
  have hy1 : octInner (cexZKer ()) y = 0 := hy (Sum.inr ())
  have he1_star : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
  have hp0 : (cexZPos ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hp1 : (cexZPos ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • octBasis 1 := rfl
  have hk0 : (cexZKer ()) 0 = ((√(2 : ℝ))⁻¹ : ℝ) • (1 : DivisionOctonionReal) := rfl
  have hk1 : (cexZKer ()) 1 = ((√(2 : ℝ))⁻¹ : ℝ) • (-octBasis 1) := rfl
  rw [octInner_piLp2_apply, Fin.sum_univ_two, hp0, hp1, CayleyDickson.star_smul,
    CayleyDickson.star_smul, star_one, he1_star, smul_mul_assoc, smul_mul_assoc, one_mul,
    neg_mul, ← smul_add] at hy0
  rw [octInner_piLp2_apply, Fin.sum_univ_two, hk0, hk1, CayleyDickson.star_smul,
    CayleyDickson.star_smul, star_one, star_neg, he1_star, neg_neg, smul_mul_assoc,
    smul_mul_assoc, one_mul, ← smul_add] at hy1
  have hsub : y 0 + -(octBasis 1 * y 1) = 0 := by
    have h := congr_arg ((√(2 : ℝ)) • ·) hy0
    rwa [smul_smul, mul_inv_cancel₀ (by positivity : √(2 : ℝ) ≠ 0), one_smul, smul_zero] at h
  have hadd : y 0 + octBasis 1 * y 1 = 0 := by
    have h := congr_arg ((√(2 : ℝ)) • ·) hy1
    rwa [smul_smul, mul_inv_cancel₀ (by positivity : √(2 : ℝ) ≠ 0), one_smul, smul_zero] at h
  have hy0_eq : y 0 = 0 := by
    have hsum := congr_arg₂ (· + ·) hsub hadd
    rw [zero_add] at hsum
    have htwo : y 0 + -(octBasis 1 * y 1) + (y 0 + octBasis 1 * y 1) = (2 : ℝ) • y 0 := by
      rw [two_smul]; abel
    rw [htwo] at hsum
    exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero
  have hy1_mul : octBasis 1 * y 1 = 0 := by
    rw [hy0_eq, zero_add] at hadd
    exact hadd
  have hy1_eq : y 1 = 0 := by
    have h := congr_arg (octBasis 1 * ·) hy1_mul
    have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
    rw [← CayleyDickson.left_alternative, hsq, neg_mul, one_mul, mul_zero, neg_eq_zero] at h
    exact h
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · exact hy0_eq
  · exact hy1_eq

/-- Two-point function on `spectralSet cexLam = {0, 1}` taking value `a₀` at `0` and `a₁` at `1`.
-/
noncomputable def cexFun (a₀ a₁ : DivisionOctonionReal) :
    BoundedOctFun (spectralSet cexLam) :=
  BoundedOctFun.ofFunOn (S := spectralSet cexLam) (fun q ↦ if q = 0 then a₀ else a₁)
    (max ‖a₀‖ ‖a₁‖) fun q _ ↦ by
      split_ifs
      · exact le_max_left _ _
      · exact le_max_right _ _

private theorem cexFun_zero (a₀ a₁ : DivisionOctonionReal) :
    cexFun a₀ a₁ ⟨0, zero_mem_spectralSet cexLam⟩ = a₀ := by
  simp [cexFun]

private theorem cexFun_one (a₀ a₁ : DivisionOctonionReal) :
    cexFun a₀ a₁ ⟨cexLam (), mem_spectralSet_apply cexLam ()⟩ = a₁ := by
  simp [cexFun, cexLam]

private theorem cexKer_isWeakAssocOrthonormal : IsWeakAssocOrthonormal cexZKer := by
  simpa only [Function.comp_def, Sum.elim_inr] using
    cex_basis_isWeakAssocOrthonormal.comp Sum.inr Sum.inr_injective

private theorem cex_rightFuncCalc_apply (a₀ a₁ : DivisionOctonionReal) (x : EuclideanOctSpace 2) :
    rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal (cexFun a₀ a₁) x =
      (sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) ◃ a₀) x +
        (sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) ◃ a₁) x := by
  have hs := hasSum_rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
    cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal (cexFun a₀ a₁) x
  have hk : kerProj cexZKer cexZKer_mem_sliceCone cexKer_isWeakAssocOrthonormal =
      sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) := by
    refine ContinuousRightParaLinearMap.ext fun y ↦ ?_
    rw [kerProj_apply, tsum_fintype, Fintype.sum_unique]
  have hunit := (hasSum_unique (f := fun i : Unit ↦
    (sliceProj (cexZPos i) (cexZPos_mem_sliceCone i) ◃
      cexFun a₀ a₁ ⟨cexLam i, mem_spectralSet_apply cexLam i⟩) x))
  have hterm := hunit.unique hs
  rw [hk, cexFun_zero, cexFun_one] at hterm
  exact (eq_add_of_sub_eq hterm.symm).trans (add_comm _ _)

private theorem cex_rightFuncCalc_apply_of_mem_reSubmodule (a₀ a₁ : DivisionOctonionReal)
    {u : EuclideanOctSpace 2} (hu : u ∈ reSubmodule (EuclideanOctSpace 2)) :
    rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal (cexFun a₀ a₁) u =
      sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) u ◃ a₀ +
        sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) u ◃ a₁ := by
  rw [cex_rightFuncCalc_apply,
    ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ _ hu,
    ContinuousRightParaLinearMap.octSMulRight_apply_of_mem_reSubmodule _ _ hu]

private theorem cex_leftFuncCalc_apply_of_mem_reSubmodule (a₀ a₁ : DivisionOctonionReal)
    {x : EuclideanOctSpace 2} (hx : x ∈ reSubmodule (EuclideanOctSpace 2)) :
    leftFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal (cexFun a₀ a₁) x =
      a₀ ▹ sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) x +
        a₁ ▹ sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) x := by
  have hs := hasSum_leftFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
    cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal (cexFun a₀ a₁) x
  have hk : kerProj cexZKer cexZKer_mem_sliceCone cexKer_isWeakAssocOrthonormal x =
      sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) x := by
    rw [kerProj_apply, tsum_fintype, Fintype.sum_unique]
  have hunit := (hasSum_unique (f := fun i : Unit ↦
    (cexFun a₀ a₁ ⟨cexLam i, mem_spectralSet_apply cexLam i⟩ ▹
      sliceProj (cexZPos i) (cexZPos_mem_sliceCone i)) x))
  have hterm := hunit.unique hs
  rw [ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule _ _ hx,
    ContinuousRightParaLinearMap.octSMulLeft_apply_of_mem_reSubmodule _ _ hx, hk, cexFun_zero,
    cexFun_one] at hterm
  exact (eq_add_of_sub_eq hterm.symm).trans (add_comm _ _)

private theorem cex_rightFuncCalc_eval_u0 (a₁ : DivisionOctonionReal) :
    rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal
      (cexFun 0 a₁) (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]) =
      (2⁻¹ : ℝ) • WithLp.toLp 2 ![a₁, octBasis 1 * a₁] := by
  have hu₀ : (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] : EuclideanOctSpace 2) ∈
      reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _
  rw [cex_rightFuncCalc_apply_of_mem_reSubmodule 0 a₁ hu₀, octSMulRight_zero_right, zero_add,
    cex_zPos_sliceProj_apply]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> simp [piLp2_octSMulRight_apply]

private theorem cex_leftFuncCalc_eval_u0 (a₁ : DivisionOctonionReal) :
    leftFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal
      (cexFun 0 a₁) (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]) =
      (2⁻¹ : ℝ) • WithLp.toLp 2 ![a₁, a₁ * octBasis 1] := by
  have hu₀ : (WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0] : EuclideanOctSpace 2) ∈
      reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _
  rw [cex_leftFuncCalc_apply_of_mem_reSubmodule 0 a₁ hu₀, octSMulLeft_zero_left, zero_add,
    cex_zPos_sliceProj_apply]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k <;> simp [piLp2_octSMulLeft_apply]

/-- Canonical spectral calculus operator on `EuclideanOctSpace 2` used to construct the Remark 11.4
counterexamples (`cexPhi` = `Φ`, `cexPsi` = `Ψ`). -/
noncomputable def cexPhi :
    BoundedOctFun (spectralSet cexLam) →ₗ[ℝ]
      ContinuousRightParaLinearMap (EuclideanOctSpace 2) (EuclideanOctSpace 2) :=
  rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
    cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal

/-- Left functional calculus operator on `EuclideanOctSpace 2` paired with `cexPhi`. -/
noncomputable def cexPsi :
    BoundedOctFun (spectralSet cexLam) →ₗ[ℝ]
      ContinuousRightParaLinearMap (EuclideanOctSpace 2) (EuclideanOctSpace 2) :=
  leftFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
    cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal

private theorem cexPhi_apply (f : BoundedOctFun (spectralSet cexLam)) :
    cexPhi f = rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal f := rfl

private theorem cexPsi_apply (f : BoundedOctFun (spectralSet cexLam)) :
    cexPsi f = leftFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
      cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal f := rfl

private theorem cex_sliceProj_pos_eval_e4_e5 :
    sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ())
        ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5]) =
      (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5] := by
  rw [cex_zPos_sliceProj_apply]
  refine PiLp.ext fun k ↦ ?_
  have h15 : octBasis 1 * octBasis 5 = -octBasis 4 := by
    have hfano := octBasis_fano_line_rels (i := 0) (j := 3) (k := 4) octBasis_mul_fano.2.1
    simpa using hfano.2.1
  have h14 : octBasis 1 * octBasis 4 = octBasis 5 := octBasis_mul_fano.2.1
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_smul_comm, h15, smul_neg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
    norm_num
  · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_smul_comm, h14, ← two_smul ℝ, smul_smul]
    norm_num

private theorem cex_sliceProj_pos_eval_e2_e4_e5 :
    sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ())
        (octBasis 2 ▹ ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5])) = 0 := by
  have h24 : octBasis 2 * octBasis 4 = octBasis 6 := octBasis_mul_fano.2.2.2.1
  have h25 : octBasis 2 * octBasis 5 = octBasis 7 := octBasis_mul_fano.2.2.2.2.1
  have h17 : octBasis 1 * octBasis 7 = octBasis 6 := octBasis_mul_fano.2.2.1
  have h16 : octBasis 1 * octBasis 6 = -octBasis 7 := by
    have hfano := octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) octBasis_mul_fano.2.2.1
    simpa using hfano.2.1
  have hvec : octBasis 2 ▹ ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5]) =
      (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 6, octBasis 7] := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> simp [piLp2_octSMulLeft_apply, h24, h25]
  rw [hvec, cex_zPos_sliceProj_apply]
  refine PiLp.ext fun k ↦ ?_
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_smul_comm, h17, sub_self, smul_zero, PiLp.zero_apply]
  · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_smul_comm, h16]
    rw [smul_neg, neg_add_cancel, smul_zero, PiLp.zero_apply]

/-- **Remark 11.4(1) witness (`251103Oselfadjoint.tex:2120`)**:
on `H = EuclideanOctSpace 2` with orthonormal spectral basis `z₀ = (√2)⁻¹ (1, e₁)` (`λ = 1`) and
`z_ker = (√2)⁻¹ (1, -e₁)` (`λ = 0`), choosing `f(1) = e₂, f(0) = 0` and `g(1) = e₄, g(0) = 0`
yields `Φ(f * g) ≠ Φ(f) ⊚ Φ(g)` (already at `u₀ = (1, 0)` on component `1`, where
`Φ(f * g)(u₀)₁ = -e₇/2 ≠ e₇/2 = (Φ(f) ⊚ Φ(g))(u₀)₁`). Multiplicativity in Theorem 11.2(3)
holds only after taking `reProj`. -/
theorem rightFuncCalc_not_homomorphism_witness :
    let f := cexFun 0 (octBasis 2)
    let g := cexFun 0 (octBasis 4)
    cexPhi (OctAlgebra.octMul f g) ≠ (cexPhi f).regComp (cexPhi g) := by
  intro f g heq
  let u₀ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
  have hu₀ : u₀ ∈ reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _
  have hval := congr_arg (fun T : ContinuousRightParaLinearMap (EuclideanOctSpace 2)
      (EuclideanOctSpace 2) ↦ (T u₀) 1) heq
  rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu₀] at hval
  have hfg : OctAlgebra.octMul f g = cexFun 0 (octBasis 6) := by
    refine lp.ext (funext fun q ↦ ?_)
    rw [BoundedOctFun.coe_octMul]
    dsimp only [f, g, cexFun]
    rw [BoundedOctFun.coe_ofFunOn, BoundedOctFun.coe_ofFunOn, BoundedOctFun.coe_ofFunOn]
    split_ifs
    · simp
    · exact octBasis_mul_fano.2.2.2.1
  have h16 : octBasis 1 * octBasis 6 = -octBasis 7 := by
    have hfano := octBasis_fano_line_rels (i := 0) (j := 6) (k := 5) octBasis_mul_fano.2.2.1
    simpa using hfano.2.1
  have hL : (cexPhi (OctAlgebra.octMul f g) u₀) 1 = (2⁻¹ : ℝ) • (-octBasis 7) := by
    rw [hfg, cexPhi_apply, cex_rightFuncCalc_eval_u0]
    simp [h16]
  have hgu₀ : cexPhi g u₀ = (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5] := by
    rw [cexPhi_apply]
    dsimp only [g]
    rw [cex_rightFuncCalc_eval_u0]
    have h14 : octBasis 1 * octBasis 4 = octBasis 5 := octBasis_mul_fano.2.1
    simp [h14]
  have hR : (cexPhi f (cexPhi g u₀)) 1 = (2⁻¹ : ℝ) • octBasis 7 := by
    rw [hgu₀, cexPhi_apply]
    dsimp only [f]
    rw [cex_rightFuncCalc_apply, octSMulRight_zero_right,
      ContinuousRightParaLinearMap.zero_apply, zero_add,
      ContinuousRightParaLinearMap.octSMulRight_apply, secondRightAssoc_def]
    change (sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ())
        (octBasis 2 ▹ ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5])) -
      (sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ())
          ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5]) ◃ octBasis 2 -
        sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ())
          (((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5]) ◃ octBasis 2))) 1 =
      (2⁻¹ : ℝ) • octBasis 7
    have h42 : octBasis 4 * octBasis 2 = -octBasis 6 := by
      have hfano := octBasis_fano_line_rels (i := 1) (j := 3) (k := 5) octBasis_mul_fano.2.2.2.1
      simpa using hfano.1
    have h52 : octBasis 5 * octBasis 2 = -octBasis 7 := by
      have hfano := octBasis_fano_line_rels (i := 1) (j := 4) (k := 6) octBasis_mul_fano.2.2.2.2.1
      simpa using hfano.1
    have hPz_right :
        sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ())
            (((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5]) ◃ octBasis 2) = 0 := by
      have h17 : octBasis 1 * octBasis 7 = octBasis 6 := octBasis_mul_fano.2.2.1
      have hvec : ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 4, octBasis 5]) ◃ octBasis 2 =
          (2⁻¹ : ℝ) • WithLp.toLp 2 ![-octBasis 6, -octBasis 7] := by
        refine PiLp.ext fun k ↦ ?_
        fin_cases k <;> simp [piLp2_octSMulRight_apply, h42, h52]
      rw [hvec, cex_zPos_sliceProj_apply]
      refine PiLp.ext fun k ↦ ?_
      fin_cases k
      · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_neg, mul_smul_comm, h17, sub_neg_eq_add, smul_neg,
          neg_add_cancel, smul_zero, PiLp.zero_apply]
      · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_neg, mul_smul_comm, h16, neg_neg, smul_neg, add_neg_cancel,
          smul_zero, PiLp.zero_apply]
    rw [cex_sliceProj_pos_eval_e2_e4_e5, cex_sliceProj_pos_eval_e4_e5, hPz_right, sub_zero,
      zero_sub, PiLp.neg_apply, piLp2_octSMulRight_apply, PiLp.smul_apply]
    change -((2⁻¹ : ℝ) • octBasis 5 * octBasis 2) = (2⁻¹ : ℝ) • octBasis 7
    rw [smul_mul_assoc, h52, smul_neg, neg_neg]
  rw [hL, hR] at hval
  have hinner := congr_arg (fun q : DivisionOctonionReal ↦ ⟪octBasis 7, q⟫_ℝ) hval
  simp only [real_inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, norm_octBasis,
    one_pow] at hinner
  norm_num at hinner

/-- **Remark 11.4(1) / Theorem 11.2(3) sharpness witness**:
on `H = EuclideanOctSpace 2`, choosing `f ∈ Re ℛ` (`f(1) = 1, f(0) = 0`) and `g ∈ ℛ`
(`g(1) = e₂, g(0) = 0`), neither `Ψ(f * g) = Ψ(f) ⊚ Ψ(g)` nor `Ψ(f) ⊚ Ψ(g) = Ψ(g) ⊚ Ψ(f)`
holds without `reProj`. -/
theorem leftFuncCalc_non_commuting_without_reProj_witness :
    let f := cexFun 0 (1 : DivisionOctonionReal)
    let g := cexFun 0 (octBasis 2)
    f ∈ reSubmodule (BoundedOctFun (spectralSet cexLam)) ∧
      cexPsi (OctAlgebra.octMul f g) ≠ (cexPsi f).regComp (cexPsi g) ∧
      (cexPsi f).regComp (cexPsi g) ≠ (cexPsi g).regComp (cexPsi f) := by
  intro f g
  have hf_re : f ∈ reSubmodule (BoundedOctFun (spectralSet cexLam)) := by
    rw [BoundedOctFun.mem_reSubmodule_iff]
    intro q
    dsimp only [f, cexFun]
    rw [BoundedOctFun.coe_ofFunOn]
    split_ifs
    · exact zero_mem _
    · exact one_mem_reSubmodule_oct
  let u₀ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
  have hu₀ : u₀ ∈ reSubmodule (EuclideanOctSpace 2) :=
    (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
      fin_cases k
      · exact one_mem_reSubmodule_oct
      · exact zero_mem _
  have hfg : OctAlgebra.octMul f g = g := by
    refine lp.ext (funext fun q ↦ ?_)
    rw [BoundedOctFun.coe_octMul]
    dsimp only [f, g, cexFun]
    rw [BoundedOctFun.coe_ofFunOn, BoundedOctFun.coe_ofFunOn]
    split_ifs <;> simp
  have hgu₀ : cexPsi g u₀ = (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 2, -octBasis 3] := by
    rw [cexPsi_apply]
    dsimp only [g]
    rw [cex_leftFuncCalc_eval_u0]
    have h21 : octBasis 2 * octBasis 1 = -octBasis 3 := by
      have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
      simpa using hfano.1
    simp [h21]
  have hfu₀ :
      cexPsi f u₀ = (2⁻¹ : ℝ) • WithLp.toLp 2 ![(1 : DivisionOctonionReal), octBasis 1] := by
    rw [cexPsi_apply]
    dsimp only [f]
    rw [cex_leftFuncCalc_eval_u0]
    simp
  have hP_gu₀ : ((cexPsi f).regComp (cexPsi g) u₀) = 0 := by
    rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu₀, hgu₀, cexPsi_apply]
    have hfre : f ∈ reSubmodule (BoundedOctFun (spectralSet cexLam)) := hf_re
    have hphi : leftFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
        cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal f =
        rightFuncCalc cexZPos_mem_sliceCone cexLam cexZKer_mem_sliceCone
          cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal f :=
      (rightFuncCalc_eq_leftFuncCalc_of_mem_reSubmodule cexZPos_mem_sliceCone cexLam
        cexZKer_mem_sliceCone cex_basis_isWeakAssocOrthonormalBasis cexKer_isWeakAssocOrthonormal
        hfre).symm
    rw [hphi]
    dsimp only [f]
    rw [cex_rightFuncCalc_apply, octSMulRight_zero_right,
      ContinuousRightParaLinearMap.zero_apply, zero_add, octSMulRight_one]
    have h13 : octBasis 1 * octBasis 3 = -octBasis 2 := by
      have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
      simpa using hfano.2.1
    have h12 : octBasis 1 * octBasis 2 = octBasis 3 := octBasis_mul_fano.1
    rw [cex_zPos_sliceProj_apply]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, mul_smul_comm, h13, neg_neg, sub_self, smul_zero,
        PiLp.zero_apply]
    · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_smul_comm, h12, smul_neg, add_neg_cancel, smul_zero,
        PiLp.zero_apply]
  have hP_gfu₀ : ((cexPsi g).regComp (cexPsi f) u₀) =
      (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 2, -octBasis 3] := by
    rw [ContinuousRightParaLinearMap.regComp_apply_of_mem_reSubmodule _ _ hu₀, hfu₀]
    let e0 : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
    let e1 : EuclideanOctSpace 2 := WithLp.toLp 2 ![0, (1 : DivisionOctonionReal)]
    have he1_re : e1 ∈ reSubmodule (EuclideanOctSpace 2) :=
      (piLp2_mem_reSubmodule_iff).mpr fun k ↦ by
        fin_cases k
        · exact zero_mem _
        · exact one_mem_reSubmodule_oct
    have hdecomp :
        (2⁻¹ : ℝ) • WithLp.toLp 2 ![(1 : DivisionOctonionReal), octBasis 1] =
          (2⁻¹ : ℝ) • (e0 + e1 ◃ octBasis 1) := by
      congr 1
      refine PiLp.ext fun k ↦ ?_
      fin_cases k <;> simp [e0, e1, piLp2_octSMulRight_apply]
    rw [hdecomp, map_smul, map_add]
    have hmap_oct : (cexPsi g) (e1 ◃ octBasis 1) = cexPsi g e1 ◃ octBasis 1 := by
      rw [← ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply,
        (cexPsi g).toRightParaLinearMap.map_octSMulRight_of_mem_reSubmodule he1_re (octBasis 1),
        ContinuousRightParaLinearMap.coe_toRightParaLinearMap_apply]
    rw [hmap_oct]
    have hge0 : cexPsi g e0 = (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 2, -octBasis 3] := hgu₀
    have hge1 : cexPsi g e1 =
        (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 3, octBasis 2] := by
      rw [cexPsi_apply]
      dsimp only [g]
      rw [cex_leftFuncCalc_apply_of_mem_reSubmodule 0 (octBasis 2) he1_re,
        octSMulLeft_zero_left, zero_add, cex_zPos_sliceProj_apply]
      have h21 : octBasis 2 * octBasis 1 = -octBasis 3 := by
        have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
        simpa using hfano.1
      refine PiLp.ext fun k ↦ ?_
      fin_cases k
      · simp only [Fin.zero_eta, e1, piLp2_octSMulLeft_apply, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_sub, mul_neg, mul_one,
          mul_smul_comm, h21, neg_neg]
      · simp only [Fin.mk_one, e1, piLp2_octSMulLeft_apply, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, mul_one, mul_smul_comm]
    have hsum_val : (2⁻¹ : ℝ) • (cexPsi g e0 + cexPsi g e1 ◃ octBasis 1) =
        (2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 2, -octBasis 3] := by
      rw [hge0, hge1]
      have h31 : octBasis 3 * octBasis 1 = octBasis 2 := by
        have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
        simpa using hfano.2.2.1
      have h21 : octBasis 2 * octBasis 1 = -octBasis 3 := by
        have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
        simpa using hfano.1
      refine PiLp.ext fun k ↦ ?_
      fin_cases k
      · simp only [Fin.zero_eta, PiLp.smul_apply, PiLp.add_apply, piLp2_octSMulRight_apply,
          Matrix.cons_val_zero, smul_mul_assoc, h31, ← two_smul ℝ, smul_smul]
        norm_num
      · simp only [Fin.mk_one, PiLp.smul_apply, PiLp.add_apply, piLp2_octSMulRight_apply,
          Matrix.cons_val_one, Matrix.cons_val_zero, smul_mul_assoc, h21, smul_neg, ← two_smul ℝ,
          smul_smul]
        norm_num
    exact hsum_val
  have hne : ((2⁻¹ : ℝ) • WithLp.toLp 2 ![octBasis 2, -octBasis 3] : EuclideanOctSpace 2) ≠ 0 := by
    intro h0
    have h0' := congr_arg (fun x : EuclideanOctSpace 2 ↦ x 0) h0
    simp only [PiLp.smul_apply, Matrix.cons_val_zero, PiLp.zero_apply,
      smul_eq_zero, inv_eq_zero, OfNat.ofNat_ne_zero, false_or] at h0'
    exact (norm_ne_zero_iff.mp (by rw [norm_octBasis]; norm_num)) h0'
  refine ⟨hf_re, fun h ↦ ?_, fun h ↦ ?_⟩
  · have := congr_arg (fun T : ContinuousRightParaLinearMap (EuclideanOctSpace 2)
        (EuclideanOctSpace 2) ↦ T u₀) h
    rw [hfg, hgu₀, hP_gu₀] at this
    exact hne this
  · have := congr_arg (fun T : ContinuousRightParaLinearMap (EuclideanOctSpace 2)
        (EuclideanOctSpace 2) ↦ T u₀) h
    rw [hP_gu₀, hP_gfu₀] at this
    exact hne this.symm

/-- **Remark 11.4(2) witness (`251103Oselfadjoint.tex:2121`)**:
for `f(1) = e₂, f(0) = 0`, `Φ(f)(u₀) = (e₂, e₃)/2 ≠ (e₂, -e₃)/2 = Ψ(f)(u₀)`. -/
theorem rightFuncCalc_ne_leftFuncCalc_witness :
    let f := cexFun 0 (octBasis 2)
    cexPhi f ≠ cexPsi f := by
  intro f heq
  let u₀ : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), 0]
  have hval := congr_arg (fun T : ContinuousRightParaLinearMap (EuclideanOctSpace 2)
      (EuclideanOctSpace 2) ↦ (T u₀) 1) heq
  rw [cexPhi_apply, cexPsi_apply] at hval
  dsimp only [f] at hval
  rw [cex_rightFuncCalc_eval_u0, cex_leftFuncCalc_eval_u0] at hval
  have h12 : octBasis 1 * octBasis 2 = octBasis 3 := octBasis_mul_fano.1
  have h21 : octBasis 2 * octBasis 1 = -octBasis 3 := by
    have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
    simpa using hfano.1
  change (2⁻¹ : ℝ) • (octBasis 1 * octBasis 2) = (2⁻¹ : ℝ) • (octBasis 2 * octBasis 1) at hval
  rw [h12, h21] at hval
  have hinner := congr_arg (fun q : DivisionOctonionReal ↦ ⟪octBasis 3, q⟫_ℝ) hval
  rw [real_inner_smul_right, real_inner_smul_right, inner_neg_right,
    real_inner_self_eq_norm_sq, norm_octBasis, one_pow] at hinner
  norm_num at hinner

/-- **Remark 11.4(3) witness (`251103Oselfadjoint.tex:2122`)**:
for `f(1) = e₂, f(0) = 1` (`‖f‖ = 1`), evaluating `Φ(f)` on `x = (1, -e₁)` (`‖x‖ = √2`)
yields `Φ(f)(x) = (1 + e₂, -e₁ + e₃)`, so `‖Φ(f)(x)‖ = 2 > √2 = ‖f‖ * ‖x‖` and strictly
`‖f‖ < ‖Φ(f)‖`. Thus the factor `8` in `‖Φ(f)‖ ≤ 8 ‖f‖` cannot be reduced to `1`. -/
theorem rightFuncCalc_norm_gt_witness :
    let f := cexFun (1 : DivisionOctonionReal) (octBasis 2)
    ‖f‖ = 1 ∧ ‖f‖ < ‖cexPhi f‖ := by
  intro f
  have hf_norm : ‖f‖ = 1 := by
    refine le_antisymm ?_ ?_
    · refine BoundedOctFun.norm_le_of_forall zero_le_one fun q ↦ ?_
      dsimp only [f, cexFun]
      rw [BoundedOctFun.coe_ofFunOn]
      split_ifs
      · simp
      · rw [norm_octBasis]
    · have h1 := BoundedOctFun.norm_apply_le f ⟨0, zero_mem_spectralSet cexLam⟩
      have h0 : f ⟨0, zero_mem_spectralSet cexLam⟩ = 1 := cexFun_zero 1 (octBasis 2)
      rwa [h0, norm_one] at h1
  refine ⟨hf_norm, ?_⟩
  let x : EuclideanOctSpace 2 := WithLp.toLp 2 ![(1 : DivisionOctonionReal), -octBasis 1]
  have hx0 : x 0 = 1 := rfl
  have hx1 : x 1 = -octBasis 1 := rfl
  have hx_norm_sq : ‖x‖ ^ 2 = 2 := by
    rw [← octRe_octInner_self x, octInner_piLp2_apply, Fin.sum_univ_two, hx0, hx1]
    have h1 : star (-octBasis 1) * (-octBasis 1) = 1 := by
      have hs : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
      have hsq : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
      rw [star_neg, neg_mul_neg, hs, neg_mul, hsq, neg_neg]
    rw [star_one, one_mul, h1, map_add, octRe_one]
    norm_num
  have h11 : octBasis 1 * octBasis 1 = -1 := octBasis_succ_sq 0
  have h12 : octBasis 1 * octBasis 2 = octBasis 3 := octBasis_mul_fano.1
  have h13 : octBasis 1 * octBasis 3 = -octBasis 2 := by
    have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
    simpa using hfano.2.1
  have h21 : octBasis 2 * octBasis 1 = -octBasis 3 := by
    have hfano := octBasis_fano_line_rels (i := 0) (j := 1) (k := 2) octBasis_mul_fano.1
    simpa using hfano.1
  have hPPos : sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) x = 0 := by
    rw [cex_zPos_sliceProj_apply]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        hx0, hx1, mul_neg, h11, neg_neg, sub_self, smul_zero, PiLp.zero_apply]
    · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hx0, hx1, mul_one, add_neg_cancel, smul_zero, PiLp.zero_apply]
  have hPKer : sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) x =
      WithLp.toLp 2 ![(1 : DivisionOctonionReal), -octBasis 1] := by
    rw [cex_zKer_sliceProj_apply]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        hx0, hx1, mul_neg, h11, neg_neg, ← two_smul ℝ, smul_smul]
      norm_num
    · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hx0, hx1, mul_one]
      have hneg : -(octBasis 1) + -(octBasis 1) = (2 : ℝ) • (-octBasis 1) := by
        rw [two_smul]
      change (2⁻¹ : ℝ) • (-(octBasis 1) + -(octBasis 1)) = -octBasis 1
      rw [hneg, smul_smul]
      norm_num
  have hx_left : octBasis 2 ▹ x = WithLp.toLp 2 ![octBasis 2, octBasis 3] := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> simp [piLp2_octSMulLeft_apply, hx0, hx1, h21]
  have hx_right : x ◃ octBasis 2 = WithLp.toLp 2 ![octBasis 2, -octBasis 3] := by
    refine PiLp.ext fun k ↦ ?_
    fin_cases k <;> simp [piLp2_octSMulRight_apply, hx0, hx1, h12]
  have hPPos_left : sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) (octBasis 2 ▹ x) =
      WithLp.toLp 2 ![octBasis 2, octBasis 3] := by
    rw [hx_left, cex_zPos_sliceProj_apply]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h13, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h12, ← two_smul ℝ, smul_smul]
      norm_num
  have hPPos_right : sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) (x ◃ octBasis 2) = 0 := by
    rw [hx_right, cex_zPos_sliceProj_apply]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · simp only [Fin.zero_eta, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_neg, h13, neg_neg, sub_self, smul_zero, PiLp.zero_apply]
    · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h12, add_neg_cancel, smul_zero, PiLp.zero_apply]
  have hPhix :
      cexPhi f x = WithLp.toLp 2 ![1 + octBasis 2, -octBasis 1 + octBasis 3] := by
    rw [cexPhi_apply]
    dsimp only [f]
    rw [cex_rightFuncCalc_apply, octSMulRight_one,
      ContinuousRightParaLinearMap.octSMulRight_apply, secondRightAssoc_def]
    change sliceProj (cexZKer ()) (cexZKer_mem_sliceCone ()) x +
        (sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) (octBasis 2 ▹ x) -
          (sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) x ◃ octBasis 2 -
            sliceProj (cexZPos ()) (cexZPos_mem_sliceCone ()) (x ◃ octBasis 2))) =
      WithLp.toLp 2 ![1 + octBasis 2, -octBasis 1 + octBasis 3]
    rw [hPKer, hPPos, hPPos_left, hPPos_right, octSMulRight_zero_left, sub_zero, sub_zero]
    refine PiLp.ext fun k ↦ ?_
    fin_cases k
    · simp [Matrix.cons_val_zero]
    · simp [Matrix.cons_val_one]
  have hy_norm_sq : ‖cexPhi f x‖ ^ 2 = 4 := by
    rw [hPhix, ← octRe_octInner_self, octInner_piLp2_apply, Fin.sum_univ_two]
    have horth : ∀ i j : Fin 7, i ≠ j → octRe (star (octBasis i.succ) * octBasis j.succ) = 0 := by
      intro i j hij
      rw [← real_inner_oct_eq_star_mul, inner_octBasis,
        ite_eq_right_iff.mpr fun h ↦ ((Fin.succ_injective _).ne hij h).elim]
    have hs1 : star (octBasis 1) = -octBasis 1 := star_octBasis_succ 0
    have hs2 : star (octBasis 2) = -octBasis 2 := star_octBasis_succ 1
    have hs3 : star (octBasis 3) = -octBasis 3 := star_octBasis_succ 2
    have h22_sq : octBasis 2 * octBasis 2 = -1 := octBasis_succ_sq 1
    have h11' : star (octBasis 1) * octBasis 1 = 1 := by
      rw [hs1, neg_mul, h11, neg_neg]
    have h33 : star (octBasis 3) * octBasis 3 = 1 := by
      have h3_sq : octBasis 3 * octBasis 3 = -1 := octBasis_succ_sq 2
      rw [hs3, neg_mul, h3_sq, neg_neg]
    have h13_re : octRe (star (octBasis 1) * octBasis 3) = 0 := horth 0 2 (by decide)
    have h31_re : octRe (star (octBasis 3) * octBasis 1) = 0 := horth 2 0 (by decide)
    have h2_re : octRe (octBasis 2) = 0 := octRe_octBasis_succ 1
    have hw0 : (WithLp.toLp 2 ![1 + octBasis 2, -octBasis 1 + octBasis 3] :
        EuclideanOctSpace 2) 0 = 1 + octBasis 2 := rfl
    have hw1 : (WithLp.toLp 2 ![1 + octBasis 2, -octBasis 1 + octBasis 3] :
        EuclideanOctSpace 2) 1 = -octBasis 1 + octBasis 3 := rfl
    rw [hw0, hw1]
    simp only [star_add, star_neg, star_one, add_mul, mul_add, neg_mul, mul_neg, one_mul, mul_one,
      hs2, h22_sq, h11', h33, map_add, map_neg, octRe_one, h2_re, h13_re, h31_re]
    norm_num
  have hx_norm : ‖x‖ = √2 := by
    rw [← Real.sqrt_sq (norm_nonneg x), hx_norm_sq]
  have hy_norm : ‖cexPhi f x‖ = 2 := by
    nlinarith [norm_nonneg (cexPhi f x)]
  have hle := ContinuousRightParaLinearMap.le_opNorm (cexPhi f) x
  rw [hy_norm, hx_norm] at hle
  have hlt : 1 * √2 < 2 := by
    have : √2 < √4 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have h4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have hmul_lt : 1 * √2 < ‖cexPhi f‖ * √2 := lt_of_lt_of_le hlt hle
  have hsqrt_pos : 0 < √(2 : ℝ) := by positivity
  rw [hf_norm]
  exact lt_of_mul_lt_mul_right hmul_lt hsqrt_pos.le

end Remark114Witnesses

/-! ### Errata #10 and #11 for Section 11 -/

section Section11Errata

/-- **Erratum #10 (`251103Oselfadjoint.tex:1965,1974`)**:
when `H = lp (fun _ : ℕ ↦ DivisionOctonionReal) 2` has infinite dimension, the orthogonal slice
projections `P_{e_n}` (`e_n = lp.single 2 n 1`) satisfy `‖P_{e_n}‖ = 1` for every `n : ℕ`, so the
series `∑ P_{e_n}` does not tend to `0` and therefore does not converge unconditionally in operator
norm. Consequently, the series defining `P_0 = ∑ P_{z_α}`, `Φ(f)`, and `Ψ(f)` in Subsection 11.2
converge strongly (pointwise in `H`) rather than in operator norm. -/
theorem not_hasSum_sliceProj_opNorm_kerProj :
    let H := lp (fun _ : ℕ ↦ DivisionOctonionReal) 2
    let e : ℕ → H := fun n ↦ lp.single 2 n (1 : DivisionOctonionReal)
    have he_slice : ∀ n : ℕ, e n ∈ sliceCone H := fun n ↦
      reSubmodule_subset_sliceCone (lp2_single_one_mem_reSubmodule n)
    (∀ n : ℕ, ‖sliceProj (e n) (he_slice n)‖ = 1) ∧
      ¬ Summable (fun n : ℕ ↦ sliceProj (e n) (he_slice n)) := by
  intro H e he_slice
  have hnorm_e : ∀ n : ℕ, ‖e n‖ = 1 := fun n ↦ by
    have h1 : ‖(1 : DivisionOctonionReal)‖ = 1 := norm_one
    rw [show e n = lp.single 2 n (1 : DivisionOctonionReal) from rfl,
      lp.norm_single (by norm_num : (0 : ENNReal) < 2), h1]
  have hnorm_P : ∀ n : ℕ, ‖sliceProj (e n) (he_slice n)‖ = 1 := fun n ↦ by
    rw [norm_sliceProj, hnorm_e n]
    norm_num
  refine ⟨hnorm_P, fun hsum ↦ ?_⟩
  have htend : Tendsto (fun n : ℕ ↦ ‖sliceProj (e n) (he_slice n)‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using hsum.tendsto_atTop_zero.norm
  simp only [hnorm_P] at htend
  have hne : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htend
  exact one_ne_zero hne

/-- **Erratum #11 (`251103Oselfadjoint.tex:2101`)**:
the proof of Theorem 11.3 in the source text approximates `f ∈ Re ℛ` uniformly on `σ(T)` by
real polynomials, which succeeds for continuous functions `C(σ(T), ℝ)` by Stone–Weierstrass
(`rightFuncCalc_eq_of_spectralDecomp_continuousOn` in `FunctionalCalculusUniqueness.lean`), but
fails for general bounded discontinuous functions `f ∈ ℛ` on an infinite compact spectrum such as
`σ(T) = insert 0 {(n + 1)⁻¹ : n ∈ ℕ}` with `f = Set.indicator {0} 1`. The eigenspace-projection
proof (`rightFuncCalc_eq_of_spectralDecomp`, `leftFuncCalc_eq_of_spectralDecomp`) resolves this
unconditionally for all `f ∈ ℛ`. -/
theorem indicator_zero_not_approx_by_polynomial :
    let lam : ℕ → ℝ := fun n ↦ (n + 1 : ℝ)⁻¹
    let S : Set ℝ := spectralSet lam
    let f₀ : ℝ → ℝ := Set.indicator {0} (fun _ ↦ (1 : ℝ))
    IsCompact S ∧
      (∀ q ∈ S, |f₀ q| ≤ 1) ∧
      ¬ (∀ ε : ℝ, 0 < ε → ∃ P : ℝ[X], ∀ q ∈ S, |P.eval q - f₀ q| < ε) := by
  intro lam S f₀
  have htend_atTop : Tendsto lam atTop (𝓝 (0 : ℝ)) := by
    simpa only [lam, one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have htend : Tendsto lam cofinite (𝓝 (0 : ℝ)) := by
    rwa [Nat.cofinite_eq_atTop]
  have hcomp : IsCompact S := isCompact_spectralSet htend
  have hbd : ∀ q ∈ S, |f₀ q| ≤ 1 := fun q _ ↦ by
    by_cases hq : q = 0 <;> simp [f₀, hq]
  refine ⟨hcomp, hbd, fun happrox ↦ ?_⟩
  obtain ⟨P, hP⟩ := happrox (1 / 4 : ℝ) (by norm_num)
  have hP0 : |P.eval 0 - f₀ 0| < 1 / 4 := hP 0 (zero_mem_spectralSet lam)
  simp only [f₀, Set.mem_singleton_iff, Set.indicator_of_mem] at hP0
  have hPcont : Continuous (fun x : ℝ ↦ P.eval x) := P.continuous
  have htend_P : Tendsto (fun n : ℕ ↦ P.eval (lam n)) atTop (𝓝 (P.eval 0)) :=
    (hPcont.tendsto 0).comp htend_atTop
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend_P (1 / 4) (by norm_num)
  have hPN : |P.eval (lam N) - P.eval 0| < 1 / 4 := by
    simpa [Real.dist_eq] using hN N le_rfl
  have hlamN_ne : lam N ≠ 0 := by
    dsimp [lam]
    positivity
  have hPN_err : |P.eval (lam N) - f₀ (lam N)| < 1 / 4 :=
    hP (lam N) (mem_spectralSet_apply lam N)
  simp only [f₀, Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hlamN_ne),
    sub_zero] at hPN_err
  have hP0' : |P.eval 0 - 1| < 1 / 4 := hP0
  have ha : 1 - P.eval 0 ≤ |P.eval 0 - 1| := by
    rw [← neg_sub (P.eval 0) 1]
    exact neg_le_abs (P.eval 0 - 1)
  have hb : P.eval 0 - P.eval (lam N) ≤ |P.eval (lam N) - P.eval 0| := by
    rw [← neg_sub (P.eval (lam N)) (P.eval 0)]
    exact neg_le_abs (P.eval (lam N) - P.eval 0)
  have hc : P.eval (lam N) ≤ |P.eval (lam N)| := le_abs_self _
  linarith [hP0', hPN, hPN_err, ha, hb, hc]

end Section11Errata

end Papers.arxiv_2512_04707
