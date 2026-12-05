module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nian Shao, "A structural bound for cluster
   robustness of randomized small-block Lanczos", arXiv:2507.10144 (v2),
   https://arxiv.org/abs/2507.10144. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.SubspaceAngle
public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import PaperLib.Analysis.Polynomial.PositiveRayBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Block Krylov Subspaces, Principal Angles, and Chebyshev Subspace Acceleration

Foundational definitions and deterministic convergence lemmas for randomized small-block Lanczos
under standard Lean axioms, corresponding to Section 1 (`K_\ell(A, \Omega)`) and the Chebyshev
acceleration estimate (`[Kressner2024, Lem. 3.4]`,
deterministic core of `\label{cor:eig}`) of Nian Shao, *A structural bound for cluster robustness
of randomized small-block Lanczos* (`arXiv:2507.10144v2`,
`arXiv_new.tex`).

## Main declarations

- **Block Krylov subspaces**:
  `blockKrylovMatrix`, `blockKrylovMatrix_apply`,
  `blockKrylovSubspace`, `blockKrylovSubspace_zero`,
  `blockKrylovSubspace_mono`, `blockKrylovSubspace_eq_iSup_range`,
  `blockKrylovSubspace_eq_iSup_krylovSubspace`,
  `mem_blockKrylovSubspace_iff_exists_poly`, `aeval_mem_blockKrylovSubspace`.
- **Unequal-dimension principal-tangent lift and block formula**:
  `exists_starProjection_eq_and_norm_orthogonal_le_tan`,
  `tan_principalAngles_zero_le_of_exists_lift`,
  `tan_maxPrincipalAngle_range_fromCols_inv`.
- **Chebyshev subspace acceleration**:
  `chebReal`, `chebReal_zero`, `chebReal_eq_eval_T`,
  `one_le_chebReal`, `half_pow_le_chebReal`, `chebReal_mono`,
  `abs_eval_T_le_one_of_mem_Icc`,
  `tan_principalAngles_zero_blockKrylovSubspace_le_cheb`.
- **Non-vacuity witness**:
  `blockKrylov_cheb_decay_finThree_witness`.

## Source correspondence

- `arXiv_new.tex`:
  - Section 1 (`\mathcal{K}_\ell(A, \Omega)`, lines 120–123):
    `blockKrylovMatrix`, `blockKrylovSubspace`, `blockKrylovSubspace_mono`,
    `blockKrylovSubspace_eq_iSup_range`, `blockKrylovSubspace_eq_iSup_krylovSubspace`,
    `mem_blockKrylovSubspace_iff_exists_poly`, `aeval_mem_blockKrylovSubspace`.
  - Section 1 (`\eqref{eq:defangle}`, lines 190–195, `[Zhu2013, Thm. 3.1]`) and
    unequal-dimension principal-angle characterization:
    `exists_starProjection_eq_and_norm_orthogonal_le_tan`,
    `tan_principalAngles_zero_le_of_exists_lift`,
    `tan_maxPrincipalAngle_range_fromCols_inv`.
  - Section 3.2.3 (`\label{cor:eig}` core deterministic lemma, lines 1120–1130,
    `[Kressner2024, Lem. 3.4]`): `chebReal`, `chebReal_eq_eval_T`,
    `one_le_chebReal`, `abs_eval_T_le_one_of_mem_Icc`,
    `tan_principalAngles_zero_blockKrylovSubspace_le_cheb`.
  - Concrete `Fin 3` witness: `blockKrylov_cheb_decay_finThree_witness`.
-/

public section

namespace Papers.arxiv_2507_10144

open Polynomial
open scoped InnerProductSpace Matrix

/-! ### 1. Block Krylov matrices and subspaces -/

private lemma toEuclideanLin_mul_eq_comp {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma toEuclideanLin_mul_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    [DecidableEq β] [DecidableEq γ] (A : Matrix α β ℝ) (B : Matrix β γ ℝ)
    (x : EuclideanSpace ℝ γ) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) :=
  congrArg (fun f : EuclideanSpace ℝ γ →ₗ[ℝ] EuclideanSpace ℝ α ↦ f x)
    (toEuclideanLin_mul_eq_comp A B)

private lemma toEuclideanLin_one_apply {α : Type*} [Fintype α] [DecidableEq α]
    (x : EuclideanSpace ℝ α) :
    (1 : Matrix α α ℝ).toEuclideanLin x = x := by
  ext i
  change ((1 : Matrix α α ℝ) *ᵥ x.ofLp) i = x.ofLp i
  rw [Matrix.one_mulVec]

section BlockKrylov

variable {n b : ℕ}

/-- The block Krylov matrix `[Ω, A * Ω, ..., A ^ (ℓ - 1) * Ω]` whose `(j, k)`-th column is
column `k` of `A ^ j.1 * Ω`. -/
def blockKrylovMatrix (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    (ℓ : ℕ) : Matrix (Fin n) (Fin ℓ × Fin b) ℝ :=
  Matrix.of fun i jk ↦ (A ^ jk.1.1 * Ω) i jk.2

/-- Entrywise evaluation of `blockKrylovMatrix`. -/
@[grind =]
theorem blockKrylovMatrix_apply (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    (ℓ : ℕ) (i : Fin n) (jk : Fin ℓ × Fin b) :
    blockKrylovMatrix A Ω ℓ i jk = (A ^ jk.1.1 * Ω) i jk.2 := by rfl

/-- The `ℓ`-th block Krylov subspace `range [Ω, A * Ω, ..., A ^ (ℓ - 1) * Ω]` inside
`EuclideanSpace ℝ (Fin n)`. -/
@[expose]
noncomputable def blockKrylovSubspace (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (ℓ : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (blockKrylovMatrix A Ω ℓ).toEuclideanLin

@[simp, grind =]
theorem blockKrylovSubspace_zero (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ) :
    blockKrylovSubspace A Ω 0 = ⊥ := by
  unfold blockKrylovSubspace
  rw [eq_bot_iff]
  rintro _ ⟨x, rfl⟩
  have hx : x = 0 := Subsingleton.elim x 0
  simp [hx]

private lemma eq_sum_single_euclideanSpace {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x : EuclideanSpace ℝ ι) :
    x = ∑ i : ι, x.ofLp i • EuclideanSpace.single i 1 := by
  ext i
  simp [EuclideanSpace.single, Pi.single_apply]

private lemma toEuclideanLin_single_eq_toLp_col {α β : Type*} [Fintype β] [DecidableEq β]
    (M : Matrix α β ℝ) (k : β) :
    M.toEuclideanLin (EuclideanSpace.single k 1) = WithLp.toLp 2 (M.col k) := by
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single]

private lemma blockKrylovMatrix_toEuclideanLin_single (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (ℓ : ℕ) (j : Fin ℓ) (k : Fin b) :
    (blockKrylovMatrix A Ω ℓ).toEuclideanLin (EuclideanSpace.single (j, k) 1) =
      (A ^ j.1 * Ω).toEuclideanLin (EuclideanSpace.single k 1) := by
  rw [toEuclideanLin_single_eq_toLp_col, toEuclideanLin_single_eq_toLp_col]
  ext i
  rfl

private lemma pow_toEuclideanLin_apply_col (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (m : ℕ) (k : Fin b) :
    (A.toEuclideanLin ^ m) (WithLp.toLp 2 (Ω.col k)) =
      (A ^ m * Ω).toEuclideanLin (EuclideanSpace.single k 1) := by
  have hpow : (A.toEuclideanLin : Module.End ℝ (EuclideanSpace ℝ (Fin n))) ^ m =
      (A ^ m).toEuclideanLin := by
    have h := Matrix.aeval_toEuclideanLin_eq A (X ^ m)
    simp only [map_pow, aeval_X] at h
    exact h
  rw [hpow, ← toEuclideanLin_single_eq_toLp_col Ω k, ← toEuclideanLin_mul_apply (A ^ m) Ω]

/-- The `ℓ`-th block Krylov subspace equals the supremum of the column spaces of `A ^ j.1 * Ω`
for `j : Fin ℓ`. -/
theorem blockKrylovSubspace_eq_iSup_range (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (ℓ : ℕ) :
    blockKrylovSubspace A Ω ℓ =
      ⨆ j : Fin ℓ, LinearMap.range (A ^ j.1 * Ω).toEuclideanLin := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx := eq_sum_single_euclideanSpace x
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun jk _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [blockKrylovMatrix_toEuclideanLin_single]
    exact Submodule.mem_iSup_of_mem jk.1 ⟨EuclideanSpace.single jk.2 1, rfl⟩
  · refine iSup_le fun j ↦ ?_
    rintro _ ⟨x, rfl⟩
    let y : EuclideanSpace ℝ (Fin ℓ × Fin b) :=
      WithLp.toLp 2 fun jk : Fin ℓ × Fin b ↦ if jk.1 = j then x.ofLp jk.2 else 0
    refine ⟨y, ?_⟩
    change WithLp.toLp 2 ((blockKrylovMatrix A Ω ℓ) *ᵥ y.ofLp) =
      WithLp.toLp 2 ((A ^ j.1 * Ω) *ᵥ x.ofLp)
    congr 1
    ext i
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, y, mul_ite, blockKrylovMatrix_apply]

/-- The `ℓ`-th block Krylov subspace equals the supremum of the single-vector order-`ℓ` Krylov
subspaces `Module.End.krylovSubspace` generated by the columns of `Ω`. -/
theorem blockKrylovSubspace_eq_iSup_krylovSubspace (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (ℓ : ℕ) :
    blockKrylovSubspace A Ω ℓ =
      ⨆ k : Fin b, Module.End.krylovSubspace A.toEuclideanLin (WithLp.toLp 2 (Ω.col k)) ℓ := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    have hx := eq_sum_single_euclideanSpace x
    rw [hx, map_sum]
    refine Submodule.sum_mem _ fun jk _ ↦ ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ ?_
    rw [blockKrylovMatrix_toEuclideanLin_single, ← pow_toEuclideanLin_apply_col]
    exact Submodule.mem_iSup_of_mem jk.2
      (Module.End.pow_apply_mem_krylovSubspace A.toEuclideanLin
        (WithLp.toLp 2 (Ω.col jk.2)) jk.1.isLt)
  · refine iSup_le fun k ↦ ?_
    rw [Module.End.krylovSubspace_def, Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    dsimp only
    rw [pow_toEuclideanLin_apply_col, ← blockKrylovMatrix_toEuclideanLin_single A Ω ℓ ⟨m, hm⟩ k]
    exact ⟨EuclideanSpace.single (⟨m, hm⟩, k) 1, rfl⟩

/-- Monotonicity of block Krylov subspaces in the Krylov order `ℓ`. -/
theorem blockKrylovSubspace_mono (A : Matrix (Fin n) (Fin n) ℝ) (Ω : Matrix (Fin n) (Fin b) ℝ)
    {d ℓ : ℕ} (hdℓ : d ≤ ℓ) :
    blockKrylovSubspace A Ω d ≤ blockKrylovSubspace A Ω ℓ := by
  rw [blockKrylovSubspace_eq_iSup_krylovSubspace, blockKrylovSubspace_eq_iSup_krylovSubspace]
  exact iSup_mono fun k ↦ Module.End.krylovSubspace_mono A.toEuclideanLin _ hdℓ

/-- Polynomial parameterization of `blockKrylovSubspace`: a vector lies in
`blockKrylovSubspace A Ω ℓ` if and only if it is a sum of `p k (A) (Ω.col k)` with
`p k ∈ Polynomial.degreeLT ℝ ℓ`. -/
theorem mem_blockKrylovSubspace_iff_exists_poly (A : Matrix (Fin n) (Fin n) ℝ)
    (Ω : Matrix (Fin n) (Fin b) ℝ) (ℓ : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ blockKrylovSubspace A Ω ℓ ↔
      ∃ p : Fin b → ℝ[X], (∀ k : Fin b, p k ∈ Polynomial.degreeLT ℝ ℓ) ∧
        v = ∑ k : Fin b, aeval A.toEuclideanLin (p k) (WithLp.toLp 2 (Ω.col k)) := by
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨fun k ↦ ∑ j : Fin ℓ, C (x.ofLp (j, k)) * X ^ j.1, fun k ↦ ?_, ?_⟩
    · refine Submodule.sum_mem _ fun j _ ↦ Polynomial.mem_degreeLT.mpr ?_
      have hdeg : (C (x.ofLp (j, k)) * X ^ j.1).degree ≤ (j.1 : WithBot ℕ) :=
        (degree_mul_le _ _).trans (by grw [degree_C_le, zero_add, degree_X_pow_le])
      exact hdeg.trans_lt (WithBot.coe_lt_coe.mpr j.isLt)
    · have hx := eq_sum_single_euclideanSpace x
      conv_lhs => rw [hx, map_sum, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [map_sum, LinearMap.sum_apply, map_mul, aeval_C, aeval_X_pow,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply, map_smul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [blockKrylovMatrix_toEuclideanLin_single, pow_toEuclideanLin_apply_col]
  · rintro ⟨p, hp, rfl⟩
    rw [blockKrylovSubspace_eq_iSup_krylovSubspace]
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.mem_iSup_of_mem k ?_
    exact Module.End.mem_krylovSubspace_iff_exists_degreeLT.mpr ⟨p k, hp k, rfl⟩

/-- **Krylov polynomial shift invariance**: if `v ∈ blockKrylovSubspace A Ω d` with `1 ≤ d ≤ ℓ`
and `p.natDegree ≤ ℓ - d`, then `p(A) v ∈ blockKrylovSubspace A Ω ℓ`. -/
theorem aeval_mem_blockKrylovSubspace {A : Matrix (Fin n) (Fin n) ℝ}
    {Ω : Matrix (Fin n) (Fin b) ℝ} {d ℓ : ℕ} {v : EuclideanSpace ℝ (Fin n)}
    (hv : v ∈ blockKrylovSubspace A Ω d) (hd : 1 ≤ d) (hdℓ : d ≤ ℓ)
    {p : ℝ[X]} (hp : p.natDegree ≤ ℓ - d) :
    aeval A.toEuclideanLin p v ∈ blockKrylovSubspace A Ω ℓ := by
  rw [mem_blockKrylovSubspace_iff_exists_poly] at hv ⊢
  obtain ⟨q, hq, rfl⟩ := hv
  refine ⟨fun k ↦ p * q k, fun k ↦ Polynomial.mem_degreeLT.mpr ?_, ?_⟩
  · by_cases hp0 : p = 0
    · simp [hp0]
    by_cases hqk0 : q k = 0
    · simp [hqk0]
    have hqk_deg : (q k).natDegree < d := by
      have hlt := Polynomial.mem_degreeLT.mp (hq k)
      rw [degree_eq_natDegree hqk0] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    have hprod_nd : (p * q k).natDegree < ℓ := by
      calc (p * q k).natDegree ≤ p.natDegree + (q k).natDegree := natDegree_mul_le
        _ ≤ (ℓ - d) + (d - 1) := by omega
        _ < ℓ := by omega
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hprod_nd)
  · simp only [map_sum, map_mul, mul_apply_eq_comp]

end BlockKrylov

/-! ### 2. Unequal-dimension principal-tangent lift, bound, and block formula -/

section UnequalDimPrincipalAngle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Unequal-dimension principal-tangent lift**: if `U.directedProjectionGap V < 1`, then
every `u ∈ U` lifts to some `w ∈ V` with `U.starProjection w = u` and
`‖Uᗮ.starProjection w‖ ≤ Real.tan (U.principalAngles V 0) * ‖u‖`. -/
theorem exists_starProjection_eq_and_norm_orthogonal_le_tan (U V : Submodule ℝ E)
    (hgap : U.directedProjectionGap V < 1) {u : E} (hu : u ∈ U) :
    ∃ w ∈ V, U.starProjection w = u ∧
      ‖Uᗮ.starProjection w‖ ≤ Real.tan (U.principalAngles V 0) * ‖u‖ := by
  let S : U →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap ∘ₗ U.subtype
  let T : V →ₗ[ℝ] U := U.orthogonalProjectionOnto.toLinearMap ∘ₗ V.subtype
  have hSadj : S.adjoint = T := by
    rw [eq_comm]
    refine (LinearMap.eq_adjoint_iff T S).2 fun y x ↦ ?_
    change ⟪U.starProjection (y : E), (x : E)⟫_ℝ = ⟪(y : E), V.starProjection (x : E)⟫_ℝ
    rw [Submodule.inner_starProjection_left_eq_right U,
      Submodule.starProjection_eq_self_iff.2 x.2,
      ← Submodule.inner_starProjection_left_eq_right V,
      Submodule.starProjection_eq_self_iff.2 y.2]
  let L : U →ₗ[ℝ] U := T ∘ₗ S
  have hL_inj : Function.Injective L := by
    suffices hker : ∀ z : U, L z = 0 → z = 0 by
      intro x y hxy
      exact sub_eq_zero.1 (hker (x - y) (by rw [map_sub, hxy, sub_self]))
    intro z hz
    have hinner : ⟪S z, S z⟫_ℝ = 0 := by
      have h0 : ⟪z, L z⟫_ℝ = 0 := by rw [hz, inner_zero_right]
      rwa [LinearMap.comp_apply, ← hSadj, LinearMap.adjoint_inner_right] at h0
    have hSz0 : V.starProjection (z : E) = 0 :=
      congrArg Subtype.val (inner_self_eq_zero.1 hinner)
    have hzV : (z : E) ∈ Vᗮ := (Submodule.starProjection_apply_eq_zero_iff V).1 hSz0
    have hz0 : (z : E) = 0 :=
      (Submodule.disjoint_def.1
        (Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one U V hgap)) _ z.2 hzV
    exact Subtype.ext hz0
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hL_inj) ⟨u, hu⟩
  let w : E := V.starProjection (x : E)
  have hwV : w ∈ V := V.starProjection_apply_mem (x : E)
  have hwU : U.starProjection w = u := by
    simpa [L, T, S, w] using congrArg (Subtype.val : U → E) hx
  set s : ℝ := U.directedProjectionGap V
  have hs0 : 0 ≤ s := U.directedProjectionGap_nonneg V
  have hs_lt : s < 1 := hgap
  have hden_pos : 0 < 1 - s ^ 2 := by nlinarith
  have htan_eq : Real.tan (U.principalAngles V 0) = s / √(1 - s ^ 2) := by
    rw [Submodule.principalAngles_apply, Submodule.principalSines_zero, Real.tan_arcsin]
  refine ⟨w, hwV, hwU, ?_⟩
  rw [htan_eq]
  rcases eq_or_ne w 0 with hw0 | hw0
  · rw [hw0, map_zero, norm_zero]
    exact mul_nonneg (div_nonneg hs0 (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hgap_x : ‖Vᗮ.starProjection (x : E)‖ ≤ s * ‖(x : E)‖ :=
    (Submodule.directedProjectionGap_le_iff U V hs0).1 le_rfl (x : E) x.2
  have hpyth_x : ‖(x : E)‖ ^ 2 = ‖w‖ ^ 2 + ‖Vᗮ.starProjection (x : E)‖ ^ 2 :=
    Submodule.norm_sq_eq_add_norm_sq_starProjection (x : E) V
  have hlow : (1 - s ^ 2) * ‖(x : E)‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    nlinarith [norm_nonneg (Vᗮ.starProjection (x : E)), norm_nonneg (x : E)]
  have hinner_w : ‖w‖ ^ 2 = ⟪(x : E), u⟫_ℝ := by
    calc ‖w‖ ^ 2 = ⟪w, w⟫_ℝ := (real_inner_self_eq_norm_sq w).symm
      _ = ⟪V.starProjection (x : E), w⟫_ℝ := rfl
      _ = ⟪(x : E), V.starProjection w⟫_ℝ :=
            Submodule.inner_starProjection_left_eq_right V _ _
      _ = ⟪(x : E), w⟫_ℝ := by rw [Submodule.starProjection_eq_self_iff.2 hwV]
      _ = ⟪U.starProjection (x : E), w⟫_ℝ := by
            rw [Submodule.starProjection_eq_self_iff.2 x.2]
      _ = ⟪(x : E), U.starProjection w⟫_ℝ :=
            Submodule.inner_starProjection_left_eq_right U _ _
      _ = ⟪(x : E), u⟫_ℝ := by rw [hwU]
  have hw_le_xu : ‖w‖ ^ 2 ≤ ‖(x : E)‖ * ‖u‖ :=
    hinner_w ▸ real_inner_le_norm (x : E) u
  have hw4_le : (1 - s ^ 2) * (‖w‖ ^ 2 * ‖w‖ ^ 2) ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 := by
    have hsq : (‖w‖ ^ 2) ^ 2 ≤ (‖(x : E)‖ * ‖u‖) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hw_le_xu 2
    calc (1 - s ^ 2) * (‖w‖ ^ 2 * ‖w‖ ^ 2)
        = (1 - s ^ 2) * (‖w‖ ^ 2) ^ 2 := by ring
      _ ≤ (1 - s ^ 2) * (‖(x : E)‖ * ‖u‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hden_pos.le
      _ = ((1 - s ^ 2) * ‖(x : E)‖ ^ 2) * ‖u‖ ^ 2 := by ring
      _ ≤ ‖w‖ ^ 2 * ‖u‖ ^ 2 := mul_le_mul_of_nonneg_right hlow (sq_nonneg _)
  have hw2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hw0)
  have hw2_le : (1 - s ^ 2) * ‖w‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hw2_pos
    linarith
  have hpyth_w : ‖w‖ ^ 2 = ‖u‖ ^ 2 + ‖Uᗮ.starProjection w‖ ^ 2 := by
    have h := Submodule.norm_sq_eq_add_norm_sq_starProjection w U
    rwa [hwU] at h
  have horth_sq : (1 - s ^ 2) * ‖Uᗮ.starProjection w‖ ^ 2 ≤ s ^ 2 * ‖u‖ ^ 2 := by
    nlinarith
  have htarget_sq : ‖Uᗮ.starProjection w‖ ^ 2 ≤ (s / √(1 - s ^ 2) * ‖u‖) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt hden_pos.le]
    have hmul : ‖Uᗮ.starProjection w‖ ^ 2 * (1 - s ^ 2) ≤ s ^ 2 * ‖u‖ ^ 2 := by linarith
    calc ‖Uᗮ.starProjection w‖ ^ 2
        ≤ (s ^ 2 * ‖u‖ ^ 2) / (1 - s ^ 2) := (le_div_iff₀ hden_pos).2 hmul
      _ = s ^ 2 / (1 - s ^ 2) * ‖u‖ ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (div_nonneg hs0 (Real.sqrt_nonneg _))
    (norm_nonneg _)) htarget_sq

/-- **Principal-tangent bound from subspace lifts**: if `0 ≤ M` and every `u ∈ U` lifts to some
`w ∈ V` with `U.starProjection w = u` and `‖Uᗮ.starProjection w‖ ≤ M * ‖u‖`, then
`U.directedProjectionGap V ≤ M / √(1 + M ^ 2)` (hence `< 1`) and
`Real.tan (U.principalAngles V 0) ≤ M`. -/
theorem tan_principalAngles_zero_le_of_exists_lift (U V : Submodule ℝ E) {M : ℝ} (hM : 0 ≤ M)
    (hlift : ∀ u ∈ U, ∃ w ∈ V, U.starProjection w = u ∧ ‖Uᗮ.starProjection w‖ ≤ M * ‖u‖) :
    U.directedProjectionGap V ≤ M / √(1 + M ^ 2) ∧ Real.tan (U.principalAngles V 0) ≤ M := by
  have hden_pos : 0 < 1 + M ^ 2 := by positivity
  have hsqrt_pos : 0 < √(1 + M ^ 2) := Real.sqrt_pos.2 hden_pos
  have hgap : U.directedProjectionGap V ≤ M / √(1 + M ^ 2) := by
    refine (Submodule.directedProjectionGap_le_iff U V (by positivity)).2 fun u hu ↦ ?_
    obtain ⟨w, hwV, hwU, hworth⟩ := hlift u hu
    let z : E := Uᗮ.starProjection w
    let c : ℝ := (1 + M ^ 2)⁻¹
    have hcw : c • w ∈ V := V.smul_mem c hwV
    have hdist : ‖Vᗮ.starProjection u‖ ≤ ‖u - c • w‖ := by
      rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_minimal]
      exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩ (⟨c • w, hcw⟩ : V)
    have hw_split : w = u + z := by
      simp [hwU, z]
    have h1c : 1 - c = M ^ 2 * c := by
      dsimp only [c]
      field_simp [hden_pos.ne']
      ring
    have hsub_eq : u - c • w = (M ^ 2 * c) • u - c • z := by
      rw [hw_split, smul_add, sub_add_eq_sub_sub]
      congr 1
      calc u - c • u = (1 - c) • u := by rw [sub_smul, one_smul]
        _ = (M ^ 2 * c) • u := by rw [h1c]
    have horth : ⟪(M ^ 2 * c) • u, -(c • z)⟫_ℝ = 0 := by
      rw [inner_neg_right,
        Submodule.inner_right_of_mem_orthogonal (U.smul_mem _ hu)
          (Uᗮ.smul_mem _ (Uᗮ.starProjection_apply_mem w)),
        neg_zero]
    have hsq : ‖u - c • w‖ ^ 2 ≤ (M / √(1 + M ^ 2) * ‖u‖) ^ 2 := by
      rw [hsub_eq, sub_eq_add_neg, sq,
        norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth,
        norm_neg, ← sq, ← sq, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), mul_pow, mul_pow]
      have hworth2 : ‖z‖ ^ 2 ≤ (M * ‖u‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hworth 2
      calc (M ^ 2) ^ 2 * c ^ 2 * ‖u‖ ^ 2 + (c * ‖z‖) ^ 2
          = (M ^ 2 * c) ^ 2 * ‖u‖ ^ 2 + c ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ (M ^ 2 * c) ^ 2 * ‖u‖ ^ 2 + c ^ 2 * (M * ‖u‖) ^ 2 := by gcongr
        _ = c ^ 2 * (1 + M ^ 2) * M ^ 2 * ‖u‖ ^ 2 := by ring
        _ = M ^ 2 / (1 + M ^ 2) * ‖u‖ ^ 2 := by
            dsimp only [c]; field_simp [hden_pos.ne']
        _ = (M / √(1 + M ^ 2) * ‖u‖) ^ 2 := by
            rw [mul_pow, div_pow, Real.sq_sqrt hden_pos.le]
    exact hdist.trans (le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq)
  refine ⟨hgap, ?_⟩
  set s : ℝ := U.directedProjectionGap V
  have hs0 : 0 ≤ s := U.directedProjectionGap_nonneg V
  have hs_lt1 : s < 1 := by
    refine hgap.trans_lt ((div_lt_one hsqrt_pos).2 ?_)
    have hsq : M ^ 2 < (√(1 + M ^ 2)) ^ 2 := by rw [Real.sq_sqrt hden_pos.le]; linarith
    exact lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) hsq
  have h1s_pos : 0 < 1 - s ^ 2 := by nlinarith
  have hs_sq : s ^ 2 * (1 + M ^ 2) ≤ M ^ 2 := by
    have hsq : s ^ 2 ≤ (M / √(1 + M ^ 2)) ^ 2 := pow_le_pow_left₀ hs0 hgap 2
    rw [div_pow, Real.sq_sqrt hden_pos.le, le_div_iff₀ hden_pos] at hsq
    exact hsq
  have htan_sq : (s / √(1 - s ^ 2)) ^ 2 ≤ M ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1s_pos.le, div_le_iff₀ h1s_pos]
    linarith
  rw [Submodule.principalAngles_apply, Submodule.principalSines_zero, Real.tan_arcsin]
  exact le_of_pow_le_pow_left₀ two_ne_zero hM htan_sq

end UnequalDimPrincipalAngle

section BlockFormula

open scoped Matrix.Norms.L2Operator

private lemma starProjection_map_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (W : Submodule ℝ E) [W.HasOrthogonalProjection] (e : E ≃ₗᵢ[ℝ] F)
    [(W.map e.toLinearMap).HasOrthogonalProjection] (x : E) :
    (W.map e.toLinearMap).starProjection (e x) = e (W.starProjection x) := by
  refine (W.map e.toLinearMap).eq_starProjection_of_mem_of_inner_eq_zero
    ⟨W.starProjection x, W.starProjection_apply_mem x, rfl⟩ ?_
  rintro _ ⟨w, hw, rfl⟩
  change ⟪e x - e (W.starProjection x), e w⟫_ℝ = 0
  rw [← map_sub, e.inner_map_map]
  exact W.inner_left_of_mem_orthogonal hw (W.sub_starProjection_mem_orthogonal x)

private lemma maxPrincipalAngle_map_linearIsometryEquiv {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U V : Submodule ℝ E) [U.HasOrthogonalProjection] [V.HasOrthogonalProjection]
    (e : E ≃ₗᵢ[ℝ] F) (U' V' : Submodule ℝ F)
    [U'.HasOrthogonalProjection] [V'.HasOrthogonalProjection]
    (hU : U.map e.toLinearMap = U') (hV : V.map e.toLinearMap = V') :
    U'.maxPrincipalAngle V' = U.maxPrincipalAngle V := by
  subst hU; subst hV
  rw [Submodule.maxPrincipalAngle_def, Submodule.maxPrincipalAngle_def]
  congr 1
  refine le_antisymm ?_ ?_
  · rw [Submodule.projectionGap_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (U.projectionGap_nonneg V) fun y ↦ ?_
    have hdiff : ((U.map e.toLinearMap).starProjection - (V.map e.toLinearMap).starProjection) y =
        e ((U.starProjection - V.starProjection) (e.symm y)) := by
      simp only [sub_apply, map_sub]
      rw [← e.apply_symm_apply y,
        starProjection_map_linearIsometryEquiv U e (e.symm y),
        starProjection_map_linearIsometryEquiv V e (e.symm y),
        e.apply_symm_apply y]
    rw [hdiff, e.norm_map, ← e.symm.norm_map, Submodule.projectionGap_def]
    exact (U.starProjection - V.starProjection).le_opNorm (e.symm y)
  · rw [Submodule.projectionGap_def]
    refine ContinuousLinearMap.opNorm_le_bound _
      ((U.map e.toLinearMap).projectionGap_nonneg (V.map e.toLinearMap)) fun x ↦ ?_
    have hdiff : (U.starProjection - V.starProjection) x =
        e.symm (((U.map e.toLinearMap).starProjection -
          (V.map e.toLinearMap).starProjection) (e x)) := by
      rw [sub_apply, sub_apply, starProjection_map_linearIsometryEquiv U e x,
        starProjection_map_linearIsometryEquiv V e x, ← map_sub, e.symm_apply_apply]
    rw [hdiff, e.symm.norm_map, ← e.norm_map, Submodule.projectionGap_def]
    exact ((U.map e.toLinearMap).starProjection -
      (V.map e.toLinearMap).starProjection).le_opNorm (e x)

private lemma fromCols_transpose_mul_self_eq_one {n r s : ℕ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    (Matrix.fromCols Q Q_perp)ᵀ * Matrix.fromCols Q Q_perp = 1 := by
  have hQpQ : Q_perpᵀ * Q = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hQ, hQQp, hQpQ, hQp]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

private lemma fromCols_mul_transpose_eq_one {n r s : ℕ} (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    Matrix.fromCols Q Q_perp * (Matrix.fromCols Q Q_perp)ᵀ = 1 := by
  let e : Fin n ≃ Fin r ⊕ Fin s := (finCongr hrs.symm).trans finSumFinEquiv.symm
  rw [Matrix.transpose_fromCols]
  refine (Matrix.fromCols_mul_fromRows_eq_one_comm e Q Q_perp Qᵀ Q_perpᵀ).2 ?_
  rw [← Matrix.transpose_fromCols]
  exact fromCols_transpose_mul_self_eq_one hQ hQp hQQp

private noncomputable def orthogBlockEquiv {n r s : ℕ} (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin s) :=
  let U : Matrix (Fin n) (Fin r ⊕ Fin s) ℝ := Matrix.fromCols Q Q_perp
  have hUtU : Uᵀ * U = 1 := fromCols_transpose_mul_self_eq_one hQ hQp hQQp
  have hUUt : U * Uᵀ = 1 := fromCols_mul_transpose_eq_one hrs hQ hQp hQQp
  { toLinearMap := Uᵀ.toEuclideanLin
    invFun := U.toEuclideanLin
    left_inv := fun x ↦ by
      change U.toEuclideanLin (Uᵀ.toEuclideanLin x) = x
      rw [← toEuclideanLin_mul_apply U Uᵀ, hUUt, toEuclideanLin_one_apply]
    right_inv := fun y ↦ by
      change Uᵀ.toEuclideanLin (U.toEuclideanLin y) = y
      rw [← toEuclideanLin_mul_apply Uᵀ U, hUtU, toEuclideanLin_one_apply]
    norm_map' := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      change ‖Uᵀ.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
      have hinner := Uᵀ.inner_toEuclideanLin_toEuclideanLin
        (1 : Matrix (Fin r ⊕ Fin s) (Fin r ⊕ Fin s) ℝ) x
      simpa only [toEuclideanLin_one_apply, Matrix.mul_one,
        Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.transpose_transpose, hUUt] using hinner }

/-- **Block-coordinate Zhu–Knyazev tangent formula**: for an orthogonal block decomposition
`[Q, Q_perp]` of `ℝ ^ n` (`r + s = n`) and `M : Matrix (Fin n) (Fin r) ℝ` with
`IsUnit (Qᵀ * M)`, `LinearMap.range M.toEuclideanLin` has dimension `r` and the tangent of the
largest principal angle between `range Q` and `range M` equals
`‖(Q_perpᵀ * M) * (Qᵀ * M)⁻¹‖`. -/
theorem tan_maxPrincipalAngle_range_fromCols_inv {n r s : ℕ} (hrs : r + s = n)
    (Q : Matrix (Fin n) (Fin r) ℝ) (Q_perp : Matrix (Fin n) (Fin s) ℝ)
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    (M : Matrix (Fin n) (Fin r) ℝ) (hM : IsUnit (Qᵀ * M)) :
    Module.finrank ℝ (LinearMap.range M.toEuclideanLin) = r ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).maxPrincipalAngle
        (LinearMap.range M.toEuclideanLin)) = ‖(Q_perpᵀ * M) * (Qᵀ * M)⁻¹‖ := by
  have hMinj : Function.Injective M.toEuclideanLin := by
    intro x y hxy
    have hcomp : (Qᵀ * M).toEuclideanLin x = (Qᵀ * M).toEuclideanLin y := by
      rw [toEuclideanLin_mul_apply Qᵀ M, toEuclideanLin_mul_apply Qᵀ M, hxy]
    obtain ⟨u, hu⟩ := hM
    let uinv : Matrix (Fin r) (Fin r) ℝ := ((u⁻¹ : (Matrix (Fin r) (Fin r) ℝ)ˣ) : _)
    have hleft : uinv * (Qᵀ * M) = 1 := by
      dsimp only [uinv]; rw [← hu]; exact u.inv_mul
    have hres := congrArg uinv.toEuclideanLin hcomp
    rwa [← toEuclideanLin_mul_apply uinv (Qᵀ * M), ← toEuclideanLin_mul_apply uinv (Qᵀ * M),
      hleft, toEuclideanLin_one_apply, toEuclideanLin_one_apply] at hres
  refine ⟨?_, ?_⟩
  · simpa [finrank_euclideanSpace] using LinearMap.finrank_range_of_inj hMinj
  · let e := orthogBlockEquiv hrs hQ hQp hQQp
    have hQpQ : Q_perpᵀ * Q = 0 := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
    have he_Q : (LinearMap.range Q.toEuclideanLin).map e.toLinearMap =
        LinearMap.range (Matrix.fromRows (1 : Matrix (Fin r) (Fin r) ℝ)
          (0 : Matrix (Fin s) (Fin r) ℝ)).toEuclideanLin := by
      rw [← LinearMap.range_comp]
      congr 1
      change (Matrix.fromCols Q Q_perp)ᵀ.toEuclideanLin ∘ₗ Q.toEuclideanLin = _
      rw [← toEuclideanLin_mul_eq_comp, Matrix.transpose_fromCols, Matrix.fromRows_mul, hQ, hQpQ]
    have he_M : (LinearMap.range M.toEuclideanLin).map e.toLinearMap =
        LinearMap.range (Matrix.fromRows (Qᵀ * M) (Q_perpᵀ * M)).toEuclideanLin := by
      rw [← LinearMap.range_comp]
      congr 1
      change (Matrix.fromCols Q Q_perp)ᵀ.toEuclideanLin ∘ₗ M.toEuclideanLin = _
      rw [← toEuclideanLin_mul_eq_comp, Matrix.transpose_fromCols, Matrix.fromRows_mul]
    rw [← maxPrincipalAngle_map_linearIsometryEquiv _ _ e _ _ he_Q he_M]
    exact Matrix.tan_maxPrincipalAngle_range_fromRows hM (Q_perpᵀ * M)

end BlockFormula

/-! ### 3. Hyperbolic Chebyshev polynomial and Chebyshev subspace acceleration -/

section ChebyshevAcceleration

open Polynomial.Chebyshev

/-- Hyperbolic Chebyshev evaluation
`\mathrm{cheb}_m(x) = \frac{1}{2}\bigl((x + \sqrt{x^2 - 1})^m + (x + \sqrt{x^2 - 1})^{-m}\bigr)`.
-/
noncomputable def chebReal (m : ℕ) (x : ℝ) : ℝ :=
  ((x + Real.sqrt (x ^ 2 - 1)) ^ (m : ℤ) + (x + Real.sqrt (x ^ 2 - 1)) ^ (-(m : ℤ))) / 2

@[simp, grind =]
theorem chebReal_zero (x : ℝ) : chebReal 0 x = 1 := by
  simp [chebReal]

private lemma zpow_neg_natCast_real (a : ℝ) : ∀ m : ℕ, a ^ (-(m : ℤ)) = (a ^ m)⁻¹
  | 0 => by simp
  | m + 1 => zpow_neg_coe_of_pos a (Nat.succ_pos m)

/-- For `1 ≤ x`, `chebReal m x` agrees with the Chebyshev polynomial `(T ℝ m).eval x`. -/
theorem chebReal_eq_eval_T (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    chebReal m x = (T ℝ m).eval x := by
  set s := Real.sqrt (x ^ 2 - 1)
  set r := x + s
  have hx2 : 0 ≤ x ^ 2 - 1 := by nlinarith
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x ^ 2 - 1 := Real.sq_sqrt hx2
  have hr_ge : 1 ≤ r := by linarith
  have hr_ne : r ≠ 0 := (zero_lt_one.trans_le hr_ge).ne'
  have hr_inv : r⁻¹ = x - s := by
    rw [inv_eq_iff_eq_inv]
    symm
    rw [inv_eq_of_mul_eq_one_right]
    dsimp only [r]
    nlinarith [hs2]
  have hmid : (r + r⁻¹) / 2 = x := by rw [hr_inv]; dsimp only [r]; ring
  dsimp only [chebReal]
  conv_rhs => rw [← hmid, Polynomial.eval_T_real_half_add_inv m hr_ne]
  rw [zpow_natCast, zpow_neg_natCast_real, inv_pow]

/-- For `1 ≤ x`, `1 ≤ chebReal m x`. -/
theorem one_le_chebReal (m : ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ chebReal m x := by
  rw [chebReal_eq_eval_T m hx]
  exact one_le_eval_T_real m hx

/-- For `1 ≤ x`, `(x + √(x ^ 2 - 1)) ^ m / 2 ≤ chebReal m x`. -/
theorem half_pow_le_chebReal (m : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (x + Real.sqrt (x ^ 2 - 1)) ^ m / 2 ≤ chebReal m x := by
  dsimp only [chebReal]
  rw [zpow_natCast, zpow_neg_natCast_real]
  have hbase : 0 ≤ x + Real.sqrt (x ^ 2 - 1) := by linarith [Real.sqrt_nonneg (x ^ 2 - 1)]
  have hinv : 0 ≤ ((x + Real.sqrt (x ^ 2 - 1)) ^ m)⁻¹ := inv_nonneg.2 (pow_nonneg hbase m)
  linarith

/-- Monotonicity of `chebReal m` on `[1, ∞)`. -/
theorem chebReal_mono (m : ℕ) {x₁ x₂ : ℝ} (hx1 : 1 ≤ x₁) (hx12 : x₁ ≤ x₂) :
    chebReal m x₁ ≤ chebReal m x₂ := by
  let r₁ := x₁ + Real.sqrt (x₁ ^ 2 - 1)
  let r₂ := x₂ + Real.sqrt (x₂ ^ 2 - 1)
  have hr₁ : 1 ≤ r₁ := by linarith [Real.sqrt_nonneg (x₁ ^ 2 - 1)]
  have hr₁₂ : r₁ ≤ r₂ := by
    refine add_le_add hx12 (Real.sqrt_le_sqrt ?_)
    nlinarith
  let a := r₁ ^ m
  let b := r₂ ^ m
  have ha : 1 ≤ a := one_le_pow₀ hr₁
  have hab : a ≤ b := pow_le_pow_left₀ (by positivity) hr₁₂ m
  have ha_pos : 0 < a := zero_lt_one.trans_le ha
  have hb_pos : 0 < b := ha_pos.trans_le hab
  have hdiff : 0 ≤ (b - a) * (1 - (a * b)⁻¹) :=
    mul_nonneg (sub_nonneg.2 hab)
      (sub_nonneg.2 (inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ha (ha.trans hab))))
  have hsum : a + a⁻¹ ≤ b + b⁻¹ := by
    have hid : (b + b⁻¹) - (a + a⁻¹) = (b - a) * (1 - (a * b)⁻¹) := by
      field_simp [ha_pos.ne', hb_pos.ne']
      ring
    linarith
  have h1 : chebReal m x₁ = (a + a⁻¹) / 2 := by
    dsimp only [chebReal]
    rw [zpow_natCast, zpow_neg_natCast_real]
  have h2 : chebReal m x₂ = (b + b⁻¹) / 2 := by
    dsimp only [chebReal]
    rw [zpow_natCast, zpow_neg_natCast_real]
  rw [h1, h2]
  linarith

/-- Chebyshev uniform bound on `[-1, 1]`: for `x ∈ Set.Icc (-1) 1`, `|(T ℝ m).eval x| ≤ 1`. -/
theorem abs_eval_T_le_one_of_mem_Icc (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |(T ℝ m).eval x| ≤ 1 :=
  abs_eval_T_real_le_one m (abs_le.mpr hx)

private lemma isometry_toEuclideanLin_of_transpose_mul_self_eq_one {n k : ℕ}
    {Q : Matrix (Fin n) (Fin k) ℝ} (hQ : Qᵀ * Q = 1) (c : EuclideanSpace ℝ (Fin k)) :
    ‖Q.toEuclideanLin c‖ = ‖c‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  have h := Q.inner_toEuclideanLin_toEuclideanLin (1 : Matrix (Fin n) (Fin n) ℝ) c
  simpa only [toEuclideanLin_one_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, hQ] using h

private lemma norm_diagonal_toEuclideanLin_le {k : ℕ} (d : Fin k → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ i : Fin k, |d i| ≤ C) (c : EuclideanSpace ℝ (Fin k)) :
    ‖(Matrix.diagonal d).toEuclideanLin c‖ ≤ C * ‖c‖ := by
  refine le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hC (norm_nonneg _)) ?_
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : ((Matrix.diagonal d).toEuclideanLin c) i = d i * c i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]
  rw [hcoord, norm_mul, mul_pow, Real.norm_eq_abs (d i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)

private lemma spectral_decomp_mul_eq_add {n r s : ℕ}
    (Q : Matrix (Fin n) (Fin r) ℝ) (Q_perp : Matrix (Fin n) (Fin s) ℝ)
    (d₁ : Fin r → ℝ) (d₂ : Fin s → ℝ) :
    Matrix.fromCols Q Q_perp *
        Matrix.fromBlocks (Matrix.diagonal d₁) 0 0 (Matrix.diagonal d₂) *
        (Matrix.fromCols Q Q_perp)ᵀ =
      Q * Matrix.diagonal d₁ * Qᵀ + Q_perp * Matrix.diagonal d₂ * Q_perpᵀ := by
  rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_zero, Matrix.mul_zero, add_zero, zero_add,
    Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows]

private lemma aeval_spectral_decomp {n r s : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {μ : Fin r → ℝ} {μ_perp : Fin s → ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks (Matrix.diagonal μ) 0 0 (Matrix.diagonal μ_perp) *
      (Matrix.fromCols Q Q_perp)ᵀ) (p : ℝ[X]) :
    aeval A p =
      Q * Matrix.diagonal (fun i ↦ p.eval (μ i)) * Qᵀ +
        Q_perp * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) * Q_perpᵀ := by
  have hQpQ : Q_perpᵀ * Q = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  have hsum1 : Q * Qᵀ + Q_perp * Q_perpᵀ = 1 := by
    have h := fromCols_mul_transpose_eq_one hrs hQ hQp hQQp
    rwa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] at h
  have hA' : A = Q * Matrix.diagonal μ * Qᵀ + Q_perp * Matrix.diagonal μ_perp * Q_perpᵀ :=
    hA.trans (spectral_decomp_mul_eq_add Q Q_perp μ μ_perp)
  have hpow : ∀ m : ℕ,
      A ^ m = Q * Matrix.diagonal (fun i ↦ μ i ^ m) * Qᵀ +
        Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Q_perpᵀ := fun m ↦ by
    induction m with
    | zero => simpa using hsum1.symm
    | succ m ih =>
      rw [pow_succ, ih, hA']
      have hterm1 : (Q * Matrix.diagonal (fun i ↦ μ i ^ m) * Qᵀ) *
          (Q * Matrix.diagonal μ * Qᵀ) =
          Q * Matrix.diagonal (fun i ↦ μ i ^ (m + 1)) * Qᵀ := by
        calc (Q * Matrix.diagonal (fun i ↦ μ i ^ m) * Qᵀ) * (Q * Matrix.diagonal μ * Qᵀ)
            = Q * Matrix.diagonal (fun i ↦ μ i ^ m) * (Qᵀ * Q) * Matrix.diagonal μ * Qᵀ := by
              simp only [Matrix.mul_assoc]
          _ = Q * (Matrix.diagonal (fun i ↦ μ i ^ m) * Matrix.diagonal μ) * Qᵀ := by
              rw [hQ, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q * Matrix.diagonal (fun i ↦ μ i ^ (m + 1)) * Qᵀ := by
              simp only [Matrix.diagonal_mul_diagonal, pow_succ]
      have hterm2 : (Q * Matrix.diagonal (fun i ↦ μ i ^ m) * Qᵀ) *
          (Q_perp * Matrix.diagonal μ_perp * Q_perpᵀ) = 0 := by
        calc (Q * Matrix.diagonal (fun i ↦ μ i ^ m) * Qᵀ) *
              (Q_perp * Matrix.diagonal μ_perp * Q_perpᵀ)
            = Q * Matrix.diagonal (fun i ↦ μ i ^ m) * (Qᵀ * Q_perp) *
              Matrix.diagonal μ_perp * Q_perpᵀ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQQp]; simp only [Matrix.mul_zero, Matrix.zero_mul]
      have hterm3 : (Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Q_perpᵀ) *
          (Q * Matrix.diagonal μ * Qᵀ) = 0 := by
        calc (Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Q_perpᵀ) *
              (Q * Matrix.diagonal μ * Qᵀ)
            = Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * (Q_perpᵀ * Q) *
              Matrix.diagonal μ * Qᵀ := by simp only [Matrix.mul_assoc]
          _ = 0 := by rw [hQpQ]; simp only [Matrix.mul_zero, Matrix.zero_mul]
      have hterm4 : (Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Q_perpᵀ) *
          (Q_perp * Matrix.diagonal μ_perp * Q_perpᵀ) =
          Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ (m + 1)) * Q_perpᵀ := by
        calc (Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Q_perpᵀ) *
              (Q_perp * Matrix.diagonal μ_perp * Q_perpᵀ)
            = Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * (Q_perpᵀ * Q_perp) *
              Matrix.diagonal μ_perp * Q_perpᵀ := by simp only [Matrix.mul_assoc]
          _ = Q_perp * (Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Matrix.diagonal μ_perp) *
              Q_perpᵀ := by
              rw [hQp, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ (m + 1)) * Q_perpᵀ := by
              simp only [Matrix.diagonal_mul_diagonal, pow_succ]
      rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hterm1, hterm2, hterm3, hterm4,
        add_zero, zero_add]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, hp, hq]
    have h1 : Q * Matrix.diagonal (fun i ↦ eval (μ i) p) * Qᵀ +
        Q * Matrix.diagonal (fun i ↦ eval (μ i) q) * Qᵀ =
        Q * Matrix.diagonal (fun i ↦ eval (μ i) (p + q)) * Qᵀ := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      simp [eval_add]
    have h2 : Q_perp * Matrix.diagonal (fun j ↦ eval (μ_perp j) p) * Q_perpᵀ +
        Q_perp * Matrix.diagonal (fun j ↦ eval (μ_perp j) q) * Q_perpᵀ =
        Q_perp * Matrix.diagonal (fun j ↦ eval (μ_perp j) (p + q)) * Q_perpᵀ := by
      rw [← Matrix.add_mul, ← Matrix.mul_add, Matrix.diagonal_add]
      simp [eval_add]
    rw [← h1, ← h2]
    abel
  | monomial m c =>
    rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, hpow m,
      smul_add]
    have h1 : c • (Q * Matrix.diagonal (fun i ↦ μ i ^ m) * Qᵀ) =
        Q * Matrix.diagonal (fun i ↦ (monomial m c).eval (μ i)) * Qᵀ := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, eval_monomial,
        smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have h2 : c • (Q_perp * Matrix.diagonal (fun j ↦ μ_perp j ^ m) * Q_perpᵀ) =
        Q_perp * Matrix.diagonal (fun j ↦ (monomial m c).eval (μ_perp j)) * Q_perpᵀ := by
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, eval_monomial,
        smul_eq_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, h2]

private lemma starProjection_range_eq_mul_transpose {n r : ℕ}
    {Q : Matrix (Fin n) (Fin r) ℝ} (hQ : Qᵀ * Q = 1) (x : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range Q.toEuclideanLin).starProjection x = (Q * Qᵀ).toEuclideanLin x := by
  refine (LinearMap.range Q.toEuclideanLin).eq_starProjection_of_mem_of_inner_eq_zero ?_ ?_
  · refine ⟨Qᵀ.toEuclideanLin x, ?_⟩
    exact (toEuclideanLin_mul_apply Q Qᵀ x).symm
  · rintro _ ⟨c, rfl⟩
    rw [inner_sub_left]
    have hinner :
        ⟪(Q * Qᵀ).toEuclideanLin x, Q.toEuclideanLin c⟫_ℝ = ⟪x, Q.toEuclideanLin c⟫_ℝ := by
      calc ⟪(Q * Qᵀ).toEuclideanLin x, Q.toEuclideanLin c⟫_ℝ
          = ⟪Q.toEuclideanLin (Qᵀ.toEuclideanLin x), Q.toEuclideanLin c⟫_ℝ := by
              rw [toEuclideanLin_mul_apply Q Qᵀ x]
        _ = ⟪Qᵀ.toEuclideanLin x, (Q.toEuclideanLin).adjoint (Q.toEuclideanLin c)⟫_ℝ :=
              (LinearMap.adjoint_inner_right _ _ _).symm
        _ = ⟪Qᵀ.toEuclideanLin x, Qᵀ.toEuclideanLin (Q.toEuclideanLin c)⟫_ℝ := by
              rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
                Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = ⟪Qᵀ.toEuclideanLin x, c⟫_ℝ := by
              rw [← toEuclideanLin_mul_apply Qᵀ Q c, hQ, toEuclideanLin_one_apply]
        _ = ⟪(Q.toEuclideanLin).adjoint x, c⟫_ℝ := by
              rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
                Matrix.conjTranspose_eq_transpose_of_trivial]
        _ = ⟪x, Q.toEuclideanLin c⟫_ℝ := LinearMap.adjoint_inner_left _ _ _
    rw [hinner, sub_self]

private lemma starProjection_orthogonal_range_eq_mul_transpose {n r s : ℕ} (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    (x : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range Q.toEuclideanLin)ᗮ.starProjection x =
      (Q_perp * Q_perpᵀ).toEuclideanLin x := by
  have hsum1 : Q * Qᵀ + Q_perp * Q_perpᵀ = 1 := by
    have h := fromCols_mul_transpose_eq_one hrs hQ hQp hQQp
    rwa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows] at h
  rw [Submodule.starProjection_orthogonal_val, starProjection_range_eq_mul_transpose hQ]
  have hsub : 1 - Q * Qᵀ = Q_perp * Q_perpᵀ := by rw [← hsum1]; simp
  rw [← hsub, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply]

private lemma starProjection_aeval_apply {n r s : ℕ} (hrs : r + s = n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {μ : Fin r → ℝ} {μ_perp : Fin s → ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks (Matrix.diagonal μ) 0 0 (Matrix.diagonal μ_perp) *
      (Matrix.fromCols Q Q_perp)ᵀ) (p : ℝ[X]) (w : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range Q.toEuclideanLin).starProjection (aeval A.toEuclideanLin p w) =
      Q.toEuclideanLin ((Matrix.diagonal (fun i ↦ p.eval (μ i))).toEuclideanLin
        (Qᵀ.toEuclideanLin ((LinearMap.range Q.toEuclideanLin).starProjection w))) := by
  rw [Matrix.aeval_toEuclideanLin_eq, starProjection_range_eq_mul_transpose hQ,
    starProjection_range_eq_mul_transpose hQ,
    ← toEuclideanLin_mul_apply (Q * Qᵀ) (aeval A p),
    ← toEuclideanLin_mul_apply Qᵀ (Q * Qᵀ),
    ← toEuclideanLin_mul_apply (Matrix.diagonal (fun i ↦ p.eval (μ i))) (Qᵀ * (Q * Qᵀ)),
    ← toEuclideanLin_mul_apply Q _]
  refine congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Z.toEuclideanLin w) ?_
  rw [aeval_spectral_decomp hrs hQ hQp hQQp hA p]
  calc
    (Q * Qᵀ) * (Q * Matrix.diagonal (fun i ↦ p.eval (μ i)) * Qᵀ +
        Q_perp * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) * Q_perpᵀ)
        = Q * (Qᵀ * Q) * Matrix.diagonal (fun i ↦ p.eval (μ i)) * Qᵀ +
          Q * (Qᵀ * Q_perp) * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) * Q_perpᵀ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = Q * Matrix.diagonal (fun i ↦ p.eval (μ i)) * Qᵀ := by
          rw [hQ, hQQp]
          simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    _ = Q * Matrix.diagonal (fun i ↦ p.eval (μ i)) * (Qᵀ * Q) * Qᵀ := by
          rw [hQ, Matrix.mul_one]
    _ = Q * (Matrix.diagonal (fun i ↦ p.eval (μ i)) * (Qᵀ * (Q * Qᵀ))) := by
          simp only [Matrix.mul_assoc]

private lemma starProjection_orthogonal_aeval_apply {n r s : ℕ} (hrs : r + s = n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {μ : Fin r → ℝ} {μ_perp : Fin s → ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks (Matrix.diagonal μ) 0 0 (Matrix.diagonal μ_perp) *
      (Matrix.fromCols Q Q_perp)ᵀ) (p : ℝ[X]) (w : EuclideanSpace ℝ (Fin n)) :
    (LinearMap.range Q.toEuclideanLin)ᗮ.starProjection (aeval A.toEuclideanLin p w) =
      Q_perp.toEuclideanLin ((Matrix.diagonal (fun j ↦ p.eval (μ_perp j))).toEuclideanLin
        (Q_perpᵀ.toEuclideanLin ((LinearMap.range Q.toEuclideanLin)ᗮ.starProjection w))) := by
  have hQpQ : Q_perpᵀ * Q = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQQp
  rw [Matrix.aeval_toEuclideanLin_eq,
    starProjection_orthogonal_range_eq_mul_transpose hrs hQ hQp hQQp,
    starProjection_orthogonal_range_eq_mul_transpose hrs hQ hQp hQQp,
    ← toEuclideanLin_mul_apply (Q_perp * Q_perpᵀ) (aeval A p),
    ← toEuclideanLin_mul_apply Q_perpᵀ (Q_perp * Q_perpᵀ),
    ← toEuclideanLin_mul_apply (Matrix.diagonal (fun j ↦ p.eval (μ_perp j)))
      (Q_perpᵀ * (Q_perp * Q_perpᵀ)),
    ← toEuclideanLin_mul_apply Q_perp _]
  refine congrArg (fun Z : Matrix (Fin n) (Fin n) ℝ ↦ Z.toEuclideanLin w) ?_
  rw [aeval_spectral_decomp hrs hQ hQp hQQp hA p]
  calc
    (Q_perp * Q_perpᵀ) * (Q * Matrix.diagonal (fun i ↦ p.eval (μ i)) * Qᵀ +
        Q_perp * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) * Q_perpᵀ)
        = Q_perp * (Q_perpᵀ * Q) * Matrix.diagonal (fun i ↦ p.eval (μ i)) * Qᵀ +
          Q_perp * (Q_perpᵀ * Q_perp) * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) *
            Q_perpᵀ := by
            simp only [Matrix.mul_add, Matrix.mul_assoc]
    _ = Q_perp * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) * Q_perpᵀ := by
          rw [hQpQ, hQp]
          simp only [Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul, zero_add]
    _ = Q_perp * Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) * (Q_perpᵀ * Q_perp) * Q_perpᵀ := by
          rw [hQp, Matrix.mul_one]
    _ = Q_perp * (Matrix.diagonal (fun j ↦ p.eval (μ_perp j)) *
          (Q_perpᵀ * (Q_perp * Q_perpᵀ))) := by
          simp only [Matrix.mul_assoc]

private lemma norm_transpose_starProjection_orthogonal_eq {n r s : ℕ} (hrs : r + s = n)
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖Q_perpᵀ.toEuclideanLin ((LinearMap.range Q.toEuclideanLin)ᗮ.starProjection w)‖ =
      ‖(LinearMap.range Q.toEuclideanLin)ᗮ.starProjection w‖ := by
  have hrec : Q_perp.toEuclideanLin (Q_perpᵀ.toEuclideanLin
      ((LinearMap.range Q.toEuclideanLin)ᗮ.starProjection w)) =
      (LinearMap.range Q.toEuclideanLin)ᗮ.starProjection w := by
    rw [starProjection_orthogonal_range_eq_mul_transpose hrs hQ hQp hQQp,
      ← toEuclideanLin_mul_apply Q_perpᵀ (Q_perp * Q_perpᵀ),
      ← toEuclideanLin_mul_apply Q_perp (Q_perpᵀ * (Q_perp * Q_perpᵀ))]
    have hmul : Q_perp * (Q_perpᵀ * (Q_perp * Q_perpᵀ)) = Q_perp * Q_perpᵀ := by
      calc Q_perp * (Q_perpᵀ * (Q_perp * Q_perpᵀ))
          = Q_perp * ((Q_perpᵀ * Q_perp) * Q_perpᵀ) := by simp only [Matrix.mul_assoc]
        _ = Q_perp * Q_perpᵀ := by rw [hQp, Matrix.one_mul]
    rw [hmul]
  conv_rhs => rw [← hrec]
  exact (isometry_toEuclideanLin_of_transpose_mul_self_eq_one hQp _).symm

/-- **Chebyshev subspace acceleration**: for symmetric `A` diagonalized by orthogonal
`[Q, Q_perp]` with `lamBd ≤ μ i ≤ lamMax` on `Q`, `lamMin ≤ μ_perp j ≤ lamBdNext` on
`Q_perp`, `lamBdNext < lamBd`, `1 ≤ d ≤ ℓ`, and
`(LinearMap.range Q.toEuclideanLin).directedProjectionGap (blockKrylovSubspace A Ω d) < 1`,
the tangent of the largest principal angle from `range Q` to `blockKrylovSubspace A Ω ℓ` decays
by at least `1 / chebReal (ℓ - d) (1 + 2 * (lamBd - lamBdNext) / (lamMax - lamMin))`. -/
theorem tan_principalAngles_zero_blockKrylovSubspace_le_cheb
    {n r s b d ℓ : ℕ} (hrs : r + s = n)
    {A : Matrix (Fin n) (Fin n) ℝ} {Ω : Matrix (Fin n) (Fin b) ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {Q_perp : Matrix (Fin n) (Fin s) ℝ}
    (hQ : Qᵀ * Q = 1) (hQp : Q_perpᵀ * Q_perp = 1) (hQQp : Qᵀ * Q_perp = 0)
    {μ : Fin r → ℝ} {μ_perp : Fin s → ℝ}
    (hA : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks (Matrix.diagonal μ) 0 0 (Matrix.diagonal μ_perp) *
      (Matrix.fromCols Q Q_perp)ᵀ)
    (hd : 1 ≤ d) (hdℓ : d ≤ ℓ)
    {lamMin lamBdNext lamBd lamMax : ℝ}
    (hμ : ∀ i : Fin r, lamBd ≤ μ i ∧ μ i ≤ lamMax)
    (hμ_perp : ∀ j : Fin s, lamMin ≤ μ_perp j ∧ μ_perp j ≤ lamBdNext)
    (hsep : lamBdNext < lamBd)
    (hgap : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace A Ω d) < 1) :
    Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω ℓ) 0) ≤
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
          (blockKrylovSubspace A Ω d) 0) /
        chebReal (ℓ - d) (1 + 2 * (lamBd - lamBdNext) / (lamMax - lamMin)) := by
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.range Q.toEuclideanLin
  let Vd := blockKrylovSubspace A Ω d
  let Vℓ := blockKrylovSubspace A Ω ℓ
  change Real.tan (U.principalAngles Vℓ 0) ≤
    Real.tan (U.principalAngles Vd 0) /
      chebReal (ℓ - d) (1 + 2 * (lamBd - lamBdNext) / (lamMax - lamMin))
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hUbot : U = ⊥ := by
      rw [eq_bot_iff]
      rintro _ ⟨c, rfl⟩
      have hc : c = 0 := Subsingleton.elim c 0
      simp [hc]
    have h0 : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
        U.principalAngles W 0 = 0 := fun W ↦ by
      rw [Submodule.principalAngles_apply, Submodule.principalSines_zero,
        (Submodule.directedProjectionGap_eq_zero_iff U W).2 (by rw [hUbot]; exact bot_le),
        Real.arcsin_zero]
    rw [h0 Vℓ, h0 Vd, Real.tan_zero, zero_div]
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · have hUtop : U = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hQQt : Q * Qᵀ = 1 := by
        have h := fromCols_mul_transpose_eq_one hrs hQ hQp hQQp
        have hQp0 : Q_perp = 0 := Matrix.ext fun i j ↦ Fin.elim0 j
        simpa [Matrix.transpose_fromCols, Matrix.fromCols_mul_fromRows, hQp0] using h
      refine ⟨Qᵀ.toEuclideanLin x, ?_⟩
      rw [← toEuclideanLin_mul_apply Q Qᵀ, hQQt, toEuclideanLin_one_apply]
    have hdisj : Disjoint U Vdᗮ :=
      Submodule.disjoint_orthogonal_of_directedProjectionGap_lt_one U Vd hgap
    have hVd_top : Vd = ⊤ := by
      rw [hUtop, top_disjoint] at hdisj
      rw [← Submodule.orthogonal_orthogonal Vd, hdisj, Submodule.bot_orthogonal_eq_top]
    have hVℓ_top : Vℓ = ⊤ := top_unique (hVd_top ▸ blockKrylovSubspace_mono A Ω hdℓ)
    have hle_d : U ≤ Vd := by rw [hVd_top]; exact le_top
    have hle_ℓ : U ≤ Vℓ := by rw [hVℓ_top]; exact le_top
    rw [Submodule.principalAngles_apply, Submodule.principalAngles_apply,
      Submodule.principalSines_zero, Submodule.principalSines_zero,
      (Submodule.directedProjectionGap_eq_zero_iff U Vℓ).2 hle_ℓ,
      (Submodule.directedProjectionGap_eq_zero_iff U Vd).2 hle_d,
      Real.arcsin_zero, Real.tan_zero, zero_div]
  have i₀ : Fin r := ⟨0, hr_pos⟩
  have j₀ : Fin s := ⟨0, hs_pos⟩
  have hlamMin_le_bdNext : lamMin ≤ lamBdNext := (hμ_perp j₀).1.trans (hμ_perp j₀).2
  have hlamBd_le_max : lamBd ≤ lamMax := (hμ i₀).1.trans (hμ i₀).2
  have hspan_pos : 0 < lamMax - lamMin := by linarith
  have hx0_ge : 1 ≤ 1 + 2 * (lamBd - lamBdNext) / (lamMax - lamMin) := by
    have : 0 ≤ 2 * (lamBd - lamBdNext) / (lamMax - lamMin) :=
      div_nonneg (by linarith) hspan_pos.le
    linarith
  set x₀ : ℝ := 1 + 2 * (lamBd - lamBdNext) / (lamMax - lamMin)
  set C_cheb : ℝ := chebReal (ℓ - d) x₀
  have hC_ge : 1 ≤ C_cheb := one_le_chebReal (ℓ - d) hx0_ge
  have hC_pos : 0 < C_cheb := zero_lt_one.trans_le hC_ge
  rcases eq_or_lt_of_le hdℓ with rfl | hdℓ_lt
  · dsimp only [Vℓ, Vd, C_cheb]
    rw [Nat.sub_self, chebReal_zero, div_one]
  have hm_pos : 0 < ℓ - d := Nat.sub_pos_of_lt hdℓ_lt
  have htan_d_nn : 0 ≤ Real.tan (U.principalAngles Vd 0) :=
    Real.tan_nonneg_of_nonneg_of_le_pi_div_two (U.principalAngles_nonneg Vd 0)
      (U.principalAngles_le_pi_div_two Vd 0)
  have lift_via_poly : ∀ (p : ℝ[X]) (M C : ℝ), 0 ≤ M → 0 < C →
      p.natDegree ≤ ℓ - d →
      (∀ i : Fin r, C ≤ p.eval (μ i)) →
      (∀ j : Fin s, |p.eval (μ_perp j)| ≤ M) →
      Real.tan (U.principalAngles Vℓ 0) ≤
        Real.tan (U.principalAngles Vd 0) * M / C := by
    intro p M C hM hC hp_deg hp_Q hp_Qp
    let K : ℝ := Real.tan (U.principalAngles Vd 0) * M / C
    have hK0 : 0 ≤ K := by positivity
    refine (tan_principalAngles_zero_le_of_exists_lift U Vℓ hK0 fun u hu ↦ ?_).2
    let c : EuclideanSpace ℝ (Fin r) := Qᵀ.toEuclideanLin u
    have hu_rec : Q.toEuclideanLin c = u := by
      have hu_proj : U.starProjection u = u := Submodule.starProjection_eq_self_iff.2 hu
      rw [starProjection_range_eq_mul_transpose hQ, toEuclideanLin_mul_apply Q Qᵀ] at hu_proj
      exact hu_proj
    have hc_norm : ‖c‖ = ‖u‖ := by
      rw [← hu_rec]
      exact (isometry_toEuclideanLin_of_transpose_mul_self_eq_one hQ c).symm
    let u_tilde : EuclideanSpace ℝ (Fin n) :=
      Q.toEuclideanLin ((Matrix.diagonal (fun i ↦ (p.eval (μ i))⁻¹)).toEuclideanLin c)
    have hu_tilde_mem : u_tilde ∈ U := ⟨_, rfl⟩
    have hu_tilde_norm : ‖u_tilde‖ ≤ C⁻¹ * ‖u‖ := by
      rw [isometry_toEuclideanLin_of_transpose_mul_self_eq_one hQ, ← hc_norm]
      refine norm_diagonal_toEuclideanLin_le _ (inv_nonneg.2 hC.le) (fun i ↦ ?_) c
      have hpi_pos : 0 < p.eval (μ i) := hC.trans_le (hp_Q i)
      rw [abs_of_pos (inv_pos.2 hpi_pos)]
      exact inv_anti₀ hC (hp_Q i)
    obtain ⟨w_tilde, hw_tilde_mem, hw_tilde_proj, hw_tilde_orth⟩ :=
      exists_starProjection_eq_and_norm_orthogonal_le_tan U Vd hgap hu_tilde_mem
    let w : EuclideanSpace ℝ (Fin n) := aeval A.toEuclideanLin p w_tilde
    have hw_mem : w ∈ Vℓ := aeval_mem_blockKrylovSubspace hw_tilde_mem hd hdℓ hp_deg
    have hw_proj : U.starProjection w = u := by
      rw [show w = aeval A.toEuclideanLin p w_tilde from rfl,
        starProjection_aeval_apply hrs hQ hQp hQQp hA p w_tilde, hw_tilde_proj]
      have hQtQ : Qᵀ.toEuclideanLin u_tilde =
          (Matrix.diagonal (fun i ↦ (p.eval (μ i))⁻¹)).toEuclideanLin c := by
        dsimp only [u_tilde]
        rw [← toEuclideanLin_mul_apply Qᵀ Q, hQ, toEuclideanLin_one_apply]
      rw [hQtQ]
      have hdiag_cancel :
          (Matrix.diagonal (fun i ↦ p.eval (μ i))).toEuclideanLin
            ((Matrix.diagonal (fun i ↦ (p.eval (μ i))⁻¹)).toEuclideanLin c) = c := by
        rw [← toEuclideanLin_mul_apply (Matrix.diagonal (fun i ↦ p.eval (μ i)))
          (Matrix.diagonal (fun i ↦ (p.eval (μ i))⁻¹)), Matrix.diagonal_mul_diagonal]
        have hid : (fun i : Fin r ↦ p.eval (μ i) * (p.eval (μ i))⁻¹) = fun _ ↦ (1 : ℝ) := by
          ext i
          exact mul_inv_cancel₀ (hC.trans_le (hp_Q i)).ne'
        rw [hid, Matrix.diagonal_one, toEuclideanLin_one_apply]
      rw [hdiag_cancel, hu_rec]
    have hw_orth : ‖Uᗮ.starProjection w‖ ≤ K * ‖u‖ := by
      rw [show w = aeval A.toEuclideanLin p w_tilde from rfl,
        starProjection_orthogonal_aeval_apply hrs hQ hQp hQQp hA p w_tilde,
        isometry_toEuclideanLin_of_transpose_mul_self_eq_one hQp]
      calc
        ‖(Matrix.diagonal (fun j ↦ p.eval (μ_perp j))).toEuclideanLin
            (Q_perpᵀ.toEuclideanLin (Uᗮ.starProjection w_tilde))‖
            ≤ M * ‖Q_perpᵀ.toEuclideanLin (Uᗮ.starProjection w_tilde)‖ :=
              norm_diagonal_toEuclideanLin_le _ hM hp_Qp _
        _ = M * ‖Uᗮ.starProjection w_tilde‖ := by
              rw [norm_transpose_starProjection_orthogonal_eq hrs hQ hQp hQQp w_tilde]
        _ ≤ M * (Real.tan (U.principalAngles Vd 0) * ‖u_tilde‖) :=
              mul_le_mul_of_nonneg_left hw_tilde_orth hM
        _ ≤ M * (Real.tan (U.principalAngles Vd 0) * (C⁻¹ * ‖u‖)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hu_tilde_norm htan_d_nn) hM
        _ = K * ‖u‖ := by dsimp only [K]; ring
    exact ⟨w, hw_mem, hw_proj, hw_orth⟩
  rcases eq_or_lt_of_le hlamMin_le_bdNext with h_eq | h_lt
  · let p : ℝ[X] := (X - C lamMin) ^ (ℓ - d)
    have hp_deg : p.natDegree ≤ ℓ - d := by
      refine natDegree_pow_le.trans ?_
      have hlin : (X - C lamMin : ℝ[X]).natDegree ≤ 1 :=
        (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
      exact (Nat.mul_le_mul_left (ℓ - d) hlin).trans_eq (mul_one _)
    have hgap_pos : 0 < lamBd - lamMin := by linarith
    have hp_Q : ∀ i : Fin r, (lamBd - lamMin) ^ (ℓ - d) ≤ p.eval (μ i) := fun i ↦ by
      simp only [p, eval_pow, eval_sub, eval_X, eval_C]
      exact pow_le_pow_left₀ hgap_pos.le (by linarith [(hμ i).1]) (ℓ - d)
    have hp_Qp : ∀ j : Fin s, |p.eval (μ_perp j)| ≤ 0 := fun j ↦ by
      have hmj : μ_perp j = lamMin :=
        le_antisymm ((hμ_perp j).2.trans h_eq.symm.le) (hμ_perp j).1
      simp [p, hmj, zero_pow hm_pos.ne']
    have hle0 := lift_via_poly p 0 ((lamBd - lamMin) ^ (ℓ - d)) le_rfl (pow_pos hgap_pos _)
      hp_deg hp_Q hp_Qp
    rw [mul_zero, zero_div] at hle0
    exact hle0.trans (div_nonneg htan_d_nn hC_pos.le)
  · have hsub_pos : 0 < lamBdNext - lamMin := sub_pos.2 h_lt
    let L : ℝ[X] :=
      C (2 / (lamBdNext - lamMin)) * X - C ((lamMin + lamBdNext) / (lamBdNext - lamMin))
    let p : ℝ[X] := (T ℝ ((ℓ - d : ℕ) : ℤ)).comp L
    have hp_deg : p.natDegree ≤ ℓ - d := by
      refine natDegree_comp_le.trans ?_
      have hL_deg : L.natDegree ≤ 1 := by
        refine (natDegree_sub_le _ _).trans (max_le ?_ (by simp))
        exact natDegree_mul_le.trans (by simp)
      have hT_deg : (T ℝ ((ℓ - d : ℕ) : ℤ)).natDegree = ℓ - d := by
        rw [natDegree_T, Int.natAbs_natCast]
      rw [hT_deg]
      exact (Nat.mul_le_mul_left (ℓ - d) hL_deg).trans_eq (mul_one _)
    have hL_eval : ∀ t : ℝ, L.eval t = (2 * t - (lamMin + lamBdNext)) / (lamBdNext - lamMin) :=
      fun t ↦ by
        simp only [L, eval_sub, eval_mul, eval_C, eval_X]
        ring
    have hp_Qp : ∀ j : Fin s, |p.eval (μ_perp j)| ≤ 1 := fun j ↦ by
      dsimp only [p]
      rw [eval_comp, hL_eval]
      refine abs_eval_T_le_one_of_mem_Icc (ℓ - d) ⟨?_, ?_⟩
      · rw [le_div_iff₀ hsub_pos]; linarith [(hμ_perp j).1]
      · rw [div_le_iff₀ hsub_pos]; linarith [(hμ_perp j).2]
    have hp_Q : ∀ i : Fin r, C_cheb ≤ p.eval (μ i) := fun i ↦ by
      have hx0_le : x₀ ≤ L.eval (μ i) := by
        rw [hL_eval]
        have hid : (2 * μ i - (lamMin + lamBdNext)) / (lamBdNext - lamMin) =
            1 + 2 * (μ i - lamBdNext) / (lamBdNext - lamMin) := by
          field_simp [hsub_pos.ne']
          ring
        rw [hid]
        have hnum : lamBd - lamBdNext ≤ μ i - lamBdNext := by linarith [(hμ i).1]
        have hden : lamBdNext - lamMin ≤ lamMax - lamMin := by linarith
        have hstep1 : 2 * (lamBd - lamBdNext) / (lamMax - lamMin) ≤
            2 * (lamBd - lamBdNext) / (lamBdNext - lamMin) :=
          div_le_div_of_nonneg_left (by linarith) hsub_pos hden
        have hstep2 : 2 * (lamBd - lamBdNext) / (lamBdNext - lamMin) ≤
            2 * (μ i - lamBdNext) / (lamBdNext - lamMin) :=
          div_le_div_of_nonneg_right (by linarith) hsub_pos.le
        dsimp only [x₀]
        linarith
      have hmono := chebReal_mono (ℓ - d) hx0_ge hx0_le
      rw [chebReal_eq_eval_T (ℓ - d) (hx0_ge.trans hx0_le)] at hmono
      simpa [p, eval_comp, C_cheb] using hmono
    have hle := lift_via_poly p 1 C_cheb zero_le_one hC_pos hp_deg hp_Q hp_Qp
    simpa only [mul_one] using hle

end ChebyshevAcceleration

/-! ### 4. Concrete `Fin 3` non-vacuity witness -/

section Witness

open scoped Matrix.Norms.L2Operator

/-- **Concrete `Fin 3` witness for Chebyshev subspace acceleration**: for
`A = diagonal ![4, 0, 2]`, `Ω = [1, 1, 1]ᵀ` (`b = 1`), `Q = [1, 0, 0]ᵀ`, `Q_perp = [e₁, e₂]`
(`d = 1`, `ℓ = 2`), the initial angle gap is `< 1` with `tan θ₁ = √2`, `chebReal 1 2 = 2`,
and `0 < tan θ₂ ≤ tan θ₁ / chebReal 1 2 < tan θ₁`. -/
theorem blockKrylov_cheb_decay_finThree_witness :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 0, 2]
    let Ω : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let Q : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    A.IsHermitian ∧
      (LinearMap.range Q.toEuclideanLin).directedProjectionGap (blockKrylovSubspace A Ω 1) < 1 ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 1) 0) = √2 ∧
      chebReal (2 - 1) (1 + 2 * (4 - 2) / (4 - 0)) = 2 ∧
      0 < Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 2) 0) ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 2) 0) ≤
          Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
            (blockKrylovSubspace A Ω 1) 0) /
            chebReal (2 - 1) (1 + 2 * (4 - 2) / (4 - 0)) ∧
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 2) 0) <
          Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
            (blockKrylovSubspace A Ω 1) 0) := by
  dsimp only
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, 0, 2]
  let Ω : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
  let Q : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Q_perp : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j.succ then 1 else 0
  let μ : Fin 1 → ℝ := ![4]
  let μ_perp : Fin 2 → ℝ := ![0, 2]
  have hAsym : A.IsHermitian := Matrix.isHermitian_diagonal _
  have hQ : Qᵀ * Q = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Matrix.mul_apply]
  have hQp : Q_perpᵀ * Q_perp = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q_perp, Matrix.mul_apply]
  have hQQp : Qᵀ * Q_perp = 0 := by
    ext i j; fin_cases i; fin_cases j <;> simp [Q, Q_perp, Matrix.mul_apply]
  have hA_decomp : A = Matrix.fromCols Q Q_perp *
      Matrix.fromBlocks (Matrix.diagonal μ) 0 0 (Matrix.diagonal μ_perp) *
      (Matrix.fromCols Q Q_perp)ᵀ := by
    rw [spectral_decomp_mul_eq_add]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Q, Q_perp, μ, μ_perp, Matrix.mul_apply]
  have hK1_eq : blockKrylovSubspace A Ω 1 = LinearMap.range Ω.toEuclideanLin := by
    rw [blockKrylovSubspace_eq_iSup_range]
    refine le_antisymm (iSup_le fun j ↦ by
      fin_cases j; simp [pow_zero, Matrix.one_mul])
      (le_iSup_of_le 0 (by simp [pow_zero, Matrix.one_mul]))
  have hQtΩ : Qᵀ * Ω = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [Q, Ω, Matrix.mul_apply]
  have hQptΩ : Q_perpᵀ * Ω = Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q_perp, Ω, Matrix.mul_apply]
  have hfromCols := tan_maxPrincipalAngle_range_fromCols_inv (show 1 + 2 = 3 by rfl)
    Q Q_perp hQ hQp hQQp Ω (hQtΩ.symm ▸ isUnit_one)
  have hnorm_R : ‖Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)‖ = √2 := by
    let R : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    have happly : ∀ x : EuclideanSpace ℝ (Fin 1), ‖R.toEuclideanLin x‖ = √2 * ‖x‖ := fun x ↦ by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq,
        EuclideanSpace.norm_sq_eq]
      simp [R, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    refine le_antisymm ?_ ?_
    · rw [Matrix.l2_opNorm_def]
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg 2) fun x ↦ ?_
      change ‖R.toEuclideanLin x‖ ≤ √2 * ‖x‖
      exact (happly x).le
    · let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
      have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.single, PiLp.norm_single]
      have h1 := R.l2_opNorm_mulVec e₀
      change ‖R.toEuclideanLin e₀‖ ≤ ‖R‖ * ‖e₀‖ at h1
      simp only [happly e₀, he₀, mul_one] at h1
      exact h1
  have hfinQ : Module.finrank ℝ (LinearMap.range Q.toEuclideanLin) = 1 := by
    have hQinj : Function.Injective Q.toEuclideanLin := by
      intro x y hxy
      have h := congrArg Qᵀ.toEuclideanLin hxy
      rwa [← toEuclideanLin_mul_apply Qᵀ Q, ← toEuclideanLin_mul_apply Qᵀ Q, hQ,
        toEuclideanLin_one_apply, toEuclideanLin_one_apply] at h
    simpa [finrank_euclideanSpace] using LinearMap.finrank_range_of_inj hQinj
  have htan1 : Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
      (blockKrylovSubspace A Ω 1) 0) = √2 := by
    rw [hK1_eq, ← Submodule.maxPrincipalAngle_eq_principalAngles_zero _ _
      (hfinQ.trans hfromCols.1.symm), hfromCols.2, hQtΩ, hQptΩ, inv_one, Matrix.mul_one, hnorm_R]
  have hgap1 : (LinearMap.range Q.toEuclideanLin).directedProjectionGap
      (blockKrylovSubspace A Ω 1) < 1 := by
    have hU := (tan_principalAngles_zero_le_of_exists_lift
      (LinearMap.range Q.toEuclideanLin) (blockKrylovSubspace A Ω 1) (Real.sqrt_nonneg 2)
      fun u hu ↦ by
        obtain ⟨c, rfl⟩ := hu
        refine ⟨Ω.toEuclideanLin c, hK1_eq ▸ ⟨c, rfl⟩, ?_, ?_⟩
        · rw [starProjection_range_eq_mul_transpose hQ, ← toEuclideanLin_mul_apply (Q * Qᵀ) Ω,
            Matrix.mul_assoc, hQtΩ, Matrix.mul_one]
        · rw [starProjection_orthogonal_range_eq_mul_transpose
            (show 1 + 2 = 3 by rfl) hQ hQp hQQp]
          have hQp_apply : (Q_perp * Q_perpᵀ).toEuclideanLin (Ω.toEuclideanLin c) =
              Q_perp.toEuclideanLin ((Q_perpᵀ * Ω).toEuclideanLin c) := by
            rw [← toEuclideanLin_mul_apply (Q_perp * Q_perpᵀ) Ω,
              ← toEuclideanLin_mul_apply Q_perp (Q_perpᵀ * Ω), Matrix.mul_assoc]
          rw [hQp_apply, isometry_toEuclideanLin_of_transpose_mul_self_eq_one hQp,
            isometry_toEuclideanLin_of_transpose_mul_self_eq_one hQ, hQptΩ]
          have hnorm_x : ‖(Matrix.of fun (_ : Fin 2) (_ : Fin 1) ↦ (1 : ℝ)).toEuclideanLin c‖ =
              √2 * ‖c‖ := by
            refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 ?_
            rw [mul_pow, Real.sq_sqrt (by norm_num), EuclideanSpace.norm_sq_eq,
              EuclideanSpace.norm_sq_eq]
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
          exact hnorm_x.le).1
    have hlt : √2 / √(1 + (√2) ^ 2) < 1 := by
      rw [Real.sq_sqrt (by norm_num), div_lt_one (Real.sqrt_pos.2 (by norm_num))]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    exact hU.trans_lt hlt
  have hcheb : chebReal (2 - 1) (1 + 2 * (4 - 2) / (4 - 0)) = 2 := by
    have harg : (1 + 2 * (4 - 2) / (4 - 0) : ℝ) = 2 := by norm_num
    rw [harg, show 2 - 1 = 1 from rfl, chebReal_eq_eval_T 1 (by norm_num)]
    simp
  have hdecay :
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 2) 0) ≤
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 1) 0) /
        chebReal (2 - 1) (1 + 2 * (4 - 2) / (4 - 0)) :=
    tan_principalAngles_zero_blockKrylovSubspace_le_cheb (show 1 + 2 = 3 by rfl)
      hQ hQp hQQp hA_decomp le_rfl (by omega)
      (fun i ↦ by fin_cases i; norm_num [μ])
      (fun j ↦ by fin_cases j <;> norm_num [μ_perp])
      (by norm_num) hgap1
  have hstrict :
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 2) 0) <
      Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 1) 0) := by
    have hpos1 : 0 < Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 1) 0) := by
      rw [htan1]; positivity
    exact hdecay.trans_lt (by rw [hcheb]; linarith)
  have htan2_pos :
      0 < Real.tan ((LinearMap.range Q.toEuclideanLin).principalAngles
        (blockKrylovSubspace A Ω 2) 0) := by
    let U := LinearMap.range Q.toEuclideanLin
    let V₁ := blockKrylovSubspace A Ω 1
    let V₂ := blockKrylovSubspace A Ω 2
    have hgap2_le : U.directedProjectionGap V₂ ≤ U.directedProjectionGap V₁ := by
      refine (Submodule.directedProjectionGap_le_iff U V₂
        (U.directedProjectionGap_nonneg V₁)).2 fun u hu ↦ ?_
      have hmin : ‖V₂ᗮ.starProjection u‖ ≤ ‖V₁ᗮ.starProjection u‖ := by
        rw [Submodule.starProjection_orthogonal_val, Submodule.starProjection_orthogonal_val,
          Submodule.starProjection_minimal]
        exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ ↦ norm_nonneg _⟩
          (⟨V₁.starProjection u,
            blockKrylovSubspace_mono A Ω (by omega : 1 ≤ 2) (V₁.starProjection_apply_mem u)⟩ : V₂)
      exact hmin.trans ((Submodule.directedProjectionGap_le_iff U V₁
        (U.directedProjectionGap_nonneg V₁)).1 le_rfl u hu)
    have hgap2_lt : U.directedProjectionGap V₂ < 1 := hgap2_le.trans_lt hgap1
    have hnot_le : ¬ U ≤ V₂ := by
      intro hle
      let e₀ : EuclideanSpace ℝ (Fin 3) := Q.toEuclideanLin (EuclideanSpace.single 0 1)
      have he₀_V2 : e₀ ∈ V₂ := hle ⟨EuclideanSpace.single 0 1, rfl⟩
      rw [mem_blockKrylovSubspace_iff_exists_poly] at he₀_V2
      obtain ⟨p, hp, heq⟩ := he₀_V2
      rw [Fin.sum_univ_one] at heq
      let q : ℝ[X] := p 0
      have hq_deg : q.degree < ((2 : ℕ) : WithBot ℕ) := Polynomial.mem_degreeLT.1 (hp 0)
      have hq_eq : q = C (q.coeff 0) + C (q.coeff 1) * X := by
        ext k
        rcases k with _ | _ | k
        · simp
        · simp
        · have hk : q.coeff (k + 2) = 0 :=
            coeff_eq_zero_of_degree_lt
              (hq_deg.trans_le (WithBot.coe_le_coe.2 (Nat.le_add_left 2 k)))
          simp [hk]
      have haeval_diag : ∀ x : ℝ[X],
          aeval A.toEuclideanLin x (WithLp.toLp 2 (Ω.col 0)) =
            WithLp.toLp 2 (fun i : Fin 3 ↦ x.eval ((![4, 0, 2] : Fin 3 → ℝ) i)) := fun x ↦ by
        rw [Matrix.aeval_toEuclideanLin_eq]
        have hdiag_x : aeval A x =
            Matrix.diagonal fun i : Fin 3 ↦ x.eval ((![4, 0, 2] : Fin 3 → ℝ) i) := by
          simpa [A, inv_one] using
            Matrix.aeval_conj_diagonal (V := (1 : Matrix (Fin 3) (Fin 3) ℝ))
              isUnit_one (![4, 0, 2] : Fin 3 → ℝ)
              (by rw [Matrix.one_mul, inv_one, Matrix.mul_one]) x
        rw [hdiag_x]
        ext i
        simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_diagonal, Ω, Matrix.col]
      have heq' := heq
      rw [haeval_diag q] at heq'
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq'
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) heq'
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) heq'
      have he0_0 : e₀.ofLp 0 = 1 := by
        simp [e₀, Matrix.toLpLin_apply, EuclideanSpace.single, Q]
      have he0_1 : e₀.ofLp 1 = 0 := by
        simp [e₀, Matrix.toLpLin_apply, EuclideanSpace.single, Q]
      have he0_2 : e₀.ofLp 2 = 0 := by
        simp [e₀, Matrix.toLpLin_apply, EuclideanSpace.single, Q]
      change e₀.ofLp 0 = q.eval ((![4, 0, 2] : Fin 3 → ℝ) 0) at h0
      change e₀.ofLp 1 = q.eval ((![4, 0, 2] : Fin 3 → ℝ) 1) at h1
      change e₀.ofLp 2 = q.eval ((![4, 0, 2] : Fin 3 → ℝ) 2) at h2
      have hdiag0 : (![4, 0, 2] : Fin 3 → ℝ) 0 = 4 := rfl
      have hdiag1 : (![4, 0, 2] : Fin 3 → ℝ) 1 = 0 := rfl
      have hdiag2 : (![4, 0, 2] : Fin 3 → ℝ) 2 = 2 := rfl
      rw [he0_0, hdiag0] at h0
      rw [he0_1, hdiag1] at h1
      rw [he0_2, hdiag2] at h2
      rw [hq_eq] at h0 h1 h2
      simp only [eval_add, eval_C, eval_mul, eval_X] at h0 h1 h2
      linarith
    have hs_pos : 0 < U.directedProjectionGap V₂ :=
      lt_of_le_of_ne (U.directedProjectionGap_nonneg V₂)
        (Ne.symm (mt (Submodule.directedProjectionGap_eq_zero_iff U V₂).1 hnot_le))
    have hden_pos : 0 < √(1 - (U.directedProjectionGap V₂) ^ 2) :=
      Real.sqrt_pos.2 (by nlinarith [U.directedProjectionGap_nonneg V₂, hgap2_lt])
    rw [Submodule.principalAngles_apply, Submodule.principalSines_zero, Real.tan_arcsin]
    exact div_pos hs_pos hden_pos
  exact ⟨hAsym, hgap1, htan1, hcheb, htan2_pos, hdecay, hstrict⟩

end Witness

end Papers.arxiv_2507_10144
