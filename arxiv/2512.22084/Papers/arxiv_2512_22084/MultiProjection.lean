module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   John M. Mango and Ronald Katende, "A Frobenius-Optimal Projection for Enforcing Linear
   Conservation in Learned Dynamical Models", arXiv:2512.22084 (v1),
   https://arxiv.org/abs/2512.22084. Original paper copyright (c) 2025 John M. Mango and Ronald
   Katende, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.LinearAlgebra.Matrix.OrthogonalProjectionMinor
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import TauCeti.Analysis.Matrix.Frobenius

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Multi-Constraint Frobenius-Optimal Conservation Projection

Formalizes Section 3 (`Extension to Multiple Conservation Constraints`) of John M. Mango and Ronald
Katende, *"A Frobenius-Optimal Projection for Enforcing Linear Conservation in Learned Dynamical
Models"* (`arXiv:2512.22084v1`). For a full-column-rank constraint matrix `C : Matrix ι κ ℝ`
(`C.rank = Fintype.card κ`) and arbitrary `A : Matrix ι ι ℝ`, the orthogonal projector
`P_C = 1 - C * (Cᵀ * C)⁻¹ * Cᵀ` onto `ker(Cᵀ)` yields the unique Frobenius-norm minimizer
`A⋆ = P_C * A` over `{M : Cᵀ * M = 0}`, with update `A⋆ - A = -(C * (Cᵀ * C)⁻¹ * Cᵀ * A)` of
exact rank `(Cᵀ * A).rank ≤ Fintype.card κ`, together with the affine discrete-time correction
`discreteConservationCorrection C A = 1 + P_C * (A - 1)`.

## Main declarations

- `Papers.«arxiv-2512.22084».isSymm_transpose_mul_self`,
  `Papers.«arxiv-2512.22084».posDef_transpose_mul_self_of_rank_eq_card`,
  `Papers.«arxiv-2512.22084».isUnit_transpose_mul_self_of_rank_eq_card`,
  `Papers.«arxiv-2512.22084».card_le_of_rank_eq_card`: Gram matrix properties and `|κ| ≤ |ι|`.
- `Papers.«arxiv-2512.22084».nullspaceSubmodule`,
  `Papers.«arxiv-2512.22084».mem_nullspaceSubmodule_iff`,
  `Papers.«arxiv-2512.22084».conservationProjector`,
  `Papers.«arxiv-2512.22084».conservationProjector_eq_one_sub_mul_pinv`,
  `Papers.«arxiv-2512.22084».conservationProjector_eq_starProjectionMatrix`: orthogonal projector
  `P_C = 1 - C * (Cᵀ * C)⁻¹ * Cᵀ` onto `ker(Cᵀ)` and `Submodule.starProjectionMatrix` bridge.
- `Papers.«arxiv-2512.22084».norm_toLp_sub_sq_eq_conservationProjector`,
  `Papers.«arxiv-2512.22084».norm_toLp_conservationProjector_sub_le`,
  `Papers.«arxiv-2512.22084».norm_toLp_sub_eq_iff_eq_conservationProjector`: columnwise Euclidean
  Pythagorean optimality and uniqueness onto `ker(Cᵀ)`.
- `Papers.«arxiv-2512.22084».conservationCorrection`,
  `Papers.«arxiv-2512.22084».col_conservationCorrection`,
  `Papers.«arxiv-2512.22084».existsUnique_frobenius_norm_sub_le_conservationCorrection`,
  `Papers.«arxiv-2512.22084».prop_multi_conservation_projection`: continuous-time projection
  `A⋆ = P_C * A`, Frobenius optimality, uniqueness, and exact update rank.
- `Papers.«arxiv-2512.22084».det_conservationCorrection`,
  `Papers.«arxiv-2512.22084».hasEigenvalue_transpose_conservationCorrection_zero`,
  `Papers.«arxiv-2512.22084».hasEigenvalue_conservationCorrection_zero`,
  `Papers.«arxiv-2512.22084».conservationCorrection_mulVec_of_mulVec_eq_smul`,
  `Papers.«arxiv-2512.22084».hasEigenvector_conservationCorrection_of_transpose_mulVec_eq_zero`,
  `Papers.«arxiv-2512.22084».hasEigenvalue_conservationCorrection_of_transpose_mulVec_eq_zero`,
  `Papers.«arxiv-2512.22084».trace_conservationCorrection`,
  `Papers.«arxiv-2512.22084».trace_conservationCorrection_cycle`,
  `Papers.«arxiv-2512.22084».multi_conservation_nonvacuity_witness`: singularity, zero eigenvalue,
  eigenvector and eigenvalue preservation on `ker(Cᵀ)`, trace identities, and unconditional
  `4 × 2` witness.
- `Papers.«arxiv-2512.22084».discreteConservationCorrection`: affine Frobenius-optimal
  discrete-time transition correction `1 + P_C * (A - 1)` over `{M : Cᵀ * M = Cᵀ}`.

## Source correspondence

- Section 3 `\label{sec:multi}`, `\label{eq:rankk-problem}` (lines 248–256):
  `forall_frobenius_norm_sub_le_iff_eq_conservationCorrection`,
  `existsUnique_frobenius_norm_sub_le_conservationCorrection`,
  `frobenius_norm_conservationCorrection_sub_le`,
  `frobenius_norm_conservationCorrection_sub_lt_of_ne`,
  `frobenius_norm_sub_eq_iff_eq_conservationCorrection`.
- Equation `\label{eq:PC-def}` and `\label{prop:rankk}` proof (lines 261–280):
  `isSymm_transpose_mul_self`, `posDef_transpose_mul_self_of_rank_eq_card`,
  `isUnit_transpose_mul_self_of_rank_eq_card`, `card_le_of_rank_eq_card`, `nullspaceSubmodule`,
  `mem_nullspaceSubmodule_iff`, `conservationProjector`, `conservationProjector_def`,
  `conservationProjector_eq_one_sub_mul_pinv`, `conservationProjector_eq_starProjectionMatrix`,
  `transpose_conservationProjector`, `isSymm_conservationProjector`,
  `transpose_mul_conservationProjector`, `conservationProjector_mul_self`,
  `isIdempotentElem_conservationProjector`, `conservationProjector_mulVec_eq_self_iff`,
  `range_mulVecLin_conservationProjector`, `norm_toLp_sub_sq_eq_conservationProjector`,
  `norm_toLp_conservationProjector_sub_le`, `norm_toLp_sub_eq_iff_eq_conservationProjector`.
- Proposition 1 `\label{prop:rankk}` (lines 258–280) & spectral/trace identities:
  `conservationCorrection`, `conservationCorrection_def`, `col_conservationCorrection`,
  `conservationCorrection_sub_self`, `transpose_mul_conservationCorrection`,
  `frobenius_inner_sub_conservationCorrection`, `frobenius_norm_sub_sq_eq_conservationCorrection`,
  `rank_conservationCorrection_sub_eq`, `rank_conservationCorrection_sub_le`,
  `prop_multi_conservation_projection`, `det_conservationCorrection`,
  `hasEigenvalue_transpose_conservationCorrection_zero`,
  `hasEigenvalue_conservationCorrection_zero`,
  `conservationCorrection_mulVec_of_mulVec_eq_smul`,
  `hasEigenvector_conservationCorrection_of_transpose_mulVec_eq_zero`,
  `hasEigenvalue_conservationCorrection_of_transpose_mulVec_eq_zero`,
  `trace_conservationCorrection`, `trace_conservationCorrection_cycle`,
  `multi_conservation_nonvacuity_witness`.
- Remark 2 discrete-time repair (lines 282–284): `discreteConservationCorrection`,
  `discreteConservationCorrection_def`, `discreteConservationCorrection_eq_sub`,
  `discreteConservationCorrection_sub_self`, `transpose_mul_discreteConservationCorrection`,
  `frobenius_norm_sub_sq_eq_discreteConservationCorrection`,
  `forall_frobenius_norm_sub_le_iff_eq_discreteConservationCorrection`,
  `rank_discreteConservationCorrection_sub_eq`, `rank_discreteConservationCorrection_sub_le`,
  `transpose_mulVec_discreteConservationCorrection_pow_mulVec`,
  `exists_transpose_mulVec_conservationCorrection_ne`.

## Formalization notes

- **Remark 2 (lines 282–284), discrete-time conservation constraint**: Remark 2 states that
  replacing `A` by `P_C * A` in `x_{k+1} = A *ᵥ x_k` keeps `Cᵀ *ᵥ x_k` constant in `k`, whereas
  `Cᵀ * (P_C * A) = 0` maps `Cᵀ *ᵥ x_1` to `0`
  (`Papers.«arxiv-2512.22084».exists_transpose_mulVec_conservationCorrection_ne`). Applying `P_C`
  to `A - 1` yields `discreteConservationCorrection C A = 1 + P_C * (A - 1)`, which enforces
  `Cᵀ * M = Cᵀ` and preserves `Cᵀ *ᵥ x_k = Cᵀ *ᵥ x_0` for all `k : ℕ`.
-/

@[expose] public section

namespace Papers.arxiv_2512_22084

open Matrix

private lemma inner_toLp_two {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    open scoped InnerProductSpace in
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm (v i) (u i)

/-! ### Gram matrix symmetry, positive definiteness, and invertibility under full column rank -/

section GramRank

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- The Gram matrix `Cᵀ * C` of any real matrix `C : Matrix ι κ ℝ` is symmetric. -/
theorem isSymm_transpose_mul_self (C : Matrix ι κ ℝ) : (Cᵀ * C).IsSymm := by
  rw [IsSymm, transpose_mul, transpose_transpose]

/-- Under full column rank `C.rank = Fintype.card κ`, `Cᵀ * C` is symmetric positive definite. -/
theorem posDef_transpose_mul_self_of_rank_eq_card {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) : (Cᵀ * C).PosDef := by
  have hinj : Function.Injective C.mulVec := C.rank_eq_card_iff_mulVec_injective.mp hC
  simpa only [conjTranspose_eq_transpose_of_trivial] using PosDef.conjTranspose_mul_self C hinj

/-- Under full column rank `C.rank = Fintype.card κ`, `Cᵀ * C` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_rank_eq_card [DecidableEq κ] {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) : IsUnit (Cᵀ * C) :=
  (posDef_transpose_mul_self_of_rank_eq_card hC).isUnit

/-- Under full column rank `C.rank = Fintype.card κ`, `Fintype.card κ ≤ Fintype.card ι`. -/
theorem card_le_of_rank_eq_card {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) : Fintype.card κ ≤ Fintype.card ι :=
  hC ▸ C.rank_le_card_height

end GramRank

/-! ### Orthogonal conservation projector `P_C` -/

section ConservationProjector

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
/-- Left-nullspace conservation subspace `{v : EuclideanSpace ℝ ι | Cᵀ *ᵥ v.ofLp = 0}`. -/
def nullspaceSubmodule (C : Matrix ι κ ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) where
  carrier := {v : EuclideanSpace ℝ ι | Cᵀ *ᵥ v.ofLp = 0}
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change Cᵀ *ᵥ (u + v).ofLp = 0
    change Cᵀ *ᵥ u.ofLp = 0 at hu; change Cᵀ *ᵥ v.ofLp = 0 at hv
    rw [WithLp.ofLp_add, mulVec_add, hu, hv, add_zero]
  smul_mem' r {v} hv := by
    change Cᵀ *ᵥ (r • v).ofLp = 0
    change Cᵀ *ᵥ v.ofLp = 0 at hv
    rw [WithLp.ofLp_smul, mulVec_smul, hv, smul_zero]

omit [Fintype κ] in
/-- Membership characterization for `Papers.«arxiv-2512.22084».nullspaceSubmodule`. -/
@[simp]
theorem mem_nullspaceSubmodule_iff (C : Matrix ι κ ℝ) (v : EuclideanSpace ℝ ι) :
    v ∈ nullspaceSubmodule C ↔ Cᵀ *ᵥ v.ofLp = 0 :=
  Iff.rfl

variable [DecidableEq ι] [DecidableEq κ]

/-- Orthogonal conservation projector `P_C = 1 - C * (Cᵀ * C)⁻¹ * Cᵀ`. -/
noncomputable def conservationProjector (C : Matrix ι κ ℝ) : Matrix ι ι ℝ :=
  1 - C * (Cᵀ * C)⁻¹ * Cᵀ

/-- Definitional unfolding of `Papers.«arxiv-2512.22084».conservationProjector`. -/
theorem conservationProjector_def (C : Matrix ι κ ℝ) :
    conservationProjector C = 1 - C * (Cᵀ * C)⁻¹ * Cᵀ :=
  rfl

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationProjector C = 1 - C * C.pinv`. -/
theorem conservationProjector_eq_one_sub_mul_pinv {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) :
    conservationProjector C = 1 - C * C.pinv := by
  have hinj : Function.Injective C.mulVec := C.rank_eq_card_iff_mulVec_injective.mp hC
  rw [conservationProjector_def, pinv_eq_of_mulVec_injective hinj,
    conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- `conservationProjector C` is fixed by transposition. -/
@[simp, grind =]
theorem transpose_conservationProjector (C : Matrix ι κ ℝ) :
    (conservationProjector C)ᵀ = conservationProjector C := by
  have hsymm : ((Cᵀ * C)⁻¹)ᵀ = (Cᵀ * C)⁻¹ := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      (isHermitian_conjTranspose_mul_self C).inv.eq
  rw [conservationProjector_def, transpose_sub, transpose_one, transpose_mul, transpose_transpose,
    transpose_mul, hsymm, Matrix.mul_assoc]

/-- `conservationProjector C` is symmetric. -/
@[simp]
theorem isSymm_conservationProjector (C : Matrix ι κ ℝ) : (conservationProjector C).IsSymm :=
  transpose_conservationProjector C

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationProjector C` is idempotent. -/
theorem isIdempotentElem_conservationProjector {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) : IsIdempotentElem (conservationProjector C) := by
  rw [IsIdempotentElem, conservationProjector_eq_one_sub_mul_pinv hC, Matrix.mul_sub,
    Matrix.mul_one, Matrix.sub_mul, Matrix.one_mul, ← Matrix.mul_assoc (C * C.pinv) C C.pinv,
    mul_pinv_mul_self]
  abel

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationProjector C * C = 0`. -/
@[simp, grind =]
theorem conservationProjector_mul_self {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) : conservationProjector C * C = 0 := by
  rw [conservationProjector_eq_one_sub_mul_pinv hC, Matrix.sub_mul, Matrix.one_mul,
    mul_pinv_mul_self, sub_self]

/-- Under full column rank `C.rank = Fintype.card κ`, `Cᵀ * conservationProjector C = 0`. -/
@[simp, grind =]
theorem transpose_mul_conservationProjector {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) : Cᵀ * conservationProjector C = 0 := by
  rw [← transpose_transpose (Cᵀ * conservationProjector C), transpose_mul,
    transpose_conservationProjector, transpose_transpose, conservationProjector_mul_self hC,
    transpose_zero]

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationProjector C` equals
`(nullspaceSubmodule C).starProjectionMatrix`. -/
theorem conservationProjector_eq_starProjectionMatrix {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) :
    conservationProjector C = (nullspaceSubmodule C).starProjectionMatrix := by
  open scoped InnerProductSpace in
  have hmulVec : ∀ v : ι → ℝ,
      (nullspaceSubmodule C).starProjectionMatrix *ᵥ v = conservationProjector C *ᵥ v := by
    intro v
    let x : EuclideanSpace ℝ ι := WithLp.toLp 2 v
    let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (conservationProjector C *ᵥ v)
    have hy_mem : y ∈ nullspaceSubmodule C := by
      rw [mem_nullspaceSubmodule_iff, WithLp.ofLp_toLp, mulVec_mulVec,
        transpose_mul_conservationProjector hC, zero_mulVec]
    have hy_orth : ∀ w ∈ nullspaceSubmodule C, ⟪x - y, w⟫_ℝ = 0 := by
      intro w hw
      rw [mem_nullspaceSubmodule_iff] at hw
      have hfac : C * (Cᵀ * C)⁻¹ * Cᵀ = C * ((Cᵀ * C)⁻¹ * Cᵀ) := Matrix.mul_assoc _ _ _
      have hxy : (x - y).ofLp = C *ᵥ (((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ v) := by
        simp only [x, y, WithLp.ofLp_sub, conservationProjector_def, sub_mulVec, one_mulVec,
          sub_sub_cancel]
        rw [hfac, mulVec_mulVec]
      rw [show x - y = WithLp.toLp 2 (x - y).ofLp from rfl,
        show w = WithLp.toLp 2 w.ofLp from rfl, inner_toLp_two, hxy, dotProduct_comm,
        dotProduct_mulVec, ← mulVec_transpose C w.ofLp, hw, zero_dotProduct]
    have hproj := Submodule.eq_starProjection_of_mem_of_inner_eq_zero hy_mem hy_orth
    rw [Submodule.starProjectionMatrix_mulVec]
    exact congrArg WithLp.ofLp hproj
  ext i j
  have hj := congrFun (hmulVec (Pi.single j 1)) i
  simpa only [mulVec_single, MulOpposite.op_one, one_smul, col_apply] using hj.symm

/-- Under full column rank `C.rank = Fintype.card κ`, `conservationProjector C *ᵥ v = v` iff
`Cᵀ *ᵥ v = 0`. -/
theorem conservationProjector_mulVec_eq_self_iff {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (v : ι → ℝ) :
    conservationProjector C *ᵥ v = v ↔ Cᵀ *ᵥ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · rw [← hv, mulVec_mulVec, transpose_mul_conservationProjector hC, zero_mulVec]
  · rw [conservationProjector_def, sub_mulVec, one_mulVec, ← mulVec_mulVec, hv, mulVec_zero,
      sub_zero]

/-- Under full column rank `C.rank = Fintype.card κ`, the column range of `conservationProjector C`
equals `ker(Cᵀ)`. -/
theorem range_mulVecLin_conservationProjector {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) :
    LinearMap.range (conservationProjector C).mulVecLin = LinearMap.ker Cᵀ.mulVecLin := by
  ext v
  simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨?_, fun hv ↦ ⟨v, (conservationProjector_mulVec_eq_self_iff hC v).mpr hv⟩⟩
  rintro ⟨u, rfl⟩
  rw [mulVec_mulVec, transpose_mul_conservationProjector hC, zero_mulVec]

/-- Columnwise Euclidean Pythagorean identity for `conservationProjector C` onto `ker(Cᵀ)`. -/
theorem norm_toLp_sub_sq_eq_conservationProjector {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (a : ι → ℝ) {m : ι → ℝ} (hm : Cᵀ *ᵥ m = 0) :
    ‖WithLp.toLp 2 (m - a)‖ ^ 2 =
      ‖WithLp.toLp 2 (m - conservationProjector C *ᵥ a)‖ ^ 2 +
        ‖WithLp.toLp 2 (conservationProjector C *ᵥ a - a)‖ ^ 2 := by
  open scoped InnerProductSpace in
  let p : ι → ℝ := conservationProjector C *ᵥ a
  have hsplit : WithLp.toLp 2 (m - a) = WithLp.toLp 2 (m - p) + WithLp.toLp 2 (p - a) := by
    rw [← WithLp.toLp_add]; congr 1; abel
  have hmp : Cᵀ *ᵥ (m - p) = 0 := by
    rw [mulVec_sub, hm, mulVec_mulVec, transpose_mul_conservationProjector hC, zero_mulVec,
      sub_zero]
  have hfac : C * (Cᵀ * C)⁻¹ * Cᵀ = C * ((Cᵀ * C)⁻¹ * Cᵀ) := Matrix.mul_assoc _ _ _
  have hpa : p - a = -(C *ᵥ (((Cᵀ * C)⁻¹ * Cᵀ) *ᵥ a)) := by
    simp only [p, conservationProjector_def, sub_mulVec, one_mulVec, sub_sub_cancel_left]
    rw [hfac, mulVec_mulVec]
  have horth : ⟪WithLp.toLp 2 (m - p), WithLp.toLp 2 (p - a)⟫_ℝ = 0 := by
    rw [inner_toLp_two, hpa, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose C (m - p), hmp,
      zero_dotProduct, neg_zero]
  rw [hsplit, norm_add_sq_real, horth, mul_zero, add_zero]

/-- Columnwise Euclidean optimality of `conservationProjector C` over `{m | Cᵀ *ᵥ m = 0}`. -/
theorem norm_toLp_conservationProjector_sub_le {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (a : ι → ℝ) {m : ι → ℝ} (hm : Cᵀ *ᵥ m = 0) :
    ‖WithLp.toLp 2 (conservationProjector C *ᵥ a - a)‖ ≤ ‖WithLp.toLp 2 (m - a)‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_toLp_sub_sq_eq_conservationProjector hC a hm]
  linarith [sq_nonneg ‖WithLp.toLp 2 (m - conservationProjector C *ᵥ a)‖]

/-- Columnwise Euclidean uniqueness of `conservationProjector C` over `{m | Cᵀ *ᵥ m = 0}`. -/
theorem norm_toLp_sub_eq_iff_eq_conservationProjector {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (a : ι → ℝ) {m : ι → ℝ} (hm : Cᵀ *ᵥ m = 0) :
    ‖WithLp.toLp 2 (m - a)‖ = ‖WithLp.toLp 2 (conservationProjector C *ᵥ a - a)‖ ↔
      m = conservationProjector C *ᵥ a := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsq := norm_toLp_sub_sq_eq_conservationProjector hC a hm
  rw [heq] at hsq
  have hzero : ‖WithLp.toLp 2 (m - conservationProjector C *ᵥ a)‖ = 0 := by
    nlinarith [norm_nonneg (WithLp.toLp 2 (m - conservationProjector C *ᵥ a))]
  exact sub_eq_zero.mp ((WithLp.toLp_eq_zero 2).mp (norm_eq_zero.mp hzero))

end ConservationProjector

/-! ### Multi-constraint Frobenius-optimal continuous-time conservation projection -/

section ConservationCorrection

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Multi-constraint conservation projection `A⋆ = conservationProjector C * A`. -/
noncomputable def conservationCorrection (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  conservationProjector C * A

/-- Definitional unfolding of `Papers.«arxiv-2512.22084».conservationCorrection`. -/
theorem conservationCorrection_def (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    conservationCorrection C A = conservationProjector C * A := rfl

/-- Columnwise action `(conservationCorrection C A).col j = conservationProjector C *ᵥ A.col j`. -/
theorem col_conservationCorrection (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) (j : ι) :
    (conservationCorrection C A).col j = conservationProjector C *ᵥ A.col j := by
  ext i; simp [conservationCorrection_def, Matrix.mul_apply, mulVec, dotProduct]

/-- Additive update formula `conservationCorrection C A - A = -(C * (Cᵀ * C)⁻¹ * Cᵀ * A)`. -/
theorem conservationCorrection_sub_self (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    conservationCorrection C A - A = -(C * (Cᵀ * C)⁻¹ * Cᵀ * A) := by
  rw [conservationCorrection_def, conservationProjector_def, Matrix.sub_mul, Matrix.one_mul,
    sub_sub_cancel_left]

/-- Under full column rank `C.rank = Fintype.card κ`, `Cᵀ * conservationCorrection C A = 0`. -/
@[simp, grind =]
theorem transpose_mul_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) : Cᵀ * conservationCorrection C A = 0 := by
  rw [conservationCorrection_def, ← Matrix.mul_assoc, transpose_mul_conservationProjector hC,
    Matrix.zero_mul]

/-- Frobenius inner-product orthogonality between `M - A⋆` (`Cᵀ * M = 0`) and `A⋆ - A`. -/
theorem frobenius_inner_sub_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : Cᵀ * M = 0) :
    ⟪M - conservationCorrection C A, conservationCorrection C A - A⟫_ℝ = 0 := by
  have hCM : Cᵀ * (M - conservationCorrection C A) = 0 := by
    rw [Matrix.mul_sub, hM, transpose_mul_conservationCorrection hC A, sub_self]
  have hfac : conservationCorrection C A - A = -(C * ((Cᵀ * C)⁻¹ * Cᵀ * A)) := by
    simpa only [Matrix.mul_assoc] using conservationCorrection_sub_self C A
  rw [real_inner_comm, frobenius_inner_eq_trace_conjTranspose_mul,
    conjTranspose_eq_transpose_of_trivial, hfac, transpose_neg, transpose_mul, Matrix.neg_mul,
    Matrix.mul_assoc, hCM, Matrix.mul_zero, neg_zero, trace_zero]

/-- Frobenius Pythagorean identity `‖M - A‖² = ‖M - A⋆‖² + ‖A⋆ - A‖²` for `Cᵀ * M = 0`. -/
theorem frobenius_norm_sub_sq_eq_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : Cᵀ * M = 0) :
    ‖M - A‖ ^ 2 = ‖M - conservationCorrection C A‖ ^ 2 + ‖conservationCorrection C A - A‖ ^ 2 := by
  have hsub : M - A = (M - conservationCorrection C A) + (conservationCorrection C A - A) :=
    (sub_add_sub_cancel M (conservationCorrection C A) A).symm
  rw [hsub, norm_add_sq_real, frobenius_inner_sub_conservationCorrection hC A hM]
  ring

/-- Frobenius optimality `‖conservationCorrection C A - A‖ ≤ ‖M - A‖` for `Cᵀ * M = 0`. -/
theorem frobenius_norm_conservationCorrection_sub_le {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : Cᵀ * M = 0) :
    ‖conservationCorrection C A - A‖ ≤ ‖M - A‖ := by
  rw [← abs_norm (conservationCorrection C A - A), ← abs_norm (M - A), ← sq_le_sq,
    frobenius_norm_sub_sq_eq_conservationCorrection hC A hM]
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Attainment equality `‖M - A‖ = ‖A⋆ - A‖ ↔ M = A⋆` for `Cᵀ * M = 0`. -/
theorem frobenius_norm_sub_eq_iff_eq_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : Cᵀ * M = 0) :
    ‖M - A‖ = ‖conservationCorrection C A - A‖ ↔ M = conservationCorrection C A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hpyth := frobenius_norm_sub_sq_eq_conservationCorrection hC A hM
  rw [heq] at hpyth
  have hsq : ‖M - conservationCorrection C A‖ ^ 2 = 0 := by linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))

/-- Strict Frobenius optimality `‖A⋆ - A‖ < ‖M - A‖` for `Cᵀ * M = 0` and `M ≠ A⋆`. -/
theorem frobenius_norm_conservationCorrection_sub_lt_of_ne {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : Cᵀ * M = 0)
    (hne : M ≠ conservationCorrection C A) :
    ‖conservationCorrection C A - A‖ < ‖M - A‖ :=
  lt_of_le_of_ne (frobenius_norm_conservationCorrection_sub_le hC A hM) fun h ↦
    hne ((frobenius_norm_sub_eq_iff_eq_conservationCorrection hC A hM).mp h.symm)

/-- Variational characterization of `conservationCorrection C A` over `{M : Cᵀ * M = 0}`. -/
theorem forall_frobenius_norm_sub_le_iff_eq_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A M : Matrix ι ι ℝ) :
    (Cᵀ * M = 0 ∧ ∀ N : Matrix ι ι ℝ, Cᵀ * N = 0 → ‖M - A‖ ≤ ‖N - A‖) ↔
      M = conservationCorrection C A := by
  refine ⟨fun ⟨hM, hmin⟩ ↦ ?_, ?_⟩
  · have hle : ‖M - A‖ ≤ ‖conservationCorrection C A - A‖ :=
      hmin (conservationCorrection C A) (transpose_mul_conservationCorrection hC A)
    have hge : ‖conservationCorrection C A - A‖ ≤ ‖M - A‖ :=
      frobenius_norm_conservationCorrection_sub_le hC A hM
    exact (frobenius_norm_sub_eq_iff_eq_conservationCorrection hC A hM).mp (le_antisymm hle hge)
  · rintro rfl
    exact ⟨transpose_mul_conservationCorrection hC A,
      fun N hN ↦ frobenius_norm_conservationCorrection_sub_le hC A hN⟩

omit [DecidableEq κ] in
/-- Existence and uniqueness of the Frobenius-optimal conservative matrix (`Cᵀ * M = 0`). -/
theorem existsUnique_frobenius_norm_sub_le_conservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    ∃! M : Matrix ι ι ℝ, Cᵀ * M = 0 ∧ ∀ N : Matrix ι ι ℝ, Cᵀ * N = 0 → ‖M - A‖ ≤ ‖N - A‖ := by
  classical
  exact ⟨conservationCorrection C A,
    (forall_frobenius_norm_sub_le_iff_eq_conservationCorrection hC A _).mpr rfl,
    fun M hM ↦ (forall_frobenius_norm_sub_le_iff_eq_conservationCorrection hC A M).mp hM⟩

/-- Exact rank identity `(conservationCorrection C A - A).rank = (Cᵀ * A).rank`. -/
theorem rank_conservationCorrection_sub_eq {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    (conservationCorrection C A - A).rank = (Cᵀ * A).rank := by
  have hdet : IsUnit ((Cᵀ * C)⁻¹).det := isUnit_nonsing_inv_det _
    ((isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_rank_eq_card hC))
  have hfac : C * (Cᵀ * C)⁻¹ * Cᵀ * A = C * ((Cᵀ * C)⁻¹ * (Cᵀ * A)) := by
    simp only [Matrix.mul_assoc]
  rw [conservationCorrection_sub_self, rank_neg, hfac,
    rank_mul_eq_right_of_rank_eq_card C _ hC, rank_mul_eq_right_of_isUnit_det _ _ hdet]

/-- Rank upper bound `(conservationCorrection C A - A).rank ≤ Fintype.card κ`. -/
theorem rank_conservationCorrection_sub_le {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    (conservationCorrection C A - A).rank ≤ Fintype.card κ := by
  rw [rank_conservationCorrection_sub_eq hC A]; exact (Cᵀ * A).rank_le_card_height

/-- **Multi-constraint Frobenius-optimal conservation projection** (Proposition 1): uniqueness,
feasibility `Cᵀ * A⋆ = 0`, explicit update, rank bound `≤ Fintype.card κ`, and exact rank. -/
theorem prop_multi_conservation_projection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    (∀ M : Matrix ι ι ℝ,
      (Cᵀ * M = 0 ∧ ∀ N : Matrix ι ι ℝ, Cᵀ * N = 0 → ‖M - A‖ ≤ ‖N - A‖) ↔
        M = conservationCorrection C A) ∧
      Cᵀ * conservationCorrection C A = 0 ∧
      conservationCorrection C A - A = -(C * (Cᵀ * C)⁻¹ * Cᵀ * A) ∧
      (conservationCorrection C A - A).rank ≤ Fintype.card κ ∧
      (conservationCorrection C A - A).rank = (Cᵀ * A).rank :=
  ⟨forall_frobenius_norm_sub_le_iff_eq_conservationCorrection hC A,
    transpose_mul_conservationCorrection hC A, conservationCorrection_sub_self C A,
    rank_conservationCorrection_sub_le hC A, rank_conservationCorrection_sub_eq hC A⟩

end ConservationCorrection

/-! ### Spectral zero-eigenvalue and trace identities -/

section SpectralAndTrace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
private lemma col_ne_zero_of_rank_eq_card {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (k : κ) : C.col k ≠ 0 := by
  classical
  intro hcol
  have hinj : Function.Injective C.mulVec := C.rank_eq_card_iff_mulVec_injective.mp hC
  have hmul : C *ᵥ Pi.single k (1 : ℝ) = C *ᵥ 0 := by
    rw [mulVec_single, MulOpposite.op_one, one_smul, hcol, mulVec_zero]
  have hsingle := congrFun (hinj hmul) k
  simp at hsingle

private lemma transpose_conservationCorrection_mulVec_col {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) (k : κ) :
    (conservationCorrection C A)ᵀ *ᵥ C.col k = 0 := by
  have hmul : (conservationCorrection C A)ᵀ * C = 0 := by
    rw [← transpose_transpose ((conservationCorrection C A)ᵀ * C), transpose_mul,
      transpose_transpose, transpose_mul_conservationCorrection hC A, transpose_zero]
  ext i
  have hi := congrFun (congrFun hmul i) k
  simpa only [Matrix.mul_apply, mulVec, dotProduct, col_apply, Matrix.zero_apply,
    Pi.zero_apply] using hi

/-- Under `[Nonempty κ]` and `C.rank = Fintype.card κ`, `(conservationCorrection C A).det = 0`. -/
theorem det_conservationCorrection [Nonempty κ] {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    (conservationCorrection C A).det = 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  by_contra hdet
  have hdetT : IsUnit (conservationCorrection C A)ᵀ.det := by
    rw [det_transpose]; exact Ne.isUnit hdet
  have hinj := mulVec_injective_of_det_mem_nonZeroDivisors hdetT.mem_nonZeroDivisors
  exact col_ne_zero_of_rank_eq_card hC k₀
    (hinj ((transpose_conservationCorrection_mulVec_col hC A k₀).trans (mulVec_zero _).symm))

/-- Under `[Nonempty κ]` and `C.rank = Fintype.card κ`, `0` is an eigenvalue of
`(conservationCorrection C A)ᵀ.toLin'`. -/
theorem hasEigenvalue_transpose_conservationCorrection_zero [Nonempty κ] {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    Module.End.HasEigenvalue (conservationCorrection C A)ᵀ.toLin' 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨?_, col_ne_zero_of_rank_eq_card hC k₀⟩
  rw [Module.End.mem_eigenspace_iff, zero_smul, toLin'_apply]
  exact transpose_conservationCorrection_mulVec_col hC A k₀

/-- Under `[Nonempty κ]` and `C.rank = Fintype.card κ`, `0` is an eigenvalue of
`(conservationCorrection C A).toLin'`. -/
theorem hasEigenvalue_conservationCorrection_zero [Nonempty κ] {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    Module.End.HasEigenvalue (conservationCorrection C A).toLin' 0 := by
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let B : Matrix ι ι ℝ := conservationCorrection C A
  rw [Module.End.hasEigenvalue_iff, Module.End.eigenspace_zero]
  intro hker
  have hker_mulVec : LinearMap.ker B.mulVecLin = ⊥ := by
    ext x
    simpa only [Submodule.mem_bot, LinearMap.mem_ker, toLin'_apply, mulVecLin_apply] using
      (Submodule.ext_iff.mp hker x)
  have hdimB := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  rw [hker_mulVec, finrank_bot, add_zero, ← Matrix.rank] at hdimB
  have hdimBT := LinearMap.finrank_range_add_finrank_ker Bᵀ.mulVecLin
  rw [← Matrix.rank, rank_transpose, hdimB] at hdimBT
  have hkerBT_zero : Module.finrank ℝ (LinearMap.ker Bᵀ.mulVecLin) = 0 := by
    have hcard : Module.finrank ℝ (ι → ℝ) = Fintype.card ι := Module.finrank_fintype_fun_eq_card ℝ
    omega
  rw [Submodule.finrank_eq_zero] at hkerBT_zero
  have hc_ker : C.col k₀ ∈ LinearMap.ker Bᵀ.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply]
    exact transpose_conservationCorrection_mulVec_col hC A k₀
  rw [hkerBT_zero, Submodule.mem_bot] at hc_ker
  exact col_ne_zero_of_rank_eq_card hC k₀ hc_ker

/-- Under full column rank `C.rank = Fintype.card κ`, any `A`-invariant vector `v ∈ ker(Cᵀ)`
with `A *ᵥ v = μ • v` satisfies `conservationCorrection C A *ᵥ v = μ • v`. -/
theorem conservationCorrection_mulVec_of_mulVec_eq_smul {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {μ : ℝ} {v : ι → ℝ}
    (hv : A *ᵥ v = μ • v) (hCv : Cᵀ *ᵥ v = 0) :
    conservationCorrection C A *ᵥ v = μ • v := by
  rw [conservationCorrection_def, ← mulVec_mulVec, hv, mulVec_smul,
    (conservationProjector_mulVec_eq_self_iff hC v).mpr hCv]

/-- Under full column rank `C.rank = Fintype.card κ`, any eigenvector `v` of `A.toLin'` lying in
`ker(Cᵀ)` remains an eigenvector of `(conservationCorrection C A).toLin'` with the same
eigenvalue `μ`. -/
theorem hasEigenvector_conservationCorrection_of_transpose_mulVec_eq_zero {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {μ : ℝ} {v : ι → ℝ}
    (hv : Module.End.HasEigenvector A.toLin' μ v) (hCv : Cᵀ *ᵥ v = 0) :
    Module.End.HasEigenvector (conservationCorrection C A).toLin' μ v := by
  refine ⟨?_, hv.2⟩
  rw [Module.End.mem_eigenspace_iff, toLin'_apply]
  have hv' : A *ᵥ v = μ • v := by
    simpa only [Module.End.mem_eigenspace_iff, toLin'_apply] using hv.1
  exact conservationCorrection_mulVec_of_mulVec_eq_smul hC A hv' hCv

/-- Under full column rank `C.rank = Fintype.card κ`, any eigenvalue `μ` of `A.toLin'` having an
eigenvector `v ∈ ker(Cᵀ)` remains an eigenvalue of `(conservationCorrection C A).toLin'`. -/
theorem hasEigenvalue_conservationCorrection_of_transpose_mulVec_eq_zero {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {μ : ℝ} {v : ι → ℝ}
    (hv : Module.End.HasEigenvector A.toLin' μ v) (hCv : Cᵀ *ᵥ v = 0) :
    Module.End.HasEigenvalue (conservationCorrection C A).toLin' μ :=
  Module.End.hasEigenvalue_of_hasEigenvector
    (hasEigenvector_conservationCorrection_of_transpose_mulVec_eq_zero hC A hv hCv)

/-- Trace `(conservationCorrection C A).trace = A.trace - (C * (Cᵀ * C)⁻¹ * Cᵀ * A).trace`. -/
theorem trace_conservationCorrection {C : Matrix ι κ ℝ} (A : Matrix ι ι ℝ) :
    (conservationCorrection C A).trace = A.trace - (C * (Cᵀ * C)⁻¹ * Cᵀ * A).trace := by
  rw [conservationCorrection_def, conservationProjector_def, Matrix.sub_mul, Matrix.one_mul,
    trace_sub]

omit [DecidableEq ι] in
/-- Cyclic trace identity for the multi-constraint projection update. -/
theorem trace_conservationCorrection_cycle {C : Matrix ι κ ℝ} (A : Matrix ι ι ℝ) :
    (C * (Cᵀ * C)⁻¹ * Cᵀ * A).trace = ((Cᵀ * C)⁻¹ * Cᵀ * A * C).trace := by
  have hfac : C * (Cᵀ * C)⁻¹ * Cᵀ * A = C * ((Cᵀ * C)⁻¹ * Cᵀ * A) := by simp only [Matrix.mul_assoc]
  rw [hfac, Matrix.trace_mul_comm]

end SpectralAndTrace

/-! ### Affine Frobenius-optimal discrete-time conservation projection -/

section DiscreteConservationCorrection

open scoped Matrix.Norms.Frobenius InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Affine Frobenius-optimal discrete-time transition `1 + conservationCorrection C (A - 1)`. -/
noncomputable def discreteConservationCorrection (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    Matrix ι ι ℝ := 1 + conservationCorrection C (A - 1)

/-- Definitional unfolding of `Papers.«arxiv-2512.22084».discreteConservationCorrection`. -/
theorem discreteConservationCorrection_def (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    discreteConservationCorrection C A = 1 + conservationCorrection C (A - 1) := rfl

/-- Subtraction formula `discreteConservationCorrection C A = A - C * (Cᵀ * C)⁻¹ * Cᵀ * (A - 1)`. -/
theorem discreteConservationCorrection_eq_sub (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    discreteConservationCorrection C A = A - C * (Cᵀ * C)⁻¹ * Cᵀ * (A - 1) := by
  rw [discreteConservationCorrection_def,
    sub_eq_iff_eq_add.mp (conservationCorrection_sub_self C (A - 1))]; abel

/-- Additive update `discreteConservationCorrection C A - A = -(C * (Cᵀ * C)⁻¹ * Cᵀ * (A - 1))`. -/
theorem discreteConservationCorrection_sub_self (C : Matrix ι κ ℝ) (A : Matrix ι ι ℝ) :
    discreteConservationCorrection C A - A = -(C * (Cᵀ * C)⁻¹ * Cᵀ * (A - 1)) := by
  rw [discreteConservationCorrection_eq_sub]; abel

/-- Under `C.rank = Fintype.card κ`, `Cᵀ * discreteConservationCorrection C A = Cᵀ`. -/
@[simp, grind =]
theorem transpose_mul_discreteConservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    Cᵀ * discreteConservationCorrection C A = Cᵀ := by
  rw [discreteConservationCorrection_def, Matrix.mul_add, Matrix.mul_one,
    transpose_mul_conservationCorrection hC (A - 1), add_zero]

/-- Frobenius Pythagorean identity for `discreteConservationCorrection C A` (`Cᵀ * M = Cᵀ`). -/
theorem frobenius_norm_sub_sq_eq_discreteConservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) {M : Matrix ι ι ℝ} (hM : Cᵀ * M = Cᵀ) :
    ‖M - A‖ ^ 2 =
      ‖M - discreteConservationCorrection C A‖ ^ 2 +
        ‖discreteConservationCorrection C A - A‖ ^ 2 := by
  have hM' : Cᵀ * (M - 1) = 0 := by rw [Matrix.mul_sub, Matrix.mul_one, hM, sub_self]
  have hMA : M - A = (M - 1) - (A - 1) := by abel
  have hMD : M - discreteConservationCorrection C A = (M - 1) - conservationCorrection C (A - 1) :=
    by rw [discreteConservationCorrection_def]; abel
  have hDA : discreteConservationCorrection C A - A = conservationCorrection C (A - 1) - (A - 1) :=
    by rw [discreteConservationCorrection_def]; abel
  rw [hMA, hMD, hDA]; exact frobenius_norm_sub_sq_eq_conservationCorrection hC (A - 1) hM'

/-- Unique minimizer characterization of `discreteConservationCorrection C A` (`Cᵀ * M = Cᵀ`). -/
theorem forall_frobenius_norm_sub_le_iff_eq_discreteConservationCorrection {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A M : Matrix ι ι ℝ) :
    (Cᵀ * M = Cᵀ ∧ ∀ N : Matrix ι ι ℝ, Cᵀ * N = Cᵀ → ‖M - A‖ ≤ ‖N - A‖) ↔
      M = discreteConservationCorrection C A := by
  have hcon (X : Matrix ι ι ℝ) : Cᵀ * X = Cᵀ ↔ Cᵀ * (X - 1) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero]
  have hsub (X : Matrix ι ι ℝ) : X - A = (X - 1) - (A - 1) := by abel
  refine Iff.trans ?_
    ((forall_frobenius_norm_sub_le_iff_eq_conservationCorrection hC (A - 1) (M - 1)).trans ?_)
  · refine and_congr (hcon M) ⟨fun h N' hN' ↦ ?_, fun h N hN ↦ ?_⟩
    · have h1 : Cᵀ * (1 + N') = Cᵀ := by rw [Matrix.mul_add, Matrix.mul_one, hN', add_zero]
      have h2 : (1 + N') - A = N' - (A - 1) := by abel
      simpa only [hsub M, h2] using h (1 + N') h1
    · simpa only [← hsub M, ← hsub N] using h (N - 1) ((hcon N).mp hN)
  · rw [discreteConservationCorrection_def, sub_eq_iff_eq_add, add_comm]

/-- Exact rank identity `(discreteConservationCorrection C A - A).rank = (Cᵀ * (A - 1)).rank`. -/
theorem rank_discreteConservationCorrection_sub_eq {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    (discreteConservationCorrection C A - A).rank = (Cᵀ * (A - 1)).rank := by
  have hDA : discreteConservationCorrection C A - A = conservationCorrection C (A - 1) - (A - 1) :=
    by rw [discreteConservationCorrection_def]; abel
  rw [hDA]; exact rank_conservationCorrection_sub_eq hC (A - 1)

/-- Rank upper bound `(discreteConservationCorrection C A - A).rank ≤ Fintype.card κ`. -/
theorem rank_discreteConservationCorrection_sub_le {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) :
    (discreteConservationCorrection C A - A).rank ≤ Fintype.card κ := by
  rw [rank_discreteConservationCorrection_sub_eq hC A]; exact (Cᵀ * (A - 1)).rank_le_card_height

/-- Discrete-time trajectory conservation along powers of `discreteConservationCorrection C A`. -/
theorem transpose_mulVec_discreteConservationCorrection_pow_mulVec {C : Matrix ι κ ℝ}
    (hC : C.rank = Fintype.card κ) (A : Matrix ι ι ℝ) (x₀ : ι → ℝ) (k : ℕ) :
    Cᵀ *ᵥ ((discreteConservationCorrection C A ^ k) *ᵥ x₀) = Cᵀ *ᵥ x₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← mulVec_mulVec, mulVec_mulVec,
      transpose_mul_discreteConservationCorrection hC A, ih]

end DiscreteConservationCorrection

/-! ### Concrete non-vacuity and separation witnesses -/

section Witnesses

/-- Unconditional non-degenerate `4 × 2` witness (`1 < |Fin 2| < |Fin 4|`) exhibiting
`C.rank = Fintype.card (Fin 2)`, `Cᵀ * conservationCorrection C A = 0`, and
`(conservationCorrection C A - A).rank = 2`. -/
theorem multi_conservation_nonvacuity_witness :
    ∃ (C : Matrix (Fin 4) (Fin 2) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ),
      C.rank = Fintype.card (Fin 2) ∧
        Cᵀ * conservationCorrection C A = 0 ∧
        (conservationCorrection C A - A).rank = 2 := by
  let C : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0], ![0, 0]]
  have hC : C.rank = Fintype.card (Fin 2) := by
    rw [C.rank_eq_card_iff_mulVec_injective]; intro u v huv; ext j; fin_cases j
    · have h0 := congrFun huv 0; simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using h0
    · have h1 := congrFun huv 1; simpa [C, mulVec, dotProduct, Fin.sum_univ_two] using h1
  refine ⟨C, 1, hC, transpose_mul_conservationCorrection hC 1, ?_⟩
  rw [rank_conservationCorrection_sub_eq hC 1, Matrix.mul_one, rank_transpose, hC,
    Fintype.card_fin]

/-- Concrete `2 × 1` witness separating `discreteConservationCorrection C A` from
`conservationCorrection C A` on discrete-time invariants. -/
theorem exists_transpose_mulVec_conservationCorrection_ne :
    ∃ (C : Matrix (Fin 2) (Fin 1) ℝ) (A : Matrix (Fin 2) (Fin 2) ℝ) (x₀ : Fin 2 → ℝ),
      C.rank = Fintype.card (Fin 1) ∧ Cᵀ * A = Cᵀ ∧ discreteConservationCorrection C A = A ∧
        Cᵀ *ᵥ (discreteConservationCorrection C A *ᵥ x₀) = Cᵀ *ᵥ x₀ ∧
        Cᵀ *ᵥ (conservationCorrection C A *ᵥ x₀) ≠ Cᵀ *ᵥ x₀ := by
  let C : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
  let x₀ : Fin 2 → ℝ := ![1, 0]
  have hC : C.rank = Fintype.card (Fin 1) := by
    rw [C.rank_eq_card_iff_mulVec_injective]; intro u v huv; ext j; fin_cases j
    have h0 := congrFun huv 0; simpa [C, mulVec, dotProduct] using h0
  have hx₀ : Cᵀ *ᵥ x₀ ≠ 0 := by
    intro h; have h0 := congrFun h 0; simp [C, x₀, mulVec, dotProduct, Fin.sum_univ_two] at h0
  refine ⟨C, 1, x₀, hC, Matrix.mul_one Cᵀ, ?_, ?_, ?_⟩
  · rw [discreteConservationCorrection_eq_sub, sub_self, Matrix.mul_zero, sub_zero]
  · simpa using transpose_mulVec_discreteConservationCorrection_pow_mulVec hC 1 x₀ 1
  · rw [mulVec_mulVec, transpose_mul_conservationCorrection hC 1, zero_mulVec]; exact hx₀.symm

end Witnesses

end Papers.arxiv_2512_22084
