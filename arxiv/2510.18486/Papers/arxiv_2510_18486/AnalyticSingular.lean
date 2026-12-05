module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Eslahchi, E. Kokabifar, "Prescribed
   Eigenvalues via Optimal Perturbation of main-diagonal submatrix", arXiv:2510.18486,
   https://arxiv.org/abs/2510.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Analytic Singular-Value Extremality and Optimal Block Perturbation

This module develops the singular-value variational calculus and optimal block perturbation
construction underlying `arXiv:2510.18486v1`:

1. **Unit singular vector pairs and simple singular values (`IsUnitSingularPair`,
   `IsSimpleSingularValue`, `blockCols`)**: unit singular pairs `(u, v)`, Gram-eigenvector
   identities, full orthonormal singular systems `exists_orthonormal_isUnitSingularPair`, and
   phase-uniqueness at a simple singular value.
2. **Analytic / differentiable singular-value extremality (Theorem 2.3)**: Courant–Fischer
   variational proof for differentiable matrix curves `F : ℝ → Matrix m n 𝕜` and real-analytic
   families `F : Ω → ℂ^{m × n}`, yielding a unit singular pair `(u, v)` with
   `RCLike.re (star u ⬝ᵥ (F' *ᵥ v)) = 0`, plus an `L2Operator` derivative bridge.
3. **Complex multi-parameter stationarity**: at a local extremum along a complex parameter
   `z : ℂ` or complex slice `z₀ + z • d`, every unit singular pair `(u, v)` of a simple
   singular value satisfies `star u ⬝ᵥ (F' *ᵥ v) = 0`.
4. **Optimal block perturbation (`optimalBlockDelta`)**: construction of `Δ_* = -α • U * V.pinv`,
   action `optimalBlockDelta α U V * V = -(α : 𝕜) • U`, unitary intertwining from `Uᴴ * U = Vᴴ * V`,
   and exact spectral-norm attainment `‖optimalBlockDelta α U V‖ = α`.

## Main declarations

- `IsUnitSingularPair`, `IsSimpleSingularValue`, `blockCols`
- `exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt`,
  `exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_analyticOnNhd`,
  `exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_analyticAt`
- `IsSimpleSingularValue.star_dotProduct_mulVec_eq_zero_of_complex_hasDerivAt`,
  `IsSimpleSingularValue.star_dotProduct_mulVec_eq_zero_of_isLocalExtr_slice`
- `optimalBlockDelta`, `optimalBlockDelta_mul_right`, `l2_opNorm_optimalBlockDelta`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Theorem 2.3 (`\label{analytic}`,
  lines 152–154): `exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_analyticOnNhd`,
  `exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt`.
- Section 2.2 (`\label{delta}`, lines 336–348) and Section 3.2 (lines 512–513):
  `optimalBlockDelta`, `optimalBlockDelta_mul_right`, `l2_opNorm_optimalBlockDelta`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Module WithLp Filter Set
open scoped Kronecker InnerProductSpace Topology

namespace Papers.arxiv_2510_18486

/-! ### Part 1: Unit singular pairs, simple singular values, and block columns -/

section BlockCols

/-- Assembly of `k` column vectors `i ↦ (r ↦ w (i, r))` into an `m × k` matrix
`W = [w₁, …, wₖ]`. -/
def blockCols {𝕜 m : Type*} {k : ℕ} (w : Fin k × m → 𝕜) : Matrix m (Fin k) 𝕜 :=
  Matrix.of fun r j ↦ w (j, r)

/-- Definitional formula for `blockCols`. -/
theorem blockCols_def {𝕜 m : Type*} {k : ℕ} (w : Fin k × m → 𝕜) :
    blockCols w = Matrix.of fun r j ↦ w (j, r) := rfl

/-- Entrywise evaluation of `blockCols`. -/
@[simp, grind =]
theorem blockCols_apply {𝕜 m : Type*} {k : ℕ} (w : Fin k × m → 𝕜) (r : m) (j : Fin k) :
    blockCols w r j = w (j, r) := rfl

end BlockCols

section SingularPairs

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- A pair `(u, v)` of unit Euclidean vectors is a **unit singular vector pair** of
`M : Matrix m n 𝕜` for singular value `σ : ℝ` if `‖u‖₂ = 1`, `‖v‖₂ = 1`, `M *ᵥ v = σ • u`, and
`Mᴴ *ᵥ u = σ • v`. -/
def IsUnitSingularPair (M : Matrix m n 𝕜) (σ : ℝ) (u : m → 𝕜) (v : n → 𝕜) : Prop :=
  ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
    M *ᵥ v = (σ : 𝕜) • u ∧ Mᴴ *ᵥ u = (σ : 𝕜) • v

/-- Definitional unfolding of `IsUnitSingularPair`. -/
theorem isUnitSingularPair_def (M : Matrix m n 𝕜) (σ : ℝ) (u : m → 𝕜) (v : n → 𝕜) :
    IsUnitSingularPair M σ u v ↔
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
        M *ᵥ v = (σ : 𝕜) • u ∧ Mᴴ *ᵥ u = (σ : 𝕜) • v := Iff.rfl

/-- Characterization of `IsUnitSingularPair` in terms of `toEuclideanLin`. -/
theorem isUnitSingularPair_iff_toEuclideanLin [DecidableEq m] [DecidableEq n]
    (M : Matrix m n 𝕜) (σ : ℝ) (u : m → 𝕜) (v : n → 𝕜) :
    IsUnitSingularPair M σ u v ↔
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 v‖ = 1 ∧
        M.toEuclideanLin (WithLp.toLp 2 v) = (σ : 𝕜) • WithLp.toLp 2 u ∧
        Mᴴ.toEuclideanLin (WithLp.toLp 2 u) = (σ : 𝕜) • WithLp.toLp 2 v := by
  simp only [isUnitSingularPair_def, toEuclideanLin, WithLp.ext_iff, toLpLin_apply,
    WithLp.ofLp_smul]

namespace IsUnitSingularPair

variable {M : Matrix m n 𝕜} {σ : ℝ} {u : m → 𝕜} {v : n → 𝕜}

lemma norm_left (h : IsUnitSingularPair M σ u v) : ‖WithLp.toLp 2 u‖ = 1 := h.1
lemma norm_right (h : IsUnitSingularPair M σ u v) : ‖WithLp.toLp 2 v‖ = 1 := h.2.1
lemma mulVec_right (h : IsUnitSingularPair M σ u v) : M *ᵥ v = (σ : 𝕜) • u := h.2.2.1
lemma conjTranspose_mulVec_left (h : IsUnitSingularPair M σ u v) :
    Mᴴ *ᵥ u = (σ : 𝕜) • v := h.2.2.2

lemma toEuclideanLin_eq [DecidableEq n] (h : IsUnitSingularPair M σ u v) :
    M.toEuclideanLin (WithLp.toLp 2 v) = (σ : 𝕜) • WithLp.toLp 2 u := by
  apply WithLp.ofLp_injective 2; simpa [toLpLin_apply] using h.mulVec_right

lemma conjTranspose_toEuclideanLin_eq [DecidableEq m] (h : IsUnitSingularPair M σ u v) :
    Mᴴ.toEuclideanLin (WithLp.toLp 2 u) = (σ : 𝕜) • WithLp.toLp 2 v := by
  apply WithLp.ofLp_injective 2; simpa [toLpLin_apply] using h.conjTranspose_mulVec_left

/-- Scaling both singular vectors of a unit singular pair by a unit-modulus scalar preserves
`IsUnitSingularPair`. -/
lemma smul {c : 𝕜} (hc : ‖c‖ = 1) (h : IsUnitSingularPair M σ u v) :
    IsUnitSingularPair M σ (c • u) (c • v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ‖c • WithLp.toLp 2 u‖ = 1; rw [norm_smul, hc, one_mul, h.norm_left]
  · change ‖c • WithLp.toLp 2 v‖ = 1; rw [norm_smul, hc, one_mul, h.norm_right]
  · rw [Matrix.mulVec_smul, h.mulVec_right, smul_comm]
  · rw [Matrix.mulVec_smul, h.conjTranspose_mulVec_left, smul_comm]

/-- A right singular vector of `M` for `σ` is an eigenvector of `Mᴴ * M` for `σ ^ 2`. -/
lemma conjTranspose_mul_self_mulVec (h : IsUnitSingularPair M σ u v) :
    (Mᴴ * M) *ᵥ v = ((σ ^ 2 : ℝ) : 𝕜) • v := by
  rw [← Matrix.mulVec_mulVec, h.mulVec_right, Matrix.mulVec_smul, h.conjTranspose_mulVec_left,
    smul_smul, ← RCLike.ofReal_mul, ← sq]

/-- A left singular vector of `M` for `σ` is an eigenvector of `M * Mᴴ` for `σ ^ 2`. -/
lemma mul_conjTranspose_mulVec (h : IsUnitSingularPair M σ u v) :
    (M * Mᴴ) *ᵥ u = ((σ ^ 2 : ℝ) : 𝕜) • u := by
  rw [← Matrix.mulVec_mulVec, h.conjTranspose_mulVec_left, Matrix.mulVec_smul, h.mulVec_right,
    smul_smul, ← RCLike.ofReal_mul, ← sq]

/-- The right singular vector satisfies `(Mᴴ * M).toEuclideanLin v = (σ ^ 2) • v`. -/
lemma conjTranspose_mul_self_toEuclideanLin [DecidableEq n] (h : IsUnitSingularPair M σ u v) :
    (Mᴴ * M).toEuclideanLin (WithLp.toLp 2 v) = ((σ ^ 2 : ℝ) : 𝕜) • WithLp.toLp 2 v := by
  apply WithLp.ofLp_injective 2; simpa [toLpLin_apply] using h.conjTranspose_mul_self_mulVec

end IsUnitSingularPair

/-- Any matrix `M : Matrix m n 𝕜` admits full orthonormal left and right singular families
`u, v : Fin (min (card m) (card n)) → ...` forming unit singular pairs for
`(toEuclideanLin M).singularValues i`. -/
theorem exists_orthonormal_isUnitSingularPair [DecidableEq n]
    (M : Matrix m n 𝕜) :
    ∃ (u : Fin (min (Fintype.card m) (Fintype.card n)) → (m → 𝕜))
      (v : Fin (min (Fintype.card m) (Fintype.card n)) → (n → 𝕜)),
      Orthonormal 𝕜 (fun i ↦ WithLp.toLp 2 (u i)) ∧
      Orthonormal 𝕜 (fun i ↦ WithLp.toLp 2 (v i)) ∧
      ∀ i : Fin (min (Fintype.card m) (Fintype.card n)),
        IsUnitSingularPair M ((toEuclideanLin M).singularValues i) (u i) (v i) := by
  classical
  let A := toEuclideanLin (𝕜 := 𝕜) M
  let rv := A.rightSingularBasis
  obtain ⟨lw, hlw⟩ := A.exists_orthonormalBasis_apply_eq_leftSingularVector
  have hE : Module.finrank 𝕜 (EuclideanSpace 𝕜 n) = Fintype.card n := finrank_euclideanSpace
  have hF : Module.finrank 𝕜 (EuclideanSpace 𝕜 m) = Fintype.card m := finrank_euclideanSpace
  let k := min (Fintype.card m) (Fintype.card n)
  let eE : Fin k → Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 n)) :=
    fun i ↦ Fin.cast hE.symm ⟨i.1, lt_of_lt_of_le i.2 (min_le_right _ _)⟩
  let eF : Fin k → Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)) :=
    fun i ↦ Fin.cast hF.symm ⟨i.1, lt_of_lt_of_le i.2 (min_le_left _ _)⟩
  let u : Fin k → (m → 𝕜) := fun i ↦ (lw (eF i)).ofLp
  let v : Fin k → (n → 𝕜) := fun i ↦ (rv (eE i)).ofLp
  refine ⟨u, v,
    lw.orthonormal.comp _ (fun a b hab ↦ Fin.ext (by simpa [eF, Fin.ext_iff] using hab)),
    rv.orthonormal.comp _ (fun a b hab ↦ Fin.ext (by simpa [eE, Fin.ext_iff] using hab)),
    fun i ↦ ?_⟩
  rw [isUnitSingularPair_iff_toEuclideanLin]
  refine ⟨lw.orthonormal.1 (eF i), rv.orthonormal.1 (eE i), ?_, ?_⟩
  · change A (rv (eE i)) = ((A.singularValues (i : ℕ) : ℝ) : 𝕜) • lw (eF i)
    rw [show (i : ℕ) = (eE i : ℕ) from rfl, A.apply_rightSingularBasis (eE i)]
    by_cases hσ : A.singularValues (eE i) = 0
    · simp [hσ]
    · rw [hlw (eE i) (eF i) rfl hσ]
  · rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change (LinearMap.adjoint A) (lw (eF i)) =
      ((A.singularValues (i : ℕ) : ℝ) : 𝕜) • rv (eE i)
    by_cases hσ : A.singularValues (eE i) = 0
    · have hσ' : A.singularValues (i : ℕ) = 0 := hσ
      rw [hσ', RCLike.ofReal_zero, zero_smul]
      refine ext_inner_right 𝕜 fun x ↦ ?_
      rw [LinearMap.adjoint_inner_left, inner_zero_left,
        A.apply_eq_sum_singularValues_smul x, inner_sum]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [inner_smul_right, inner_smul_right]
      by_cases hσr : A.singularValues (r : ℕ) = 0
      · simp [hσr]
      · have hrF : (r : ℕ) < Module.finrank 𝕜 (EuclideanSpace 𝕜 m) := by
          by_contra hge; push Not at hge
          exact hσr (A.singularValues_of_finrank_le_right hge)
        let rF : Fin (Module.finrank 𝕜 (EuclideanSpace 𝕜 m)) := ⟨r.1, hrF⟩
        rw [← hlw r rF rfl hσr]
        have hne : eF i ≠ rF := fun heq ↦ hσr <| by
          have hidx : (i : ℕ) = (r : ℕ) := by
            simpa [eF, rF, Fin.ext_iff] using congrArg Fin.val heq
          exact hidx ▸ hσ'
        simp [lw.orthonormal.2 hne]
    · rw [hlw (eE i) (eF i) rfl hσ, A.adjoint_leftSingularVector (eE i)]; rfl

/-- Every index `i < min (card m) (card n)` admits a unit singular pair for
`(toEuclideanLin M).singularValues i`. -/
theorem exists_isUnitSingularPair_of_lt_min [DecidableEq n]
    (M : Matrix m n 𝕜) {i : ℕ} (hi : i < min (Fintype.card m) (Fintype.card n)) :
    ∃ u : m → 𝕜, ∃ v : n → 𝕜,
      IsUnitSingularPair M ((toEuclideanLin M).singularValues i) u v := by
  classical
  obtain ⟨u, v, _, _, hp⟩ := exists_orthonormal_isUnitSingularPair M
  exact ⟨u ⟨i, hi⟩, v ⟨i, hi⟩, hp ⟨i, hi⟩⟩

/-- Every positive singular value `(toEuclideanLin M).singularValues i > 0` admits a unit
singular pair. -/
theorem exists_isUnitSingularPair_of_singularValues_pos [DecidableEq n]
    (M : Matrix m n 𝕜) {i : ℕ} (hpos : 0 < (toEuclideanLin M).singularValues i) :
    ∃ u : m → 𝕜, ∃ v : n → 𝕜,
      IsUnitSingularPair M ((toEuclideanLin M).singularValues i) u v := by
  have hm : i < Fintype.card m := by
    by_contra hge; push Not at hge
    exact hpos.ne' ((toEuclideanLin M).singularValues_of_finrank_le_right
      (by simpa [finrank_euclideanSpace] using hge))
  have hn : i < Fintype.card n := by
    by_contra hge; push Not at hge
    exact hpos.ne' ((toEuclideanLin M).singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hge))
  exact exists_isUnitSingularPair_of_lt_min M (lt_min hm hn)

/-- The `i`-th singular value of `M` is **simple** when it occurs with multiplicity `1` in the
singular-value spectrum `(toEuclideanLin M).singularValues`. -/
def IsSimpleSingularValue [DecidableEq n]
    (M : Matrix m n 𝕜) (i : ℕ) : Prop :=
  {j : ℕ | (toEuclideanLin M).singularValues j = (toEuclideanLin M).singularValues i}.ncard = 1

/-- Definitional unfolding of `IsSimpleSingularValue`. -/
theorem isSimpleSingularValue_def [DecidableEq n]
    (M : Matrix m n 𝕜) (i : ℕ) :
    IsSimpleSingularValue M i ↔
      {j : ℕ | (toEuclideanLin M).singularValues j = (toEuclideanLin M).singularValues i}.ncard
        = 1 := Iff.rfl

/-- A simple singular value is strictly positive (since `0` occurs at all indices `≥ card n`). -/
theorem IsSimpleSingularValue.pos [DecidableEq n]
    {M : Matrix m n 𝕜} {i : ℕ} (h : IsSimpleSingularValue M i) :
    0 < (toEuclideanLin M).singularValues i := by
  refine lt_of_le_of_ne ((toEuclideanLin M).singularValues_nonneg i) (fun h0 ↦ ?_)
  have hsub : Set.Ici (Fintype.card n) ⊆
      {j : ℕ | (toEuclideanLin M).singularValues j = (toEuclideanLin M).singularValues i} := by
    intro j hj
    change (toEuclideanLin M).singularValues j = (toEuclideanLin M).singularValues i
    rw [← h0]
    exact (toEuclideanLin M).singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hj)
  rw [isSimpleSingularValue_def, ((Set.Ici_infinite (Fintype.card n)).mono hsub).ncard] at h
  exact zero_ne_one h

/-- A simple singular value index lies strictly below `min (card m) (card n)`. -/
theorem IsSimpleSingularValue.lt_min [DecidableEq n]
    {M : Matrix m n 𝕜} {i : ℕ} (h : IsSimpleSingularValue M i) :
    i < min (Fintype.card m) (Fintype.card n) := by
  have hpos := h.pos
  rw [lt_min_iff]
  refine ⟨?_, ?_⟩
  · by_contra hge; push Not at hge
    exact hpos.ne' ((toEuclideanLin M).singularValues_of_finrank_le_right
      (by simpa [finrank_euclideanSpace] using hge))
  · by_contra hge; push Not at hge
    exact hpos.ne' ((toEuclideanLin M).singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hge))

/-- At a simple singular value `σ = s_i(M)`, the `σ²`-eigenspace of `(Mᴴ * M).toEuclideanLin`
is one-dimensional. -/
theorem IsSimpleSingularValue.finrank_eigenspace_conjTranspose_mul_self_eq_one
    [DecidableEq n] {M : Matrix m n 𝕜} {i : ℕ}
    (h : IsSimpleSingularValue M i) :
    finrank 𝕜 (Module.End.eigenspace (Mᴴ * M).toEuclideanLin
      ((((toEuclideanLin M).singularValues i) ^ 2 : ℝ) : 𝕜)) = 1 := by
  classical
  have hadj : LinearMap.adjoint (toEuclideanLin (𝕜 := 𝕜) M) ∘ₗ toEuclideanLin (𝕜 := 𝕜) M =
      (Mᴴ * M).toEuclideanLin := by
    rw [← toEuclideanLin_conjTranspose_eq_adjoint]
    change toLpLin 2 2 Mᴴ ∘ₗ toLpLin 2 2 M = toLpLin 2 2 (Mᴴ * M)
    exact (Matrix.toLpLin_mul_same 2 Mᴴ M).symm
  rw [← hadj, ← (toEuclideanLin M).ncard_ofPred_singularValues_eq h.pos]
  exact h

/-- At a simple singular value, any two unit singular pairs differ by a unit-modulus scalar. -/
theorem IsSimpleSingularValue.exists_norm_eq_one_smul_eq
    [DecidableEq n] {M : Matrix m n 𝕜} {i : ℕ}
    (h : IsSimpleSingularValue M i) {u₁ u₂ : m → 𝕜} {v₁ v₂ : n → 𝕜}
    (hp₁ : IsUnitSingularPair M ((toEuclideanLin M).singularValues i) u₁ v₁)
    (hp₂ : IsUnitSingularPair M ((toEuclideanLin M).singularValues i) u₂ v₂) :
    ∃ c : 𝕜, ‖c‖ = 1 ∧ u₂ = c • u₁ ∧ v₂ = c • v₁ := by
  let σ : ℝ := (toEuclideanLin M).singularValues i
  have hσ_ne : ((σ : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr h.pos.ne'
  have hdim := h.finrank_eigenspace_conjTranspose_mul_self_eq_one
  let w₁ : EuclideanSpace 𝕜 n := WithLp.toLp 2 v₁
  let w₂ : EuclideanSpace 𝕜 n := WithLp.toLp 2 v₂
  have hw₁_mem : w₁ ∈ Module.End.eigenspace (Mᴴ * M).toEuclideanLin ((σ ^ 2 : ℝ) : 𝕜) :=
    Module.End.mem_eigenspace_iff.mpr hp₁.conjTranspose_mul_self_toEuclideanLin
  have hw₂_mem : w₂ ∈ Module.End.eigenspace (Mᴴ * M).toEuclideanLin ((σ ^ 2 : ℝ) : 𝕜) :=
    Module.End.mem_eigenspace_iff.mpr hp₂.conjTranspose_mul_self_toEuclideanLin
  have hw₁_ne : (⟨w₁, hw₁_mem⟩ : Module.End.eigenspace (Mᴴ * M).toEuclideanLin
      ((σ ^ 2 : ℝ) : 𝕜)) ≠ 0 := fun hz ↦ by
    have hnorm := hp₁.norm_right; change ‖w₁‖ = 1 at hnorm
    rw [show w₁ = 0 from congrArg Subtype.val hz, norm_zero] at hnorm; exact zero_ne_one hnorm
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' ⟨w₁, hw₁_mem⟩ hw₁_ne).mp hdim ⟨w₂, hw₂_mem⟩
  have hw₂_eq : w₂ = c • w₁ := (congrArg Subtype.val hc).symm
  have hv₂_eq : v₂ = c • v₁ := congrArg WithLp.ofLp hw₂_eq
  have hc_norm : ‖c‖ = 1 := by
    have h2 := hp₂.norm_right; change ‖w₂‖ = 1 at h2
    rw [hw₂_eq, norm_smul, show ‖w₁‖ = 1 from hp₁.norm_right, mul_one] at h2; exact h2
  have hu₂_eq : u₂ = c • u₁ := by
    have hM2 := hp₂.mulVec_right
    rw [hv₂_eq, Matrix.mulVec_smul, hp₁.mulVec_right, smul_comm] at hM2
    exact smul_right_injective (m → 𝕜) hσ_ne hM2.symm
  exact ⟨c, hc_norm, hu₂_eq, hv₂_eq⟩

/-- At a simple singular value, `star u ⬝ᵥ (A *ᵥ v)` is independent of the choice of unit
singular pair `(u, v)`. -/
theorem IsSimpleSingularValue.star_dotProduct_mulVec_eq
    [DecidableEq n] {M : Matrix m n 𝕜} {i : ℕ}
    (h : IsSimpleSingularValue M i) (A : Matrix m n 𝕜) {u₁ u₂ : m → 𝕜} {v₁ v₂ : n → 𝕜}
    (hp₁ : IsUnitSingularPair M ((toEuclideanLin M).singularValues i) u₁ v₁)
    (hp₂ : IsUnitSingularPair M ((toEuclideanLin M).singularValues i) u₂ v₂) :
    star u₂ ⬝ᵥ (A *ᵥ v₂) = star u₁ ⬝ᵥ (A *ᵥ v₁) := by
  obtain ⟨c, hc, rfl, rfl⟩ := h.exists_norm_eq_one_smul_eq hp₁ hp₂
  have hc_sq : c * star c = 1 := by rw [RCLike.star_def, RCLike.mul_conj, hc]; norm_num
  have hst : star (c • u₁) = star c • star u₁ := by
    ext x; simp [Pi.star_def, star_mul, mul_comm]
  rw [hst, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_smul, hc_sq, one_smul]

end SingularPairs

/-! ### Part 2: Differentiable and analytic singular-value extremality (Theorem 2.3) -/

section SingularExtremality

private lemma linear_approx_of_hasDerivAt_entry {𝕜 n : Type*} [RCLike 𝕜] [Fintype n]
    [DecidableEq n] {G : ℝ → Matrix n n 𝕜} {G' : Matrix n n 𝕜} {t₀ : ℝ}
    (hG : ∀ j k, HasDerivAt (fun t ↦ G t j k) (G' j k) t₀) :
    ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ x : EuclideanSpace 𝕜 n,
      ‖(G t).toEuclideanLin x - (G t₀).toEuclideanLin x -
          ((t - t₀ : ℝ) : 𝕜) • G'.toEuclideanLin x‖ ≤
        ε * |t - t₀| * ‖x‖ := by
  intro ε hε
  by_cases hcard : Fintype.card n = 0
  · refine ⟨1, one_pos, fun t _ x ↦ ?_⟩
    have hx : x = 0 := by ext j; exact False.elim ((Fintype.card_eq_zero_iff.mp hcard).elim j)
    subst hx; simp
  · have hcard_pos : (0 : ℝ) < Fintype.card n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard)
    let ε₁ : ℝ := ε / Fintype.card n
    have h_entry : ∀ p : n × n, ∀ᶠ t in 𝓝 t₀,
        ‖G t p.1 p.2 - G t₀ p.1 p.2 - ((t - t₀ : ℝ) : 𝕜) * G' p.1 p.2‖ ≤ ε₁ * |t - t₀| := by
      intro p
      filter_upwards [(hasDerivAt_iff_isLittleO.mp (hG p.1 p.2)).bound (div_pos hε hcard_pos)]
        with t ht
      simpa [Real.norm_eq_abs, Algebra.smul_def, map_sub, ε₁] using ht
    have h_all : ∀ᶠ t in 𝓝 t₀, ∀ p : n × n,
        ‖G t p.1 p.2 - G t₀ p.1 p.2 - ((t - t₀ : ℝ) : 𝕜) * G' p.1 p.2‖ ≤ ε₁ * |t - t₀| := by
      simpa using (Filter.eventually_all_finset (Finset.univ : Finset (n × n))).mpr
        fun p _ ↦ h_entry p
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp h_all
    refine ⟨δ, hδ_pos, fun t ht x ↦ ?_⟩
    have hbd := hδ_ball (by simpa [Real.dist_eq] using ht)
    let D : Matrix n n 𝕜 := G t - G t₀ - ((t - t₀ : ℝ) : 𝕜) • G'
    have hD_lin : D.toEuclideanLin x = (G t).toEuclideanLin x - (G t₀).toEuclideanLin x -
        ((t - t₀ : ℝ) : 𝕜) • G'.toEuclideanLin x := by
      simp only [D, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
    rw [← hD_lin]
    refine (Matrix.norm_toEuclideanLin_le_of_entry_le_square
      (fun j k ↦ by simpa [D] using hbd (j, k)) x).trans_eq ?_
    have hne : (Fintype.card n : ℝ) ≠ 0 := hcard_pos.ne'
    dsimp only [ε₁]; field_simp [hne]

private lemma exists_unit_eigenvector_re_inner_nonpos_of_nhdsGT_le
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {N : ℕ} (hN : finrank 𝕜 E = N)
    {H : ℝ → (E →ₗ[𝕜] E)} (hH : ∀ t, (H t).IsSymmetric)
    {H' : E →ₗ[𝕜] E} (hH' : H'.IsSymmetric) {t₀ : ℝ}
    (happrox : ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ x : E,
      ‖H t x - H t₀ x - ((t - t₀ : ℝ) : 𝕜) • H' x‖ ≤ ε * |t - t₀| * ‖x‖)
    {i : Fin N}
    (hmax : ∀ᶠ t in 𝓝[>] t₀, (hH t).eigenvalues hN i ≤ (hH t₀).eigenvalues hN i) :
    ∃ v : E, ‖v‖ = 1 ∧ H t₀ v = ((hH t₀).eigenvalues hN i : 𝕜) • v ∧
      RCLike.re ⟪v, H' v⟫_𝕜 ≤ 0 := by
  classical
  let T₀ := H t₀; let hT₀ := hH t₀; let b := hT₀.eigenvectorBasis hN
  let lam₀ : Fin N → ℝ := hT₀.eigenvalues hN; let μ₀ : ℝ := lam₀ i
  let S_gt : Set (Fin N) := {j : Fin N | μ₀ < lam₀ j}
  let S_eq : Set (Fin N) := {j : Fin N | lam₀ j = μ₀}
  let E_gt : Submodule 𝕜 E := b.spanIndices S_gt
  let E₀ : Submodule 𝕜 E := b.spanIndices S_eq
  let d : ℕ := S_eq.ncard
  have hd_pos : 0 < d := (Set.ncard_pos (Set.toFinite S_eq)).mpr ⟨i, rfl⟩
  let p : ℕ := S_gt.ncard
  have hp_eq : p = (Finset.univ.filter fun j : Fin N ↦ μ₀ < lam₀ j).card := by
    dsimp only [p]; rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
  have hp_le_i : p ≤ (i : ℕ) := by
    rw [hp_eq, ← Fin.card_Iio i]
    refine Finset.card_le_card fun k hk ↦ Finset.mem_Iio.mpr ?_
    have hk' := (Finset.mem_filter.mp hk).2
    by_contra hle; push Not at hle
    exact hk'.not_ge (hT₀.eigenvalues_antitone hN hle)
  have hi_lt_pd : (i : ℕ) < p + d := by
    have hd_eq : d = (Finset.univ.filter fun j : Fin N ↦ lam₀ j = μ₀).card := by
      dsimp only [d]; rw [← Set.ncard_coe_finset, Finset.coe_filter_univ]
    have hsub : Finset.Iic i ⊆
        (Finset.univ.filter fun j : Fin N ↦ μ₀ < lam₀ j) ∪
          (Finset.univ.filter fun j : Fin N ↦ lam₀ j = μ₀) := fun j hj ↦ by
      have hge := hT₀.eigenvalues_antitone hN (Finset.mem_Iic.mp hj)
      rcases lt_or_eq_of_le hge with hlt | heq
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hlt⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, heq.symm⟩)
    have hcard := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Fin.card_Iic, ← hp_eq, ← hd_eq] at hcard; omega
  have hE₀_dim : finrank 𝕜 E₀ = d := b.finrank_spanIndices_set S_eq
  have hE_gt_dim : finrank 𝕜 E_gt = p := b.finrank_spanIndices_set S_gt
  let P₀ : E →ₗ[𝕜] E₀ := E₀.orthogonalProjectionOnto.toLinearMap
  let T'_sub : E₀ →ₗ[𝕜] E₀ := P₀ ∘ₗ H' ∘ₗ E₀.subtype
  have hP₀_inner : ∀ (u : E) (w : E₀), ⟪P₀ u, w⟫_𝕜 = ⟪u, w.1⟫_𝕜 := fun u w ↦ by
    change ⟪(E₀.orthogonalProjectionOnto u : E), w.1⟫_𝕜 = ⟪u, w.1⟫_𝕜
    rw [Submodule.coe_orthogonalProjectionOnto_apply]
    have hz := E₀.starProjection_inner_eq_zero u w.1 w.2
    rw [inner_sub_left, sub_eq_zero] at hz; exact hz.symm
  have hT'_sub_symm : T'_sub.IsSymmetric := fun x y ↦ by
    change ⟪P₀ (H' x.1), y⟫_𝕜 = ⟪x, P₀ (H' y.1)⟫_𝕜
    rw [hP₀_inner, hH' x.1 y.1, ← inner_conj_symm x (P₀ (H' y.1)), hP₀_inner, inner_conj_symm]
  let e₀ := hT'_sub_symm.eigenvectorBasis hE₀_dim
  let ν : Fin d → ℝ := hT'_sub_symm.eigenvalues hE₀_dim
  let k : ℕ := (i : ℕ) - p
  have hk_lt_d : k < d := by omega
  let k_fin : Fin d := ⟨k, hk_lt_d⟩
  let v : E := (e₀ k_fin : E₀).1
  have hv_norm : ‖v‖ = 1 := by rw [Submodule.norm_coe]; exact e₀.orthonormal.1 k_fin
  have hv_eig : T₀ v = (μ₀ : 𝕜) • v := by
    rw [← b.sum_repr v, show ∑ j : Fin N, b.repr v j • b j =
        ∑ j : Fin N, if j ∈ S_eq then b.repr v j • b j else 0 from Finset.sum_congr rfl fun j _ ↦ by
      split_ifs with hj
      · rfl
      · rw [b.repr_eq_zero_of_mem_spanIndices (e₀ k_fin).2 hj, zero_smul],
      map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs with hj
    · rw [map_smul, hT₀.apply_eigenvectorBasis hN j, smul_comm,
        show hT₀.eigenvalues hN j = μ₀ from hj]
    · simp
  have hv_ray : RCLike.re ⟪v, H' v⟫_𝕜 = ν k_fin := by
    have hinner_sub : ⟪e₀ k_fin, T'_sub (e₀ k_fin)⟫_𝕜 = ⟪v, H' v⟫_𝕜 := by
      rw [← inner_conj_symm]; change starRingEnd 𝕜 ⟪P₀ (H' v), e₀ k_fin⟫_𝕜 = ⟪v, H' v⟫_𝕜
      rw [hP₀_inner, inner_conj_symm]
    have hval : ⟪e₀ k_fin, T'_sub (e₀ k_fin)⟫_𝕜 = (ν k_fin : 𝕜) := by
      rw [show T'_sub (e₀ k_fin) = (ν k_fin : 𝕜) • e₀ k_fin from
        hT'_sub_symm.apply_eigenvectorBasis hE₀_dim k_fin,
        inner_smul_right, inner_self_eq_norm_sq_to_K, e₀.orthonormal.1 k_fin]; simp
    simpa only [RCLike.ofReal_re] using congrArg RCLike.re (hinner_sub.symm.trans hval)
  refine ⟨v, hv_norm, hv_eig, ?_⟩
  rw [hv_ray]
  by_contra hpos; push Not at hpos
  let W₀ : Submodule 𝕜 E := (e₀.spanIndices {j : Fin d | (j : ℕ) ≤ k}).map E₀.subtype
  have hW₀_dim : finrank 𝕜 W₀ = k + 1 := by
    dsimp only [W₀]
    rw [Submodule.finrank_map_subtype_eq, e₀.finrank_spanIndices_set,
      show {j : Fin d | (j : ℕ) ≤ k} = (Finset.Iic k_fin : Set (Fin d)) by
        ext j; simp [k_fin, Fin.le_def],
      Set.ncard_coe_finset, Fin.card_Iic]
  have hW₀_le : W₀ ≤ E₀ := Submodule.map_subtype_le E₀ _
  have hE_gt_orth_E₀ : E_gt ⟂ E₀ := by
    rw [Submodule.isOrtho_iff_inner_eq]; intro x hx y hy
    rw [← b.repr.inner_map_map x y, PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j ∈ S_gt
    · have hj_not : j ∉ S_eq := fun hj2 ↦ by
        change μ₀ < lam₀ j at hj; change lam₀ j = μ₀ at hj2; linarith
      rw [b.repr_eq_zero_of_mem_spanIndices hy hj_not, inner_zero_right]
    · rw [b.repr_eq_zero_of_mem_spanIndices hx hj, inner_zero_left]
  have hE_gt_orth_W₀ : E_gt ⟂ W₀ := hE_gt_orth_E₀.mono_right hW₀_le
  let W : Submodule 𝕜 E := E_gt ⊔ W₀
  have hW_dim : finrank 𝕜 W = (i : ℕ) + 1 := by
    have hsum := Submodule.finrank_sup_add_finrank_inf_eq E_gt W₀
    rw [hE_gt_orth_W₀.disjoint.eq_bot, finrank_bot, add_zero, hE_gt_dim, hW₀_dim] at hsum
    change finrank 𝕜 W = p + (k + 1) at hsum; omega
  obtain ⟨gap, hgap_pos, hgap_le⟩ : ∃ gap > 0, ∀ j ∈ S_gt, μ₀ + gap ≤ lam₀ j := by
    by_cases hne : (Finset.univ.filter fun j : Fin N ↦ μ₀ < lam₀ j).Nonempty
    · let S_fin := Finset.univ.filter fun j : Fin N ↦ μ₀ < lam₀ j
      refine ⟨S_fin.inf' hne (fun j ↦ lam₀ j - μ₀),
        (S_fin.lt_inf'_iff hne).mpr fun j hj ↦ by linarith [(Finset.mem_filter.mp hj).2],
        fun j hj ↦ by
          have hle := S_fin.inf'_le (fun j ↦ lam₀ j - μ₀)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
          linarith⟩
    · exact ⟨1, one_pos, fun j hj ↦ False.elim (hne ⟨j, Finset.mem_filter.mpr
        ⟨Finset.mem_univ j, hj⟩⟩)⟩
  have hE_gt_bound : ∀ x ∈ E_gt, (μ₀ + gap) * ‖x‖ ^ 2 ≤ RCLike.re ⟪T₀ x, x⟫_𝕜 := fun x hx ↦
    hT₀.le_re_inner_apply_self_of_mem_spanIndices hN hgap_le hx
  have hW₀_bound : ∀ y ∈ W₀, RCLike.re ⟪T₀ y, y⟫_𝕜 = μ₀ * ‖y‖ ^ 2 := fun y hy ↦ le_antisymm
    (hT₀.re_inner_apply_self_le_of_mem_spanIndices hN
      (fun (_ : Fin N) (hj : lam₀ _ = μ₀) ↦ le_of_eq hj) (hW₀_le hy))
    (hT₀.le_re_inner_apply_self_of_mem_spanIndices hN
      (fun (_ : Fin N) (hj : lam₀ _ = μ₀) ↦ le_of_eq hj.symm) (hW₀_le hy))
  have hW₀_H'_bound : ∀ y ∈ W₀, ν k_fin * ‖y‖ ^ 2 ≤ RCLike.re ⟪y, H' y⟫_𝕜 := by
    rintro y ⟨y₀, hy₀, rfl⟩
    have hinner_eq : ⟪E₀.subtype y₀, H' (E₀.subtype y₀)⟫_𝕜 = ⟪T'_sub y₀, y₀⟫_𝕜 := by
      calc ⟪E₀.subtype y₀, H' (E₀.subtype y₀)⟫_𝕜
          = starRingEnd 𝕜 ⟪H' (E₀.subtype y₀), E₀.subtype y₀⟫_𝕜 :=
              (inner_conj_symm _ _).symm
        _ = starRingEnd 𝕜 ⟪T'_sub y₀, y₀⟫_𝕜 :=
              congrArg (starRingEnd 𝕜) (hP₀_inner (H' (E₀.subtype y₀)) y₀).symm
        _ = ⟪y₀, T'_sub y₀⟫_𝕜 := inner_conj_symm _ _
        _ = ⟪T'_sub y₀, y₀⟫_𝕜 := (hT'_sub_symm y₀ y₀).symm
    have hnorm_y₀ : ‖E₀.subtype y₀‖ = ‖y₀‖ := rfl
    dsimp only [ν]
    rw [congrArg RCLike.re hinner_eq, hnorm_y₀]
    exact hT'_sub_symm.le_re_inner_apply_self_of_mem_spanIndices hE₀_dim
      (fun j (hj : (j : ℕ) ≤ k) ↦
        hT'_sub_symm.eigenvalues_antitone hE₀_dim (show j ≤ k_fin from hj))
      hy₀
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C = ‖H'.toContinuousLinearMap‖ := ⟨_, rfl⟩
  have hH'_norm : ∀ u : E, ‖H' u‖ ≤ C * ‖u‖ := fun u ↦
    hC_def ▸ H'.toContinuousLinearMap.le_opNorm u
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = (ν k_fin) / 2 := ⟨_, rfl⟩
  obtain ⟨δ₁, hδ₁_pos, hδ₁_approx⟩ := happrox ε (hε_def ▸ half_pos hpos)
  obtain ⟨δ₂, hδ₂_pos, hs_sub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hmax)
  obtain ⟨δ_bound, hδ_bound_def⟩ :
      ∃ δ_bound : ℝ,
        δ_bound = min δ₁ (min δ₂ ((gap * min 1 ((ν k_fin) / 8)) /
          (2 * C ^ 2 + 2 * (ν k_fin) + 4))) :=
    ⟨_, rfl⟩
  have hδ_num_pos : 0 < gap * min 1 ((ν k_fin) / 8) :=
    mul_pos hgap_pos (lt_min zero_lt_one (div_pos hpos (by norm_num : (0 : ℝ) < 8)))
  have hδ_bound_pos : 0 < δ_bound := by
    rw [hδ_bound_def]
    exact lt_min hδ₁_pos (lt_min hδ₂_pos (div_pos hδ_num_pos (by positivity)))
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = t₀ + δ_bound / 2 := ⟨_, rfl⟩
  have ht_pos : 0 < t - t₀ := by rw [ht_def]; linarith only [hδ_bound_pos]
  have ht_lt_δ₁ : |t - t₀| < δ₁ := by
    rw [abs_of_pos ht_pos]
    calc t - t₀ = δ_bound / 2 := by rw [ht_def]; ring
      _ < δ_bound := half_lt_self hδ_bound_pos
      _ ≤ δ₁ := hδ_bound_def ▸ min_le_left _ _
  have ht_le_max : (hH t).eigenvalues hN i ≤ μ₀ := hs_sub (by
    rw [Real.dist_eq, abs_of_pos ht_pos]
    calc t - t₀ = δ_bound / 2 := by rw [ht_def]; ring
      _ < δ_bound := half_lt_self hδ_bound_pos
      _ ≤ δ₂ := hδ_bound_def ▸ (min_le_right δ₁ _).trans (min_le_left δ₂ _))
    (by rw [Set.mem_Ioi, ht_def]; linarith only [hδ_bound_pos])
  obtain ⟨z, hz_W, hz_norm, hz_le⟩ :=
    (hH t).exists_unit_vector_re_inner_le_eigenvalue hN i W hW_dim
  have hz_eig_le : RCLike.re ⟪H t z, z⟫_𝕜 ≤ μ₀ := hz_le.trans ht_le_max
  obtain ⟨x, hx_E_gt, y, hy_W₀, hz_eq⟩ := Submodule.mem_sup.mp hz_W
  have hxy_orth : ⟪x, y⟫_𝕜 = 0 :=
    (Submodule.isOrtho_iff_inner_eq.mp hE_gt_orth_W₀) x hx_E_gt y hy_W₀
  have hnorm_sq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 1 := by
    have hpyth := @norm_add_sq 𝕜 _ _ _ _ x y
    rw [hz_eq, hz_norm, one_pow, hxy_orth, map_zero, mul_zero, add_zero] at hpyth
    exact hpyth.symm
  have hT₀_xy_orth : ⟪T₀ x, y⟫_𝕜 = 0 := by
    have hsub : T₀ x ∈ E_gt := by
      rw [← b.sum_repr x, show ∑ j : Fin N, b.repr x j • b j =
          ∑ j : Fin N, if j ∈ S_gt then b.repr x j • b j else 0 from
        Finset.sum_congr rfl fun j _ ↦ by
          split_ifs with hj
          · rfl
          · rw [b.repr_eq_zero_of_mem_spanIndices hx_E_gt hj, zero_smul], map_sum]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      split_ifs with hj
      · rw [map_smul, hT₀.apply_eigenvectorBasis hN j, smul_smul]
        exact E_gt.smul_mem _ (b.mem_spanIndices_of_mem hj)
      · simp
    exact (Submodule.isOrtho_iff_inner_eq.mp hE_gt_orth_W₀) (T₀ x) hsub y hy_W₀
  have hT₀_z_ge : μ₀ + gap * ‖x‖ ^ 2 ≤ RCLike.re ⟪T₀ z, z⟫_𝕜 := by
    have hT₀_exp : ⟪T₀ z, z⟫_𝕜 = ⟪T₀ x, x⟫_𝕜 + ⟪T₀ y, y⟫_𝕜 := by
      have hyx : ⟪T₀ y, x⟫_𝕜 = 0 := by rw [hT₀ y x, ← inner_conj_symm, hT₀_xy_orth, map_zero]
      rw [← hz_eq, map_add, inner_add_left, inner_add_right, inner_add_right, hT₀_xy_orth, hyx]
      ring
    rw [hT₀_exp, map_add]
    have h1 := hE_gt_bound x hx_E_gt
    have h2 := hW₀_bound y hy_W₀
    have h3 : (μ₀ + gap) * ‖x‖ ^ 2 + μ₀ * ‖y‖ ^ 2 = μ₀ + gap * ‖x‖ ^ 2 := by
      linear_combination μ₀ * hnorm_sq
    linarith
  obtain ⟨h, hh_def⟩ : ∃ h : ℝ, h = t - t₀ := ⟨_, rfl⟩
  have hh_pos : 0 < h := hh_def ▸ ht_pos
  have h_re_diff :
      |RCLike.re ⟪H t z, z⟫_𝕜 - (RCLike.re ⟪T₀ z, z⟫_𝕜 + h * RCLike.re ⟪z, H' z⟫_𝕜)| ≤ ε * h := by
    have hdiff_eq : ⟪H t z, z⟫_𝕜 - (⟪T₀ z, z⟫_𝕜 + (h : 𝕜) * ⟪z, H' z⟫_𝕜) =
        ⟪H t z - T₀ z - (h : 𝕜) • H' z, z⟫_𝕜 := by
      rw [inner_sub_left, inner_sub_left, inner_smul_left, RCLike.conj_ofReal, hH' z z]; ring
    have hre_eq := congrArg RCLike.re hdiff_eq
    simp only [map_sub, map_add, RCLike.re_ofReal_mul] at hre_eq
    rw [hre_eq]
    have h_ap := hδ₁_approx t ht_lt_δ₁ z
    rw [← hh_def, abs_of_pos hh_pos, hz_norm, mul_one] at h_ap
    exact ((RCLike.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
      (by rw [hz_norm, mul_one]; exact h_ap)
  have hH'_z_exp :
      RCLike.re ⟪z, H' z⟫_𝕜 =
        RCLike.re ⟪x, H' x⟫_𝕜 + 2 * RCLike.re ⟪x, H' y⟫_𝕜 + RCLike.re ⟪y, H' y⟫_𝕜 := by
    have hre_symm : RCLike.re ⟪y, H' x⟫_𝕜 = RCLike.re ⟪x, H' y⟫_𝕜 := by
      have hs : ⟪y, H' x⟫_𝕜 = starRingEnd 𝕜 ⟪x, H' y⟫_𝕜 :=
        (@inner_conj_symm 𝕜 E _ _ _ y (H' x)).symm.trans (congrArg (starRingEnd 𝕜) (hH' x y))
      rw [hs, RCLike.conj_re]
    rw [← hz_eq, map_add, inner_add_left, inner_add_right, inner_add_right, map_add, map_add,
      map_add, hre_symm]; ring
  have h_re_xx : -C * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H' x⟫_𝕜 := by
    have h1 := ((RCLike.abs_re_le_norm (K := 𝕜) _).trans (norm_inner_le_norm x (H' x))).trans
      (mul_le_mul_of_nonneg_left (hH'_norm x) (norm_nonneg x))
    nlinarith [(abs_le.mp h1).1]
  have h_re_xy : -C * ‖x‖ * ‖y‖ ≤ RCLike.re ⟪x, H' y⟫_𝕜 := by
    have h1 := ((RCLike.abs_re_le_norm (K := 𝕜) _).trans (norm_inner_le_norm x (H' y))).trans
      (mul_le_mul_of_nonneg_left (hH'_norm y) (norm_nonneg x))
    nlinarith [(abs_le.mp h1).1]
  have h_young : 2 * (h * C * ‖x‖ * ‖y‖) ≤
      (gap / 4) * ‖x‖ ^ 2 + (4 * C ^ 2 * h ^ 2 / gap) * ‖y‖ ^ 2 := by
    rw [← mul_le_mul_iff_left₀ hgap_pos, add_mul,
      show (4 * C ^ 2 * h ^ 2 / gap) * ‖y‖ ^ 2 * gap = 4 * C ^ 2 * h ^ 2 * ‖y‖ ^ 2 by
        rw [mul_right_comm, div_mul_cancel₀ _ hgap_pos.ne']]
    nlinarith [sq_nonneg ((gap / 2) * ‖x‖ - 2 * h * C * ‖y‖)]
  have hh_mul_lt : h * (2 * C ^ 2 + 2 * (ν k_fin) + 4) < gap * min 1 ((ν k_fin) / 8) := by
    refine (lt_div_iff₀ (by positivity)).mp ?_
    have hmin2 : δ_bound ≤ (gap * min 1 ((ν k_fin) / 8)) / (2 * C ^ 2 + 2 * (ν k_fin) + 4) :=
      hδ_bound_def ▸ (min_le_right δ₁ _).trans (min_le_right δ₂ _)
    have hh_eq : h = δ_bound / 2 := by rw [hh_def, ht_def]; ring
    rw [hh_eq]; linarith only [hδ_bound_pos, hmin2]
  have hh_mul_lt_gap : h * (2 * C ^ 2 + 2 * (ν k_fin) + 4) < gap :=
    hh_mul_lt.trans_le (mul_le_of_le_one_right hgap_pos.le (min_le_left _ _))
  have hh_le_gap4 : h * C ≤ gap / 4 := by
    have hC4 : 4 * C ≤ 2 * C ^ 2 + 2 * (ν k_fin) + 4 := by
      have hsq : 0 ≤ 2 * (C - 1) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg (C - 1))
      linarith only [hsq, hpos]
    have hmul4 : h * (4 * C) ≤ h * (2 * C ^ 2 + 2 * (ν k_fin) + 4) :=
      mul_le_mul_of_nonneg_left hC4 hh_pos.le
    linarith only [hmul4, hh_mul_lt_gap]
  have hh_4C2 : 4 * C ^ 2 * h ^ 2 / gap ≤ h * (ν k_fin) / 4 := by
    rw [div_le_iff₀ hgap_pos]
    have h2C2 : 2 * C ^ 2 ≤ 2 * C ^ 2 + 2 * (ν k_fin) + 4 := by linarith only [hpos]
    have hC2h : h * (2 * C ^ 2) ≤ gap * ((ν k_fin) / 8) :=
      ((mul_le_mul_of_nonneg_left h2C2 hh_pos.le).trans hh_mul_lt.le).trans
        (mul_le_mul_of_nonneg_left (min_le_right _ _) hgap_pos.le)
    have h_step : 8 * (h * (2 * C ^ 2)) * h ≤ 8 * (gap * ((ν k_fin) / 8)) * h :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC2h (by norm_num)) hh_pos.le
    have h_step2 : (4 * C ^ 2 * h ^ 2) * 4 ≤ (h * (ν k_fin) / 4 * gap) * 4 := by
      calc (4 * C ^ 2 * h ^ 2) * 4 = 8 * (h * (2 * C ^ 2)) * h := by ring
        _ ≤ 8 * (gap * ((ν k_fin) / 8)) * h := h_step
        _ = (h * (ν k_fin) / 4 * gap) * 4 := by ring
    exact le_of_mul_le_mul_right h_step2 (by norm_num : (0 : ℝ) < 4)
  have h_quad_ge : h * (ν k_fin) * ‖y‖ ^ 2 ≤ h * RCLike.re ⟪y, H' y⟫_𝕜 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hW₀_H'_bound y hy_W₀) hh_pos.le
  have h_total : μ₀ + (gap / 2) * ‖x‖ ^ 2 +
      h * ((3 * (ν k_fin) / 4) * ‖y‖ ^ 2 - ε) ≤ RCLike.re ⟪H t z, z⟫_𝕜 := by
    have h_abs1 := (abs_le.mp h_re_diff).1
    have h_quad_xy : 2 * (h * C * ‖x‖ * ‖y‖) ≤
        (gap / 4) * ‖x‖ ^ 2 + (h * (ν k_fin) / 4) * ‖y‖ ^ 2 := by
      have hy2 := mul_le_mul_of_nonneg_right hh_4C2 (sq_nonneg ‖y‖)
      linarith only [h_young, hy2]
    have h_re_combined :
        -(gap / 2) * ‖x‖ ^ 2 + h * (3 * (ν k_fin) / 4) * ‖y‖ ^ 2 ≤ h * RCLike.re ⟪z, H' z⟫_𝕜 := by
      have h1a : h * (-C * ‖x‖ ^ 2) ≤ h * RCLike.re ⟪x, H' x⟫_𝕜 :=
        mul_le_mul_of_nonneg_left h_re_xx hh_pos.le
      have h1b : -(gap / 4) * ‖x‖ ^ 2 ≤ h * (-C * ‖x‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_right hh_le_gap4 (sq_nonneg ‖x‖)
        linarith only [hmul]
      have h2a : (2 * h) * (-C * ‖x‖ * ‖y‖) ≤ (2 * h) * RCLike.re ⟪x, H' y⟫_𝕜 :=
        mul_le_mul_of_nonneg_left h_re_xy (by positivity)
      have h_mul_exp : h * RCLike.re ⟪z, H' z⟫_𝕜 =
          h * RCLike.re ⟪x, H' x⟫_𝕜 + h * (2 * RCLike.re ⟪x, H' y⟫_𝕜) +
            h * RCLike.re ⟪y, H' y⟫_𝕜 := by
        rw [hH'_z_exp]; ring
      linarith only [h_mul_exp, h1a, h1b, h2a, h_quad_xy, h_quad_ge]
    have h_re_ge :
        RCLike.re ⟪T₀ z, z⟫_𝕜 + h * RCLike.re ⟪z, H' z⟫_𝕜 - ε * h ≤ RCLike.re ⟪H t z, z⟫_𝕜 := by
      linarith only [h_abs1]
    calc μ₀ + (gap / 2) * ‖x‖ ^ 2 + h * ((3 * (ν k_fin) / 4) * ‖y‖ ^ 2 - ε)
        = (μ₀ + gap * ‖x‖ ^ 2) +
            (-(gap / 2) * ‖x‖ ^ 2 + h * (3 * (ν k_fin) / 4) * ‖y‖ ^ 2) - ε * h := by ring
      _ ≤ RCLike.re ⟪T₀ z, z⟫_𝕜 + h * RCLike.re ⟪z, H' z⟫_𝕜 - ε * h :=
          sub_le_sub_right (add_le_add hT₀_z_ge h_re_combined) _
      _ ≤ RCLike.re ⟪H t z, z⟫_𝕜 := h_re_ge
  have hx_nonneg : 0 ≤ (gap / 2 - h * (3 * (ν k_fin) / 4)) * ‖x‖ ^ 2 := by
    have hC2_nonneg : 0 ≤ 2 * C ^ 2 := mul_nonneg (by norm_num) (sq_nonneg C)
    have h_nu4 : 3 * (ν k_fin) / 2 ≤ 2 * C ^ 2 + 2 * (ν k_fin) + 4 := by
      linarith only [hC2_nonneg, hpos]
    have h_le_g : h * (3 * (ν k_fin) / 4) ≤ gap / 2 := by
      have h1 : h * (3 * (ν k_fin) / 2) ≤ h * (2 * C ^ 2 + 2 * (ν k_fin) + 4) :=
        mul_le_mul_of_nonneg_left h_nu4 hh_pos.le
      linarith only [h1, hh_mul_lt_gap]
    exact mul_nonneg (sub_nonneg.mpr h_le_g) (sq_nonneg ‖x‖)
  have h_pos_term : 0 < h * ((ν k_fin) / 4) :=
    mul_pos hh_pos (div_pos hpos (by norm_num : (0 : ℝ) < 4))
  have h_rew : (gap / 2 : ℝ) * ‖x‖ ^ 2 + h * ((3 * (ν k_fin) / 4) * ‖y‖ ^ 2 - ε) =
      (gap / 2 - h * (3 * (ν k_fin) / 4)) * ‖x‖ ^ 2 + h * ((ν k_fin) / 4) := by
    rw [eq_sub_of_add_eq' hnorm_sq, hε_def]; ring
  have h_strict : μ₀ < RCLike.re ⟪H t z, z⟫_𝕜 :=
    calc μ₀ < μ₀ + (0 + h * ((ν k_fin) / 4)) := by
          rw [zero_add]; exact lt_add_of_pos_right μ₀ h_pos_term
      _ ≤ μ₀ + ((gap / 2 - h * (3 * (ν k_fin) / 4)) * ‖x‖ ^ 2 + h * ((ν k_fin) / 4)) := by
          linarith only [hx_nonneg]
      _ = μ₀ + (gap / 2) * ‖x‖ ^ 2 + h * ((3 * (ν k_fin) / 4) * ‖y‖ ^ 2 - ε) := by
          rw [← h_rew, add_assoc]
      _ ≤ RCLike.re ⟪H t z, z⟫_𝕜 := h_total
  exact absurd hz_eig_le (not_le_of_gt h_strict)

private lemma exists_unit_eigenvector_re_inner_nonneg_of_nhdsGT_ge
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {N : ℕ} (hN : finrank 𝕜 E = N)
    {H : ℝ → (E →ₗ[𝕜] E)} (hH : ∀ t, (H t).IsSymmetric)
    {H' : E →ₗ[𝕜] E} (hH' : H'.IsSymmetric) {t₀ : ℝ}
    (happrox : ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ x : E,
      ‖H t x - H t₀ x - ((t - t₀ : ℝ) : 𝕜) • H' x‖ ≤ ε * |t - t₀| * ‖x‖)
    {i : Fin N}
    (hmin : ∀ᶠ t in 𝓝[>] t₀, (hH t₀).eigenvalues hN i ≤ (hH t).eigenvalues hN i) :
    ∃ v : E, ‖v‖ = 1 ∧ H t₀ v = ((hH t₀).eigenvalues hN i : 𝕜) • v ∧
      0 ≤ RCLike.re ⟪v, H' v⟫_𝕜 := by
  let Hneg : ℝ → (E →ₗ[𝕜] E) := fun t ↦ -H t
  have hHneg : ∀ t, (Hneg t).IsSymmetric := fun t x y ↦ by
    simp only [Hneg, LinearMap.neg_apply, inner_neg_left, inner_neg_right, (hH t) x y]
  have hH'neg : (-H').IsSymmetric := fun x y ↦ by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hH' x y]
  have happrox_neg : ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ x : E,
      ‖Hneg t x - Hneg t₀ x - ((t - t₀ : ℝ) : 𝕜) • (-H') x‖ ≤ ε * |t - t₀| * ‖x‖ := by
    intro ε hε; obtain ⟨δ, hδ, h⟩ := happrox ε hε
    refine ⟨δ, hδ, fun t ht x ↦ ?_⟩
    rw [show Hneg t x - Hneg t₀ x - ((t - t₀ : ℝ) : 𝕜) • (-H') x =
      -(H t x - H t₀ x - ((t - t₀ : ℝ) : 𝕜) • H' x) by simp [Hneg]; abel, norm_neg]
    exact h t ht x
  have heig_neg : ∀ t, (hHneg t).eigenvalues hN i.rev = -((hH t).eigenvalues hN i) := fun t ↦ by
    let b := (hH t).eigenvectorBasis hN
    let b_rev : OrthonormalBasis (Fin N) 𝕜 E := b.reindex Fin.revPerm
    have hanti : Antitone (fun j : Fin N ↦ -((hH t).eigenvalues hN (Fin.revPerm.symm j))) :=
      fun j₁ j₂ hj ↦
        neg_le_neg ((hH t).eigenvalues_antitone hN (Fin.rev_le_rev.mpr hj))
    have heig_b : ∀ j : Fin N, Hneg t (b_rev j) =
        ((-((hH t).eigenvalues hN (Fin.revPerm.symm j)) : ℝ) : 𝕜) • b_rev j := fun j ↦ by
      simp only [b_rev, OrthonormalBasis.reindex_apply]
      change -H t (b (Fin.revPerm.symm j)) = _
      rw [(hH t).apply_eigenvectorBasis hN (Fin.revPerm.symm j), RCLike.ofReal_neg, neg_smul]
    have hval := congrFun ((hHneg t).eigenvalues_eq_of_eigenbasis hN b_rev hanti heig_b) i.rev
    simpa [Equiv.symm_apply_apply] using hval
  have hmax_neg : ∀ᶠ t in 𝓝[>] t₀,
      (hHneg t).eigenvalues hN i.rev ≤ (hHneg t₀).eigenvalues hN i.rev := by
    filter_upwards [hmin] with t ht; rw [heig_neg t, heig_neg t₀, neg_le_neg_iff]; exact ht
  obtain ⟨v, hv_norm, hv_eig, hv_ray⟩ :=
    exists_unit_eigenvector_re_inner_nonpos_of_nhdsGT_le hN hHneg hH'neg happrox_neg hmax_neg
  refine ⟨v, hv_norm, ?_, ?_⟩
  · rw [heig_neg t₀, RCLike.ofReal_neg, neg_smul] at hv_eig
    exact neg_inj.mp (by simpa [Hneg, neg_smul] using hv_eig)
  · simpa only [LinearMap.neg_apply, inner_neg_right, map_neg, neg_nonpos] using hv_ray

private lemma exists_unit_eigenvector_re_inner_zero_of_isLocalExtr
    {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] {N : ℕ} (hN : finrank 𝕜 E = N)
    {H : ℝ → (E →ₗ[𝕜] E)} (hH : ∀ t, (H t).IsSymmetric)
    {H' : E →ₗ[𝕜] E} (hH' : H'.IsSymmetric) {t₀ : ℝ}
    (happrox : ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ x : E,
      ‖H t x - H t₀ x - ((t - t₀ : ℝ) : 𝕜) • H' x‖ ≤ ε * |t - t₀| * ‖x‖)
    {i : Fin N}
    (hextr : IsLocalExtr (fun t ↦ (hH t).eigenvalues hN i) t₀) :
    ∃ v : E, ‖v‖ = 1 ∧ H t₀ v = ((hH t₀).eigenvalues hN i : 𝕜) • v ∧
      RCLike.re ⟪v, H' v⟫_𝕜 = 0 := by
  let H_rev : ℝ → (E →ₗ[𝕜] E) := fun t ↦ H (2 * t₀ - t)
  have hH_rev : ∀ t, (H_rev t).IsSymmetric := fun t ↦ hH (2 * t₀ - t)
  have hH'neg : (-H').IsSymmetric := fun x y ↦ by
    simp only [LinearMap.neg_apply, inner_neg_left, inner_neg_right, hH' x y]
  have happrox_rev : ∀ ε > 0, ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ x : E,
      ‖H_rev t x - H_rev t₀ x - ((t - t₀ : ℝ) : 𝕜) • (-H') x‖ ≤ ε * |t - t₀| * ‖x‖ := by
    intro ε hε; obtain ⟨δ, hδ, h⟩ := happrox ε hε
    refine ⟨δ, hδ, fun t ht x ↦ ?_⟩
    have hdist : |(2 * t₀ - t) - t₀| < δ := by
      rw [show (2 * t₀ - t) - t₀ = -(t - t₀) by ring, abs_neg]; exact ht
    have hrw : (H_rev t) x - (H_rev t₀) x - ((t - t₀ : ℝ) : 𝕜) • (-H') x =
        (H (2 * t₀ - t)) x - (H t₀) x - (((2 * t₀ - t) - t₀ : ℝ) : 𝕜) • H' x := by
      dsimp only [H_rev]
      rw [show 2 * t₀ - t₀ = t₀ by ring, show (t - t₀ : ℝ) = -((2 * t₀ - t) - t₀) by ring,
        RCLike.ofReal_neg, neg_smul, LinearMap.neg_apply, smul_neg, neg_neg]
    rw [hrw]
    exact (h (2 * t₀ - t) hdist x).trans_eq (by
      rw [show |(2 * t₀ - t) - t₀| = |t - t₀| by
        rw [show (2 * t₀ - t) - t₀ = -(t - t₀) by ring, abs_neg]])
  have heig_rev : ∀ t, (hH_rev t).eigenvalues hN i = (hH (2 * t₀ - t)).eigenvalues hN i := fun t ↦
    congrFun (LinearMap.IsSymmetric.eigenvalues_congr rfl (hH_rev t) (hH (2 * t₀ - t)) hN) i
  have htend_rev : Tendsto (fun t : ℝ ↦ 2 * t₀ - t) (𝓝[>] t₀) (𝓝 t₀) :=
    tendsto_nhdsWithin_of_tendsto_nhds (by
      simpa [show 2 * t₀ - t₀ = t₀ by ring] using
        (tendsto_const_nhds (x := 2 * t₀)).sub (continuousAt_id (x := t₀)).tendsto)
  obtain ⟨v₁, v₂, hv₁_norm, hv₁_eig, hv₁_le, hv₂_norm, hv₂_eig, hv₂_ge⟩ :
      ∃ v₁ v₂ : E, ‖v₁‖ = 1 ∧ H t₀ v₁ = ((hH t₀).eigenvalues hN i : 𝕜) • v₁ ∧
        RCLike.re ⟪v₁, H' v₁⟫_𝕜 ≤ 0 ∧ ‖v₂‖ = 1 ∧
        H t₀ v₂ = ((hH t₀).eigenvalues hN i : 𝕜) • v₂ ∧ 0 ≤ RCLike.re ⟪v₂, H' v₂⟫_𝕜 := by
    rcases hextr with hmin | hmax
    · have hmin_rev : ∀ᶠ t in 𝓝[>] t₀,
          (hH_rev t₀).eigenvalues hN i ≤ (hH_rev t).eigenvalues hN i := by
        filter_upwards [htend_rev.eventually hmin] with t ht
        rw [heig_rev t, heig_rev t₀, show 2 * t₀ - t₀ = t₀ by ring]; exact ht
      obtain ⟨v₁, hn₁, he₁, hg₁⟩ :=
        exists_unit_eigenvector_re_inner_nonneg_of_nhdsGT_ge hN hH_rev hH'neg happrox_rev hmin_rev
      obtain ⟨v₂, hn₂, he₂, hg₂⟩ :=
        exists_unit_eigenvector_re_inner_nonneg_of_nhdsGT_ge hN hH hH' happrox
          (hmin.filter_mono nhdsWithin_le_nhds)
      exact ⟨v₁, v₂, hn₁, by simpa [H_rev, show 2 * t₀ - t₀ = t₀ by ring, heig_rev t₀] using he₁,
        by simpa only [LinearMap.neg_apply, inner_neg_right, map_neg, Left.nonneg_neg_iff] using
          hg₁,
        hn₂, he₂, hg₂⟩
    · have hmax_rev : ∀ᶠ t in 𝓝[>] t₀,
          (hH_rev t).eigenvalues hN i ≤ (hH_rev t₀).eigenvalues hN i := by
        filter_upwards [htend_rev.eventually hmax] with t ht
        rw [heig_rev t, heig_rev t₀, show 2 * t₀ - t₀ = t₀ by ring]; exact ht
      obtain ⟨v₁, hn₁, he₁, hl₁⟩ :=
        exists_unit_eigenvector_re_inner_nonpos_of_nhdsGT_le hN hH hH' happrox
          (hmax.filter_mono nhdsWithin_le_nhds)
      obtain ⟨v₂, hn₂, he₂, hl₂⟩ :=
        exists_unit_eigenvector_re_inner_nonpos_of_nhdsGT_le hN hH_rev hH'neg happrox_rev hmax_rev
      exact ⟨v₁, v₂, hn₁, he₁, hl₁, hn₂,
        by simpa [H_rev, show 2 * t₀ - t₀ = t₀ by ring, heig_rev t₀] using he₂,
        by simpa only [LinearMap.neg_apply, inner_neg_right, map_neg, neg_nonpos] using hl₂⟩
  let γ : ℝ → E := fun θ ↦ ((1 - θ : ℝ) : 𝕜) • v₁ + (θ : 𝕜) • v₂
  let φ : ℝ → ℝ := fun θ ↦ RCLike.re ⟪γ θ, H' (γ θ)⟫_𝕜
  have hγ_eig : ∀ θ, H t₀ (γ θ) = ((hH t₀).eigenvalues hN i : 𝕜) • γ θ := fun θ ↦ by
    simp only [γ, map_add, map_smul, hv₁_eig, hv₂_eig, smul_add]
    rw [smul_comm (((1 - θ : ℝ) : 𝕜)), smul_comm (θ : 𝕜)]
  have hγ_cont : Continuous γ := by dsimp only [γ]; fun_prop
  have hφ_cont : Continuous φ :=
    RCLike.continuous_re.comp (hγ_cont.inner (H'.continuous_of_finiteDimensional.comp hγ_cont))
  by_cases hzero : ∃ θ ∈ Set.Icc (0 : ℝ) 1, γ θ = 0
  · obtain ⟨θ, -, hγ0⟩ := hzero
    have hv₂_eq : ((1 - θ : ℝ) : 𝕜) • v₁ = ((-θ : ℝ) : 𝕜) • v₂ := by
      rw [show γ θ = ((1 - θ : ℝ) : 𝕜) • v₁ + (θ : 𝕜) • v₂ from rfl] at hγ0
      rw [RCLike.ofReal_neg, neg_smul]
      exact eq_neg_of_add_eq_zero_left hγ0
    have hnorm_eq : |1 - θ| = |θ| := by
      simpa only [norm_smul, RCLike.norm_ofReal, abs_neg, hv₁_norm, hv₂_norm, mul_one] using
        congrArg norm hv₂_eq
    have hθ_half : θ = 1 / 2 := by rcases abs_eq_abs.mp hnorm_eq with h1 | h1 <;> linarith
    rw [hθ_half] at hv₂_eq
    have hv₂_neg_v₁ : v₂ = -v₁ := by
      have h2 := congrArg (((2 : ℝ) : 𝕜) • ·) hv₂_eq
      rw [smul_smul, ← RCLike.ofReal_mul, smul_smul, ← RCLike.ofReal_mul] at h2
      norm_num at h2
      rw [h2, neg_neg]
    have hre_eq : RCLike.re ⟪v₂, H' v₂⟫_𝕜 = RCLike.re ⟪v₁, H' v₁⟫_𝕜 := by
      rw [hv₂_neg_v₁, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    exact ⟨v₁, hv₁_norm, hv₁_eig, le_antisymm hv₁_le (hre_eq ▸ hv₂_ge)⟩
  · push Not at hzero
    obtain ⟨θ, hθ_mem, hφθ⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn
      ⟨by simpa [φ, γ] using hv₁_le, by simpa [φ, γ] using hv₂_ge⟩
    have hnorm_ne : ‖γ θ‖ ≠ 0 := norm_ne_zero_iff.mpr (hzero θ hθ_mem)
    refine ⟨(‖γ θ‖⁻¹ : 𝕜) • γ θ,
      by rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hnorm_ne],
      by rw [map_smul, hγ_eig θ, smul_comm], ?_⟩
    have hquad : ⟪(‖γ θ‖⁻¹ : 𝕜) • γ θ, H' ((‖γ θ‖⁻¹ : 𝕜) • γ θ)⟫_𝕜 =
        ((‖γ θ‖⁻¹ ^ 2 : ℝ) : 𝕜) * ⟪γ θ, H' (γ θ)⟫_𝕜 := by
      rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_inv₀,
        RCLike.star_def, RCLike.conj_ofReal, RCLike.ofReal_pow, RCLike.ofReal_inv,
        ← mul_assoc, ← sq]
    rw [hquad, RCLike.re_ofReal_mul, show RCLike.re ⟪γ θ, H' (γ θ)⟫_𝕜 = φ θ from rfl, hφθ,
      mul_zero]

/-- **Differentiable singular-value extremality** over `[RCLike 𝕜]`:
if `F : ℝ → Matrix m n 𝕜` is entrywise differentiable at `t₀` with derivative `F'`, and
`t ↦ (toEuclideanLin (F t)).singularValues i` has a positive local extremum at `t₀`, then there
exists a unit singular vector pair `(u, v)` of `F t₀` for `(toEuclideanLin (F t₀)).singularValues i`
such that `RCLike.re (star u ⬝ᵥ (F' *ᵥ v)) = 0`. -/
theorem exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt
    {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]
    {F : ℝ → Matrix m n 𝕜} {F' : Matrix m n 𝕜} {t₀ : ℝ} {i : ℕ}
    (hF : ∀ r c, HasDerivAt (fun t ↦ F t r c) (F' r c) t₀)
    (hpos : 0 < (toEuclideanLin (F t₀)).singularValues i)
    (hextr : IsLocalExtr (fun t ↦ (toEuclideanLin (F t)).singularValues i) t₀) :
    ∃ u : m → 𝕜, ∃ v : n → 𝕜,
      IsUnitSingularPair (F t₀) ((toEuclideanLin (F t₀)).singularValues i) u v ∧
        RCLike.re (star u ⬝ᵥ (F' *ᵥ v)) = 0 := by
  classical
  have hi_n : i < Fintype.card n := by
    by_contra hge; push Not at hge
    exact hpos.ne' ((toEuclideanLin (F t₀)).singularValues_of_finrank_le
      (by simpa [finrank_euclideanSpace] using hge))
  let N : ℕ := Fintype.card n
  have hN : finrank 𝕜 (EuclideanSpace 𝕜 n) = N := finrank_euclideanSpace
  let i_fin : Fin N := ⟨i, hi_n⟩
  let G : ℝ → Matrix n n 𝕜 := fun t ↦ (F t)ᴴ * F t
  let G' : Matrix n n 𝕜 := F'ᴴ * F t₀ + (F t₀)ᴴ * F'
  have hG_deriv : ∀ j k, HasDerivAt (fun t ↦ G t j k) (G' j k) t₀ := fun j k ↦ by
    have hsum : (fun t ↦ G t j k) = fun t ↦ ∑ r : m, star (F t r j) * F t r k := by
      ext t; simp [G, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hG'_jk : G' j k = ∑ r : m, (star (F' r j) * F t₀ r k + star (F t₀ r j) * F' r k) := by
      simp only [G', Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_add_distrib]
    rw [hsum, hG'_jk]
    exact HasDerivAt.fun_sum fun r _ ↦
      ((RCLike.conjCLE (K := 𝕜)).hasFDerivAt.comp_hasDerivAt t₀ (hF r j)).mul (hF r k)
  let H : ℝ → (EuclideanSpace 𝕜 n →ₗ[𝕜] EuclideanSpace 𝕜 n) := fun t ↦ (G t).toEuclideanLin
  have hH : ∀ t, (H t).IsSymmetric := fun t ↦
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_conjTranspose_mul_self (F t))
  have hG'_herm : G'.IsHermitian := by
    change G'ᴴ = G'; dsimp only [G']
    simp [Matrix.conjTranspose_add, Matrix.conjTranspose_mul, add_comm]
  have hH' : G'.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hG'_herm
  have heig_sq : ∀ t, (hH t).eigenvalues hN i_fin =
      ((toEuclideanLin (F t)).singularValues i) ^ 2 := fun t ↦ by
    have hG_adj : H t = LinearMap.adjoint (toEuclideanLin (F t)) ∘ₗ toEuclideanLin (F t) := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      change toLpLin 2 2 ((F t)ᴴ * F t) = toLpLin 2 2 (F t)ᴴ ∘ₗ toLpLin 2 2 (F t)
      exact Matrix.toLpLin_mul_same 2 (F t)ᴴ (F t)
    rw [LinearMap.IsSymmetric.eigenvalues_congr hG_adj (hH t)
      (toEuclideanLin (F t)).isSymmetric_adjoint_comp_self hN]
    exact ((toEuclideanLin (F t)).sq_singularValues_fin hN i_fin).symm
  have hextr_sq : IsLocalExtr (fun t ↦ (hH t).eigenvalues hN i_fin) t₀ := by
    rw [show (fun t ↦ (hH t).eigenvalues hN i_fin) =
      fun t ↦ ((toEuclideanLin (F t)).singularValues i) ^ 2 from funext heig_sq]
    rcases hextr with hmin | hmax
    · exact Or.inl <| hmin.mono fun t ht ↦
        pow_le_pow_left₀ ((toEuclideanLin (F t₀)).singularValues_nonneg i) ht 2
    · exact Or.inr <| hmax.mono fun t ht ↦
        pow_le_pow_left₀ ((toEuclideanLin (F t)).singularValues_nonneg i) ht 2
  obtain ⟨v, hv_norm, hv_eig, hv_ray⟩ := exists_unit_eigenvector_re_inner_zero_of_isLocalExtr
    hN hH hH' (linear_approx_of_hasDerivAt_entry hG_deriv) hextr_sq
  let σ₀ : ℝ := (toEuclideanLin (F t₀)).singularValues i
  have hσ₀_ne : (σ₀ : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hpos.ne'
  let u_vec : EuclideanSpace 𝕜 m := (σ₀ : 𝕜)⁻¹ • (F t₀).toEuclideanLin v
  have hv_eig_sq : H t₀ v = ((σ₀ ^ 2 : ℝ) : 𝕜) • v := by rw [hv_eig, heig_sq t₀]
  have hadj_mul : ∀ (A B : Matrix m n 𝕜) (x : EuclideanSpace 𝕜 n),
      (Aᴴ * B).toEuclideanLin x = LinearMap.adjoint A.toEuclideanLin (B.toEuclideanLin x) := by
    intro A B x; rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change toLpLin 2 2 (Aᴴ * B) x = (toLpLin 2 2 Aᴴ ∘ₗ toLpLin 2 2 B) x
    rw [Matrix.toLpLin_mul_same]
  have hFu : (F t₀).toEuclideanLin v = (σ₀ : 𝕜) • u_vec := by
    simp only [u_vec, smul_smul, mul_inv_cancel₀ hσ₀_ne, one_smul]
  have hu_norm : ‖u_vec‖ = 1 := by
    have hre := congrArg RCLike.re (show ⟪(F t₀).toEuclideanLin v, (F t₀).toEuclideanLin v⟫_𝕜 =
        ((σ₀ ^ 2 : ℝ) : 𝕜) by
      rw [← LinearMap.adjoint_inner_right, ← hadj_mul (F t₀) (F t₀) v]
      change ⟪v, H t₀ v⟫_𝕜 = _
      rw [hv_eig_sq, inner_smul_right, inner_self_eq_norm_sq_to_K, hv_norm]; simp)
    rw [inner_self_eq_norm_sq, RCLike.ofReal_re] at hre
    have hsq : ‖u_vec‖ ^ 2 = 1 := by
      rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_of_pos hpos, mul_pow, inv_pow, hre,
        inv_mul_cancel₀ (pow_ne_zero 2 hpos.ne')]
    nlinarith [norm_nonneg u_vec]
  refine ⟨u_vec.ofLp, v.ofLp, ?_, ?_⟩
  · rw [isUnitSingularPair_iff_toEuclideanLin]
    simp only [WithLp.toLp_ofLp]
    refine ⟨hu_norm, hv_norm, hFu, ?_⟩
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    dsimp only [u_vec]
    rw [map_smul, ← hadj_mul (F t₀) (F t₀) v]
    change (σ₀ : 𝕜)⁻¹ • H t₀ v = (σ₀ : 𝕜) • v
    rw [hv_eig_sq, smul_smul, RCLike.ofReal_pow, sq, ← mul_assoc, inv_mul_cancel₀ hσ₀_ne, one_mul]
  · have h_G'_inner : ⟪v, G'.toEuclideanLin v⟫_𝕜 =
        ((σ₀ : 𝕜) * ⟪u_vec, F'.toEuclideanLin v⟫_𝕜) +
          ((σ₀ : 𝕜) * ⟪F'.toEuclideanLin v, u_vec⟫_𝕜) := by
      rw [show G'.toEuclideanLin v = (F'ᴴ * F t₀).toEuclideanLin v +
          ((F t₀)ᴴ * F').toEuclideanLin v from by simp only [G', map_add]; rfl,
        inner_add_right, hadj_mul F' (F t₀) v, hadj_mul (F t₀) F' v,
        LinearMap.adjoint_inner_right, LinearMap.adjoint_inner_right, hFu,
        inner_smul_left, inner_smul_right, RCLike.conj_ofReal, add_comm]
    have hre_inner : 2 * σ₀ * RCLike.re ⟪u_vec, F'.toEuclideanLin v⟫_𝕜 = 0 := by
      have hre := congrArg RCLike.re h_G'_inner
      rw [hv_ray, map_add, RCLike.re_ofReal_mul, RCLike.re_ofReal_mul,
        ← inner_conj_symm (F'.toEuclideanLin v) u_vec, RCLike.conj_re] at hre; linarith
    have hre_zero : RCLike.re ⟪u_vec, F'.toEuclideanLin v⟫_𝕜 = 0 :=
      (mul_eq_zero.mp hre_inner).resolve_left (mul_ne_zero two_ne_zero hpos.ne')
    have hdot_eq : star u_vec.ofLp ⬝ᵥ (F' *ᵥ v.ofLp) = ⟪u_vec, F'.toEuclideanLin v⟫_𝕜 := by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [RCLike.inner_apply, mul_comm]; rfl
    rw [hdot_eq, hre_zero]

/-- **Theorem 2.3 (Analytic singular-value extremality, `AnalyticOnNhd` on open `Ω ⊆ ℝ`)**:
if `Ω ⊆ ℝ` is open, `t₀ ∈ Ω`, `F : ℝ → Matrix m n ℂ` is entrywise real-analytic on `Ω`, and
`t ↦ (toEuclideanLin (F t)).singularValues i` has a positive local extremum on `Ω` at `t₀`, then
there exists a unit singular vector pair `(u, v)` of `F t₀` for
`(toEuclideanLin (F t₀)).singularValues i` satisfying
`(star u ⬝ᵥ ((Matrix.of fun r c ↦ deriv (fun t ↦ F t r c) t₀) *ᵥ v)).re = 0`. -/
theorem exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_analyticOnNhd
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {Ω : Set ℝ} (hΩ : IsOpen Ω) {t₀ : ℝ} (ht₀ : t₀ ∈ Ω)
    {F : ℝ → Matrix m n ℂ}
    (hF : ∀ r c, AnalyticOnNhd ℝ (fun t ↦ F t r c) Ω) {i : ℕ}
    (hpos : 0 < (toEuclideanLin (F t₀)).singularValues i)
    (hextr : IsLocalExtrOn (fun t ↦ (toEuclideanLin (F t)).singularValues i) Ω t₀) :
    ∃ u : m → ℂ, ∃ v : n → ℂ,
      IsUnitSingularPair (F t₀) ((toEuclideanLin (F t₀)).singularValues i) u v ∧
        (star u ⬝ᵥ ((Matrix.of fun r c ↦ deriv (fun t ↦ F t r c) t₀) *ᵥ v)).re = 0 := by
  let F' : Matrix m n ℂ := Matrix.of fun r c ↦ deriv (fun t ↦ F t r c) t₀
  have hderiv : ∀ r c, HasDerivAt (fun t ↦ F t r c) (F' r c) t₀ :=
    fun r c ↦ (hF r c t₀ ht₀).differentiableAt.hasDerivAt
  simpa only [RCLike.re_to_complex] using
    exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt
      hderiv hpos (hextr.isLocalExtr (hΩ.mem_nhds ht₀))

/-- Pointwise `AnalyticAt` version of Theorem 2.3 over `ℝ → Matrix m n ℂ`. -/
theorem exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_analyticAt
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {t₀ : ℝ} {F : ℝ → Matrix m n ℂ}
    (hF : ∀ r c, AnalyticAt ℝ (fun t ↦ F t r c) t₀) {i : ℕ}
    (hpos : 0 < (toEuclideanLin (F t₀)).singularValues i)
    (hextr : IsLocalExtr (fun t ↦ (toEuclideanLin (F t)).singularValues i) t₀) :
    ∃ u : m → ℂ, ∃ v : n → ℂ,
      IsUnitSingularPair (F t₀) ((toEuclideanLin (F t₀)).singularValues i) u v ∧
        (star u ⬝ᵥ ((Matrix.of fun r c ↦ deriv (fun t ↦ F t r c) t₀) *ᵥ v)).re = 0 := by
  let F' : Matrix m n ℂ := Matrix.of fun r c ↦ deriv (fun t ↦ F t r c) t₀
  have hderiv : ∀ r c, HasDerivAt (fun t ↦ F t r c) (F' r c) t₀ :=
    fun r c ↦ (hF r c).differentiableAt.hasDerivAt
  simpa only [RCLike.re_to_complex] using
    exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt hderiv hpos hextr

end SingularExtremality

/-! ### Part 3: Complex and multi-parameter singular-value stationarity -/

section ComplexStationarity

/-- **Complex 1-parameter singular-value stationarity**: if `F : ℂ → Matrix m n ℂ` has entrywise
complex derivative `F'` at `z₀` and `z ↦ (toEuclideanLin (F z)).singularValues i` has a positive
local extremum at `z₀`, then there exist unit singular pairs `(u₁, v₁)` and `(u₂, v₂)` of `F z₀`
at `σ₀` with `(star u₁ ⬝ᵥ (F' *ᵥ v₁)).re = 0` and `(star u₂ ⬝ᵥ (F' *ᵥ v₂)).im = 0`. -/
theorem exists_isUnitSingularPair_re_and_im_eq_zero_of_complex_hasDerivAt
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : ℂ → Matrix m n ℂ} {F' : Matrix m n ℂ} {z₀ : ℂ} {i : ℕ}
    (hF : ∀ r c, HasDerivAt (fun z ↦ F z r c) (F' r c) z₀)
    (hpos : 0 < (toEuclideanLin (F z₀)).singularValues i)
    (hextr : IsLocalExtr (fun z ↦ (toEuclideanLin (F z)).singularValues i) z₀) :
    (∃ u₁ : m → ℂ, ∃ v₁ : n → ℂ,
      IsUnitSingularPair (F z₀) ((toEuclideanLin (F z₀)).singularValues i) u₁ v₁ ∧
        (star u₁ ⬝ᵥ (F' *ᵥ v₁)).re = 0) ∧
    (∃ u₂ : m → ℂ, ∃ v₂ : n → ℂ,
      IsUnitSingularPair (F z₀) ((toEuclideanLin (F z₀)).singularValues i) u₂ v₂ ∧
        (star u₂ ⬝ᵥ (F' *ᵥ v₂)).im = 0) := by
  let F_re : ℝ → Matrix m n ℂ := fun t ↦ F (z₀ + (t : ℂ))
  let F_im : ℝ → Matrix m n ℂ := fun t ↦ F (z₀ + (t : ℂ) * Complex.I)
  have h_ofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) (1 : ℂ) 0 :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_id 0)
  have h_re_line : HasDerivAt (fun t : ℝ ↦ z₀ + (t : ℂ)) (1 : ℂ) 0 := by
    simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) z₀).add h_ofReal
  have h_im_line : HasDerivAt (fun t : ℝ ↦ z₀ + (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa [Pi.add_def] using (hasDerivAt_const (0 : ℝ) z₀).add (h_ofReal.mul_const Complex.I)
  have hF_re_deriv : ∀ r c, HasDerivAt (fun t ↦ F_re t r c) (F' r c) 0 := fun r c ↦ by
    have hc : HasDerivAt (fun z ↦ F z r c) (F' r c) (z₀ + ((0 : ℝ) : ℂ)) := by simpa using hF r c
    change HasDerivAt ((fun z ↦ F z r c) ∘ fun t : ℝ ↦ z₀ + (t : ℂ)) (F' r c) 0
    simpa using (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h_re_line
  let F'_im : Matrix m n ℂ := Complex.I • F'
  have hF_im_deriv : ∀ r c, HasDerivAt (fun t ↦ F_im t r c) (F'_im r c) 0 := fun r c ↦ by
    have hc : HasDerivAt (fun z ↦ F z r c) (F' r c) (z₀ + ((0 : ℝ) : ℂ) * Complex.I) := by
      simpa using hF r c
    change HasDerivAt ((fun z ↦ F z r c) ∘ fun t : ℝ ↦ z₀ + (t : ℂ) * Complex.I) (F'_im r c) 0
    simpa [F'_im, smul_eq_mul, mul_comm] using
      (hc.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt 0 h_im_line
  have hextr_re : IsLocalExtr (fun t : ℝ ↦ (toEuclideanLin (F_re t)).singularValues i) 0 := by
    have h0 : IsLocalExtr (fun z ↦ (toEuclideanLin (F z)).singularValues i)
        (z₀ + ((0 : ℝ) : ℂ)) := by simpa using hextr
    exact h0.comp_continuous (g := fun t : ℝ ↦ z₀ + (t : ℂ)) (by fun_prop)
  have hextr_im : IsLocalExtr (fun t : ℝ ↦ (toEuclideanLin (F_im t)).singularValues i) 0 := by
    have h0 : IsLocalExtr (fun z ↦ (toEuclideanLin (F z)).singularValues i)
        (z₀ + ((0 : ℝ) : ℂ) * Complex.I) := by simpa using hextr
    exact h0.comp_continuous (g := fun t : ℝ ↦ z₀ + (t : ℂ) * Complex.I) (by fun_prop)
  obtain ⟨u₁, v₁, hp₁, hre₁⟩ :=
    exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt
      hF_re_deriv (by simpa [F_re] using hpos) hextr_re
  obtain ⟨u₂, v₂, hp₂, hre₂⟩ :=
    exists_isUnitSingularPair_re_star_dotProduct_mulVec_eq_zero_of_hasDerivAt
      hF_im_deriv (by simpa [F_im] using hpos) hextr_im
  refine ⟨⟨u₁, v₁, by simpa [F_re] using hp₁, by simpa using hre₁⟩,
    ⟨u₂, v₂, by simpa [F_im] using hp₂, ?_⟩⟩
  have hmul : F'_im *ᵥ v₂ = Complex.I • (F' *ᵥ v₂) := by
    ext r; simp [F'_im, Matrix.mulVec, dotProduct, Finset.mul_sum, smul_eq_mul, mul_assoc]
  rw [hmul, dotProduct_smul, smul_eq_mul] at hre₂
  simp only [RCLike.re_to_complex, Complex.mul_re, Complex.I_re, Complex.I_im,
    zero_mul, one_mul, zero_sub, neg_eq_zero] at hre₂
  exact hre₂

/-- **Simple singular-value complex stationarity**: at a local extremum `z₀` of a simple singular
value `s_i(F(z))` of a complex-differentiable matrix function `F : ℂ → Matrix m n ℂ`, **every**
unit singular pair `(u, v)` of `F z₀` at `s_i(F z₀)` satisfies `star u ⬝ᵥ (F' *ᵥ v) = 0`. -/
theorem IsSimpleSingularValue.star_dotProduct_mulVec_eq_zero_of_complex_hasDerivAt
    {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    {F : ℂ → Matrix m n ℂ} {F' : Matrix m n ℂ} {z₀ : ℂ} {i : ℕ}
    (hF : ∀ r c, HasDerivAt (fun z ↦ F z r c) (F' r c) z₀)
    (hsimple : IsSimpleSingularValue (F z₀) i)
    (hextr : IsLocalExtr (fun z ↦ (toEuclideanLin (F z)).singularValues i) z₀)
    {u : m → ℂ} {v : n → ℂ}
    (hp : IsUnitSingularPair (F z₀) ((toEuclideanLin (F z₀)).singularValues i) u v) :
    star u ⬝ᵥ (F' *ᵥ v) = 0 := by
  classical
  obtain ⟨⟨u₁, v₁, hp₁, hre₁⟩, ⟨u₂, v₂, hp₂, him₂⟩⟩ :=
    exists_isUnitSingularPair_re_and_im_eq_zero_of_complex_hasDerivAt hF hsimple.pos hextr
  have h1 := hsimple.star_dotProduct_mulVec_eq F' hp hp₁
  have h2 := hsimple.star_dotProduct_mulVec_eq F' hp hp₂
  exact Complex.ext (by rw [← h1, hre₁]; rfl) (by rw [← h2, him₂]; rfl)

/-- **Multi-parameter directional slice stationarity**: if `F : P → Matrix m n ℂ` has a local
extremum of a simple singular value `s_i(F(z))` at `z₀ : P` and `z ↦ F (z₀ + z • d)` is
entrywise complex-differentiable at `0` with derivative `D`, then every unit singular pair
`(u, v)` of `F z₀` at `s_i(F z₀)` satisfies `star u ⬝ᵥ (D *ᵥ v) = 0`. -/
theorem IsSimpleSingularValue.star_dotProduct_mulVec_eq_zero_of_isLocalExtr_slice
    {P m n : Type*} [AddCommGroup P] [Module ℂ P] [TopologicalSpace P]
    [ContinuousAdd P] [ContinuousSMul ℂ P]
    [Fintype m] [Fintype n] [DecidableEq n]
    {F : P → Matrix m n ℂ} {z₀ d : P} {D : Matrix m n ℂ} {i : ℕ}
    (hF : ∀ r c, HasDerivAt (fun z : ℂ ↦ F (z₀ + z • d) r c) (D r c) 0)
    (hsimple : IsSimpleSingularValue (F z₀) i)
    (hextr : IsLocalExtr (fun p : P ↦ (toEuclideanLin (F p)).singularValues i) z₀)
    {u : m → ℂ} {v : n → ℂ}
    (hp : IsUnitSingularPair (F z₀) ((toEuclideanLin (F z₀)).singularValues i) u v) :
    star u ⬝ᵥ (D *ᵥ v) = 0 := by
  have hextr_slice :
      IsLocalExtr (fun z : ℂ ↦ (toEuclideanLin (F (z₀ + z • d))).singularValues i) 0 := by
    have h0 : IsLocalExtr (fun p : P ↦ (toEuclideanLin (F p)).singularValues i)
        (z₀ + (0 : ℂ) • d) := by simpa using hextr
    exact h0.comp_continuous (g := fun z : ℂ ↦ z₀ + z • d) (by fun_prop)
  have hsimple0 : IsSimpleSingularValue (F (z₀ + (0 : ℂ) • d)) i := by simpa using hsimple
  have hp0 : IsUnitSingularPair (F (z₀ + (0 : ℂ) • d))
      ((toEuclideanLin (F (z₀ + (0 : ℂ) • d))).singularValues i) u v := by simpa using hp
  exact hsimple0.star_dotProduct_mulVec_eq_zero_of_complex_hasDerivAt hF hextr_slice hp0

end ComplexStationarity

/-! ### Part 4: Optimal block perturbation `Δ_* = -α U V†` -/

section OptimalPerturbation

open scoped ComplexOrder

variable {𝕜 m l : Type*} [RCLike 𝕜] [Fintype m]

/-- Optimal block perturbation matrix `Δ_* = -(α : 𝕜) • (U * V.pinv)` constructed from singular
block matrices `U, V : Matrix m l 𝕜` and singular value `α : ℝ`. -/
noncomputable def optimalBlockDelta [Fintype l]
    (α : ℝ) (U V : Matrix m l 𝕜) : Matrix m m 𝕜 :=
  -((α : 𝕜) • (U * V.pinv))

/-- Definitional formula for `optimalBlockDelta`. -/
theorem optimalBlockDelta_def [Fintype l]
    (α : ℝ) (U V : Matrix m l 𝕜) :
    optimalBlockDelta α U V = -((α : 𝕜) • (U * V.pinv)) := rfl

/-- When `V` has full column rank (`Function.Injective V.mulVec`), `V.pinv * V = 1`. -/
theorem pinv_mul_self_of_mulVec_injective [Fintype l] [DecidableEq l] {V : Matrix m l 𝕜}
    (hV : Function.Injective V.mulVec) : V.pinv * V = 1 := by
  have hunit : IsUnit (Vᴴ * V) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective V).mpr hV
  have hdet : IsUnit (Vᴴ * V).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.pinv_eq_of_mulVec_injective hV, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Right-multiplication identity `optimalBlockDelta α U V * V = -(α : 𝕜) • U` when `V` has full
column rank. -/
theorem optimalBlockDelta_mul_right [Fintype l]
    (α : ℝ) (U : Matrix m l 𝕜) {V : Matrix m l 𝕜} (hV : Function.Injective V.mulVec) :
    optimalBlockDelta α U V * V = -((α : 𝕜) • U) := by
  classical
  rw [optimalBlockDelta_def, Matrix.neg_mul, Matrix.smul_mul, Matrix.mul_assoc,
    pinv_mul_self_of_mulVec_injective hV, Matrix.mul_one]

/-- Column-action identity `optimalBlockDelta α U V *ᵥ col_j(V) = -(α : 𝕜) • col_j(U)` when `V`
has full column rank. -/
theorem optimalBlockDelta_mulVec_col [Fintype l]
    (α : ℝ) (U : Matrix m l 𝕜) {V : Matrix m l 𝕜} (hV : Function.Injective V.mulVec) (j : l) :
    optimalBlockDelta α U V *ᵥ (fun r ↦ V r j) = -((α : 𝕜) • (fun r ↦ U r j)) := by
  ext r
  have hcol := congrArg (fun M : Matrix m l 𝕜 ↦ M r j) (optimalBlockDelta_mul_right α U hV)
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using hcol

open scoped Matrix.Norms.L2Operator in
/-- **Spectral-norm attainment for `optimalBlockDelta`**: if `Nonempty l`, `0 ≤ α`,
`Uᴴ * U = Vᴴ * V`, and `V` has full column rank, then `‖optimalBlockDelta α U V‖ = α`. -/
theorem l2_opNorm_optimalBlockDelta [DecidableEq m] [Fintype l] [Nonempty l]
    {α : ℝ} (hα : 0 ≤ α) {U V : Matrix m l 𝕜} (hUV : Uᴴ * U = Vᴴ * V)
    (hV : Function.Injective V.mulVec) :
    ‖optimalBlockDelta α U V‖ = α := by
  classical
  rcases hα.eq_or_lt with rfl | hα_pos
  · simp [optimalBlockDelta_def]
  let P : Matrix m m 𝕜 := V * V.pinv
  have hP_idem : P * P = P := by
    dsimp only [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc V.pinv V V.pinv, Matrix.pinv_mul_self_mul_pinv]
  have hP_ne : P ≠ 0 := fun hP0 ↦ by
    have hPV : P * V = V := Matrix.mul_pinv_mul_self V
    rw [hP0, Matrix.zero_mul] at hPV
    obtain ⟨j₀⟩ := ‹Nonempty l›
    let e₀ : l → 𝕜 := Pi.single j₀ 1
    have he₀_ne : e₀ ≠ 0 := fun h ↦ by have := congrFun h j₀; simp [e₀] at this
    have hVe₀ : V *ᵥ e₀ = 0 := by have := congrArg (· *ᵥ e₀) hPV.symm; simpa using this
    exact he₀_ne (hV (hVe₀.trans (Matrix.mulVec_zero V).symm))
  have hP_norm_sq : ‖P‖ * ‖P‖ = ‖P‖ := by
    calc ‖P‖ * ‖P‖ = ‖Pᴴ * P‖ := (Matrix.l2_opNorm_conjTranspose_mul_self P).symm
      _ = ‖P‖ := by rw [(Matrix.isHermitian_mul_pinv V).eq, hP_idem]
  have hP_norm : ‖P‖ = 1 :=
    mul_right_cancel₀ (norm_ne_zero_iff.mpr hP_ne) (hP_norm_sq.trans (one_mul ‖P‖).symm)
  let Q : Matrix m m 𝕜 := U * V.pinv
  have hQ_gram : Qᴴ * Q = Pᴴ * P := by
    calc Qᴴ * Q = V.pinvᴴ * (Uᴴ * U) * V.pinv := by
          simp only [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = V.pinvᴴ * (Vᴴ * V) * V.pinv := by rw [hUV]
      _ = Pᴴ * P := by simp only [P, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hQ_sq : ‖Q‖ * ‖Q‖ = 1 := by
    calc ‖Q‖ * ‖Q‖ = ‖Qᴴ * Q‖ := (Matrix.l2_opNorm_conjTranspose_mul_self Q).symm
      _ = ‖Pᴴ * P‖ := by rw [hQ_gram]
      _ = ‖P‖ * ‖P‖ := Matrix.l2_opNorm_conjTranspose_mul_self P
      _ = 1 := by rw [hP_norm, mul_one]
  have hQ_norm : ‖Q‖ = 1 := by nlinarith [norm_nonneg Q]
  rw [optimalBlockDelta_def, norm_neg, norm_smul, RCLike.norm_ofReal, abs_of_pos hα_pos]
  change α * ‖Q‖ = α
  rw [hQ_norm, mul_one]

end OptimalPerturbation

end Papers.arxiv_2510_18486
