module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Le Vu Anh, Mehmet Dik, Nguyen Viet Anh,
   "Lipschitz Bounds for Persistent Laplacian Eigenvalues under One-Simplex Insertions",
   arXiv:2506.21352 (v1), https://arxiv.org/abs/2506.21352. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.AscendingWeyl
public import Papers.arxiv_2506_21352.Defs

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Rank-One Hermitian Perturbation, Interlacing, and Spectral Lipschitz Bounds

Matrix-level perturbation results for rank-one symmetric updates `B = A + u uᵀ` of real
symmetric matrices and zero-padded block matrices `diag(M, 0)`:

1. **Rank-one outer product properties**: symmetry and exact Euclidean operator norm
   `‖Matrix.vecMulVec u u‖ = u ⬝ᵥ u`.
2. **Dimension-jump interlacing**: for symmetric `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ` and
   `u : Fin (m + 1) → ℝ`, `λⱼ(A) ≤ λⱼ(A + u uᵀ) ≤ λ_{j + 1}(A)` for all `j : Fin m` via
   isometric compression onto `(span {u})ᗮ`.
3. **Rank-one Weyl perturbation bounds**: `0 ≤ λᵢ(A + u uᵀ) - λᵢ(A) ≤ u ⬝ᵥ u` for all indices,
   together with batch `t`-step rank-one perturbation sums.
4. **Repaired two-sided and square-root Lipschitz bounds**: for positive semidefinite `A`,
   `|√(λᵢ(A + u uᵀ)) - √(λᵢ(A))| ≤ √(u ⬝ᵥ u)`, and when `u ⬝ᵥ u ≤ 4`,
   `|λᵢ(A + u uᵀ) - λᵢ(A)| ≤ 2 * √(u ⬝ᵥ u)`.
5. **Zero-padded block spectrum**: for positive semidefinite `M : Matrix (Fin m) (Fin m) ℝ`,
   the ascending eigenvalues of `zeroPadMatrix M` are `0` followed by `λ₀(M), ..., λ_{m - 1}(M)`.

## Main declarations

- `Papers.arxiv_2506_21352.isHermitian_vecMulVec_self`,
  `Papers.arxiv_2506_21352.l2_opNorm_vecMulVec_self`.
- `Papers.arxiv_2506_21352.eigenvaluesInc_le_add_vecMulVec`,
  `Papers.arxiv_2506_21352.eigenvaluesInc_add_vecMulVec_le_succ`,
  `Papers.arxiv_2506_21352.interlaces_of_add_vecMulVec`.
- `Papers.arxiv_2506_21352.eigenvaluesInc_add_vecMulVec_sub_le`,
  `Papers.arxiv_2506_21352.isHermitian_sum_vecMulVec_self`,
  `Papers.arxiv_2506_21352.eigenvaluesInc_add_sum_vecMulVec_sub_le`.
- `Papers.arxiv_2506_21352.abs_sqrt_eigenvaluesInc_add_vecMulVec_sub_le`,
  `Papers.arxiv_2506_21352.abs_sqrt_eigenvaluesInc_add_sum_vecMulVec_sub_le`,
  `Papers.arxiv_2506_21352.abs_eigenvaluesInc_add_vecMulVec_sub_le_two_mul_sqrt`,
  `Papers.arxiv_2506_21352.rankOne_two_mul_sqrt_optimal`.
- `Papers.arxiv_2506_21352.eigenvaluesInc_zeroPadMatrix_zero`,
  `Papers.arxiv_2506_21352.eigenvaluesInc_zeroPadMatrix_succ`,
  `Papers.arxiv_2506_21352.eigenvaluesInc_zeroPadMatrix_add_vecMulVec_zero_le`.

## Source correspondence

- `main.tex` (`arXiv:2506.21352v1`):
  - Theorem 3.1 (`\label{thm:lipschitz}`, lines 268–269): `rankOne_two_mul_sqrt_optimal`.
  - `\label{lem:interlace}` (lines 399–482): `eigenvaluesInc_le_add_vecMulVec`,
    `eigenvaluesInc_add_vecMulVec_le_succ`, `interlaces_of_add_vecMulVec`.
  - `\label{lem:weyl}` (lines 485–530): `l2_opNorm_vecMulVec_self`,
    `eigenvaluesInc_add_vecMulVec_sub_le`.
  - `\label{lem:two-sided}` (lines 533–615, repaired):
    `abs_sqrt_eigenvaluesInc_add_vecMulVec_sub_le`,
    `abs_eigenvaluesInc_add_vecMulVec_sub_le_two_mul_sqrt`,
    `eigenvaluesInc_zeroPadMatrix_add_vecMulVec_zero_le`.
  - Section 3.4 batch extension (lines 672–678):
    `eigenvaluesInc_add_sum_vecMulVec_sub_le`,
    `abs_sqrt_eigenvaluesInc_add_sum_vecMulVec_sub_le`.

## Formalization Notes

- In Lemma 3.5, the source takes square roots only on the right-hand
  side of `|λⱼ(B) - λⱼ(A)| ≤ 2 ‖u‖₂²`, claiming `|λⱼ(B) - λⱼ(A)| ≤ 2 ‖u‖₂` and
  `|λ_{m + 1}(B)| ≤ ‖u‖₂`. The sharp bounds proved here are `0 ≤ λᵢ(B) - λᵢ(A) ≤ ‖u‖₂²` and
  `|√(λᵢ(B)) - √(λᵢ(A))| ≤ ‖u‖₂`, while `|λᵢ(B) - λᵢ(A)| ≤ 2 ‖u‖₂` holds when `‖u‖₂² ≤ 4`.
- In the proof of Lemma 3.3, deleting the last row and column of `B`
  recovers `Δ_k^K(r)` only when `u` is supported in the last coordinate; the proof here uses
  isometric compression onto `(span {u})ᗮ`, which holds unconditionally for all `u`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_21352

open scoped BigOperators InnerProductSpace Matrix
open Matrix

section RankOneOuter

/-- The real rank-one outer product `Matrix.vecMulVec u u` is Hermitian (symmetric). -/
theorem isHermitian_vecMulVec_self {n : Type*} (u : n → ℝ) :
    (Matrix.vecMulVec u u).IsHermitian := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self {n : Type*} [Finite n] (u : n → ℝ) :
    (Matrix.vecMulVec u u).PosSemidef := by
  cases nonempty_fintype n
  refine PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_vecMulVec_self u) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (Matrix.vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, Matrix.vecMulVec_apply]
    have hsum : (∑ i, x i * ∑ j, u i * u j * x j) =
        ∑ i, (x i * u i) * ∑ j, u j * x j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, ← Finset.sum_mul, sq]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm (x i) (u i)
  rw [hquad]
  exact sq_nonneg _

private lemma mulVec_vecMulVec_self {n : Type*} [Fintype n] (u x : n → ℝ) :
    (Matrix.vecMulVec u u) *ᵥ x = (u ⬝ᵥ x) • u := by
  ext i
  simp only [mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

section L2OpNorm

variable {n : Type*} [Fintype n] [DecidableEq n]

open scoped Matrix.Norms.L2Operator

/-- Under `Matrix.Norms.L2Operator`, the rank-one matrix `Matrix.vecMulVec u u` has operator norm
`u ⬝ᵥ u = ‖u‖₂²`. -/
theorem l2_opNorm_vecMulVec_self (u : n → ℝ) :
    ‖Matrix.vecMulVec u u‖ = u ⬝ᵥ u := by
  let ue : EuclideanSpace ℝ n := WithLp.toLp 2 u
  have hue_sq : ‖ue‖ ^ 2 = u ⬝ᵥ u := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [ue, Real.norm_eq_abs, sq, abs_mul_abs_self, dotProduct]
  have hnonneg : 0 ≤ u ⬝ᵥ u := hue_sq ▸ sq_nonneg ‖ue‖
  refine le_antisymm ?_ ?_
  · rw [l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ hnonneg fun x ↦ ?_
    have hmul : (toEuclideanLin.trans LinearMap.toContinuousLinearMap)
        (Matrix.vecMulVec u u) x = (u ⬝ᵥ x.ofLp) • ue := by
      ext i
      simp [toLpLin_apply, mulVec_vecMulVec_self, ue]
    have hdot : |u ⬝ᵥ x.ofLp| ≤ ‖ue‖ * ‖x‖ := by
      have hinn : ⟪ue, x⟫_ℝ = u ⬝ᵥ x.ofLp := by
        simp [ue, PiLp.inner_apply, dotProduct, mul_comm]
      rw [← hinn]
      exact abs_real_inner_le_norm ue x
    rw [hmul, norm_smul, Real.norm_eq_abs]
    calc |u ⬝ᵥ x.ofLp| * ‖ue‖
        ≤ (‖ue‖ * ‖x‖) * ‖ue‖ := mul_le_mul_of_nonneg_right hdot (norm_nonneg ue)
      _ = ‖ue‖ ^ 2 * ‖x‖ := by ring
      _ = (u ⬝ᵥ u) * ‖x‖ := by rw [hue_sq]
  · by_cases hu : ue = 0
    · have hu0 : u = 0 := by simpa only [ue, WithLp.toLp_eq_zero] using hu
      simp [hu0]
    · have hpos : 0 < ‖ue‖ := norm_pos_iff.mpr hu
      have hmul : (EuclideanSpace.equiv n ℝ).symm ((Matrix.vecMulVec u u) *ᵥ ue.ofLp) =
          (u ⬝ᵥ u) • ue := by
        ext i
        simp [mulVec_vecMulVec_self, ue]
      have hle := (Matrix.vecMulVec u u).l2_opNorm_mulVec ue
      have heq : ‖(EuclideanSpace.equiv n ℝ).symm ((Matrix.vecMulVec u u) *ᵥ ue.ofLp)‖ =
          (u ⬝ᵥ u) * ‖ue‖ := by
        rw [hmul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]
      rw [heq] at hle
      exact le_of_mul_le_mul_right hle hpos

end L2OpNorm

end RankOneOuter

section WeylAndInterlacing

/-- A finite sum of rank-one outer products `∑ s, Matrix.vecMulVec (v s) (v s)` is Hermitian. -/
theorem isHermitian_sum_vecMulVec_self {n : Type*} {t : ℕ} (v : Fin t → (n → ℝ)) :
    (∑ s : Fin t, Matrix.vecMulVec (v s) (v s)).IsHermitian :=
  isHermitian_sum Finset.univ (fun s ↦ Matrix.vecMulVec (v s) (v s)) fun s _ ↦
    isHermitian_vecMulVec_self (v s)

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Adding a rank-one positive semidefinite matrix `Matrix.vecMulVec u u` does not decrease any
ascending eigenvalue of a real symmetric matrix `A`. -/
theorem eigenvaluesInc_le_add_vecMulVec {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (u : n → ℝ) (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i ≤ (hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc i := by
  have hU := isHermitian_vecMulVec_self u
  let z : Fin (Fintype.card n) := ⟨0, i.pos⟩
  have hzi : z ≤ i := Nat.zero_le i.1
  have hle := hA.le_eigenvaluesInc_add hU (hA.add hU) i z hzi
  have hnonneg : 0 ≤ hU.eigenvaluesInc z :=
    (posSemidef_vecMulVec_self u).eigenvaluesInc_nonneg z
  have hi_eq : (⟨i.1 - z.1, by omega⟩ : Fin (Fintype.card n)) = i := Fin.ext (Nat.sub_zero i.1)
  rw [hi_eq] at hle
  linarith

/-- **Rank-one Weyl bound**: for any real symmetric matrix `A` and vector `u`, every ascending
eigenvalue of `A + Matrix.vecMulVec u u` satisfies
`0 ≤ λᵢ(A + u uᵀ) - λᵢ(A) ≤ u ⬝ᵥ u`. -/
theorem eigenvaluesInc_add_vecMulVec_sub_le {A : Matrix n n ℝ} (hA : A.IsHermitian)
    (u : n → ℝ) (i : Fin (Fintype.card n)) :
    0 ≤ (hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc i - hA.eigenvaluesInc i ∧
      (hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc i - hA.eigenvaluesInc i ≤
        u ⬝ᵥ u := by
  open scoped Matrix.Norms.L2Operator in
  have hU := isHermitian_vecMulVec_self u
  have hlow := eigenvaluesInc_le_add_vecMulVec hA u i
  have hweyl := (hA.add hU).abs_eigenvalues₀_sub_le_norm hA i.rev
  rw [← (hA.add hU).eigenvaluesInc_rev_eq_eigenvalues₀,
    ← hA.eigenvaluesInc_rev_eq_eigenvalues₀, Fin.rev_rev, add_sub_cancel_left,
    l2_opNorm_vecMulVec_self] at hweyl
  exact ⟨sub_nonneg.mpr hlow, (abs_le.mp hweyl).2⟩

/-- **Batch rank-one Weyl bound**: adding `t` rank-one updates `∑ s, Matrix.vecMulVec (v s) (v s)`
shifts each ascending eigenvalue of `A` by an amount in `[0, ∑ s, v s ⬝ᵥ v s]`. -/
theorem eigenvaluesInc_add_sum_vecMulVec_sub_le {A : Matrix n n ℝ}
    (hA : A.IsHermitian) {t : ℕ} (v : Fin t → (n → ℝ)) (i : Fin (Fintype.card n)) :
    0 ≤ (hA.add (isHermitian_sum_vecMulVec_self v)).eigenvaluesInc i - hA.eigenvaluesInc i ∧
      (hA.add (isHermitian_sum_vecMulVec_self v)).eigenvaluesInc i - hA.eigenvaluesInc i ≤
        ∑ s : Fin t, v s ⬝ᵥ v s := by
  induction t with
  | zero =>
    have hzero : A + ∑ s : Fin 0, Matrix.vecMulVec (v s) (v s) = A := by simp
    rw [IsHermitian.eigenvaluesInc_congr hzero (hA.add (isHermitian_sum_vecMulVec_self v)) hA]
    simp
  | succ t ih =>
    let v' : Fin t → (n → ℝ) := fun s ↦ v s.castSucc
    have ih' := ih v'
    have hsplit : A + ∑ s : Fin (t + 1), Matrix.vecMulVec (v s) (v s) =
        (A + ∑ s : Fin t, Matrix.vecMulVec (v' s) (v' s)) +
          Matrix.vecMulVec (v (Fin.last t)) (v (Fin.last t)) := by
      rw [Fin.sum_univ_castSucc, ← add_assoc]
    have hS' := hA.add (isHermitian_sum_vecMulVec_self v')
    have hstep := eigenvaluesInc_add_vecMulVec_sub_le hS' (v (Fin.last t)) i
    rw [IsHermitian.eigenvaluesInc_congr hsplit (hA.add (isHermitian_sum_vecMulVec_self v))
      (hS'.add (isHermitian_vecMulVec_self (v (Fin.last t)))), Fin.sum_univ_castSucc]
    exact ⟨by linarith [ih'.1, hstep.1], by linarith [ih'.2, hstep.2]⟩

private lemma inner_toEuclideanLin_isometry {m k : ℕ}
    {A : Matrix (Fin k) (Fin k) ℝ} (hA : A.IsHermitian)
    (ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin k)) :
    let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p q ↦
      ⟪A.toEuclideanLin (ι (EuclideanSpace.single p 1)),
        ι (EuclideanSpace.single q 1)⟫_ℝ
    ∀ x : EuclideanSpace ℝ (Fin m),
      ⟪C.toEuclideanLin x, x⟫_ℝ = ⟪A.toEuclideanLin (ι x), ι x⟫_ℝ := by
  intro C x
  have hx : x = ∑ p : Fin m, x p • EuclideanSpace.single p (1 : ℝ) := by
    ext q
    simp [EuclideanSpace.single, Finset.sum_apply, Pi.single_apply]
  have hAx : A.toEuclideanLin (ι x) =
      ∑ p : Fin m, x p • A.toEuclideanLin (ι (EuclideanSpace.single p 1)) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
  have hCx : C.toEuclideanLin x =
      ∑ p : Fin m, x p • C.toEuclideanLin (EuclideanSpace.single p 1) := by
    conv_lhs => rw [hx]
    simp only [map_sum, map_smul]
  have hbasis : ∀ p q : Fin m,
      ⟪C.toEuclideanLin (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ =
        ⟪A.toEuclideanLin (ι (EuclideanSpace.single p 1)),
          ι (EuclideanSpace.single q 1)⟫_ℝ := fun p q ↦ by
    have h1 : ⟪C.toEuclideanLin (EuclideanSpace.single p 1), EuclideanSpace.single q 1⟫_ℝ =
        C q p := by
      simp [PiLp.inner_apply, toLpLin_apply, EuclideanSpace.single]
    rw [h1]
    simp only [C, Matrix.of_apply]
    rw [real_inner_comm]
    exact ((isSymmetric_toEuclideanLin_iff.mpr hA) _ _).symm
  conv_lhs => rw [hCx]
  conv_rhs => rw [hAx]
  simp_rw [sum_inner, real_inner_smul_left]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  congr 1
  conv_lhs => rw [hx]
  conv_rhs => rw [hx]
  simp_rw [map_sum, map_smul, inner_sum, real_inner_smul_right]
  exact Finset.sum_congr rfl fun q _ ↦ congrArg (x q * ·) (hbasis p q)

/-- **Dimension-jump interlacing (upper inequality)**: for a real symmetric `(m + 1) × (m + 1)`
matrix `A` and any vector `u : Fin (m + 1) → ℝ`, the `j`-th ascending eigenvalue of
`A + Matrix.vecMulVec u u` is at most the `(j + 1)`-st ascending eigenvalue of `A` for all
`j : Fin m`. -/
theorem eigenvaluesInc_add_vecMulVec_le_succ {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) (u : Fin (m + 1) → ℝ)
    (j : Fin m) :
    (hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc ⟨j.1, by simp⟩ ≤
      hA.eigenvaluesInc ⟨j.1 + 1, by simp⟩ := by
  have hB := hA.add (isHermitian_vecMulVec_self u)
  by_cases hu : u = 0
  · subst hu
    have hBA : A + Matrix.vecMulVec (0 : Fin (m + 1) → ℝ) 0 = A := by simp
    rw [IsHermitian.eigenvaluesInc_congr hBA hB hA]
    exact hA.eigenvaluesInc_mono (by simp [Fin.le_def])
  · let ue : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 u
    have hue : ue ≠ 0 := fun h ↦ hu (by simpa only [ue, WithLp.toLp_eq_zero] using h)
    let S : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Submodule.span ℝ {ue}
    have hS_dim : Module.finrank ℝ S = 1 := finrank_span_singleton hue
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin (m + 1))) := Sᗮ
    have hW_dim : Module.finrank ℝ W = m := by
      have hsum : Module.finrank ℝ S + Module.finrank ℝ W =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) :=
        S.finrank_add_finrank_orthogonal
      have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1 := by simp
      linarith
    let bW : OrthonormalBasis (Fin m) ℝ W :=
      (stdOrthonormalBasis ℝ W).reindex (finCongr hW_dim)
    let ι : EuclideanSpace ℝ (Fin m) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
      W.subtypeₗᵢ.comp bW.repr.symm.toLinearIsometry
    let C : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun p q ↦
      ⟪A.toEuclideanLin (ι (EuclideanSpace.single p 1)),
        ι (EuclideanSpace.single q 1)⟫_ℝ
    have hC : C.IsHermitian := by
      ext p q
      simp only [C, conjTranspose_apply, star_trivial, Matrix.of_apply]
      rw [real_inner_comm]
      exact ((isSymmetric_toEuclideanLin_iff.mpr hA) _ _).symm
    have hCA : ∀ x : EuclideanSpace ℝ (Fin m),
        ⟪C.toEuclideanLin x, x⟫_ℝ = ⟪A.toEuclideanLin (ι x), ι x⟫_ℝ :=
      inner_toEuclideanLin_isometry hA ι
    have hCB : ∀ x : EuclideanSpace ℝ (Fin m),
        ⟪C.toEuclideanLin x, x⟫_ℝ =
          ⟪(A + Matrix.vecMulVec u u).toEuclideanLin (ι x), ι x⟫_ℝ := fun x ↦ by
      rw [hCA x]
      have hxW : ι x ∈ W := (bW.repr.symm x).2
      have horth : ⟪ue, (ι x : EuclideanSpace ℝ (Fin (m + 1)))⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (Submodule.mem_span_singleton_self ue) hxW
      have hdot0 : u ⬝ᵥ (ι x : EuclideanSpace ℝ (Fin (m + 1))).ofLp = 0 := by
        simpa [ue, PiLp.inner_apply, dotProduct, mul_comm] using horth
      have hU0 : (Matrix.vecMulVec u u).toEuclideanLin (ι x) = 0 := by
        ext i
        simp [toLpLin_apply, mulVec_vecMulVec_self, hdot0]
      rw [map_add, LinearMap.add_apply, hU0, add_zero]
    have hinterCA := Interlaces.of_isometry hC hA ι hCA
    have hinterCB := Interlaces.of_isometry hC hB ι hCB
    let jC : Fin (Fintype.card (Fin m)) := Fin.cast (Fintype.card_fin m).symm j
    have h1 := hinterCB.le_eigenvaluesInc jC
    have h2 := hinterCA.eigenvaluesInc_le jC
    have hcard_diff : Fintype.card (Fin (m + 1)) - Fintype.card (Fin m) = 1 := by simp
    have hjB : Fin.castLE hinterCB.card_le jC = ⟨j.1, by simp⟩ := Fin.ext rfl
    have hjA : (⟨jC.1 + (Fintype.card (Fin (m + 1)) - Fintype.card (Fin m)), by
        have := jC.2; have := hinterCA.card_le; omega⟩ :
        Fin (Fintype.card (Fin (m + 1)))) = ⟨j.1 + 1, by simp⟩ :=
      Fin.ext (by simp [jC])
    rw [hjB] at h1
    rw [hjA] at h2
    exact h1.trans h2

/-- **Bundled dimension-jump interlacing**: for symmetric `A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ`
and `B = A + Matrix.vecMulVec u u`, `λⱼ(A) ≤ λⱼ(B) ≤ λ_{j + 1}(A)` for all `j : Fin m`. -/
theorem interlaces_of_add_vecMulVec {m : ℕ}
    {A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hA : A.IsHermitian) (u : Fin (m + 1) → ℝ) :
    ∀ j : Fin m,
      hA.eigenvaluesInc ⟨j.1, by simp⟩ ≤
        (hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc ⟨j.1, by simp⟩ ∧
      (hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc ⟨j.1, by simp⟩ ≤
        hA.eigenvaluesInc ⟨j.1 + 1, by simp⟩ := fun j ↦
  ⟨eigenvaluesInc_le_add_vecMulVec hA u ⟨j.1, by simp⟩,
   eigenvaluesInc_add_vecMulVec_le_succ hA u j⟩

end WeylAndInterlacing

section RepairedLipschitz

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma abs_sqrt_sub_sqrt_le_of_sub_le {x y r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y)
    (hyxr : y - x ≤ r) : |Real.sqrt y - Real.sqrt x| ≤ Real.sqrt r := by
  have hy : 0 ≤ y := hx.trans hxy
  have hsqrt_le : Real.sqrt x ≤ Real.sqrt y := Real.sqrt_le_sqrt hxy
  rw [abs_of_nonneg (sub_nonneg.mpr hsqrt_le)]
  refine (sq_le_sq₀ (sub_nonneg.mpr hsqrt_le) (Real.sqrt_nonneg r)).mp ?_
  have hmul : (Real.sqrt y - Real.sqrt x) ^ 2 ≤
      (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left
      (by linarith [Real.sqrt_nonneg x]) (sub_nonneg.mpr hsqrt_le)
  have hdiff : (Real.sqrt y - Real.sqrt x) * (Real.sqrt y + Real.sqrt x) = y - x := by
    ring_nf
    rw [Real.sq_sqrt hy, Real.sq_sqrt hx]
  have hr : 0 ≤ r := (sub_nonneg.mpr hxy).trans hyxr
  exact hmul.trans (hdiff ▸ hyxr.trans_eq (Real.sq_sqrt hr).symm)

/-- **Repaired rank-one square-root Lipschitz bound**: if `A` is positive semidefinite and
`u : n → ℝ`, then `|√(λᵢ(A + u uᵀ)) - √(λᵢ(A))| ≤ √(u ⬝ᵥ u)` for every index `i`. -/
theorem abs_sqrt_eigenvaluesInc_add_vecMulVec_sub_le {A : Matrix n n ℝ}
    (hA : A.PosSemidef) (u : n → ℝ) (i : Fin (Fintype.card n)) :
    |Real.sqrt ((hA.isHermitian.add (isHermitian_vecMulVec_self u)).eigenvaluesInc i) -
        Real.sqrt (hA.isHermitian.eigenvaluesInc i)| ≤
      Real.sqrt (u ⬝ᵥ u) := by
  obtain ⟨hlow, hup⟩ := eigenvaluesInc_add_vecMulVec_sub_le hA.isHermitian u i
  exact abs_sqrt_sub_sqrt_le_of_sub_le (hA.eigenvaluesInc_nonneg i) (sub_nonneg.mp hlow) hup

/-- **Repaired batch square-root Lipschitz bound**: adding `t` rank-one updates `v s ⊗ v s` to a
positive semidefinite matrix `A` shifts `√(λᵢ)` by at most `∑ s, √(v s ⬝ᵥ v s)`. -/
theorem abs_sqrt_eigenvaluesInc_add_sum_vecMulVec_sub_le {A : Matrix n n ℝ}
    (hA : A.PosSemidef) {t : ℕ} (v : Fin t → (n → ℝ)) (i : Fin (Fintype.card n)) :
    |Real.sqrt ((hA.isHermitian.add (isHermitian_sum_vecMulVec_self v)).eigenvaluesInc i) -
        Real.sqrt (hA.isHermitian.eigenvaluesInc i)| ≤
      ∑ s : Fin t, Real.sqrt (v s ⬝ᵥ v s) := by
  induction t generalizing A with
  | zero =>
    have hzero : A + ∑ s : Fin 0, Matrix.vecMulVec (v s) (v s) = A := by simp
    rw [IsHermitian.eigenvaluesInc_congr hzero
      (hA.isHermitian.add (isHermitian_sum_vecMulVec_self v)) hA.isHermitian]
    simp
  | succ t ih =>
    let v' : Fin t → (n → ℝ) := fun s ↦ v s.castSucc
    let S' : Matrix n n ℝ := A + ∑ s : Fin t, Matrix.vecMulVec (v' s) (v' s)
    have hS'_psd : S'.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (hA.isHermitian.add (isHermitian_sum_vecMulVec_self v')) fun x ↦ ?_
      rw [add_mulVec, dotProduct_add, sum_mulVec, dotProduct_sum]
      refine add_nonneg (hA.dotProduct_mulVec_nonneg x) (Finset.sum_nonneg fun s _ ↦ ?_)
      exact (posSemidef_vecMulVec_self (v' s)).dotProduct_mulVec_nonneg x
    have ih' := ih hA v'
    have hstep := abs_sqrt_eigenvaluesInc_add_vecMulVec_sub_le
      hS'_psd (v (Fin.last t)) i
    have hsplit : A + ∑ s : Fin (t + 1), Matrix.vecMulVec (v s) (v s) =
        S' + Matrix.vecMulVec (v (Fin.last t)) (v (Fin.last t)) := by
      rw [Fin.sum_univ_castSucc, ← add_assoc]
    rw [IsHermitian.eigenvaluesInc_congr hsplit
      (hA.isHermitian.add (isHermitian_sum_vecMulVec_self v))
      (hS'_psd.isHermitian.add (isHermitian_vecMulVec_self (v (Fin.last t))))]
    conv_rhs => rw [Fin.sum_univ_castSucc, add_comm]
    exact (abs_sub_le
      (Real.sqrt ((hS'_psd.isHermitian.add (isHermitian_vecMulVec_self
        (v (Fin.last t)))).eigenvaluesInc i))
      (Real.sqrt (hS'_psd.isHermitian.eigenvaluesInc i))
      (Real.sqrt (hA.isHermitian.eigenvaluesInc i))).trans (add_le_add hstep ih')

/-- **Low-dimensional linear Lipschitz specialization**: whenever `u ⬝ᵥ u ≤ 4` (which holds for
boundary vectors of simplices of dimension `d ≤ 3`), the quadratic bound `u ⬝ᵥ u` is at most
`2 * √(u ⬝ᵥ u)`, so `|λᵢ(A + u uᵀ) - λᵢ(A)| ≤ 2 * √(u ⬝ᵥ u)`. -/
theorem abs_eigenvaluesInc_add_vecMulVec_sub_le_two_mul_sqrt
    {A : Matrix n n ℝ} (hA : A.IsHermitian) {u : n → ℝ} (hu : u ⬝ᵥ u ≤ 4)
    (i : Fin (Fintype.card n)) :
    |(hA.add (isHermitian_vecMulVec_self u)).eigenvaluesInc i - hA.eigenvaluesInc i| ≤
      2 * Real.sqrt (u ⬝ᵥ u) := by
  obtain ⟨hlow, hup⟩ := eigenvaluesInc_add_vecMulVec_sub_le hA u i
  rw [abs_of_nonneg hlow]
  have hnonneg : 0 ≤ u ⬝ᵥ u := by linarith [sub_nonneg.mpr hlow, hup]
  have hsqrt_le : Real.sqrt (u ⬝ᵥ u) ≤ 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by norm_num; exact hu)
  have hquad : u ⬝ᵥ u ≤ 2 * Real.sqrt (u ⬝ᵥ u) := by
    calc u ⬝ᵥ u
        = Real.sqrt (u ⬝ᵥ u) * Real.sqrt (u ⬝ᵥ u) := (Real.mul_self_sqrt hnonneg).symm
      _ ≤ 2 * Real.sqrt (u ⬝ᵥ u) :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg _)
  exact hup.trans hquad

end RepairedLipschitz

section ZeroPaddingSpectrum

private lemma eigenvaluesInc_zeroPadMatrix_aux {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) :
    let hA := isHermitian_zeroPadMatrix hM.isHermitian
    hA.eigenvaluesInc ⟨0, by simp⟩ = 0 ∧
      ∀ j : Fin m,
        hA.eigenvaluesInc ⟨j.1 + 1, by simp⟩ =
          hM.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) := by
  intro hA
  let Z : Matrix (Fin 1) (Fin 1) ℝ := 0
  have hZ : Z.IsHermitian := isHermitian_zero
  let B : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℝ := Matrix.fromBlocks M 0 0 Z
  have hB : B.IsHermitian := hM.isHermitian.fromBlocks_zero hZ
  have hAB : zeroPadMatrix M = B.reindex finSumFinEquiv finSumFinEquiv := rfl
  obtain ⟨e₀, he₀⟩ := hM.isHermitian.eigenvalues₀_fromBlocks_zero_equiv hZ
  have hZ0 : ∀ b : Fin (Fintype.card (Fin 1)), hZ.eigenvalues₀ b = 0 := fun b ↦ by
    rw [← hZ.eigenvaluesInc_rev_eq_eigenvalues₀, hZ.eigenvaluesInc_zero]
  let d : Fin (m + 1) → ℝ := fun r ↦
    if hr : r.1 = 0 then 0 else
      hM.isHermitian.eigenvaluesInc ⟨r.1 - 1, by simp; omega⟩
  have hd_mono : Monotone d := by
    intro a b hab
    by_cases ha : a.1 = 0 <;> by_cases hb : b.1 = 0
    · simp only [d, ha, ↓reduceDIte, hb, le_rfl]
    · simp only [d, ha, ↓reduceDIte, hb]
      exact hM.eigenvaluesInc_nonneg _
    · have : a.1 ≤ b.1 := hab
      omega
    · simp only [d, ha, ↓reduceDIte, hb]
      exact hM.isHermitian.eigenvaluesInc_mono (by simp [Fin.le_def]; omega)
  have hmult : Multiset.map (fun r ↦ hB.eigenvalues₀ r) Finset.univ.val =
      Multiset.map d Finset.univ.val := by
    let eL : Fin (Fintype.card (Fin m)) ↪
        Fin (Fintype.card (Fin m)) ⊕ Fin (Fintype.card (Fin 1)) :=
      ⟨Sum.inl, Sum.inl_injective⟩
    let eR : Fin (Fintype.card (Fin 1)) ↪
        Fin (Fintype.card (Fin m)) ⊕ Fin (Fintype.card (Fin 1)) :=
      ⟨Sum.inr, Sum.inr_injective⟩
    have hdisj : Disjoint (Finset.univ.map eL) (Finset.univ.map eR) :=
      Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, eL, eR,
          Function.Embedding.coeFn_mk] at h1 h2
        obtain ⟨_, rfl⟩ := h1
        cases h2.choose_spec
    have hsum_univ : (Finset.univ :
        Finset (Fin (Fintype.card (Fin m)) ⊕ Fin (Fintype.card (Fin 1)))) =
        (Finset.univ.map eL).disjUnion (Finset.univ.map eR) hdisj :=
      Finset.ext fun x ↦ by cases x <;> simp [eL, eR]
    have he0_perm : Finset.univ.val.map e₀ = Finset.univ.val := by
      simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val
        (show Finset.univ.map e₀.toEmbedding = Finset.univ from Finset.ext fun _ ↦ by simp)
    have hLHS : Multiset.map hB.eigenvalues₀ Finset.univ.val =
        Multiset.map hM.isHermitian.eigenvalues₀ Finset.univ.val + {(0 : ℝ)} := by
      have hfun : hB.eigenvalues₀ =
          (Sum.elim hM.isHermitian.eigenvalues₀ hZ.eigenvalues₀) ∘ e₀ := funext he₀
      rw [hfun, ← Multiset.map_map, he0_perm, congrArg Finset.val hsum_univ,
        Finset.disjUnion_val, Multiset.map_add, Finset.map_val, Multiset.map_map,
        Finset.map_val, Multiset.map_map]
      congr 1
      have hZ_eq : (Sum.elim hM.isHermitian.eigenvalues₀ hZ.eigenvalues₀ ∘ eR) =
          fun _ ↦ (0 : ℝ) := funext fun b ↦ hZ0 b
      rw [hZ_eq, Multiset.map_const', Finset.card_val, Finset.card_univ]
      simp
    have hd_split : Multiset.map d Finset.univ.val =
        Multiset.map (fun j : Fin m ↦ d j.succ) Finset.univ.val + {(0 : ℝ)} := by
      rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val,
        Multiset.map_map, ← Multiset.singleton_add, add_comm]
      congr 1
    have hM_rev : Multiset.map hM.isHermitian.eigenvalues₀ Finset.univ.val =
        Multiset.map (fun j : Fin m ↦ d j.succ) Finset.univ.val := by
      let revM : Fin (Fintype.card (Fin m)) ≃ Fin m :=
        Fin.revPerm.trans (finCongr (Fintype.card_fin m))
      have hpermM : Finset.univ.val.map revM = Finset.univ.val := by
        simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val
          (show Finset.univ.map revM.toEmbedding = Finset.univ from Finset.ext fun _ ↦ by simp)
      have hfunM : hM.isHermitian.eigenvalues₀ =
          (fun j : Fin m ↦ d j.succ) ∘ revM := by
        ext i
        simp only [Function.comp_apply, d, Fin.val_succ, Nat.add_eq_zero_iff,
          one_ne_zero, and_false, ↓reduceDIte, Nat.add_sub_cancel,
          IsHermitian.eigenvaluesInc_def, revM, Equiv.trans_apply, Fin.revPerm_apply,
          finCongr_apply, Fin.cast_rev]
        congr 1
        ext
        simp only [Fin.val_rev, Fin.val_cast, Fintype.card_fin]
        have hi : i.1 < m := by simpa only [Fintype.card_fin] using i.2
        omega
      rw [hfunM, ← Multiset.map_map, hpermM]
    rw [hLHS, hd_split, hM_rev]
  have hlist : List.ofFn (fun r : Fin (m + 1) ↦
      hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm r)) = List.ofFn d := by
    have hsort1 : (Multiset.map (fun r ↦ hB.eigenvalues₀ r) Finset.univ.val).sort (· ≤ ·) =
        List.ofFn (fun r : Fin (m + 1) ↦
          hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm r)) := by
      have hcardB : Fintype.card (Fin m ⊕ Fin 1) = m + 1 := by simp
      let eB : Fin (m + 1) ≃ Fin (Fintype.card (Fin m ⊕ Fin 1)) :=
        Fin.revPerm.trans (finCongr hcardB.symm)
      have heB_perm : Finset.univ.val.map eB = Finset.univ.val := by
        simpa only [Finset.map_val, Equiv.coe_toEmbedding] using congrArg Finset.val
          (show Finset.univ.map eB.toEmbedding = Finset.univ from Finset.ext fun _ ↦ by simp)
      have hfunB : (fun r ↦ hB.eigenvalues₀ r) ∘ eB = fun r : Fin (m + 1) ↦
          hA.eigenvaluesInc (Fin.cast (Fintype.card_fin (m + 1)).symm r) := by
        ext r
        rw [Function.comp_apply, IsHermitian.eigenvaluesInc_congr hAB hA
          (hB.reindex finSumFinEquiv), hB.eigenvaluesInc_reindex finSumFinEquiv,
          IsHermitian.eigenvaluesInc_def]
        congr 1
        ext
        simp [eB, hcardB]
      rw [← heB_perm, Multiset.map_map, hfunB, Fin.univ_val_map, Multiset.coe_sort]
      refine List.mergeSort_of_pairwise (List.pairwise_ofFn.mpr fun a b hab ↦ ?_)
      simp only [decide_eq_true_eq]
      exact hA.eigenvaluesInc_mono (Fin.le_def.mpr hab.le)
    have hsort2 : (Multiset.map d Finset.univ.val).sort (· ≤ ·) = List.ofFn d := by
      rw [Fin.univ_val_map, Multiset.coe_sort]
      refine List.mergeSort_of_pairwise (List.pairwise_ofFn.mpr fun _ _ hab ↦ ?_)
      simp only [decide_eq_true_eq]
      exact hd_mono hab.le
    rw [← hsort1, hmult, hsort2]
  have hfun_eq := List.ofFn_inj.mp hlist
  refine ⟨?_, fun j ↦ ?_⟩
  · have h0 := congrFun hfun_eq 0
    simp only [d, Fin.val_zero, ↓reduceDIte] at h0
    exact h0
  · have hj := congrFun hfun_eq j.succ
    simp only [d, Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel] at hj
    exact hj

/-- The smallest ascending eigenvalue of `zeroPadMatrix M` for positive semidefinite `M` is `0`. -/
theorem eigenvaluesInc_zeroPadMatrix_zero {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) :
    (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc ⟨0, by simp⟩ = 0 :=
  (eigenvaluesInc_zeroPadMatrix_aux hM).1

/-- For `j : Fin m`, the `(j + 1)`-st ascending eigenvalue of `zeroPadMatrix M` equals the `j`-th
ascending eigenvalue of positive semidefinite `M`. -/
theorem eigenvaluesInc_zeroPadMatrix_succ {m : ℕ} {M : Matrix (Fin m) (Fin m) ℝ}
    (hM : M.PosSemidef) (j : Fin m) :
    (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc ⟨j.1 + 1, by simp⟩ =
      hM.isHermitian.eigenvaluesInc (Fin.cast (Fintype.card_fin m).symm j) :=
  (eigenvaluesInc_zeroPadMatrix_aux hM).2 j

/-- **Repaired zero-padded eigenvalue bound**: for a positive semidefinite matrix `M` and vector
`u`, the smallest ascending eigenvalue of `zeroPadMatrix M + Matrix.vecMulVec u u` satisfies
`0 ≤ λ₀(diag(M, 0) + u uᵀ) ≤ u ⬝ᵥ u` and `√(λ₀(diag(M, 0) + u uᵀ)) ≤ √(u ⬝ᵥ u)`. -/
theorem eigenvaluesInc_zeroPadMatrix_add_vecMulVec_zero_le {m : ℕ}
    {M : Matrix (Fin m) (Fin m) ℝ} (hM : M.PosSemidef) (u : Fin (m + 1) → ℝ) :
    let hB := (isHermitian_zeroPadMatrix hM.isHermitian).add (isHermitian_vecMulVec_self u)
    0 ≤ hB.eigenvaluesInc ⟨0, by simp⟩ ∧
      hB.eigenvaluesInc ⟨0, by simp⟩ ≤ u ⬝ᵥ u ∧
      Real.sqrt (hB.eigenvaluesInc ⟨0, by simp⟩) ≤ Real.sqrt (u ⬝ᵥ u) := by
  intro hB
  have hweyl := eigenvaluesInc_add_vecMulVec_sub_le
    (isHermitian_zeroPadMatrix hM.isHermitian) u ⟨0, by simp⟩
  have hsqrt := abs_sqrt_eigenvaluesInc_add_vecMulVec_sub_le
    (posSemidef_zeroPadMatrix hM) u ⟨0, by simp⟩
  rw [eigenvaluesInc_zeroPadMatrix_zero hM] at hweyl hsqrt
  rw [sub_zero] at hweyl
  rw [Real.sqrt_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hsqrt
  exact ⟨hweyl.1, hweyl.2, hsqrt⟩

/-- **Optimality of the constant `2` for rank-one perturbations (`u ⬝ᵥ u ≤ 4`)**: taking `m = 1`,
`M = diag ![4]`, `A = zeroPadMatrix M = diag ![4, 0]`, and `u = ![0, 2]` (`u ⬝ᵥ u = 4`), the
rank-one perturbation `A + u uᵀ = diag ![4, 4]` satisfies
`|λ₀(A + u uᵀ) - λ₀(A)| = 4 = 2 * √(u ⬝ᵥ u)`, so no constant `C < 2` can replace `2`. -/
theorem rankOne_two_mul_sqrt_optimal :
    ∃ (M : Matrix (Fin 1) (Fin 1) ℝ) (hM : M.PosSemidef) (u : Fin 2 → ℝ),
      u ≠ 0 ∧ u ⬝ᵥ u ≤ 4 ∧
      let hA := isHermitian_zeroPadMatrix hM.isHermitian
      let hB := hA.add (isHermitian_vecMulVec_self u)
      |hB.eigenvaluesInc 0 - hA.eigenvaluesInc 0| = 2 * Real.sqrt (u ⬝ᵥ u) ∧
      ∀ C : ℝ, C < 2 → C * Real.sqrt (u ⬝ᵥ u) < |hB.eigenvaluesInc 0 - hA.eigenvaluesInc 0| := by
  let M : Matrix (Fin 1) (Fin 1) ℝ := Matrix.diagonal (![4] : Fin 1 → ℝ)
  have hM : M.PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_diagonal _) fun x ↦ by
      have h : star x ⬝ᵥ M *ᵥ x = 4 * (x 0) ^ 2 := by
        simp [M, dotProduct, Matrix.mulVec_diagonal]
        ring
      rw [h]
      positivity
  let u : Fin 2 → ℝ := ![0, 2]
  have hu_ne : u ≠ 0 := by
    intro h0
    have h1 := congrFun h0 1
    norm_num [u] at h1
  have hu_dot : u ⬝ᵥ u = 4 := by
    simp [u, dotProduct, Fin.sum_univ_two]
    norm_num
  have hu_sqrt : Real.sqrt (u ⬝ᵥ u) = 2 := by
    rw [hu_dot, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let A := zeroPadMatrix M
  have hA_eq : A = Matrix.diagonal (![4, 0] : Fin 2 → ℝ) := by
    ext i j
    have h0 : finSumFinEquiv.symm (0 : Fin (1 + 1)) = Sum.inl 0 :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    have h1 : finSumFinEquiv.symm (1 : Fin (1 + 1)) = Sum.inr 0 :=
      finSumFinEquiv.symm_apply_eq.mpr rfl
    fin_cases i <;> fin_cases j <;> simp [A, M, zeroPadMatrix_def, h0, h1]
  have hA0 : (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc 0 = 0 :=
    eigenvaluesInc_zeroPadMatrix_zero hM
  let B := A + Matrix.vecMulVec u u
  have hB_eq : B = Matrix.diagonal (![4, 4] : Fin 2 → ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, hA_eq, u]
    norm_num
  let hB := (isHermitian_zeroPadMatrix hM.isHermitian).add (isHermitian_vecMulVec_self u)
  let hD : (Matrix.diagonal (![4, 4] : Fin 2 → ℝ)).IsHermitian := Matrix.isHermitian_diagonal _
  have hmono : Monotone (![4, 4] : Fin 2 → ℝ) := fun i j _ ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hB0 : hB.eigenvaluesInc 0 = 4 := by
    rw [Matrix.IsHermitian.eigenvaluesInc_congr hB_eq hB hD,
      hD.eigenvaluesInc_diagonal (𝕜 := ℝ) hmono 0]
    rfl
  refine ⟨M, hM, u, hu_ne, by rw [hu_dot], ?_, fun C hC ↦ ?_⟩
  · change |hB.eigenvaluesInc 0 - (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc 0| =
      2 * Real.sqrt (u ⬝ᵥ u)
    rw [hB0, hA0, hu_sqrt]
    norm_num
  · change C * Real.sqrt (u ⬝ᵥ u) <
      |hB.eigenvaluesInc 0 - (isHermitian_zeroPadMatrix hM.isHermitian).eigenvaluesInc 0|
    rw [hB0, hA0, hu_sqrt]
    norm_num
    linarith

end ZeroPaddingSpectrum

end Papers.arxiv_2506_21352
