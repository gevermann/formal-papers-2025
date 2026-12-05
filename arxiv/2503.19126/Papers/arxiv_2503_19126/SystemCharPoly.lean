module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maya V. Marmary, Christian Grussler,
   "Tractable Downfall of Basis Pursuit in Structured Sparse Optimization", arXiv:2503.19126,
   https://arxiv.org/abs/2503.19126, DOI: https://doi.org/10.1137/25m178122x. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_19126/README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2503_19126.LTISystems
public import Papers.arxiv_2503_19126.SparseRecovery

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Krylov Controllability Projection and Characteristic-Polynomial BP Failure (arXiv:2503.19126)

Formalization of the Krylov prefix basis and rank stabilization theorem for the infinite
controllability operator, the Moore–Penrose controllable-subspace projection and companion-matrix
dynamics, the characteristic-polynomial Basis Pursuit `(BP)` failure criterion on the controllable
subspace, and the `3 × 3` uncontrollable projection counterexample from Marmary and Grussler
(arXiv:2503.19126).

## Main declarations

- `Papers.arxiv_2503_19126.infControllabilityRank`,
  `Papers.arxiv_2503_19126.infControllabilityRank_le`,
  `Papers.arxiv_2503_19126.span_range_pow_mulVec_fin_eq`,
  `Papers.arxiv_2503_19126.rank_extControllabilityMatrix_eq_infControllabilityRank`,
  `Papers.arxiv_2503_19126.infControllabilityRank_eq_rank_extControllabilityMatrix`,
  `Papers.arxiv_2503_19126.pinv_mul_extControllabilityMatrix_infControllabilityRank`,
  `Papers.arxiv_2503_19126.mulVec_pinv_extControllabilityMatrix_pow_mulVec`,
  `Papers.arxiv_2503_19126.extControllabilityMatrix_eq_mul_pinv_mul`: Krylov prefix basis
  stabilization and Moore–Penrose controllable-subspace projection.
- `Papers.arxiv_2503_19126.pinv_mul_mul_extControllabilityMatrix_mulVec_single_of_lt`,
  `Papers.arxiv_2503_19126.pinv_mul_mul_extControllabilityMatrix_mulVec_single_last`,
  `Papers.arxiv_2503_19126.pinv_extControllabilityMatrix_mulVec_pow`,
  `vecL1Norm_pinv_infControllability_col_lt_one_of_sum_abs_charpoly_coeff_lt_one`,
  `not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one`,
  `Papers.arxiv_2503_19126.isBPMinimizer_iff_isL0Minimizer_of_isControllableVec_self`,
  `Papers.arxiv_2503_19126.exists_isL0Minimizer_not_isBPMinimizer_of_lt`,
  `Papers.arxiv_2503_19126.isBPMinimizer_forall_l0_iff_eq_of_isControllableVec`:
  companion form of the projected state matrix, characteristic-polynomial `(BP)` failure theorem,
  and exact `N = m` recovery characterization for controllable systems.
- `Papers.arxiv_2503_19126.exampleUncontrollableA`,
  `Papers.arxiv_2503_19126.exampleUncontrollableB`,
  `Papers.arxiv_2503_19126.charpoly_exampleUncontrollableA`,
  `Papers.arxiv_2503_19126.sum_abs_charpoly_coeff_exampleUncontrollableA`,
  `Papers.arxiv_2503_19126.infControllabilityRank_exampleUncontrollable`,
  `Papers.arxiv_2503_19126.charpoly_reduced_exampleUncontrollable`,
  `Papers.arxiv_2503_19126.sum_abs_charpoly_coeff_reduced_exampleUncontrollable`,
  `Papers.arxiv_2503_19126.exists_controllable_lti_witness_not_isBPMinimizer`: concrete `3 × 3`
  uncontrollable system (`∑ |α_i| = 4/5 < 1` globally vs `6/5 ≥ 1` on the controllable subspace)
  and intended-domain controllable witness.

## Source correspondence

- `\label{thm:char_poly}` (`sec_main.tex:88–99`, proof in `sec_appendix.tex:14–34`):
  `infControllabilityRank`, `span_range_pow_mulVec_fin_eq`,
  `pinv_mul_mul_extControllabilityMatrix_mulVec_single_of_lt`,
  `pinv_mul_mul_extControllabilityMatrix_mulVec_single_last`,
  `pinv_extControllabilityMatrix_mulVec_pow`,
  `vecL1Norm_pinv_infControllability_col_lt_one_of_sum_abs_charpoly_coeff_lt_one`,
  `not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one`,
  `isBPMinimizer_iff_isL0Minimizer_of_isControllableVec_self`,
  `exists_isL0Minimizer_not_isBPMinimizer_of_lt`,
  `isBPMinimizer_forall_l0_iff_eq_of_isControllableVec`.
- `sec_main.tex:100–122` (uncontrollable projection counterexample):
  `exampleUncontrollableA`, `exampleUncontrollableB`, `charpoly_exampleUncontrollableA`,
  `sum_abs_charpoly_coeff_exampleUncontrollableA`, `infControllabilityRank_exampleUncontrollable`,
  `charpoly_reduced_exampleUncontrollable`, `sum_abs_charpoly_coeff_reduced_exampleUncontrollable`.

## Formalization Notes

None.
-/

public section

open Polynomial

namespace Papers.arxiv_2503_19126

open Matrix

/-! ### Section 1: Infinite Controllability Rank and Krylov Prefix Basis Theorem -/

section KrylovRank

variable {m : ℕ} {K : Type*} [Field K]

/-- Rank of the infinite controllability operator `C(A, b)` over a field `K`, defined as the
vector-space dimension of the Krylov subspace `span_K { A^j *ᵥ b | j ∈ ℕ }`. -/
noncomputable def infControllabilityRank (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) : ℕ :=
  Module.finrank K (Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b))

/-- Definitional unfolding of `infControllabilityRank`. -/
theorem infControllabilityRank_def (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) :
    infControllabilityRank A b =
      Module.finrank K (Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b)) := by rfl

/-- The infinite controllability rank is bounded above by the state dimension `m`. -/
theorem infControllabilityRank_le (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) :
    infControllabilityRank A b ≤ m := by
  simpa [infControllabilityRank_def] using
    (Submodule.finrank_le (Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b)))

/-- The column space of `extControllabilityMatrix N A b` equals the `K`-span of the first `N`
Krylov vectors `{ A^j *ᵥ b | j < N }`. -/
theorem range_extControllabilityMatrix_mulVecLin (N : ℕ) (A : Matrix (Fin m) (Fin m) K)
    (b : Fin m → K) :
    LinearMap.range (extControllabilityMatrix N A b).mulVecLin =
      Submodule.span K (Set.range fun j : Fin N ↦ A ^ j.1 *ᵥ b) := by
  refine le_antisymm ?_ ?_
  · rintro y ⟨u, rfl⟩
    have hsum : extControllabilityMatrix N A b *ᵥ u = ∑ j : Fin N, u j • (A ^ j.1 *ᵥ b) := by
      ext i
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm]
    rw [mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (u j) (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro y ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    rw [mulVecLin_apply, mulVec_single_one, col_apply, extControllabilityMatrix_apply]

private def krylovPrefixSubmodule (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) (N : ℕ) :
    Submodule K (Fin m → K) :=
  Submodule.span K (Set.range fun j : Fin N ↦ A ^ j.1 *ᵥ b)

private lemma krylovPrefixSubmodule_mono (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) :
    Monotone (krylovPrefixSubmodule A b) := fun _ _ hN ↦
  Submodule.span_mono <| by rintro _ ⟨j, rfl⟩; exact ⟨Fin.castLE hN j, rfl⟩

private lemma krylovPrefixSubmodule_le_inf (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K)
    (N : ℕ) : krylovPrefixSubmodule A b N ≤ Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b) :=
  Submodule.span_mono <| by rintro _ ⟨j, rfl⟩; exact ⟨j.1, rfl⟩

private lemma pow_mulVec_mem_of_krylovPrefix_eq {A : Matrix (Fin m) (Fin m) K} {b : Fin m → K}
    {N : ℕ} (hEq : krylovPrefixSubmodule A b (N + 1) = krylovPrefixSubmodule A b N) :
    ∀ k : ℕ, A ^ k *ᵥ b ∈ krylovPrefixSubmodule A b N := by
  have hmap : ∀ v ∈ krylovPrefixSubmodule A b N, A *ᵥ v ∈ krylovPrefixSubmodule A b N := by
    intro v hv
    refine Submodule.span_induction (p := fun x _ ↦ A *ᵥ x ∈ krylovPrefixSubmodule A b N)
      (fun _ hx ↦ by
        rcases hx with ⟨j, rfl⟩
        rw [← hEq, mulVec_mulVec, ← pow_succ']
        exact Submodule.subset_span ⟨⟨j.1 + 1, Nat.succ_lt_succ j.2⟩, rfl⟩)
      (by simp) (fun _ _ _ _ hx hy ↦ by rw [mulVec_add]; exact add_mem hx hy)
      (fun c _ _ hx ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c hx) hv
  intro k
  by_cases hk : k < N
  · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
  · have hge := not_lt.mp hk; clear hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge; clear hge
    induction d with
    | zero => rw [Nat.add_zero, ← hEq]; exact Submodule.subset_span ⟨⟨N, Nat.lt_succ_self N⟩, rfl⟩
    | succ d ih => rw [← Nat.add_assoc, pow_succ', ← mulVec_mulVec]; exact hmap _ ih

/-- **Krylov prefix basis stabilization.** Over any field `K`, the first
`r = infControllabilityRank A b` Krylov vectors `{b, A b, …, A^(r - 1) b}` already span the full
infinite-horizon Krylov subspace `{ A^j *ᵥ b | j ∈ ℕ }`. -/
theorem span_range_pow_mulVec_fin_eq (A : Matrix (Fin m) (Fin m) K) (b : Fin m → K) :
    Submodule.span K (Set.range fun j : Fin (infControllabilityRank A b) ↦ A ^ j.1 *ᵥ b) =
      Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b) := by
  let r := infControllabilityRank A b
  change krylovPrefixSubmodule A b r = Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b)
  refine le_antisymm (krylovPrefixSubmodule_le_inf A b r) ?_
  by_contra hnot
  have hstrict : ∀ k ≤ r, krylovPrefixSubmodule A b k < krylovPrefixSubmodule A b (k + 1) := by
    intro k hk
    refine lt_of_le_of_ne (krylovPrefixSubmodule_mono A b (Nat.le_succ k)) fun heq ↦ hnot ?_
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact krylovPrefixSubmodule_mono A b hk (pow_mulVec_mem_of_krylovPrefix_eq heq.symm j)
  have hdim : ∀ k ≤ r + 1, k ≤ Module.finrank K (krylovPrefixSubmodule A b k) := by
    intro k hk
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have hlt := Submodule.finrank_lt_finrank_of_lt (hstrict k (by omega))
      have hprev := ih (by omega)
      omega
  have hr1 : r + 1 ≤ Module.finrank K (krylovPrefixSubmodule A b (r + 1)) := hdim (r + 1) le_rfl
  have hr2 : Module.finrank K (krylovPrefixSubmodule A b (r + 1)) ≤ r := by
    rw [show r = Module.finrank K (Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b)) from
      infControllabilityRank_def A b]
    exact Submodule.finrank_mono (krylovPrefixSubmodule_le_inf A b (r + 1))
  omega

/-- For every horizon `N ≥ infControllabilityRank A b`, the `N`-step extended controllability
matrix `C^N(A, b)` has rank equal to `infControllabilityRank A b`. -/
theorem rank_extControllabilityMatrix_eq_infControllabilityRank {A : Matrix (Fin m) (Fin m) K}
    {b : Fin m → K} {N : ℕ} (hN : infControllabilityRank A b ≤ N) :
    (extControllabilityMatrix N A b).rank = infControllabilityRank A b := by
  have hspan : Submodule.span K (Set.range fun j : Fin N ↦ A ^ j.1 *ᵥ b) =
      Submodule.span K (Set.range fun j : ℕ ↦ A ^ j *ᵥ b) :=
    le_antisymm (krylovPrefixSubmodule_le_inf A b N)
      (span_range_pow_mulVec_fin_eq A b ▸ krylovPrefixSubmodule_mono A b hN)
  rw [Matrix.rank, range_extControllabilityMatrix_mulVecLin, hspan, infControllabilityRank_def]

/-- The leading `r`-column extended controllability matrix (`r = infControllabilityRank A b`) has
full column rank `r`. -/
@[simp, grind =]
theorem rank_extControllabilityMatrix_infControllabilityRank (A : Matrix (Fin m) (Fin m) K)
    (b : Fin m → K) :
    (extControllabilityMatrix (infControllabilityRank A b) A b).rank =
      infControllabilityRank A b :=
  rank_extControllabilityMatrix_eq_infControllabilityRank le_rfl

/-- Over any field `K`, `infControllabilityRank A b` equals the rank of the `m`-step extended
controllability matrix `extControllabilityMatrix m A b`. -/
theorem infControllabilityRank_eq_rank_extControllabilityMatrix (A : Matrix (Fin m) (Fin m) K)
    (b : Fin m → K) :
    infControllabilityRank A b = (extControllabilityMatrix m A b).rank :=
  (rank_extControllabilityMatrix_eq_infControllabilityRank (infControllabilityRank_le A b)).symm

end KrylovRank

section KrylovProjectionReal

variable {m : ℕ}

/-- Over `ℝ`, the leading `r = infControllabilityRank A b` controllability matrix
`Vr = extControllabilityMatrix r A b` has left Moore–Penrose inverse `Vr.pinv * Vr = 1`. -/
@[simp, grind =]
theorem pinv_mul_extControllabilityMatrix_infControllabilityRank
    (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    (extControllabilityMatrix (infControllabilityRank A b) A b).pinv *
        extControllabilityMatrix (infControllabilityRank A b) A b = 1 := by
  let r := infControllabilityRank A b
  let Vr := extControllabilityMatrix r A b
  have hinj : Function.Injective Vr.mulVec :=
    Vr.rank_eq_card_iff_mulVec_injective.mp (by simp [Vr, r])
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ hinj ?_)
  simp only [Matrix.toLin'_apply]
  rw [mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, one_mulVec]

/-- Over `ℝ`, orthogonal projection `Vr * Vr.pinv` fixes every vector in the infinite Krylov
subspace `span_ℝ { A^j *ᵥ b | j ∈ ℕ }`. -/
theorem mulVec_pinv_extControllabilityMatrix_of_mem_span {A : Matrix (Fin m) (Fin m) ℝ}
    {b v : Fin m → ℝ} (hv : v ∈ Submodule.span ℝ (Set.range fun j : ℕ ↦ A ^ j *ᵥ b)) :
    extControllabilityMatrix (infControllabilityRank A b) A b *ᵥ
      ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ v) = v := by
  let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
  rw [← span_range_pow_mulVec_fin_eq A b, ← range_extControllabilityMatrix_mulVecLin] at hv
  obtain ⟨z, rfl⟩ := hv
  change Vr *ᵥ (Vr.pinv *ᵥ (Vr *ᵥ z)) = Vr *ᵥ z
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_pinv_mul_self]

/-- Over `ℝ`, for `Vr = extControllabilityMatrix (infControllabilityRank A b) A b`, every Krylov
column `A^j *ᵥ b` (`j ∈ ℕ`) satisfies `Vr *ᵥ (Vr.pinv *ᵥ (A^j *ᵥ b)) = A^j *ᵥ b`. -/
@[grind =]
theorem mulVec_pinv_extControllabilityMatrix_pow_mulVec (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (j : ℕ) :
    extControllabilityMatrix (infControllabilityRank A b) A b *ᵥ
      ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ (A ^ j *ᵥ b)) =
      A ^ j *ᵥ b :=
  mulVec_pinv_extControllabilityMatrix_of_mem_span (Submodule.subset_span ⟨j, rfl⟩)

/-- Over `ℝ`, for every `N ≥ infControllabilityRank A b` and
`Vr = extControllabilityMatrix (infControllabilityRank A b) A b`, one has
`extControllabilityMatrix N A b = Vr * Vr.pinv * extControllabilityMatrix N A b`. -/
theorem extControllabilityMatrix_eq_mul_pinv_mul {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    {N : ℕ} (hN : infControllabilityRank A b ≤ N) :
    let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
    extControllabilityMatrix N A b = Vr * Vr.pinv * extControllabilityMatrix N A b := by
  intro Vr
  simpa [Vr] using eq_leadingCols_mul_pinv_mul_of_rank_eq hN (by simp)
    (rank_extControllabilityMatrix_eq_infControllabilityRank hN)

end KrylovProjectionReal

/-! ### Section 2: Companion Form and Characteristic-Polynomial BP Failure Criterion -/

section SystemCharPoly

variable {m : ℕ}

private lemma extControllabilityMatrix_mulVec_single {R : Type*} [CommRing R] {N : ℕ}
    (A : Matrix (Fin m) (Fin m) R) (b : Fin m → R) (j : Fin N) :
    extControllabilityMatrix N A b *ᵥ Pi.single j 1 = A ^ j.1 *ᵥ b := by
  ext i; rw [mulVec_single_one, col_apply, extControllabilityMatrix_apply]

private lemma pinv_extControllabilityMatrix_mulVec_pow_fin (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (j : Fin (infControllabilityRank A b)) :
    (extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ (A ^ j.1 *ᵥ b) =
      Pi.single j 1 := by
  let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
  rw [← extControllabilityMatrix_mulVec_single A b j, mulVec_mulVec,
    pinv_mul_extControllabilityMatrix_infControllabilityRank, one_mulVec]

/-- Exact intertwining identity `Vr * (Vr.pinv * A * Vr) = A * Vr` on the controllable Krylov
subspace (`r = infControllabilityRank A b`). -/
theorem mul_pinv_mul_mul_extControllabilityMatrix (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ) :
    let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
    Vr * (Vr.pinv * A * Vr) = A * Vr := by
  intro Vr
  refine Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
  simp only [Matrix.toLin'_apply]
  have hmem : A *ᵥ (Vr *ᵥ x) ∈ Submodule.span ℝ (Set.range fun j : ℕ ↦ A ^ j *ᵥ b) := by
    have hx : Vr *ᵥ x ∈ Submodule.span ℝ (Set.range fun j : ℕ ↦ A ^ j *ᵥ b) := by
      rw [← span_range_pow_mulVec_fin_eq A b, ← range_extControllabilityMatrix_mulVecLin]
      exact ⟨x, rfl⟩
    refine Submodule.span_induction
      (p := fun v _ ↦ A *ᵥ v ∈ Submodule.span ℝ (Set.range fun j : ℕ ↦ A ^ j *ᵥ b))
      (fun _ hv ↦ by
        rcases hv with ⟨j, rfl⟩
        rw [mulVec_mulVec, ← pow_succ']
        exact Submodule.subset_span ⟨j + 1, rfl⟩)
      (by simp)
      (fun u v _ _ hu hv ↦ by rw [mulVec_add]; exact add_mem hu hv)
      (fun c u _ hu ↦ by rw [mulVec_smul]; exact Submodule.smul_mem _ c hu) hx
  calc (Vr * (Vr.pinv * A * Vr)) *ᵥ x
      = Vr *ᵥ (Vr.pinv *ᵥ (A *ᵥ (Vr *ᵥ x))) := by
          rw [← mulVec_mulVec x Vr (Vr.pinv * A * Vr), Matrix.mul_assoc Vr.pinv A Vr,
            ← mulVec_mulVec x Vr.pinv (A * Vr), ← mulVec_mulVec x A Vr]
    _ = A *ᵥ (Vr *ᵥ x) := mulVec_pinv_extControllabilityMatrix_of_mem_span hmem
    _ = (A * Vr) *ᵥ x := mulVec_mulVec x A Vr

private lemma mul_pow_pinv_mul_mul_extControllabilityMatrix (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (j : ℕ) :
    let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
    let Ar := Vr.pinv * A * Vr
    Vr * Ar ^ j = A ^ j * Vr := by
  intro Vr Ar
  induction j with
  | zero => simp
  | succ j ih =>
    calc Vr * Ar ^ (j + 1)
        = (Vr * Ar ^ j) * Ar := by rw [pow_succ, ← Matrix.mul_assoc]
      _ = A ^ j * (Vr * Ar) := by rw [ih, Matrix.mul_assoc]
      _ = A ^ (j + 1) * Vr := by
          rw [mul_pinv_mul_mul_extControllabilityMatrix A b, ← Matrix.mul_assoc, ← pow_succ]

/-- Sub-last columns (`j + 1 < r`) of the reduced controllable dynamics matrix
`Ar = Vr.pinv * A * Vr` shift standard basis vectors: `Ar *ᵥ e_j = e_{j+1}`. -/
theorem pinv_mul_mul_extControllabilityMatrix_mulVec_single_of_lt (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) {j : Fin (infControllabilityRank A b)}
    (hj : j.1 + 1 < infControllabilityRank A b) :
    let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
    (Vr.pinv * A * Vr) *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, hj⟩ 1 := by
  intro Vr
  calc (Vr.pinv * A * Vr) *ᵥ Pi.single j 1
      = Vr.pinv *ᵥ (A *ᵥ (Vr *ᵥ Pi.single j 1)) := by
          rw [Matrix.mul_assoc Vr.pinv A Vr,
            ← mulVec_mulVec (Pi.single j 1) Vr.pinv (A * Vr),
            ← mulVec_mulVec (Pi.single j 1) A Vr]
    _ = Vr.pinv *ᵥ (A ^ (j.1 + 1) *ᵥ b) := by
          rw [extControllabilityMatrix_mulVec_single, mulVec_mulVec b A (A ^ j.1), ← pow_succ']
    _ = Pi.single ⟨j.1 + 1, hj⟩ 1 :=
          pinv_extControllabilityMatrix_mulVec_pow_fin A b ⟨j.1 + 1, hj⟩

/-- Coordinates of any Krylov vector `Vr.pinv *ᵥ (A^j *ᵥ b)` evolve under powers of the reduced
dynamics matrix `Ar = Vr.pinv * A * Vr`: `Vr.pinv *ᵥ (A^j *ᵥ b) = Ar^j *ᵥ (Vr.pinv *ᵥ b)`. -/
theorem pinv_extControllabilityMatrix_mulVec_pow (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (j : ℕ) :
    let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
    let Ar := Vr.pinv * A * Vr
    Vr.pinv *ᵥ (A ^ j *ᵥ b) = Ar ^ j *ᵥ (Vr.pinv *ᵥ b) := by
  intro Vr Ar
  by_cases hr : 0 < infControllabilityRank A b
  · let e₀ : Fin (infControllabilityRank A b) := ⟨0, hr⟩
    have hb_pinv : Vr.pinv *ᵥ b = Pi.single e₀ 1 := by
      simpa [e₀] using pinv_extControllabilityMatrix_mulVec_pow_fin A b e₀
    have hAb : A ^ j *ᵥ b = (A ^ j * Vr) *ᵥ Pi.single e₀ 1 := by
      have hb_eq : b = Vr *ᵥ Pi.single e₀ 1 := by
        simpa [Vr, e₀] using (extControllabilityMatrix_mulVec_single A b e₀).symm
      conv_lhs => rw [hb_eq]
      rw [mulVec_mulVec]
    calc Vr.pinv *ᵥ (A ^ j *ᵥ b)
        = Vr.pinv *ᵥ ((A ^ j * Vr) *ᵥ Pi.single e₀ 1) := congrArg (Vr.pinv *ᵥ ·) hAb
      _ = Vr.pinv *ᵥ ((Vr * Ar ^ j) *ᵥ Pi.single e₀ 1) := by
            rw [← mul_pow_pinv_mul_mul_extControllabilityMatrix A b j]
      _ = ((Vr.pinv * Vr) * Ar ^ j) *ᵥ Pi.single e₀ 1 := by
            rw [mulVec_mulVec, Matrix.mul_assoc]
      _ = Ar ^ j *ᵥ (Vr.pinv *ᵥ b) := by
            rw [pinv_mul_extControllabilityMatrix_infControllabilityRank, Matrix.one_mul, hb_pinv]
  · have hr0 : infControllabilityRank A b = 0 := by omega
    have : IsEmpty (Fin (infControllabilityRank A b)) := by rw [hr0]; infer_instance
    exact Subsingleton.elim _ _

private lemma pow_reduced_mulVec_single_zero (A : Matrix (Fin m) (Fin m) ℝ) (b : Fin m → ℝ)
    (hr : 0 < infControllabilityRank A b) (k : Fin (infControllabilityRank A b)) :
    let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
    let Ar := Vr.pinv * A * Vr
    Ar ^ k.1 *ᵥ Pi.single ⟨0, hr⟩ 1 = Pi.single k 1 := by
  intro Vr Ar
  have hb_pinv : Vr.pinv *ᵥ b = Pi.single ⟨0, hr⟩ 1 := by
    simpa using pinv_extControllabilityMatrix_mulVec_pow_fin A b ⟨0, hr⟩
  rw [← hb_pinv, ← pinv_extControllabilityMatrix_mulVec_pow A b k.1,
    pinv_extControllabilityMatrix_mulVec_pow_fin A b k]

private lemma pow_card_eq_neg_sum_charpoly {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M ^ n = -∑ k : Fin n, M.charpoly.coeff k.1 • M ^ k.1 := by
  have heval := Matrix.aeval_self_charpoly M
  rw [Polynomial.aeval_eq_sum_range, M.charpoly_natDegree_eq_dim, Fintype.card_fin,
    Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range] at heval
  have hdeg : M.charpoly.natDegree = n := by simp
  have hlead : M.charpoly.coeff n = 1 := by
    have h1 : M.charpoly.coeff M.charpoly.natDegree = 1 := by
      rw [Polynomial.coeff_natDegree]; exact M.charpoly_monic.leadingCoeff
    rwa [hdeg] at h1
  rwa [hlead, one_smul, add_comm, add_eq_zero_iff_eq_neg] at heval

/-- Last column (`r - 1`) of the companion matrix `Ar = Vr.pinv * A * Vr` (`0 < r`): by the
Cayley–Hamilton theorem (`Matrix.aeval_self_charpoly`), `Ar *ᵥ e_{r-1} = (-α_0, …, -α_{r-1})`. -/
theorem pinv_mul_mul_extControllabilityMatrix_mulVec_single_last (A : Matrix (Fin m) (Fin m) ℝ)
    (b : Fin m → ℝ) (hr : 0 < infControllabilityRank A b) :
    let r := infControllabilityRank A b
    let Vr := extControllabilityMatrix r A b
    let Ar := Vr.pinv * A * Vr
    Ar *ᵥ Pi.single ⟨r - 1, Nat.sub_lt hr one_pos⟩ 1 =
      fun i : Fin r ↦ -Ar.charpoly.coeff i.1 := by
  intro r Vr Ar
  have hpow : Ar *ᵥ Pi.single (⟨r - 1, Nat.sub_lt hr one_pos⟩ : Fin r) (1 : ℝ) =
      Ar ^ r *ᵥ Pi.single ⟨0, hr⟩ 1 := by
    rw [← pow_reduced_mulVec_single_zero A b hr ⟨r - 1, Nat.sub_lt hr one_pos⟩,
      mulVec_mulVec, ← pow_succ']
    congr 2; exact Nat.sub_add_cancel hr
  rw [hpow, pow_card_eq_neg_sum_charpoly Ar, neg_mulVec, sum_mulVec]
  ext i
  rw [Pi.neg_apply, Finset.sum_apply]
  suffices h : (∑ k : Fin r, ((Ar.charpoly.coeff k.1 • Ar ^ k.1) *ᵥ Pi.single ⟨0, hr⟩ 1) i) =
      Ar.charpoly.coeff i.1 by rw [h]
  calc ∑ k : Fin r, ((Ar.charpoly.coeff k.1 • Ar ^ k.1) *ᵥ Pi.single ⟨0, hr⟩ 1) i
      = ∑ k : Fin r, Ar.charpoly.coeff k.1 * (Pi.single k (1 : ℝ) : Fin r → ℝ) i := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk := pow_reduced_mulVec_single_zero A b hr k
          dsimp only [Vr, Ar, r] at hk
          rw [smul_mulVec, hk, Pi.smul_apply, smul_eq_mul]
    _ = Ar.charpoly.coeff i.1 := by simp [Pi.single_apply]

private lemma vecL1Norm_sum_le {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    vecL1Norm (∑ a ∈ s, f a) ≤ ∑ a ∈ s, vecL1Norm (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (vecL1Norm_add_le _ _).trans (add_le_add le_rfl ih)

private lemma vecL1Norm_single_one {n : ℕ} (j : Fin n) :
    vecL1Norm (Pi.single j (1 : ℝ)) = 1 := by
  rw [vecL1Norm_def]
  have hterm : ∀ i : Fin n, |(Pi.single j (1 : ℝ) : Fin n → ℝ) i| = if i = j then 1 else 0 :=
    fun i ↦ by by_cases hij : i = j <;> simp [hij]
  simp [hterm]

private lemma vecL1Norm_mulVec_le_of_col_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ k : Fin n, vecL1Norm (M *ᵥ Pi.single k 1) ≤ 1) (x : Fin n → ℝ) :
    vecL1Norm (M *ᵥ x) ≤ vecL1Norm x := by
  have hx : x = ∑ k : Fin n, x k • Pi.single k (1 : ℝ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  have hMx : M *ᵥ x = ∑ k : Fin n, x k • (M *ᵥ Pi.single k 1) := by
    conv_lhs => rw [hx]
    rw [mulVec_sum]
    exact Finset.sum_congr rfl fun k _ ↦ mulVec_smul M (x k) _
  rw [hMx]
  calc vecL1Norm (∑ k : Fin n, x k • (M *ᵥ Pi.single k 1))
      ≤ ∑ k : Fin n, vecL1Norm (x k • (M *ᵥ Pi.single k 1)) := vecL1Norm_sum_le _ _
    _ = ∑ k : Fin n, |x k| * vecL1Norm (M *ᵥ Pi.single k 1) :=
          Finset.sum_congr rfl fun k _ ↦ vecL1Norm_smul _ _
    _ ≤ ∑ k : Fin n, |x k| * 1 :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hcol k) (abs_nonneg _)
    _ = vecL1Norm x := by simp [vecL1Norm_def]

private lemma vecL1Norm_pow_mulVec_le_of_col_le_one {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hcol : ∀ k : Fin n, vecL1Norm (M *ᵥ Pi.single k 1) ≤ 1) (d : ℕ) (x : Fin n → ℝ) :
    vecL1Norm (M ^ d *ᵥ x) ≤ vecL1Norm x := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', ← mulVec_mulVec]
    exact (vecL1Norm_mulVec_le_of_col_le_one hcol _).trans ih

/-- **Characteristic-polynomial `ℓ_1` column contraction.** Let `r = infControllabilityRank A b`,
`Vr = extControllabilityMatrix r A b`, and `Ar = Vr.pinv * A * Vr`. If the non-leading
coefficients of `Ar.charpoly` satisfy `∑ i : Fin r, |Ar.charpoly.coeff i.1| < 1`, then for all
`j ≥ r` one has `‖Vr.pinv *ᵥ (A^j *ᵥ b)‖₁ < 1`. -/
theorem vecL1Norm_pinv_infControllability_col_lt_one_of_sum_abs_charpoly_coeff_lt_one
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hcoeff : ∑ i : Fin (infControllabilityRank A b),
      |((extControllabilityMatrix (infControllabilityRank A b) A b).pinv * A *
          extControllabilityMatrix (infControllabilityRank A b) A b).charpoly.coeff i.1| < 1) :
    ∀ j : ℕ, infControllabilityRank A b ≤ j →
      vecL1Norm ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv *ᵥ
        (A ^ j *ᵥ b)) < 1 := by
  let r := infControllabilityRank A b
  let Vr := extControllabilityMatrix r A b
  let Ar := Vr.pinv * A * Vr
  intro j hj
  by_cases hr : 0 < r
  · have hcol : ∀ k : Fin r, vecL1Norm (Ar *ᵥ Pi.single k 1) ≤ 1 := fun k ↦ by
      by_cases hk : k.1 + 1 < r
      · have hshift := pinv_mul_mul_extControllabilityMatrix_mulVec_single_of_lt A b hk
        dsimp only [Vr, Ar, r] at hshift ⊢
        rw [hshift, vecL1Norm_single_one]
      · have hkeq : k = ⟨r - 1, Nat.sub_lt hr one_pos⟩ := by ext; dsimp; have := k.2; omega
        have hlast := pinv_mul_mul_extControllabilityMatrix_mulVec_single_last A b hr
        dsimp only [Vr, Ar, r] at hlast ⊢
        rw [hkeq, hlast, vecL1Norm_def]
        simpa only [abs_neg] using hcoeff.le
    have hbase : vecL1Norm (Ar ^ r *ᵥ (Vr.pinv *ᵥ b)) < 1 := by
      have hb_pinv : Vr.pinv *ᵥ b = Pi.single ⟨0, hr⟩ 1 := by
        simpa [Vr, r] using pinv_extControllabilityMatrix_mulVec_pow_fin A b ⟨0, hr⟩
      have hpow_r : Ar ^ r *ᵥ Pi.single ⟨0, hr⟩ 1 =
          Ar *ᵥ Pi.single ⟨r - 1, Nat.sub_lt hr one_pos⟩ 1 := by
        rw [← pow_reduced_mulVec_single_zero A b hr ⟨r - 1, Nat.sub_lt hr one_pos⟩,
          mulVec_mulVec, ← pow_succ']
        congr 2
        exact (Nat.sub_add_cancel hr).symm
      have hlast := pinv_mul_mul_extControllabilityMatrix_mulVec_single_last A b hr
      dsimp only [Vr, Ar, r] at hlast
      rw [hb_pinv, hpow_r, hlast, vecL1Norm_def]
      simpa only [abs_neg] using hcoeff
    have heq := pinv_extControllabilityMatrix_mulVec_pow A b j
    dsimp only [Vr, Ar, r] at heq ⊢
    rw [heq, show j = (j - r) + r by omega, pow_add, ← mulVec_mulVec]
    exact (vecL1Norm_pow_mulVec_le_of_col_le_one hcol (j - r) _).trans_lt hbase
  · have hr0 : r = 0 := by omega
    rw [vecL1Norm_def]
    have hempty : (Finset.univ : Finset (Fin r)) = ∅ := by
      ext x; exact False.elim (Nat.not_lt_zero x.1 (hr0 ▸ x.2))
    rw [hempty, Finset.sum_empty]
    exact zero_lt_one

/-- **Characteristic-polynomial Basis Pursuit failure theorem for controllability matrices.**
Let `r = infControllabilityRank A b`, `Vr = extControllabilityMatrix r A b`, and
`Ar = Vr.pinv * A * Vr`. If `∑ i : Fin r, |Ar.charpoly.coeff i.1| < 1`, then no `ℓ_0` minimizer
`uStar : Fin N → ℝ` for `V = extControllabilityMatrix N A b` having a nonzero entry at an index
`iStar` with `r ≤ iStar.1` can solve Basis Pursuit `(BP)`. -/
theorem not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hcoeff : ∑ i : Fin (infControllabilityRank A b),
      |((extControllabilityMatrix (infControllabilityRank A b) A b).pinv * A *
          extControllabilityMatrix (infControllabilityRank A b) A b).charpoly.coeff i.1| < 1)
    {N : ℕ} {y : Fin m → ℝ} {uStar : Fin N → ℝ}
    (huStar : IsL0Minimizer (extControllabilityMatrix N A b) y uStar)
    (hi : ∃ iStar : Fin N, infControllabilityRank A b ≤ iStar.1 ∧ uStar iStar ≠ 0) :
    ¬ IsBPMinimizer (extControllabilityMatrix N A b) y uStar := by
  obtain ⟨iStar, hri, hui⟩ := hi
  have hrN : infControllabilityRank A b ≤ N := hri.trans iStar.2.le
  have hcol_lt :=
    vecL1Norm_pinv_infControllability_col_lt_one_of_sum_abs_charpoly_coeff_lt_one hcoeff iStar.1 hri
  exact not_isBPMinimizer_of_isL0Minimizer_of_rank_eq hrN huStar (by simp)
    (rank_extControllabilityMatrix_eq_infControllabilityRank hrN) hui
    (by simpa using hcol_lt)

private lemma mulVec_injective_extControllabilityMatrix_of_isControllableVec
    {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ} (hctrl : IsControllableVec A b) :
    Function.Injective (extControllabilityMatrix m A b).mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr ((isControllableVec_iff A b).mp hctrl)))

/-- When `(A, b)` is controllable (`IsControllableVec A b`), the controllable-subspace projection
`Vr.pinv * A * Vr` (`Vr = extControllabilityMatrix (infControllabilityRank A b) A b`) has the
exact same characteristic polynomial as `A`. -/
theorem charpoly_reduced_eq_of_isControllableVec {A : Matrix (Fin m) (Fin m) ℝ} {b : Fin m → ℝ}
    (hctrl : IsControllableVec A b) :
    ((extControllabilityMatrix (infControllabilityRank A b) A b).pinv * A *
      extControllabilityMatrix (infControllabilityRank A b) A b).charpoly = A.charpoly := by
  let Vr := extControllabilityMatrix (infControllabilityRank A b) A b
  let Vm := extControllabilityMatrix m A b
  have hunit : IsUnit Vm.det := isUnit_iff_ne_zero.mpr ((isControllableVec_iff A b).mp hctrl)
  have hr : infControllabilityRank A b = m := by
    rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
    simpa [Vm] using Matrix.rank_of_det_ne_zero ((isControllableVec_iff A b).mp hctrl)
  let e : Fin m ≃ Fin (infControllabilityRank A b) := (finCongr hr).symm
  let P : Matrix (Fin (infControllabilityRank A b)) (Fin m) ℝ := Vm⁻¹.submatrix e.symm id
  have hVr : Vr = Vm.submatrix id e.symm := by
    ext i j; simp [Vr, Vm, e, extControllabilityMatrix_apply]
  have hVrP : Vr * P = 1 := by
    rw [hVr, ← Matrix.submatrix_mul Vm Vm⁻¹ id e.symm id e.symm.bijective, Vm.mul_nonsing_inv hunit]
    ext i j; rfl
  have hpinv : Vr.pinv = P := by
    rw [← Matrix.mul_one Vr.pinv, ← hVrP, ← Matrix.mul_assoc,
      pinv_mul_extControllabilityMatrix_infControllabilityRank, Matrix.one_mul]
  have hconj : Vr.pinv * A * Vr = Matrix.reindex e e (Vm⁻¹ * A * Vm) := by
    rw [hpinv, hVr]
    change P * A.submatrix id id * Vm.submatrix id e.symm = (Vm⁻¹ * A * Vm).submatrix e.symm e.symm
    rw [← Matrix.submatrix_mul Vm⁻¹ A e.symm id id Function.bijective_id,
      ← Matrix.submatrix_mul (Vm⁻¹ * A) Vm e.symm id e.symm Function.bijective_id]
  change (Vr.pinv * A * Vr).charpoly = A.charpoly
  rw [hconj, Matrix.charpoly_reindex, Matrix.mul_assoc Vm⁻¹ A Vm,
    Matrix.charpoly_mul_comm Vm⁻¹ (A * Vm), Matrix.mul_assoc A Vm Vm⁻¹,
    Vm.mul_nonsing_inv hunit, Matrix.mul_one]

/-- For a controllable pair `(A, b)`, `A ^ m *ᵥ b ≠ 0` if and only if at least one non-leading
characteristic-polynomial coefficient `A.charpoly.coeff i.1` (`i : Fin m`) is nonzero. -/
theorem pow_card_mulVec_ne_zero_iff_exists_charpoly_coeff_ne_zero {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hctrl : IsControllableVec A b) :
    A ^ m *ᵥ b ≠ 0 ↔ ∃ i : Fin m, A.charpoly.coeff i.1 ≠ 0 := by
  have hmul : A ^ m *ᵥ b =
      -(extControllabilityMatrix m A b *ᵥ fun i : Fin m ↦ A.charpoly.coeff i.1) := by
    rw [pow_card_eq_neg_sum_charpoly A, neg_mulVec, sum_mulVec]
    congr 1; ext a
    simp only [Finset.sum_apply, smul_mulVec, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct,
      extControllabilityMatrix_apply]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hinj := mulVec_injective_extControllabilityMatrix_of_isControllableVec hctrl
  rw [hmul, ne_eq, neg_eq_zero]
  refine ⟨fun hne ↦ ?_, fun ⟨i, hi⟩ h0 ↦ hi (congrFun (hinj (h0.trans (mulVec_zero _).symm)) i)⟩
  by_contra! hall
  exact hne (by rw [show (fun i : Fin m ↦ A.charpoly.coeff i.1) = 0 from funext hall, mulVec_zero])

/-- At horizon `N = m`, controllability (`IsControllableVec A b`) makes the linear system
`extControllabilityMatrix m A b *ᵥ u = y` uniquely solvable, so `(ℓ_0)` and `(BP)` coincide for
every `y` and `uStar`. -/
theorem isBPMinimizer_iff_isL0Minimizer_of_isControllableVec_self {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hctrl : IsControllableVec A b) (y : Fin m → ℝ) (uStar : Fin m → ℝ) :
    IsBPMinimizer (extControllabilityMatrix m A b) y uStar ↔
      IsL0Minimizer (extControllabilityMatrix m A b) y uStar := by
  have hinj := mulVec_injective_extControllabilityMatrix_of_isControllableVec hctrl
  rw [isBPMinimizer_iff, isL0Minimizer_iff]
  exact and_congr_right fun hfeas ↦
    ⟨fun _ u hu ↦ by rw [hinj (hu.trans hfeas.symm)],
      fun _ u hu ↦ by rw [hinj (hu.trans hfeas.symm)]⟩

/-- When `(A, b)` is controllable (`IsControllableVec A b`),
`∑ i : Fin m, |A.charpoly.coeff i.1| < 1`, `A ^ m *ᵥ b ≠ 0`, and `m < N`, there exists a
`1`-sparse `(ℓ_0)`-minimizer (`uStar = e_m`) for `extControllabilityMatrix N A b` that Basis
Pursuit `(BP)` fails to recover. -/
theorem exists_isL0Minimizer_not_isBPMinimizer_of_lt {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hcoeff : ∑ i : Fin m, |A.charpoly.coeff i.1| < 1) (hne : A ^ m *ᵥ b ≠ 0)
    {N : ℕ} (hmN : m < N) :
    ∃ (y : Fin m → ℝ) (uStar : Fin N → ℝ),
      IsL0Minimizer (extControllabilityMatrix N A b) y uStar ∧
        vecL0Count uStar = 1 ∧
        ¬ IsBPMinimizer (extControllabilityMatrix N A b) y uStar := by
  let uStar : Fin N → ℝ := Pi.single ⟨m, hmN⟩ 1
  let y : Fin m → ℝ := extControllabilityMatrix N A b *ᵥ uStar
  have hcnt : vecL0Count uStar = 1 := by
    classical
    rw [vecL0Count_def]
    have hfilt : (Finset.univ.filter fun i : Fin N ↦ uStar i ≠ 0) = {⟨m, hmN⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, uStar,
        Pi.single_apply]
      by_cases hi : i = ⟨m, hmN⟩ <;> simp [hi]
    rw [hfilt, Finset.card_singleton]
  have hl0 : IsL0Minimizer (extControllabilityMatrix N A b) y uStar := by
    rw [isL0Minimizer_iff]
    refine ⟨rfl, fun u hu ↦ ?_⟩
    rw [hcnt]
    by_contra! hlt
    have hu0 : u = 0 := (vecL0Count_eq_zero_iff u).mp (by omega)
    rw [hu0, mulVec_zero] at hu
    exact hne (hu.trans (extControllabilityMatrix_mulVec_single A b ⟨m, hmN⟩)).symm
  have hr : infControllabilityRank A b = m := by
    rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
    simpa using Matrix.rank_of_det_ne_zero ((isControllableVec_iff A b).mp hctrl)
  have hcoeff_rk : ∑ i : Fin (infControllabilityRank A b),
      |((extControllabilityMatrix (infControllabilityRank A b) A b).pinv * A *
          extControllabilityMatrix (infControllabilityRank A b) A b).charpoly.coeff i.1| < 1 := by
    rw [charpoly_reduced_eq_of_isControllableVec hctrl]
    have hsum_eq : (∑ i : Fin (infControllabilityRank A b), |A.charpoly.coeff i.1|) =
        ∑ i : Fin m, |A.charpoly.coeff i.1| :=
      Finset.sum_bij (fun i _ ↦ Fin.cast hr i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective hr h) (fun j _ ↦ ⟨Fin.cast hr.symm j, Finset.mem_univ _,
        by ext; simp⟩) (fun _ _ ↦ rfl)
    rwa [hsum_eq]
  exact ⟨y, uStar, hl0, hcnt,
    not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one hcoeff_rk hl0
      ⟨⟨m, hmN⟩, by rw [hr], by simp [uStar]⟩⟩

/-- Exact `N = m` recovery characterization (`sec_main.tex:99`): if `(A, b)` is controllable
(`IsControllableVec A b`), `∑ i : Fin m, |A.charpoly.coeff i.1| < 1`, and `A ^ m *ᵥ b ≠ 0`
(equivalently `∃ i : Fin m, A.charpoly.coeff i.1 ≠ 0`), then for any horizon `N ≥ m`, Basis Pursuit
`(BP)` recovers every `(ℓ_0)`-minimizer if and only if `N = m`. -/
theorem isBPMinimizer_forall_l0_iff_eq_of_isControllableVec {A : Matrix (Fin m) (Fin m) ℝ}
    {b : Fin m → ℝ} (hctrl : IsControllableVec A b)
    (hcoeff : ∑ i : Fin m, |A.charpoly.coeff i.1| < 1) (hne : A ^ m *ᵥ b ≠ 0)
    {N : ℕ} (hmN : m ≤ N) :
    (∀ (y : Fin m → ℝ) (uStar : Fin N → ℝ),
      IsL0Minimizer (extControllabilityMatrix N A b) y uStar →
        IsBPMinimizer (extControllabilityMatrix N A b) y uStar) ↔ N = m := by
  refine ⟨fun hall ↦ ?_, ?_⟩
  · by_contra hne_N
    obtain ⟨y, uStar, hl0, _, hnot⟩ := exists_isL0Minimizer_not_isBPMinimizer_of_lt hctrl hcoeff
      hne (lt_of_le_of_ne hmN (Ne.symm hne_N))
    exact hnot (hall y uStar hl0)
  · rintro rfl y uStar hl0
    exact (isBPMinimizer_iff_isL0Minimizer_of_isControllableVec_self hctrl y uStar).mpr hl0

end SystemCharPoly

/-! ### Section 3: Uncontrollable Projection Counterexample and Non-Vacuity Witness -/

section Examples

/-- The `3 × 3` state matrix `A = [[0, -7/10, 0], [1, -1/2, 0], [0, 0, 1/2]]` whose full
characteristic polynomial satisfies `∑ |α_i| = 4/5 < 1`, while its `2 × 2` controllable projection
violates the bound (`∑ |α_i| = 6/5 ≥ 1`). -/
noncomputable def exampleUncontrollableA : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, -(7 / 10 : ℝ), 0], ![1, -(1 / 2 : ℝ), 0], ![0, 0, (1 / 2 : ℝ)]]

/-- Definitional unfolding of `exampleUncontrollableA`. -/
theorem exampleUncontrollableA_def :
    exampleUncontrollableA =
      Matrix.of ![![0, -(7 / 10 : ℝ), 0], ![1, -(1 / 2 : ℝ), 0], ![0, 0, (1 / 2 : ℝ)]] := by rfl

/-- The input vector `b = ![1, 1, 0]` paired with `exampleUncontrollableA`. -/
noncomputable def exampleUncontrollableB : Fin 3 → ℝ := ![1, 1, 0]

/-- Definitional unfolding of `exampleUncontrollableB`. -/
theorem exampleUncontrollableB_def : exampleUncontrollableB = (![1, 1, 0] : Fin 3 → ℝ) := by rfl

/-- Exact characteristic polynomial of `exampleUncontrollableA`:
`det(X I - A) = X^3 + (9/20) X - 7/20`. -/
theorem charpoly_exampleUncontrollableA :
    exampleUncontrollableA.charpoly = X ^ 3 + (9 / 20 : ℝ) • X - C (7 / 20 : ℝ) := by
  have hexp : exampleUncontrollableA.charpoly =
      X * (X + C (2 : ℝ)⁻¹) * (X - C (2 : ℝ)⁻¹) + C (7 / 10 : ℝ) * (X - C (2 : ℝ)⁻¹) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]; simp [exampleUncontrollableA_def]
  rw [hexp, Algebra.smul_def, ← C_eq_algebraMap]
  have h1 : C (2 : ℝ)⁻¹ * C (2 : ℝ)⁻¹ = C (1 / 4 : ℝ) := by rw [← map_mul]; congr 1; norm_num
  have h2 : C (7 / 10 : ℝ) * C (2 : ℝ)⁻¹ = C (7 / 20 : ℝ) := by rw [← map_mul]; congr 1; norm_num
  have h3 : C (7 / 10 : ℝ) - C (1 / 4 : ℝ) = C (9 / 20 : ℝ) := by rw [← map_sub]; congr 1; norm_num
  calc X * (X + C (2 : ℝ)⁻¹) * (X - C (2 : ℝ)⁻¹) + C (7 / 10 : ℝ) * (X - C (2 : ℝ)⁻¹)
      = X ^ 3 + (C (7 / 10 : ℝ) - C (2 : ℝ)⁻¹ * C (2 : ℝ)⁻¹) * X -
          C (7 / 10 : ℝ) * C (2 : ℝ)⁻¹ := by ring
    _ = X ^ 3 + C (9 / 20 : ℝ) * X - C (7 / 20 : ℝ) := by rw [h1, h2, h3]

/-- For `exampleUncontrollableA`, the sum of absolute values of the non-leading characteristic
polynomial coefficients equals `4 / 5 < 1`. -/
theorem sum_abs_charpoly_coeff_exampleUncontrollableA :
    (∑ i : Fin 3, |exampleUncontrollableA.charpoly.coeff i.1|) = 4 / 5 ∧
      (∑ i : Fin 3, |exampleUncontrollableA.charpoly.coeff i.1|) < 1 := by
  have hsum : (∑ i : Fin 3, |exampleUncontrollableA.charpoly.coeff i.1|) = 4 / 5 := by
    rw [charpoly_exampleUncontrollableA, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Algebra.smul_def, C_eq_algebraMap]
    simp [pow_succ, coeff_X]; norm_num
  exact ⟨hsum, hsum ▸ by norm_num⟩

private lemma exampleUncontrollable_pow_mulVec_two_eq_zero (j : ℕ) :
    (exampleUncontrollableA ^ j *ᵥ exampleUncontrollableB) 2 = 0 := by
  induction j with
  | zero => simp [exampleUncontrollableB_def]
  | succ j ih =>
    rw [pow_succ', ← mulVec_mulVec]
    let v := exampleUncontrollableA ^ j *ᵥ exampleUncontrollableB
    change (exampleUncontrollableA *ᵥ v) 2 = 0
    have hv2 : v 2 = 0 := ih
    simp [exampleUncontrollableA_def, mulVec, dotProduct, Fin.sum_univ_three, hv2]

/-- The uncontrollable pair `(exampleUncontrollableA, exampleUncontrollableB)` has infinite
controllability rank `2`. -/
theorem infControllabilityRank_exampleUncontrollable :
    infControllabilityRank exampleUncontrollableA exampleUncontrollableB = 2 := by
  let S := Submodule.span ℝ
    (Set.range fun j : ℕ ↦ exampleUncontrollableA ^ j *ᵥ exampleUncontrollableB)
  let p : (Fin 3 → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (R := ℝ) (2 : Fin 3)
  have hSH : S ≤ LinearMap.ker p := by
    rw [Submodule.span_le]; rintro v ⟨j, rfl⟩; exact exampleUncontrollable_pow_mulVec_two_eq_zero j
  have hHdim : Module.finrank ℝ (LinearMap.ker p) = 2 := by
    have hsurj : Function.Surjective p := fun r ↦ ⟨![0, 0, r], by simp [p]⟩
    have hrng : Module.finrank ℝ (LinearMap.range p) = 1 := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
    have hker := p.finrank_range_add_finrank_ker
    rw [hrng, Module.finrank_fin_fun] at hker; omega
  have hle2 : infControllabilityRank exampleUncontrollableA exampleUncontrollableB ≤ 2 := by
    rw [infControllabilityRank_def]; exact hHdim ▸ Submodule.finrank_mono hSH
  let f : Fin 2 → Fin 3 → ℝ :=
    ![exampleUncontrollableB, exampleUncontrollableA *ᵥ exampleUncontrollableB]
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congr_fun hc 0; have h1 := congr_fun hc 1
    simp [Fin.sum_univ_two, f, exampleUncontrollableA_def, exampleUncontrollableB_def] at h0 h1
    have hc0 : c 0 = 0 := by linarith
    have hc1 : c 1 = 0 := by linarith
    intro i; fin_cases i
    · exact hc0
    · exact hc1
  have hsub : Submodule.span ℝ (Set.range f) ≤ S := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact Submodule.subset_span ⟨0, by simp [f]⟩
    · exact Submodule.subset_span ⟨1, by simp [f]⟩
  have hge2 : 2 ≤ infControllabilityRank exampleUncontrollableA exampleUncontrollableB := by
    rw [infControllabilityRank_def]
    calc 2 = Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
          rw [finrank_span_eq_card hli, Fintype.card_fin]
      _ ≤ Module.finrank ℝ S := Submodule.finrank_mono hsub
  omega

/-- Explicit formula for the `2 × 2` controllable-subspace projection
`V2.pinv * exampleUncontrollableA * V2` where
`V2 = extControllabilityMatrix 2 exampleUncontrollableA exampleUncontrollableB`. -/
theorem reducedMatrix_exampleUncontrollable_eq :
    let V2 := extControllabilityMatrix 2 exampleUncontrollableA exampleUncontrollableB
    V2.pinv * exampleUncontrollableA * V2 =
      Matrix.of ![![0, -(7 / 10 : ℝ)], ![1, -(1 / 2 : ℝ)]] := by
  intro V2
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -(7 / 10 : ℝ)], ![1, -(1 / 2 : ℝ)]]
  have hintertwine : exampleUncontrollableA * V2 = V2 * M := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [V2, M, extControllabilityMatrix_apply, exampleUncontrollableA_def,
        exampleUncontrollableB_def, Matrix.mul_apply, mulVec, dotProduct,
        Fin.sum_univ_three, Fin.sum_univ_two] <;> norm_num
  have hpinvV2 : V2.pinv * V2 = 1 := by
    have h := pinv_mul_extControllabilityMatrix_infControllabilityRank
      exampleUncontrollableA exampleUncontrollableB
    rwa [infControllabilityRank_exampleUncontrollable] at h
  rw [Matrix.mul_assoc, hintertwine, ← Matrix.mul_assoc, hpinvV2, Matrix.one_mul]

/-- The characteristic polynomial of the `2 × 2` controllable-subspace projection
`V2.pinv * exampleUncontrollableA * V2` equals `X^2 + (1/2) X + 7/10`. -/
theorem charpoly_reduced_exampleUncontrollable :
    let V2 := extControllabilityMatrix 2 exampleUncontrollableA exampleUncontrollableB
    (V2.pinv * exampleUncontrollableA * V2).charpoly =
      X ^ 2 + (1 / 2 : ℝ) • X + C (7 / 10 : ℝ) := by
  intro V2
  rw [reducedMatrix_exampleUncontrollable_eq, Matrix.charpoly_fin_two,
    Algebra.smul_def, ← C_eq_algebraMap]
  simp only [Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
  have htr : C ((0 : ℝ) + -(1 / 2 : ℝ)) = -C (1 / 2 : ℝ) := by rw [zero_add, map_neg]
  have hdet : C ((0 : ℝ) * -(1 / 2 : ℝ) - -(7 / 10 : ℝ) * 1) = C (7 / 10 : ℝ) := by
    congr 1; norm_num
  rw [htr, hdet]; ring

/-- The controllable-subspace projection `V2.pinv * exampleUncontrollableA * V2` has characteristic
polynomial coefficient sum `6 / 5 ≥ 1`, violating the hypothesis of
`vecL1Norm_pinv_infControllability_col_lt_one_of_sum_abs_charpoly_coeff_lt_one`. -/
theorem sum_abs_charpoly_coeff_reduced_exampleUncontrollable :
    let V2 := extControllabilityMatrix 2 exampleUncontrollableA exampleUncontrollableB
    (∑ i : Fin 2, |(V2.pinv * exampleUncontrollableA * V2).charpoly.coeff i.1|) = 6 / 5 ∧
      1 ≤ ∑ i : Fin 2, |(V2.pinv * exampleUncontrollableA * V2).charpoly.coeff i.1| := by
  intro V2
  have hsum :
      (∑ i : Fin 2, |(V2.pinv * exampleUncontrollableA * V2).charpoly.coeff i.1|) = 6 / 5 := by
    rw [charpoly_reduced_exampleUncontrollable, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one, Algebra.smul_def, C_eq_algebraMap]
    simp [pow_succ, coeff_X]; norm_num
  exact ⟨hsum, hsum ▸ by norm_num⟩

/-- Intended-domain joint non-vacuity witness for
`not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one` on a controllable
`2`-state LTI system `A = diag(1/5, 3/10)`, `b = ![1, 1]`, `N = 3`, where
`r = infControllabilityRank A b = 2`, `∑ |α_i| = 14/25 < 1`, and `uStar = ![0, 0, 1]` solves `ℓ_0`
with `uStar 2 ≠ 0` yet fails Basis Pursuit. -/
theorem exists_controllable_lti_witness_not_isBPMinimizer :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![(1 / 5 : ℝ), 3 / 10]
    let b : Fin 2 → ℝ := ![1, 1]
    let uStar : Fin 3 → ℝ := ![0, 0, 1]
    let y : Fin 2 → ℝ := extControllabilityMatrix 3 A b *ᵥ uStar
    IsControllableVec A b ∧
      infControllabilityRank A b = 2 ∧
      (∑ i : Fin (infControllabilityRank A b),
        |((extControllabilityMatrix (infControllabilityRank A b) A b).pinv * A *
            extControllabilityMatrix (infControllabilityRank A b) A b).charpoly.coeff i.1| < 1) ∧
      IsL0Minimizer (extControllabilityMatrix 3 A b) y uStar ∧
      (∃ iStar : Fin 3, infControllabilityRank A b ≤ iStar.1 ∧ uStar iStar ≠ 0) ∧
      ¬ IsBPMinimizer (extControllabilityMatrix 3 A b) y uStar := by
  intro A b uStar y
  have hdet : (extControllabilityMatrix 2 A b).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    simp [A, b, extControllabilityMatrix_apply, Matrix.mulVec_diagonal]; norm_num
  have hctrl : IsControllableVec A b := (isControllableVec_iff A b).mpr hdet
  have hr : infControllabilityRank A b = 2 := by
    rw [infControllabilityRank_eq_rank_extControllabilityMatrix]
    simpa using Matrix.rank_of_det_ne_zero hdet
  have hcoeff : ∑ i : Fin (infControllabilityRank A b),
      |((extControllabilityMatrix (infControllabilityRank A b) A b).pinv * A *
          extControllabilityMatrix (infControllabilityRank A b) A b).charpoly.coeff i.1| < 1 := by
    rw [charpoly_reduced_eq_of_isControllableVec hctrl]
    have hsum_eq : (∑ i : Fin (infControllabilityRank A b), |A.charpoly.coeff i.1|) =
        ∑ i : Fin 2, |A.charpoly.coeff i.1| :=
      Finset.sum_bij (fun i _ ↦ Fin.cast hr i) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.cast_injective hr h) (fun j _ ↦ ⟨Fin.cast hr.symm j, Finset.mem_univ _,
        by ext; simp⟩) (fun _ _ ↦ rfl)
    rw [hsum_eq, Matrix.charpoly_fin_two, Fin.sum_univ_two]
    simp [A, pow_succ, coeff_X]; norm_num
  have hl0 : IsL0Minimizer (extControllabilityMatrix 3 A b) y uStar := by
    rw [isL0Minimizer_iff]
    refine ⟨rfl, fun u hu ↦ ?_⟩
    have hcnt : vecL0Count uStar = 1 := by
      classical
      rw [vecL0Count_def]
      have hfilt : (Finset.univ.filter fun i : Fin 3 ↦ uStar i ≠ 0) = {2} := by
        ext i; fin_cases i <;> simp [uStar]
      rw [hfilt, Finset.card_singleton]
    rw [hcnt]; by_contra hlt
    rw [(vecL0Count_eq_zero_iff u).mp (by omega), mulVec_zero] at hu
    have hy0 := congr_fun hu 0
    simp [y, uStar, A, b, extControllabilityMatrix_apply, Matrix.diagonal_pow,
      mulVec, dotProduct, Fin.sum_univ_three] at hy0
    norm_num at hy0
  exact ⟨hctrl, hr, hcoeff, hl0, ⟨2, by rw [hr]; decide, by norm_num [uStar]⟩,
    not_isBPMinimizer_extControllabilityMatrix_of_sum_abs_charpoly_coeff_lt_one hcoeff hl0
      ⟨2, by rw [hr]; decide, by norm_num [uStar]⟩⟩

end Examples

end Papers.arxiv_2503_19126
