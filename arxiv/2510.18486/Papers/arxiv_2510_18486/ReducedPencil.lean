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

public import Papers.arxiv_2510_18486.BlockRank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.InnerProductSpace.CourantFischer
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Charpoly.Quotient

/-!
# Reduced Schur Pencil, Lower Bounds, and Asymptotic Decay

Formalization of the reduced Schur pencil `S_k(D, γ)` and lower-bound / asymptotic analysis in
Sections 2 and 3 of `arXiv:2510.18486v1`:

1. **Explicit upper-triangular block inverse (`shiftedPencilInvBlock`, `shiftedPencilInv`)**:
   recursive formula for `(Q_A(γ))⁻¹` and right/left inverse identities when `A - λ_i I` is
   invertible for every `i`.
2. **Reduced Schur pencil (`schurBlockDiag`, `schurBlockCoupling`, `reducedPencil`)**: block
   decomposition and explicit `3 × 3` entry
   formulas for `k = 3`.
3. **Spectral-norm lower bounds (Lemmas 2.4 `\label{lemmalowerbound3}` and 3.2
   `\label{lemmalowerbound}`)**: whenever `Λ` lies in the spectrum of `K_X`,
   `s_{k(m - 1) + 1}(S_k(D, γ)) ≤ ‖X - D‖` (0-based index `k * (m - 1)`).
4. **Uniform upper bound and repaired asymptotic decay (Lemma 3.3 `\label{tend20}`)**: uniform
   bound by `max_i ‖M_i‖`, vanishing `s_{k(m - 1)}(S_k(D, γ)) → 0` as the strictly
   upper-triangular entries of `γ` leave bounded sets (without diagonal invertibility of `M_i`
   and assuming only `k ≤ rank N_{ij}` for `i < j`, via diagonal perturbation and Weyl's
   inequality), and its specialization along every nonzero strictly upper-triangular ray `t • γ₀`.

## Main declarations

- `Papers.arxiv_2510_18486.shiftedPencilInvBlock`, `Papers.arxiv_2510_18486.shiftedPencilInv`
- `Papers.arxiv_2510_18486.schurBlockDiag`, `Papers.arxiv_2510_18486.schurBlockCoupling`,
  `Papers.arxiv_2510_18486.reducedPencil`, `Papers.arxiv_2510_18486.reducedPencil_block_apply`,
  `Papers.arxiv_2510_18486.reducedPencil_three_blocks`
- `Papers.arxiv_2510_18486.singularValues_reducedPencil_le_l2_opNorm_sub`
  (and `_of_injective_mem_spectrum`),
  `Papers.arxiv_2510_18486.singularValues_reducedPencil_three_le_l2_opNorm_sub`
- `Papers.arxiv_2510_18486.singularValues_reducedPencil_le_sup_schurBlockDiag`,
  `Papers.arxiv_2510_18486.tendsto_singularValues_reducedPencil_zero`,
  `Papers.arxiv_2510_18486.tendsto_singularValues_reducedPencil_ray_zero`

## Source correspondence

- `K_eigenvalue_SBMD.tex`, Sections 2.1–2.2 (lines 180–329) and
  Sections 3.1–3.2 (lines 429–508).

## Formalization Notes

- In Lemma 3.3 (`\label{tend20}`, line 504 of `arXiv:2510.18486v1`), `rank s^k_{ij} ≥ k` is printed
  for `i > j` (where `s^k_{ij} = 0`) and `s_κ(Q_A(γ)) → 0` is written instead of
  `s_κ(S_k(D, γ)) → 0`; repaired in `tendsto_singularValues_reducedPencil_zero` (for unbounded
  strictly upper-triangular `γ`, under `IsUnit (A - lam i • 1)` and `k ≤ rank N_{ij}` for `i < j`)
  and its ray specialization `tendsto_singularValues_reducedPencil_ray_zero`.
-/

public section

noncomputable section

open Matrix Polynomial Module WithLp Filter Set
open scoped Kronecker InnerProductSpace Topology

namespace Papers.arxiv_2510_18486

/-! ### Part 1: Explicit upper-triangular block inverse and reduced Schur pencil -/

section BlockHelpers

/-- Block-row extraction of `((1 : Matrix (Fin k) (Fin k) R) ⊗ₖ M) *ᵥ z`. -/
theorem kronecker_one_mulVec_block {R α β : Type*} [CommRing R] [Fintype β]
    {k : ℕ} (M : Matrix α β R) (z : Fin k × β → R) (j : Fin k) :
    (fun r : α ↦ (((1 : Matrix (Fin k) (Fin k) R) ⊗ₖ M) *ᵥ z) (j, r)) =
      M *ᵥ (fun s : β ↦ z (j, s)) := by
  ext r; simp only [mulVec, dotProduct, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro a _ ha; simp [ha.symm]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Block-row expansion of `shiftedPencil T lam γ *ᵥ z`. -/
theorem shiftedPencil_mulVec_block {R ι : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
    {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R) (γ : Fin k → Fin k → R)
    (z : Fin k × ι → R) (j : Fin k) :
    (fun r : ι ↦ (shiftedPencil T lam γ *ᵥ z) (j, r)) =
      (T - lam j • (1 : Matrix ι ι R)) *ᵥ (fun r ↦ z (j, r)) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ j < a), γ j a • (fun r ↦ z (a, r)) := by
  ext r; simp only [mulVec, dotProduct, Fintype.sum_prod_type, shiftedPencil_apply, Pi.add_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  conv_rhs => rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h1 : (∑ x : ι, (if j = j then (T - lam j • (1 : Matrix ι ι R)) r x
      else if j < j then (γ j j • (1 : Matrix ι ι R)) r x else 0) * z (j, x)) =
      ∑ x : ι, (T - lam j • (1 : Matrix ι ι R)) r x * z (j, x) := by simp
  have h2 : (∑ a ∈ Finset.univ.erase j, ∑ x : ι,
      (if j = a then (T - lam j • (1 : Matrix ι ι R)) r x
        else if j < a then (γ j a • (1 : Matrix ι ι R)) r x else 0) * z (a, x)) =
      ∑ a ∈ Finset.univ.erase j, if j < a then γ j a * z (a, r) else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hja := (Finset.ne_of_mem_erase ha).symm
    by_cases hlt : j < a <;> simp [hja, hlt, Matrix.one_apply]
  rw [h1, h2]; simp

/-- Block-row expansion of `(shiftedPencil T lam γ)ᴴ *ᵥ z`. -/
theorem shiftedPencil_conjTranspose_mulVec_block {R ι : Type*} [CommRing R] [StarRing R]
    [Fintype ι] [DecidableEq ι] {k : ℕ} (T : Matrix ι ι R) (lam : Fin k → R)
    (γ : Fin k → Fin k → R) (z : Fin k × ι → R) (i : Fin k) :
    (fun r : ι ↦ ((shiftedPencil T lam γ)ᴴ *ᵥ z) (i, r)) =
      (Tᴴ - star (lam i) • (1 : Matrix ι ι R)) *ᵥ (fun r ↦ z (i, r)) +
        ∑ a ∈ Finset.univ.filter (fun a : Fin k ↦ a < i), star (γ a i) • (fun r ↦ z (a, r)) := by
  ext r; simp only [mulVec, dotProduct, Fintype.sum_prod_type, shiftedPencil_conjTranspose,
    Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  have h1 : (∑ x : ι, (if i = i then (Tᴴ - star (lam i) • (1 : Matrix ι ι R)) r x
      else if i < i then (star (γ i i) • (1 : Matrix ι ι R)) r x else 0) * z (i, x)) =
      ∑ x : ι, (Tᴴ - star (lam i) • (1 : Matrix ι ι R)) r x * z (i, x) := by simp
  have h2 : (∑ a ∈ Finset.univ.erase i, ∑ x : ι,
      (if i = a then (Tᴴ - star (lam i) • (1 : Matrix ι ι R)) r x
        else if a < i then (star (γ a i) • (1 : Matrix ι ι R)) r x else 0) * z (a, x)) =
      ∑ a ∈ Finset.univ.erase i, if a < i then star (γ a i) * z (a, r) else 0 := by
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hia := (Finset.ne_of_mem_erase ha).symm
    by_cases hlt : a < i <;> simp [hia, hlt, Matrix.one_apply]
  rw [h1, h2]; simp

end BlockHelpers

section ShiftedPencilInverse

variable {𝕜 ι₁ : Type*} [Field 𝕜] [Fintype ι₁] [DecidableEq ι₁]

/-- Recursive `(i, j)` block of the inverse of `shiftedPencil A lam γ` on `Fin k × ι₁`. -/
@[expose] def shiftedPencilInvBlock {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (i j : Fin k) : Matrix ι₁ ι₁ 𝕜 :=
  if i < j then
    -((A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
      ∑ r ∈ (Finset.Ioc i j).attach, γ i r.1 • shiftedPencilInvBlock A lam γ r.1 j)
  else if i = j then (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ else 0
termination_by k - i.val
decreasing_by
  have h1 : i.val < r.1.val := (Finset.mem_Ioc.mp r.2).1
  have := r.1.isLt
  omega

/-- Lower-triangular blocks (`j < i`) of `shiftedPencilInvBlock` vanish. -/
theorem shiftedPencilInvBlock_of_gt {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) {i j : Fin k} (h : j < i) :
    shiftedPencilInvBlock A lam γ i j = 0 := by
  rw [shiftedPencilInvBlock]; simp [not_lt.mpr h.le, h.ne']

/-- Diagonal blocks (`i = j`) of `shiftedPencilInvBlock` equal `(A - lam i • 1)⁻¹`. -/
@[simp]
theorem shiftedPencilInvBlock_self {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (i : Fin k) :
    shiftedPencilInvBlock A lam γ i i = (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ := by
  rw [shiftedPencilInvBlock]; simp

/-- Strictly upper-triangular blocks (`i < j`) of `shiftedPencilInvBlock`. -/
theorem shiftedPencilInvBlock_of_lt {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) {i j : Fin k} (h : i < j) :
    shiftedPencilInvBlock A lam γ i j =
      -((A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
        ∑ r ∈ Finset.Ioc i j, γ i r • shiftedPencilInvBlock A lam γ r j) := by
  rw [shiftedPencilInvBlock]; simp only [h, ↓reduceIte]; congr 2
  exact Finset.sum_attach (Finset.Ioc i j) (fun r ↦ γ i r • shiftedPencilInvBlock A lam γ r j)

/-- Explicit upper-triangular block inverse of `shiftedPencil A lam γ` on `Fin k × ι₁`. -/
@[expose] def shiftedPencilInv {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) : Matrix (Fin k × ι₁) (Fin k × ι₁) 𝕜 :=
  Matrix.of fun p q ↦ shiftedPencilInvBlock A lam γ p.1 q.1 p.2 q.2

/-- Definitional formula for `shiftedPencilInv`. -/
theorem shiftedPencilInv_def {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) :
    shiftedPencilInv A lam γ =
      Matrix.of fun p q ↦ shiftedPencilInvBlock A lam γ p.1 q.1 p.2 q.2 := rfl

/-- Entrywise evaluation of `shiftedPencilInv`. -/
@[simp, grind =]
theorem shiftedPencilInv_apply {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (p q : Fin k × ι₁) :
    shiftedPencilInv A lam γ p q = shiftedPencilInvBlock A lam γ p.1 q.1 p.2 q.2 := rfl

/-- Right-inverse identity `shiftedPencil A lam γ * shiftedPencilInv A lam γ = 1`. -/
theorem shiftedPencil_mul_shiftedPencilInv {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) :
    shiftedPencil A lam γ * shiftedPencilInv A lam γ = 1 := by
  ext ⟨i, r⟩ ⟨j, s⟩
  have hD_mul (m : Fin k) :
      (A - lam m • (1 : Matrix ι₁ ι₁ 𝕜)) * (A - lam m • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (hA m))
  have hprod :
      (shiftedPencil A lam γ * shiftedPencilInv A lam γ) (i, r) (j, s) =
        ((A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)) * shiftedPencilInvBlock A lam γ i j +
          ∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i < m),
            γ i m • shiftedPencilInvBlock A lam γ m j) r s := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, shiftedPencil_apply,
      shiftedPencilInv_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    conv_lhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    conv_rhs => rw [Finset.sum_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have h1 : (∑ x : ι₁, (if i = i then (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)) r x
        else if i < i then γ i i * (1 : Matrix ι₁ ι₁ 𝕜) r (i, x).2 else 0) *
          shiftedPencilInvBlock A lam γ i j x s) =
        ∑ x : ι₁, (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)) r x *
          shiftedPencilInvBlock A lam γ i j x s := by simp
    have h2 : (∑ m ∈ Finset.univ.erase i, ∑ x : ι₁,
        (if i = m then (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)) r x
          else if i < m then γ i m * (1 : Matrix ι₁ ι₁ 𝕜) r (m, x).2 else 0) *
            shiftedPencilInvBlock A lam γ m j x s) =
        ∑ m ∈ Finset.univ.erase i,
          if i < m then γ i m * shiftedPencilInvBlock A lam γ m j r s else 0 := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have him := (Finset.ne_of_mem_erase hm).symm
      by_cases hlt : i < m <;> simp [him, hlt, Matrix.one_apply]
    rw [h1, h2]; simp
  rw [hprod]; rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hsum_ioc :
        (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i < m),
          γ i m • shiftedPencilInvBlock A lam γ m j) =
          ∑ m ∈ Finset.Ioc i j, γ i m • shiftedPencilInvBlock A lam γ m j := by
      rw [← Finset.sum_subset (s₁ := Finset.Ioc i j)]
      · intro m hm; exact Finset.mem_filter.mpr ⟨Finset.mem_univ m, (Finset.mem_Ioc.mp hm).1⟩
      · intro m hm hnot
        have him := (Finset.mem_filter.mp hm).2
        have hjm : j < m := by
          by_contra hle; push Not at hle; exact hnot (Finset.mem_Ioc.mpr ⟨him, hle⟩)
        simp [shiftedPencilInvBlock_of_gt A lam γ hjm]
    have hBij :
        (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)) * shiftedPencilInvBlock A lam γ i j =
          -(∑ m ∈ Finset.Ioc i j, γ i m • shiftedPencilInvBlock A lam γ m j) := by
      rw [shiftedPencilInvBlock_of_lt A lam γ hlt, Matrix.mul_neg, ← Matrix.mul_assoc,
        hD_mul, Matrix.one_mul]
    rw [hsum_ioc, hBij, neg_add_cancel, Matrix.zero_apply,
      Matrix.one_apply_ne (fun h ↦ hlt.ne (congrArg Prod.fst h))]
  · have hsum0 :
        (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i < m),
          γ i m • shiftedPencilInvBlock A lam γ m i) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [shiftedPencilInvBlock_of_gt A lam γ (Finset.mem_filter.mp hm).2]
    rw [hsum0, add_zero, shiftedPencilInvBlock_self, hD_mul i]
    by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs]
  · have hsum0 :
        (∑ m ∈ Finset.univ.filter (fun m : Fin k ↦ i < m),
          γ i m • shiftedPencilInvBlock A lam γ m j) = 0 :=
      Finset.sum_eq_zero fun m hm ↦ by
        simp [shiftedPencilInvBlock_of_gt A lam γ (lt_trans hgt (Finset.mem_filter.mp hm).2)]
    rw [shiftedPencilInvBlock_of_gt A lam γ hgt, Matrix.mul_zero, hsum0, add_zero,
      Matrix.zero_apply, Matrix.one_apply_ne (fun h ↦ hgt.ne' (congrArg Prod.fst h))]

/-- Left-inverse identity `shiftedPencilInv A lam γ * shiftedPencil A lam γ = 1`. -/
theorem shiftedPencilInv_mul_shiftedPencil {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) :
    shiftedPencilInv A lam γ * shiftedPencil A lam γ = 1 :=
  mul_eq_one_comm.mp (shiftedPencil_mul_shiftedPencilInv A lam γ hA)

/-- Invertibility of `shiftedPencil A lam γ`. -/
theorem isUnit_shiftedPencil_of_isUnit_sub {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) :
    IsUnit (shiftedPencil A lam γ) :=
  ⟨⟨shiftedPencil A lam γ, shiftedPencilInv A lam γ,
    shiftedPencil_mul_shiftedPencilInv A lam γ hA,
    shiftedPencilInv_mul_shiftedPencil A lam γ hA⟩, rfl⟩

/-- Matrix inverse `(shiftedPencil A lam γ)⁻¹ = shiftedPencilInv A lam γ`. -/
theorem shiftedPencil_inv_eq_shiftedPencilInv {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) :
    (shiftedPencil A lam γ)⁻¹ = shiftedPencilInv A lam γ :=
  Matrix.inv_eq_right_inv (shiftedPencil_mul_shiftedPencilInv A lam γ hA)

end ShiftedPencilInverse

section ReducedPencil

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Diagonal Schur block `M_i = (D - lam i • 1) - C * (A - lam i • 1)⁻¹ * B`. -/
@[expose] def schurBlockDiag {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (i : Fin k) :
    Matrix ι₂ ι₂ 𝕜 :=
  (D - lam i • (1 : Matrix ι₂ ι₂ 𝕜)) - C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B

omit [Fintype ι₂] in
/-- Definitional formula for `schurBlockDiag`. -/
theorem schurBlockDiag_def {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (i : Fin k) :
    schurBlockDiag A B C D lam i =
      (D - lam i • (1 : Matrix ι₂ ι₂ 𝕜)) - C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B := rfl

/-- Off-diagonal coupling block `N_{ij} = 1 + C * (A - lam i • 1)⁻¹ * (A - lam j • 1)⁻¹ * B`. -/
@[expose] def schurBlockCoupling {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (lam : Fin k → 𝕜) (i j : Fin k) : Matrix ι₂ ι₂ 𝕜 :=
  1 + C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * (A - lam j • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B

omit [Fintype ι₂] in
/-- Definitional formula for `schurBlockCoupling`. -/
theorem schurBlockCoupling_def {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (lam : Fin k → 𝕜) (i j : Fin k) :
    schurBlockCoupling A B C lam i j =
      1 + C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
        (A - lam j • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B := rfl

/-- Reduced Schur pencil `S_k(D, γ)` on `Fin k × ι₂`. -/
@[expose] def reducedPencil {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) : Matrix (Fin k × ι₂) (Fin k × ι₂) 𝕜 :=
  compressedSchur (shiftedPencil A lam γ)
    ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ B)
    ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ C)
    (shiftedPencil D lam γ)

/-- Definitional formula for `reducedPencil`. -/
theorem reducedPencil_def {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜)
    (γ : Fin k → Fin k → 𝕜) :
    reducedPencil A B C D lam γ =
      compressedSchur (shiftedPencil A lam γ)
        ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ B)
        ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ C)
        (shiftedPencil D lam γ) := rfl

/-- Explicit Schur-complement formula for `reducedPencil` under `∀ i, IsUnit (A - lam i • 1)`. -/
theorem reducedPencil_eq_sub_of_isUnit {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) :
    reducedPencil A B C D lam γ =
      shiftedPencil D lam γ -
        ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ C) * shiftedPencilInv A lam γ *
          ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ B) := by
  rw [reducedPencil_def, compressedSchur_of_isUnit (isUnit_shiftedPencil_of_isUnit_sub A lam γ hA),
    shiftedPencil_inv_eq_shiftedPencilInv A lam γ hA]

private lemma finset_Ioc_eq_insert_Ioo {α : Type*} [LinearOrder α] [LocallyFiniteOrder α]
    {a b : α} (hab : a < b) : Finset.Ioc a b = insert b (Finset.Ioo a b) := by
  ext u; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ioo]
  refine ⟨fun ⟨hau, hub⟩ ↦ (eq_or_lt_of_le hub).elim Or.inl (fun h ↦ Or.inr ⟨hau, h⟩), ?_⟩
  rintro (rfl | ⟨hau, hub⟩); exacts [⟨hab, le_rfl⟩, ⟨hau, hub.le⟩]

/-- Entrywise block evaluation of `reducedPencil A B C D lam γ`. -/
theorem reducedPencil_block_apply {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) (i j : Fin k) (r s : ι₂) :
    reducedPencil A B C D lam γ (i, r) (j, s) =
      if i = j then
        schurBlockDiag A B C D lam i r s
      else if i < j then
        (γ i j • schurBlockCoupling A B C lam i j +
          C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (∑ u ∈ Finset.Ioo i j, γ i u • shiftedPencilInvBlock A lam γ u j) * B) r s
      else
        0 := by
  rw [reducedPencil_eq_sub_of_isUnit A B C D lam γ hA, Matrix.sub_apply, shiftedPencil_apply]
  have hmid :
      (((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ C) * shiftedPencilInv A lam γ *
          ((1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ B)) (i, r) (j, s) =
        (C * shiftedPencilInvBlock A lam γ i j * B) r s := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kronecker_apply, Matrix.one_apply,
      shiftedPencilInv_apply]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul, ite_mul, zero_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · simp
      · intro b _ hbi; simp [hbi.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hxj; simp [hxj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hmid]; rcases lt_trichotomy i j with hlt | rfl | hgt
  · have hj_not : j ∉ Finset.Ioo i j := fun h ↦ (Finset.mem_Ioo.mp h).2.false
    have hBij :
        shiftedPencilInvBlock A lam γ i j =
          -((A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (γ i j • (A - lam j • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ +
              ∑ u ∈ Finset.Ioo i j, γ i u • shiftedPencilInvBlock A lam γ u j)) := by
      rw [shiftedPencilInvBlock_of_lt A lam γ hlt, finset_Ioc_eq_insert_Ioo hlt,
        Finset.sum_insert hj_not, shiftedPencilInvBlock_self]
    have hs1 :
        C * ((A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (γ i j • (A - lam j • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹)) * B =
          γ i j • (C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (A - lam j • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B) := by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
    have hmat :
        γ i j • (1 : Matrix ι₂ ι₂ 𝕜) - C * shiftedPencilInvBlock A lam γ i j * B =
          γ i j • schurBlockCoupling A B C lam i j +
            C * (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (∑ u ∈ Finset.Ioo i j, γ i u • shiftedPencilInvBlock A lam γ u j) * B := by
      rw [hBij, schurBlockCoupling_def, Matrix.mul_neg C, Matrix.neg_mul, sub_neg_eq_add,
        Matrix.mul_add (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹, Matrix.mul_add C,
        Matrix.add_mul, smul_add, hs1]
      abel_nf; simp only [Matrix.mul_assoc]
    simp only [hlt.ne, ↓reduceIte, hlt]; exact congrArg (fun M : Matrix ι₂ ι₂ 𝕜 ↦ M r s) hmat
  · simp [schurBlockDiag_def]
  · simp [hgt.ne', not_lt.mpr hgt.le, shiftedPencilInvBlock_of_gt A lam γ hgt]

/-- Diagonal `(i, i)` block of `reducedPencil A B C D lam γ`. -/
@[simp]
theorem reducedPencil_block_self {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) (i : Fin k) (r s : ι₂) :
    reducedPencil A B C D lam γ (i, r) (i, s) = schurBlockDiag A B C D lam i r s := by
  rw [reducedPencil_block_apply A B C D lam γ hA]; simp

/-- Strictly lower-triangular blocks (`j < i`) of `reducedPencil A B C D lam γ` vanish. -/
theorem reducedPencil_block_of_gt {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) {i j : Fin k} (h : j < i)
    (r s : ι₂) :
    reducedPencil A B C D lam γ (i, r) (j, s) = 0 := by
  rw [reducedPencil_block_apply A B C D lam γ hA]; simp [h.ne', not_lt.mpr h.le]

/-- `reducedPencil A B C D lam γ` depends only on the strictly upper-triangular entries
`γ i j` (`i < j`). -/
theorem reducedPencil_congr_upper {k : ℕ} (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜)
    {γ₁ γ₂ : Fin k → Fin k → 𝕜} (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)))
    (hγ : ∀ i j : Fin k, i < j → γ₁ i j = γ₂ i j) :
    reducedPencil A B C D lam γ₁ = reducedPencil A B C D lam γ₂ := by
  have hinv : ∀ (n : ℕ) (i j : Fin k), k - i.val = n →
      shiftedPencilInvBlock A lam γ₁ i j = shiftedPencilInvBlock A lam γ₂ i j := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro i j hn
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · rw [shiftedPencilInvBlock_of_lt A lam γ₁ hlt, shiftedPencilInvBlock_of_lt A lam γ₂ hlt]
          congr 2
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hir : i < r := (Finset.mem_Ioc.mp hr).1
          have hir' : i.val < r.val := hir
          have hrk : r.val < k := r.isLt
          rw [hγ i r hir, ih (k - r.val) (by omega) r j rfl]
        · simp
        · rw [shiftedPencilInvBlock_of_gt A lam γ₁ hgt, shiftedPencilInvBlock_of_gt A lam γ₂ hgt]
  ext ⟨i, r⟩ ⟨j, s⟩
  rw [reducedPencil_block_apply A B C D lam γ₁ hA, reducedPencil_block_apply A B C D lam γ₂ hA]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hlt : i < j
    · simp only [hij, ↓reduceIte, hlt, hγ i j hlt]
      have hsum : (∑ u ∈ Finset.Ioo i j, γ₁ i u • shiftedPencilInvBlock A lam γ₁ u j) =
          ∑ u ∈ Finset.Ioo i j, γ₂ i u • shiftedPencilInvBlock A lam γ₂ u j := by
        refine Finset.sum_congr rfl fun u hu ↦ ?_
        have hiu : i < u := (Finset.mem_Ioo.mp hu).1
        rw [hγ i u hiu, hinv (k - u.val) u j rfl]
      rw [hsum]
    · simp [hij, hlt]

/-- Explicit `3 × 3` block entries (`(0, 1)`, `(1, 2)`, and `(0, 2)`) of `reducedPencil` for `k
= 3`. -/
theorem reducedPencil_three_blocks (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin 3 → 𝕜) (γ : Fin 3 → Fin 3 → 𝕜)
    (hA : ∀ i : Fin 3, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) (r s : ι₂) :
    reducedPencil A B C D lam γ (0, r) (1, s) =
      (γ 0 1 • schurBlockCoupling A B C lam 0 1) r s ∧
    reducedPencil A B C D lam γ (1, r) (2, s) =
      (γ 1 2 • schurBlockCoupling A B C lam 1 2) r s ∧
    reducedPencil A B C D lam γ (0, r) (2, s) =
      (γ 0 2 • schurBlockCoupling A B C lam 0 2 -
        (γ 0 1 * γ 1 2) •
          (C * (A - lam 0 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (A - lam 1 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (A - lam 2 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B)) r s := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reducedPencil_block_apply A B C D lam γ hA]
    simp [show Finset.Ioo (0 : Fin 3) 1 = ∅ by ext x; fin_cases x <;> simp]
  · rw [reducedPencil_block_apply A B C D lam γ hA]
    simp [show Finset.Ioo (1 : Fin 3) 2 = ∅ by ext x; fin_cases x <;> simp]
  · rw [reducedPencil_block_apply A B C D lam γ hA]
    have hioo : Finset.Ioo (0 : Fin 3) 2 = {1} := by ext x; fin_cases x <;> simp
    have hioc : Finset.Ioc (1 : Fin 3) 2 = {2} := by ext x; fin_cases x <;> simp
    have hB12 : shiftedPencilInvBlock A lam γ 1 2 =
        -((A - lam 1 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
          (γ 1 2 • (A - lam 2 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹)) := by
      rw [shiftedPencilInvBlock_of_lt A lam γ (by decide : (1 : Fin 3) < 2), hioc]; simp
    simp only [hioo, Finset.sum_singleton, hB12]
    have hs2 :
        γ 0 1 • (C * (A - lam 0 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            ((A - lam 1 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (γ 1 2 • (A - lam 2 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹)) * B) =
          (γ 0 1 * γ 1 2) •
            (C * (A - lam 0 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (A - lam 1 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (A - lam 2 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B) := by
      rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
      simp only [Matrix.mul_assoc]
    have hmat :
        γ 0 2 • schurBlockCoupling A B C lam 0 2 +
          C * (A - lam 0 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
            (γ 0 1 • -((A - lam 1 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (γ 1 2 • (A - lam 2 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹))) * B =
        γ 0 2 • schurBlockCoupling A B C lam 0 2 -
          (γ 0 1 * γ 1 2) •
            (C * (A - lam 0 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (A - lam 1 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ *
              (A - lam 2 • (1 : Matrix ι₁ ι₁ 𝕜))⁻¹ * B) := by
      rw [smul_neg, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul,
        Matrix.smul_mul, hs2, ← sub_eq_add_neg]
    exact congrArg (fun M : Matrix ι₂ ι₂ 𝕜 ↦ M r s) hmat

end ReducedPencil

/-! ### Part 2: Spectral-norm lower bounds (Lemmas 2.4 and 3.2) -/

section LowerBounds

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

/-- Rank bound `(reducedPencil A B C X lam γ).rank ≤ k * (Fintype.card ι₂ - 1)` under
characteristic-polynomial divisibility. -/
theorem rank_reducedPencil_le_of_prod_dvd_charpoly {k : ℕ}
    (hm : 1 ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (X : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)))
    (hdvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
      (seBlockPerturb A B C X).charpoly) :
    (reducedPencil A B C X lam γ).rank ≤ k * (Fintype.card ι₂ - 1) := by
  have hQ_rank := rank_shiftedPencil_le_of_prod_dvd_charpoly (seBlockPerturb A B C X) lam γ hdvd
  rw [rank_shiftedPencil_seBlockPerturb, rank_seBlockPerturb, ← reducedPencil_def,
    blockBorderRank_of_isUnit (isUnit_shiftedPencil_of_isUnit_sub A lam γ hA),
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hQ_rank
  obtain ⟨m, hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card ι₂ ≠ 0)
  rw [hm'] at hQ_rank ⊢
  simp only [Nat.succ_sub_one] at hQ_rank ⊢
  have hmul : k * (Fintype.card ι₁ + m.succ) - k = k * Fintype.card ι₁ + k * m := by
    simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one]; omega
  omega

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 3.2:** Spectral-norm lower bound
`(toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1)) ≤
  ‖X - D‖` whenever `∏ i, (X - C (lam i))` divides `(seBlockPerturb A B C X).charpoly`. -/
theorem singularValues_reducedPencil_le_l2_opNorm_sub {k : ℕ} (hk : 1 ≤ k)
    (hm : 1 ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D X : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)))
    (hdvd : (∏ i : Fin k, (Polynomial.X - Polynomial.C (lam i))) ∣
      (seBlockPerturb A B C X).charpoly) :
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1)) ≤
      ‖X - D‖ := by
  let idx := k * (Fintype.card ι₂ - 1)
  have hSX_sv : (toEuclideanLin (reducedPencil A B C X lam γ)).singularValues idx = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    exact rank_reducedPencil_le_of_prod_dvd_charpoly hm A B C X lam γ hA hdvd
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (reducedPencil A B C D lam γ))
    (toEuclideanLin (reducedPencil A B C X lam γ)) idx
  have hdiff :
      reducedPencil A B C X lam γ - reducedPencil A B C D lam γ =
        (1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ (X - D) := by
    rw [reducedPencil_eq_sub_of_isUnit A B C X lam γ hA,
      reducedPencil_eq_sub_of_isUnit A B C D lam γ hA,
      sub_sub_sub_cancel_right, shiftedPencil_sub_shiftedPencil_left]
  have hclm :
      ‖LinearMap.toContinuousLinearMap
        (toEuclideanLin (reducedPencil A B C D lam γ) -
          toEuclideanLin (reducedPencil A B C X lam γ))‖ = ‖X - D‖ := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    calc
      ‖LinearMap.toContinuousLinearMap
          (toEuclideanLin (reducedPencil A B C D lam γ) -
            toEuclideanLin (reducedPencil A B C X lam γ))‖
        = ‖LinearMap.toContinuousLinearMap
            (toEuclideanLin (reducedPencil A B C D lam γ - reducedPencil A B C X lam γ))‖ := by
          rw [← map_sub]
      _ = ‖reducedPencil A B C D lam γ - reducedPencil A B C X lam γ‖ :=
          (Matrix.l2_opNorm_def _).symm
      _ = ‖reducedPencil A B C X lam γ - reducedPencil A B C D lam γ‖ := norm_sub_rev _ _
      _ = ‖(1 : Matrix (Fin k) (Fin k) 𝕜) ⊗ₖ (X - D)‖ := by rw [hdiff]
      _ = ‖X - D‖ := l2_opNorm_one_kronecker (X - D)
  rw [hSX_sv, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _), hclm] at hweyl
  exact hweyl

open scoped Matrix.Norms.L2Operator in
/-- Distinct-eigenvalue (`spectrum`) form of Lemma 3.2. -/
theorem singularValues_reducedPencil_le_l2_opNorm_sub_of_injective_mem_spectrum {k : ℕ}
    (hk : 1 ≤ k) (hm : 1 ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D X : Matrix ι₂ ι₂ 𝕜) {lam : Fin k → 𝕜} (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)))
    (hinj : Function.Injective lam)
    (hspec : ∀ i : Fin k, lam i ∈ spectrum 𝕜 (seBlockPerturb A B C X)) :
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1)) ≤
      ‖X - D‖ :=
  singularValues_reducedPencil_le_l2_opNorm_sub hk hm A B C D X lam γ hA
    (prod_X_sub_C_dvd_charpoly_of_injective_mem_spectrum (seBlockPerturb A B C X) hinj hspec)

open scoped Matrix.Norms.L2Operator in
/-- **Lemma 2.4:** `k = 3` lower bound
`(toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (3 * Fintype.card ι₂ - 3) ≤
  ‖X - D‖`. -/
theorem singularValues_reducedPencil_three_le_l2_opNorm_sub
    (hm : 1 ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D X : Matrix ι₂ ι₂ 𝕜) {lam : Fin 3 → 𝕜} (γ : Fin 3 → Fin 3 → 𝕜)
    (hA : ∀ i : Fin 3, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜)))
    (hinj : Function.Injective lam)
    (hspec : ∀ i : Fin 3, lam i ∈ spectrum 𝕜 (seBlockPerturb A B C X)) :
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (3 * Fintype.card ι₂ - 3) ≤
      ‖X - D‖ := by
  have hidx : 3 * (Fintype.card ι₂ - 1) = 3 * Fintype.card ι₂ - 3 := by omega
  rw [← hidx]
  exact singularValues_reducedPencil_le_l2_opNorm_sub_of_injective_mem_spectrum
    (by decide : 1 ≤ 3) hm A B C D X γ hA hinj hspec

end LowerBounds

/-! ### Part 3: Uniform upper bound, repaired asymptotic decay (Lemma 3.3), and maximizer -/

section UpperBoundAndDecay

variable {𝕜 ι₁ ι₂ : Type*} [RCLike 𝕜] [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]

open scoped Matrix.Norms.L2Operator in
private lemma norm_blockDiag_le_sup {k : ℕ} (hk : 1 ≤ k) (M : Fin k → Matrix ι₂ ι₂ 𝕜)
    (x : EuclideanSpace 𝕜 (Fin k × ι₂)) :
    ‖toEuclideanLin (Matrix.of fun p q : Fin k × ι₂ ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0) x‖ ≤
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i : Fin k ↦ ‖M i‖) * ‖x‖ := by
  let S_diag : Matrix (Fin k × ι₂) (Fin k × ι₂) 𝕜 :=
    Matrix.of fun p q ↦ if p.1 = q.1 then M p.1 p.2 q.2 else 0
  let M_max : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i : Fin k ↦ ‖M i‖)
  have hM_nonneg : 0 ≤ M_max :=
    (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin k ↦ ‖M i‖) (Finset.mem_univ ⟨0, hk⟩))
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM_nonneg (norm_nonneg x))).mp ?_
  let slice (i : Fin k) : EuclideanSpace 𝕜 ι₂ := WithLp.toLp 2 fun s ↦ x (i, s)
  have hmulVec (i : Fin k) (r : ι₂) :
      (S_diag.toEuclideanLin x) (i, r) = ((M i).toEuclideanLin (slice i)) r := by
    simp only [S_diag, slice, Matrix.of_apply, toEuclideanLin, toLpLin_apply, mulVec, dotProduct,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; exact Finset.sum_eq_zero fun s _ ↦ by simp [hj.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hrowSq :
      ‖S_diag.toEuclideanLin x‖ ^ 2 = ∑ i : Fin k, ‖(M i).toEuclideanLin (slice i)‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hmulVec]
  have hdomSq : ‖x‖ ^ 2 = ∑ i : Fin k, ‖slice i‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
  change ‖S_diag.toEuclideanLin x‖ ^ 2 ≤ (M_max * ‖x‖) ^ 2
  rw [hrowSq, mul_pow, hdomSq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [← mul_pow]
  have hi_le : ‖M i‖ ≤ M_max := Finset.le_sup' (fun j : Fin k ↦ ‖M j‖) (Finset.mem_univ i)
  exact pow_le_pow_left₀ (norm_nonneg _)
    (((M i).l2_opNorm_mulVec (slice i)).trans (mul_le_mul_of_nonneg_right hi_le (norm_nonneg _))) 2

open scoped Matrix.Norms.L2Operator in
/-- Uniform spectral-norm upper bound on
`(toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1))` by
`max_i ‖schurBlockDiag A B C D lam i‖` for `1 ≤ k ≤ card ι₂`. -/
theorem singularValues_reducedPencil_le_sup_schurBlockDiag {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ 𝕜) (B : Matrix ι₁ ι₂ 𝕜)
    (C : Matrix ι₂ ι₁ 𝕜) (D : Matrix ι₂ ι₂ 𝕜) (lam : Fin k → 𝕜) (γ : Fin k → Fin k → 𝕜)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ 𝕜))) :
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1)) ≤
      Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
        (fun i : Fin k ↦ ‖schurBlockDiag A B C D lam i‖) := by
  let S := reducedPencil A B C D lam γ
  let S_diag : Matrix (Fin k × ι₂) (Fin k × ι₂) 𝕜 :=
    Matrix.of fun p q ↦ if p.1 = q.1 then schurBlockDiag A B C D lam p.1 p.2 q.2 else 0
  let S_off : Matrix (Fin k × ι₂) (Fin k × ι₂) 𝕜 := S - S_diag
  let idx := k * (Fintype.card ι₂ - 1)
  have hS_off_last : ∀ (r : ι₂) (q : Fin k × ι₂), S_off (⟨k - 1, by omega⟩, r) q = 0 := by
    intro r ⟨j, s⟩
    change S (⟨k - 1, by omega⟩, r) (j, s) - S_diag (⟨k - 1, by omega⟩, r) (j, s) = 0
    dsimp only [S, S_diag]
    rw [reducedPencil_block_apply A B C D lam γ hA ⟨k - 1, by omega⟩ j r s]
    have hnot_lt : ¬ (⟨k - 1, by omega⟩ : Fin k) < j := by
      simp only [Fin.lt_def]; omega
    by_cases hij : (⟨k - 1, by omega⟩ : Fin k) = j
    · simp [hij]
    · simp [hij, hnot_lt]
  have hS_off_rank : S_off.rank ≤ (k - 1) * Fintype.card ι₂ := by
    let phi : (Fin (k - 1) × ι₂ → 𝕜) →ₗ[𝕜] (Fin k × ι₂ → 𝕜) :=
      { toFun := fun c q ↦ if hq : q.1.val < k - 1 then c (⟨q.1.val, hq⟩, q.2) else 0
        map_add' := fun _ _ ↦ by ext q; by_cases hq : q.1.val < k - 1 <;> simp [hq]
        map_smul' := fun _ _ ↦ by ext q; by_cases hq : q.1.val < k - 1 <;> simp [hq] }
    have hrange_le : LinearMap.range S_off.mulVecLin ≤ LinearMap.range phi := by
      rintro _ ⟨v, rfl⟩
      refine ⟨fun p : Fin (k - 1) × ι₂ ↦ (S_off *ᵥ v) (⟨p.1.val, by omega⟩, p.2), ?_⟩
      ext ⟨i, r⟩; simp only [phi, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mulVecLin_apply]
      split_ifs with hi
      · rfl
      · have hi_lt : i.val < k := i.isLt
        have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (show i.val = k - 1 by omega)
        rw [heq]; simp [mulVec, dotProduct, hS_off_last]
    rw [Matrix.rank]
    exact (Submodule.finrank_mono hrange_le).trans
      ((LinearMap.finrank_range_le phi).trans_eq (by simp))
  have hS_off_sv : (toEuclideanLin S_off).singularValues idx = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin]
    refine hS_off_rank.trans ?_
    obtain ⟨k', hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Fintype.card ι₂ ≠ 0)
    simp only [idx, hk', hm', Nat.succ_sub_one]; nlinarith
  let M_max : ℝ := Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩
    (fun i : Fin k ↦ ‖schurBlockDiag A B C D lam i‖)
  have hM_nonneg : 0 ≤ M_max :=
    (norm_nonneg _).trans (Finset.le_sup' (fun i : Fin k ↦ ‖schurBlockDiag A B C D lam i‖)
      (Finset.mem_univ ⟨0, hk⟩))
  have hS_diag_norm : ‖S_diag‖ ≤ M_max := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ hM_nonneg
      (norm_blockDiag_le_sup hk (schurBlockDiag A B C D lam))
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin S) (toEuclideanLin S_off) idx
  have hclm : ‖LinearMap.toContinuousLinearMap (toEuclideanLin S - toEuclideanLin S_off)‖ =
      ‖S_diag‖ := by
    rw [← map_sub, sub_sub_cancel]; rfl
  rw [hS_off_sv, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _), hclm] at hweyl
  exact hweyl.trans hS_diag_norm

/-- Singular values of the inverse `M⁻¹` of an invertible `n × n` complex matrix satisfy
`s_i(M⁻¹) = (s_{n - 1 - i}(M))⁻¹`. -/
theorem singularValues_inv_fin {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ} (hM : IsUnit M)
    (i : Fin n) :
    (toEuclideanLin M⁻¹).singularValues i = ((toEuclideanLin M).singularValues i.rev)⁻¹ := by
  let L := toEuclideanLin (𝕜 := ℂ) M; let Linv := toEuclideanLin (𝕜 := ℂ) M⁻¹
  let e' := EuclideanSpace.basisFun (Fin n) ℂ
  obtain ⟨U, V, hL⟩ := L.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e'
  have hσ_pos (j : Fin n) : 0 < L.singularValues j := by
    refine lt_of_le_of_ne (L.singularValues_nonneg j) (fun h0 ↦ ?_)
    have hle := L.singularValues_eq_zero_iff_le_finrank_range.mp h0.symm
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, Matrix.rank_of_isUnit M hM,
      Fintype.card_fin] at hle
    exact not_le_of_gt j.isLt hle
  let dInv : Fin n → ℂ := fun j ↦ ((L.singularValues j)⁻¹ : ℂ)
  let Dinv := Matrix.toLin e'.toBasis e'.toBasis (Matrix.diagonal dInv)
  have hLinv_eq :
      Linv = (V.symm : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ Dinv ∘ₗ
        (U.symm : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    have hD_mul :
        Matrix.toLin e'.toBasis e'.toBasis
            (Matrix.diagonal fun j ↦ (L.singularValues j : ℂ)) ∘ₗ Dinv = LinearMap.id := by
      rw [← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
      have hd1 : (Matrix.diagonal fun j : Fin n ↦ (L.singularValues j : ℂ) * dInv j) = 1 := by
        ext a b; by_cases hab : a = b
        · subst hab; simp [dInv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hσ_pos a).ne')]
        · simp [hab]
      rw [hd1, Matrix.toLin_one]
    have hV : ∀ z : EuclideanSpace ℂ (Fin n),
        (V : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
          ((V.symm : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) z) = z :=
      fun z ↦ V.apply_symm_apply z
    have hU : ∀ z : EuclideanSpace ℂ (Fin n),
        (U : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
          ((U.symm : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) z) = z :=
      fun z ↦ U.apply_symm_apply z
    have hcomp : L ∘ₗ ((V.symm : _ →ₗ[ℂ] _) ∘ₗ Dinv ∘ₗ (U.symm : _ →ₗ[ℂ] _)) = LinearMap.id := by
      rw [hL]; refine LinearMap.ext fun x ↦ ?_
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq, hV]
      have h1 := congrArg (fun f : _ →ₗ[ℂ] _ ↦
        (U : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n))
          (f ((U.symm : _ →ₗ[ℂ] _) x))) hD_mul
      simp only [LinearMap.id_apply] at h1
      exact h1.trans (hU x)
    have hLinvL : Linv ∘ₗ L = LinearMap.id := by
      refine LinearMap.ext fun x ↦ ?_
      have hdet := (Matrix.isUnit_iff_isUnit_det M).mp hM
      simp [Linv, L, toEuclideanLin, toLpLin_apply, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul M hdet]
    refine LinearMap.ext fun x ↦ ?_
    have h1 := congrArg (fun f : _ →ₗ[ℂ] _ ↦ Linv (f x)) hcomp
    have h2 := congrArg (fun f : _ →ₗ[ℂ] _ ↦
      f (((V.symm : _ →ₗ[ℂ] _) ∘ₗ Dinv ∘ₗ (U.symm : _ →ₗ[ℂ] _)) x)) hLinvL
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_coe, id_eq] at h1 h2
    exact h1.symm.trans h2
  change Linv.singularValues i = (L.singularValues i.rev)⁻¹
  rw [hLinv_eq, LinearMap.singularValues_linearIsometryEquiv_comp,
    LinearMap.singularValues_comp_linearIsometryEquiv]
  have hanti : Antitone fun j : Fin n ↦ ‖dInv (Fin.revPerm j)‖ := fun a b hab ↦ by
    simp only [dInv, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (L.singularValues_nonneg _)]
    exact inv_anti₀ (hσ_pos _) (L.singularValues_antitone (Fin.rev_le_rev.mpr hab))
  rw [Matrix.singularValues_toLin_diagonal e' dInv Fin.revPerm hanti i]
  simp [dInv, norm_inv, Complex.norm_real, Real.norm_eq_abs, LinearMap.singularValues_nonneg]

private lemma norm_sum_le_card_mul {E : Type*} [NormedAddCommGroup E] {k : ℕ}
    (s : Finset (Fin k)) {g : Fin k → E} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ u ∈ s, ‖g u‖ ≤ C) :
    ‖∑ u ∈ s, g u‖ ≤ (k : ℝ) * C :=
  (norm_sum_le s g).trans <| (Finset.sum_le_sum hg).trans <| by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr ((Finset.card_le_univ s).trans_eq (Fintype.card_fin k))) hC

private lemma mem_Ioo_sub_le {k : ℕ} {a u b : Fin k} (hu : u ∈ Finset.Ioo a b) {d : ℕ}
    (hle : b.val - a.val ≤ d + 1) : u.val - a.val ≤ d ∧ b.val - u.val ≤ d := by
  rcases Finset.mem_Ioo.mp hu with ⟨h1, h2⟩
  change a.val < u.val at h1; change u.val < b.val at h2; omega

private def blk {k : ℕ} (M : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) (a b : Fin k) :
    Matrix ι₂ ι₂ ℂ := Matrix.of fun r s ↦ M (a, r) (b, s)

omit [DecidableEq ι₂] in
private lemma blk_mulVec {k : ℕ} (M : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) (v : Fin k × ι₂ → ℂ)
    (a : Fin k) :
    (fun r : ι₂ ↦ (M *ᵥ v) (a, r)) = ∑ c : Fin k, blk M a c *ᵥ (fun s ↦ v (c, s)) := by
  ext r; simp [blk, mulVec, dotProduct, Fintype.sum_prod_type]

omit [DecidableEq ι₂] in
private lemma blk_mul {k : ℕ} (X Y : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) (a b : Fin k) :
    blk (X * Y) a b = ∑ c : Fin k, blk X a c * blk Y c b := by
  ext r s; simp [blk, Matrix.mul_apply, Fintype.sum_prod_type]

omit [Fintype ι₂] in
private lemma blk_one {k : ℕ} (a b : Fin k) :
    blk (1 : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) a b = if a = b then 1 else 0 := by
  ext r s; by_cases hab : a = b <;> by_cases hrs : r = s <;> simp [blk, Matrix.one_apply, hab, hrs]

section DecayHelpers

variable {k : ℕ} {A : Matrix ι₁ ι₁ ℂ} {B : Matrix ι₁ ι₂ ℂ} {C : Matrix ι₂ ι₁ ℂ}
  {D : Matrix ι₂ ι₂ ℂ} {lam : Fin k → ℂ}

private lemma blk_reducedPencil_self (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ))) (a : Fin k) :
    blk (reducedPencil A B C D lam γ) a a = schurBlockDiag A B C D lam a := by
  ext r s; simp [blk, reducedPencil_block_self A B C D lam γ hA]

private lemma blk_reducedPencil_of_gt (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ))) {a b : Fin k} (h : b < a) :
    blk (reducedPencil A B C D lam γ) a b = 0 := by
  ext r s; simp [blk, reducedPencil_block_of_gt A B C D lam γ hA h]

private lemma reducedPencil_isUnit_of_isUnit_diag (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) :
    IsUnit (reducedPencil A B C D lam γ) := by
  let S := reducedPencil A B C D lam γ; let M_blk := schurBlockDiag A B C D lam
  have hmul_inj : Function.Injective S.mulVecLin := by
    rw [injective_iff_map_eq_zero]; intro v hv
    have hzero : ∀ (n : ℕ) (i : Fin k), k - i.val = n → ∀ r : ι₂, v (i, r) = 0 := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
          intro i hn r
          have hrow : (∑ c : Fin k, blk S i c *ᵥ fun s ↦ v (c, s)) = 0 := by
            rw [← blk_mulVec S v i]; ext r'; exact congrFun hv (i, r')
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
          have htail : ∑ c ∈ Finset.univ.erase i, blk S i c *ᵥ (fun s ↦ v (c, s)) = 0 :=
            Finset.sum_eq_zero fun c hc ↦ by
              by_cases hlt : i < c
              · have hc_lt := c.isLt; have hic : i.val < c.val := hlt
                rw [show (fun s ↦ v (c, s)) = 0 from
                    funext fun s ↦ ih (k - c.val) (by omega) c rfl s, Matrix.mulVec_zero]
              · rw [blk_reducedPencil_of_gt γ hA
                    (lt_of_le_of_ne (not_lt.mp hlt) (Finset.ne_of_mem_erase hc)),
                      Matrix.zero_mulVec]
          rw [htail, add_zero, blk_reducedPencil_self γ hA] at hrow
          have hdet := (Matrix.isUnit_iff_isUnit_det (M_blk i)).mp (hM i)
          have hrow' : (M_blk i)⁻¹ *ᵥ (M_blk i *ᵥ fun s ↦ v (i, s)) = 0 := by
            have h1 := congrArg (fun w ↦ (M_blk i)⁻¹ *ᵥ w) hrow
            rwa [Matrix.mulVec_zero] at h1
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at hrow'
          exact congrFun hrow' r
    ext ⟨i, r⟩; exact hzero (k - i.val) i rfl r
  let eS := LinearEquiv.ofBijective S.mulVecLin
    ⟨hmul_inj, LinearMap.injective_iff_surjective.mp hmul_inj⟩
  let Sinv : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ := Matrix.of fun p q ↦ eS.symm (Pi.single q 1) p
  have hSSinv : S * Sinv = 1 := by
    ext p q
    have h1 := congrFun (eS.apply_symm_apply (Pi.single q 1)) p
    change (S *ᵥ eS.symm (Pi.single q 1)) p = (Pi.single q (1 : ℂ) : Fin k × ι₂ → ℂ) p at h1
    simpa [Sinv, Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using h1
  exact ⟨⟨S, Sinv, hSSinv, mul_eq_one_comm.mp hSSinv⟩, rfl⟩

private lemma blk_reducedPencil_mul_inv (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) (a b : Fin k) :
    ∑ c : Fin k, blk (reducedPencil A B C D lam γ) a c *
      blk (reducedPencil A B C D lam γ)⁻¹ c b = if a = b then 1 else 0 := by
  let S := reducedPencil A B C D lam γ
  rw [← blk_mul, Matrix.mul_nonsing_inv S
    ((Matrix.isUnit_iff_isUnit_det S).mp (reducedPencil_isUnit_of_isUnit_diag γ hA hM)), blk_one]

private lemma reducedPencil_inv_lower_zero (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) {a b : Fin k} (hba : b < a) :
    blk (reducedPencil A B C D lam γ)⁻¹ a b = 0 := by
  let S := reducedPencil A B C D lam γ; let M_blk := schurBlockDiag A B C D lam
  have hind : ∀ (n : ℕ) (a' b' : Fin k), k - a'.val = n → b' < a' → blk S⁻¹ a' b' = 0 := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
        intro a' b' ha' hba'
        have h0 : ∑ c : Fin k, blk S a' c * blk S⁻¹ c b' = 0 := by
          simpa [hba'.ne'] using blk_reducedPencil_mul_inv (D := D) γ hA hM a' b'
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a')] at h0
        have herase : ∑ c ∈ Finset.univ.erase a', blk S a' c * blk S⁻¹ c b' = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            by_cases hca : c < a'
            · rw [blk_reducedPencil_of_gt γ hA hca, Matrix.zero_mul]
            · have ha'_lt_c : a' < c :=
                lt_of_le_of_ne (not_lt.mp hca) (Finset.ne_of_mem_erase hc).symm
              have hc_lt_k := c.isLt; have ha'_lt_c' : a'.val < c.val := ha'_lt_c
              rw [ih (k - c.val) (by omega) c b' rfl (lt_trans hba' ha'_lt_c), Matrix.mul_zero]
        rw [herase, add_zero, blk_reducedPencil_self γ hA] at h0
        have hdet := (Matrix.isUnit_iff_isUnit_det (M_blk a')).mp (hM a')
        simpa [M_blk, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet] using
          congrArg (fun x ↦ (M_blk a')⁻¹ * x) h0
  exact hind (k - a.val) a b rfl hba

private lemma reducedPencil_inv_diag_eq (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) (a : Fin k) :
    blk (reducedPencil A B C D lam γ)⁻¹ a a = (schurBlockDiag A B C D lam a)⁻¹ := by
  let S := reducedPencil A B C D lam γ
  have h0 : ∑ c : Fin k, blk S a c * blk S⁻¹ c a = 1 := by
    simpa using blk_reducedPencil_mul_inv (D := D) γ hA hM a a
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at h0
  have herase : ∑ c ∈ Finset.univ.erase a, blk S a c * blk S⁻¹ c a = 0 :=
    Finset.sum_eq_zero fun c hc ↦ by
      by_cases hca : c < a
      · rw [blk_reducedPencil_of_gt γ hA hca, Matrix.zero_mul]
      · rw [reducedPencil_inv_lower_zero γ hA hM
          (lt_of_le_of_ne (not_lt.mp hca) (Finset.ne_of_mem_erase hc).symm), Matrix.mul_zero]
  rw [herase, add_zero, blk_reducedPencil_self γ hA] at h0
  exact (Matrix.inv_eq_right_inv h0).symm

private lemma blk_reducedPencil_inv_eq (γ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) {a b : Fin k} (hab : a < b) :
    blk (reducedPencil A B C D lam γ)⁻¹ a b = -((schurBlockDiag A B C D lam a)⁻¹ *
      ∑ c ∈ Finset.Ioc a b,
        blk (reducedPencil A B C D lam γ) a c * blk (reducedPencil A B C D lam γ)⁻¹ c b) := by
  let S := reducedPencil A B C D lam γ; let M_blk := schurBlockDiag A B C D lam
  have h0 : ∑ c : Fin k, blk S a c * blk S⁻¹ c b = 0 := by
    simpa [hab.ne] using blk_reducedPencil_mul_inv (D := D) γ hA hM a b
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), ← Finset.sum_subset (s₁ := Finset.Ioc a b)
    (fun c hc ↦ Finset.mem_erase.mpr ⟨(Finset.mem_Ioc.mp hc).1.ne', Finset.mem_univ c⟩)
    (fun c hc hn ↦ by
      by_cases hac : a < c
      · rw [reducedPencil_inv_lower_zero γ hA hM
            (not_le.mp fun h ↦ hn (Finset.mem_Ioc.mpr ⟨hac, h⟩)), Matrix.mul_zero]
      · rw [blk_reducedPencil_of_gt γ hA (lt_of_le_of_ne (not_lt.mp hac)
            (Finset.mem_erase.mp hc).1), Matrix.zero_mul]),
    blk_reducedPencil_self γ hA] at h0
  have hdet := (Matrix.isUnit_iff_isUnit_det (M_blk a)).mp (hM a)
  rw [← Matrix.mul_neg, ← eq_neg_of_add_eq_zero_left h0, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

private lemma singularValues_reducedPencil_eq_inv (hk : 1 ≤ k) (hkm : k ≤ Fintype.card ι₂)
    (γ : Fin k → Fin k → ℂ) (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) :
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1)) =
      ((toEuclideanLin (reducedPencil A B C D lam γ)⁻¹).singularValues (k - 1))⁻¹ := by
  let m := Fintype.card ι₂; have hm_pos : 1 ≤ m := le_trans hk hkm
  let e : Fin (k * m) ≃ Fin k × ι₂ := (finProdFinEquiv : Fin k × Fin m ≃ Fin (k * m)).symm.trans
    ((Equiv.refl (Fin k)).prodCongr (Fintype.equivFin ι₂).symm)
  let U : EuclideanSpace ℂ (Fin (k * m)) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k × ι₂) :=
    { toFun := fun x ↦ toLp 2 (x.ofLp ∘ e.symm), invFun := fun y ↦ toLp 2 (y.ofLp ∘ e)
      left_inv := fun _ ↦ by ext; simp, right_inv := fun _ ↦ by ext; simp
      map_add' := fun _ _ ↦ by ext; simp, map_smul' := fun _ _ ↦ by ext; simp
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [EuclideanSpace.norm_sq_eq]; exact Equiv.sum_comp e.symm fun p ↦ ‖x.ofLp p‖ ^ 2 }
  have hsv_r (M : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) (idx : ℕ) :
      (toEuclideanLin M).singularValues idx =
        (toEuclideanLin (Matrix.reindex e.symm e.symm M)).singularValues idx := by
    rw [show toEuclideanLin (Matrix.reindex e.symm e.symm M) =
        (U.symm : _ →ₗ[ℂ] _) ∘ₗ toEuclideanLin M ∘ₗ (U : _ →ₗ[ℂ] _) from LinearMap.ext fun x ↦ by
          ext p
          have hR : (U.symm (toEuclideanLin M (U x))).ofLp p =
              ∑ q : Fin k × ι₂, M (e p) q * x.ofLp (e.symm q) := rfl
          change (toEuclideanLin (Matrix.reindex e.symm e.symm M) x).ofLp p =
            (U.symm (toEuclideanLin M (U x))).ofLp p
          rw [hR]
          simp only [toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
            Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
          rw [← Equiv.sum_comp e (fun q ↦ M (e p) q * x.ofLp (e.symm q))]
          simp only [e.symm_apply_apply],
      LinearMap.singularValues_linearIsometryEquiv_comp,
      LinearMap.singularValues_comp_linearIsometryEquiv]
  let S := reducedPencil A B C D lam γ; let Sr := Matrix.reindex e.symm e.symm S
  have hS_unit := reducedPencil_isUnit_of_isUnit_diag γ hA hM
  have hrmul (X Y : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) :
      Matrix.reindex e.symm e.symm X * Matrix.reindex e.symm e.symm Y =
        Matrix.reindex e.symm e.symm (X * Y) := by
    ext a b; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm]; exact Equiv.sum_comp e (fun q ↦ X (e a) q * Y q (e b))
  have hSr_unit : IsUnit Sr := by
    obtain ⟨u, hu⟩ := hS_unit; have hu' : (u : Matrix _ _ ℂ) = S := hu
    exact ⟨⟨Sr, Matrix.reindex e.symm e.symm (↑u⁻¹),
      by dsimp only [Sr]; rw [hrmul, ← hu', u.mul_inv]; simp,
      by dsimp only [Sr]; rw [hrmul, ← hu', u.inv_mul]; simp⟩, rfl⟩
  have hSr_inv : Sr⁻¹ = Matrix.reindex e.symm e.symm S⁻¹ := Matrix.inv_eq_right_inv <| by
    rw [hrmul, Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS_unit)]; simp
  let idx_fin : Fin (k * m) :=
    ⟨k - 1, lt_of_lt_of_le (Nat.sub_lt hk zero_lt_one) (Nat.le_mul_of_pos_right k hm_pos)⟩
  have hrev_eq : (idx_fin.rev : ℕ) = k * (m - 1) := by
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    simp only [idx_fin, Fin.rev]; rw [hm', Nat.succ_sub_one, Nat.mul_succ]; omega
  rw [hsv_r S⁻¹ (k - 1), ← hSr_inv, singularValues_inv_fin hSr_unit idx_fin, inv_inv,
    hrev_eq, ← hsv_r S (k * (m - 1))]

private lemma exists_unit_schurBlockDiag_add_smul_one {ε : ℝ} (hε : 0 < ε) :
    ∃ z : ℝ, 0 < z ∧ z < ε ∧
      ∀ i : Fin k, IsUnit (schurBlockDiag A B C (D + (z : ℂ) • 1) lam i) := by
  let P : ℂ[X] := ∏ i : Fin k, (-schurBlockDiag A B C D lam i).charpoly
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun i _ ↦ Matrix.charpoly_monic _
  obtain ⟨w, ⟨z, hz, rfl⟩, hw_not⟩ := ((Set.Ioo_infinite hε).image
    Complex.ofReal_injective.injOn).exists_notMem_finset P.roots.toFinset
  refine ⟨z, hz.1, hz.2, fun i ↦ ?_⟩
  have hi_eval : (-schurBlockDiag A B C D lam i).charpoly.eval (z : ℂ) ≠ 0 := fun h0 ↦ hw_not
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hP_monic.ne_zero).mpr <| by
      rw [Polynomial.IsRoot.def]; dsimp only [P]; rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0))
  have hdet_eq : (schurBlockDiag A B C (D + (z : ℂ) • 1) lam i).det =
      (-schurBlockDiag A B C D lam i).charpoly.eval (z : ℂ) := by
    rw [Matrix.eval_charpoly]; congr 1; ext a b
    by_cases hab : a = b
    · simp [schurBlockDiag_def, Matrix.scalar_apply, hab]; ring
    · simp [schurBlockDiag_def, Matrix.scalar_apply, hab]
  rw [Matrix.isUnit_iff_isUnit_det, hdet_eq, isUnit_iff_ne_zero]; exact hi_eval

open scoped Matrix.Norms.L2Operator in
private lemma shiftedPencilInvBlock_norm_bound (d : ℕ) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∃ B_inv : ℝ, 0 ≤ B_inv ∧ ∀ (γ : Fin k → Fin k → ℂ),
      (∀ a b : Fin k, a < b → b.val - a.val ≤ d → ‖γ a b‖ ≤ B₀) →
      ∀ a b : Fin k, a < b → b.val - a.val ≤ d → ‖shiftedPencilInvBlock A lam γ a b‖ ≤ B_inv := by
  let M_A := ∑ i : Fin k, ‖(A - lam i • (1 : Matrix ι₁ ι₁ ℂ))⁻¹‖
  have hMA_nn : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMA_b (i : Fin k) : ‖(A - lam i • (1 : Matrix ι₁ ι₁ ℂ))⁻¹‖ ≤ M_A :=
    Finset.single_le_sum (fun j _ ↦ norm_nonneg (A - lam j • (1 : Matrix ι₁ ι₁ ℂ))⁻¹)
      (Finset.mem_univ i)
  induction d with
  | zero => refine ⟨0, le_rfl, fun _ _ a b hab hle ↦ by have : a.val < b.val := hab; omega⟩
  | succ d ih =>
      obtain ⟨B_prev, hBp_nn, hBp⟩ := ih
      refine ⟨M_A * ((k : ℝ) * (B₀ * max M_A B_prev)), by positivity, fun γ hγ a b hab hle ↦ ?_⟩
      have hBp' := hBp γ fun x y hxy hxy_d ↦ hγ x y hxy (by omega)
      rw [shiftedPencilInvBlock_of_lt A lam γ hab, norm_neg]
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hMA_b a)
        (norm_sum_le_card_mul _ (by positivity) fun u hu ↦ ?_) (norm_nonneg _) hMA_nn)
      have ⟨hau, hub⟩ := Finset.mem_Ioc.mp hu; have hau' : a.val < u.val := hau; rw [norm_smul]
      refine mul_le_mul (hγ a u hau (by omega)) ?_ (norm_nonneg _) hB₀
      rcases eq_or_lt_of_le hub with rfl | hub_lt
      · rw [shiftedPencilInvBlock_self]; exact (hMA_b u).trans (le_max_left _ _)
      · have hub' : u.val < b.val := hub_lt
        exact (hBp' u b hub_lt (by omega)).trans (le_max_right _ _)

open scoped Matrix.Norms.L2Operator in
private lemma reducedPencil_rem_norm_le (γ : Fin k → Fin k → ℂ) {a b : Fin k} {B₀ B_inv : ℝ}
    (hB₀ : 0 ≤ B₀) (hBinv : 0 ≤ B_inv) (hγ : ∀ u ∈ Finset.Ioo a b, ‖γ a u‖ ≤ B₀)
    (hinv : ∀ u ∈ Finset.Ioo a b, ‖shiftedPencilInvBlock A lam γ u b‖ ≤ B_inv) :
    ‖C * (A - lam a • (1 : Matrix ι₁ ι₁ ℂ))⁻¹ *
        (∑ u ∈ Finset.Ioo a b, γ a u • shiftedPencilInvBlock A lam γ u b) * B‖ ≤
      ‖C‖ * ‖(A - lam a • (1 : Matrix ι₁ ι₁ ℂ))⁻¹‖ * ((k : ℝ) * B₀ * B_inv) * ‖B‖ := by
  have hsum_le :
      ‖∑ u ∈ Finset.Ioo a b, γ a u • shiftedPencilInvBlock A lam γ u b‖ ≤ (k : ℝ) * B₀ * B_inv := by
    rw [mul_assoc]; refine norm_sum_le_card_mul _ (mul_nonneg hB₀ hBinv) fun u hu ↦ ?_
    rw [norm_smul]; exact mul_le_mul (hγ u hu) (hinv u hu) (norm_nonneg _) hB₀
  exact (Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2_opNorm_mul _ _).trans <| mul_le_mul (Matrix.l2_opNorm_mul _ _) hsum_le
      (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (norm_nonneg _)

open scoped Matrix.Norms.L2Operator in
private lemma reducedPencil_block_norm_bound
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (d : ℕ) {B₀ B_inv : ℝ} (hB₀ : 0 ≤ B₀) (hBinv : 0 ≤ B_inv) :
    ∃ B_S : ℝ, 0 ≤ B_S ∧ ∀ (γ : Fin k → Fin k → ℂ),
      (∀ a b : Fin k, a < b → b.val - a.val ≤ d → ‖γ a b‖ ≤ B₀) →
      (∀ a b : Fin k, a < b → b.val - a.val ≤ d → ‖shiftedPencilInvBlock A lam γ a b‖ ≤ B_inv) →
      ∀ a b : Fin k, a < b → b.val - a.val ≤ d → ‖blk (reducedPencil A B C D lam γ) a b‖ ≤ B_S := by
  let M_N := ∑ pq : Fin k × Fin k, ‖schurBlockCoupling A B C lam pq.1 pq.2‖
  let M_A := ∑ i : Fin k, ‖(A - lam i • (1 : Matrix ι₁ ι₁ ℂ))⁻¹‖
  refine ⟨B₀ * M_N + ‖C‖ * M_A * ((k : ℝ) * B₀ * B_inv) * ‖B‖,
    by have : 0 ≤ M_N := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
       have : 0 ≤ M_A := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _; positivity,
    fun γ hγ hinv a b hab hle ↦ ?_⟩
  rw [show blk (reducedPencil A B C D lam γ) a b = γ a b • schurBlockCoupling A B C lam a b +
      C * (A - lam a • (1 : Matrix ι₁ ι₁ ℂ))⁻¹ *
        (∑ u ∈ Finset.Ioo a b, γ a u • shiftedPencilInvBlock A lam γ u b) * B from by
      ext p q; simp only [blk, Matrix.of_apply]
      rw [reducedPencil_block_apply A B C D lam γ hA]; simp [hab.ne, hab]]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul]
    have hN_le : ‖schurBlockCoupling A B C lam a b‖ ≤ M_N := Finset.single_le_sum
      (fun pq _ ↦ norm_nonneg (schurBlockCoupling A B C lam pq.1 pq.2)) (Finset.mem_univ (a, b))
    exact mul_le_mul (hγ a b hab hle) hN_le (norm_nonneg _) hB₀
  · have hA_le : ‖(A - lam a • (1 : Matrix ι₁ ι₁ ℂ))⁻¹‖ ≤ M_A := Finset.single_le_sum
      (fun j _ ↦ norm_nonneg (A - lam j • (1 : Matrix ι₁ ι₁ ℂ))⁻¹) (Finset.mem_univ a)
    have hle' := Nat.le_succ_of_le hle
    exact (reducedPencil_rem_norm_le γ hB₀ hBinv
      (fun u hu ↦ hγ a u (Finset.mem_Ioo.mp hu).1 (mem_Ioo_sub_le hu hle').1)
      (fun u hu ↦ hinv u b (Finset.mem_Ioo.mp hu).2 (mem_Ioo_sub_le hu hle').2)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hA_le (norm_nonneg _)) (by positivity)) (norm_nonneg _))

open scoped Matrix.Norms.L2Operator in
private lemma reducedPencil_inv_block_norm_bound
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i)) (d : ℕ) {B_S : ℝ} (hBS : 0 ≤ B_S) :
    ∃ B_Sinv : ℝ, 0 ≤ B_Sinv ∧ ∀ (γ : Fin k → Fin k → ℂ),
      (∀ a b : Fin k, a < b → b.val - a.val ≤ d → ‖blk (reducedPencil A B C D lam γ) a b‖ ≤ B_S) →
      ∀ a b : Fin k, a < b → b.val - a.val ≤ d →
        ‖blk (reducedPencil A B C D lam γ)⁻¹ a b‖ ≤ B_Sinv := by
  let M_blk := schurBlockDiag A B C D lam; let M_Minv := ∑ i : Fin k, ‖(M_blk i)⁻¹‖
  have hMMinv_nn : 0 ≤ M_Minv := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hMMinv_b (i : Fin k) : ‖(M_blk i)⁻¹‖ ≤ M_Minv := Finset.single_le_sum
    (f := fun j : Fin k ↦ ‖(M_blk j)⁻¹‖) (fun j _ ↦ norm_nonneg (M_blk j)⁻¹) (Finset.mem_univ i)
  induction d with
  | zero => refine ⟨0, le_rfl, fun _ _ a b hab hle ↦ by have : a.val < b.val := hab; omega⟩
  | succ d ih =>
      obtain ⟨B_prev, hBp_nn, hBp⟩ := ih
      refine ⟨M_Minv * ((k : ℝ) * (B_S * max M_Minv B_prev)), by positivity,
        fun γ hS_bnd a b hab hle ↦ ?_⟩
      have hBp' := hBp γ fun x y hxy hxy_d ↦ hS_bnd x y hxy (by omega)
      rw [blk_reducedPencil_inv_eq γ hA hM hab, norm_neg]
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hMMinv_b a)
        (norm_sum_le_card_mul _ (by positivity) fun c hc ↦ ?_) (norm_nonneg _) hMMinv_nn)
      have ⟨hac, hcb⟩ := Finset.mem_Ioc.mp hc; have hac' : a.val < c.val := hac
      refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hS_bnd a c hac (by omega)) ?_
        (norm_nonneg _) hBS)
      rcases eq_or_lt_of_le hcb with rfl | hcb_lt
      · rw [reducedPencil_inv_diag_eq γ hA hM c]; exact (hMMinv_b c).trans (le_max_left _ _)
      · have hcb' : c.val < b.val :=
        hcb_lt; exact (hBp' c b hcb_lt (by omega)).trans (le_max_right _ _)

private lemma exists_isometry_singularValue_lower_of_rank_le (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card ι₂) (K : Matrix ι₂ ι₂ ℂ) (hkK : k ≤ K.rank) :
    0 < (toEuclideanLin K).singularValues (k - 1) ∧
      ∃ P : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ ι₂,
        ∀ x : EuclideanSpace ℂ (Fin k),
          (toEuclideanLin K).singularValues (k - 1) * ‖x‖ ≤ ‖(toEuclideanLin K) (P x)‖ := by
  let m := Fintype.card ι₂; let L := toEuclideanLin K; let c₀ : ℝ := L.singularValues (k - 1)
  have hc₀_pos : 0 < c₀ := lt_of_le_of_ne (L.singularValues_nonneg _) fun h0 ↦ by
    have hle := (LinearMap.singularValues_eq_zero_iff_le_finrank_range L).mp h0.symm
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin] at hle; omega
  let e' := (EuclideanSpace.basisFun ι₂ ℂ).reindex (Fintype.equivFin ι₂)
  obtain ⟨U, V, hL⟩ := L.exists_linearIsometryEquiv_eq_comp_toLin_diagonal_comp e'
  let pad : EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin m) :=
    { toFun := fun x ↦ toLp 2 fun r : Fin m ↦ if hr : r.val < k then x ⟨r.val, hr⟩ else 0
      map_add' := fun _ _ ↦ by ext r; by_cases hr : r.val < k <;> simp [hr]
      map_smul' := fun _ _ ↦ by ext r; by_cases hr : r.val < k <;> simp [hr]
      norm_map' := fun x ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        simp only [EuclideanSpace.norm_sq_eq]
        rw [← Finset.sum_subset (s₁ := Finset.image (Fin.castLE hkm) Finset.univ)
          (Finset.subset_univ _) (fun r _ hr ↦ by
            have hnot : ¬ r.val < k := fun h ↦ hr (Finset.mem_image.mpr
              ⟨⟨r.val, h⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            simp [hnot]),
          Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hkm hab)]
        exact Finset.sum_congr rfl fun s _ ↦ by simp }
  let P_top := V.symm.toLinearIsometry.comp (e'.repr.symm.toLinearIsometry.comp pad)
  refine ⟨hc₀_pos, P_top, fun x ↦ (sq_le_sq₀ (mul_nonneg hc₀_pos.le (norm_nonneg _))
    (norm_nonneg _)).mp ?_⟩
  have hLy : ‖L (P_top x)‖ = ‖Matrix.toLin e'.toBasis e'.toBasis
      (Matrix.diagonal fun r : Fin m ↦ (L.singularValues r : ℂ)) (V (P_top x))‖ := by
    rw [show L (P_top x) = U (Matrix.toLin e'.toBasis e'.toBasis
      (Matrix.diagonal fun r : Fin m ↦ (L.singularValues r : ℂ)) (V (P_top x))) from by
      nth_rw 1 [hL]; rfl, U.norm_map]
  have hrep : e'.repr (V (P_top x)) = pad x := by
    change e'.repr (V (V.symm (e'.repr.symm (pad x)))) = pad x
    rw [V.apply_symm_apply, e'.repr.apply_symm_apply]
  rw [mul_pow, ← pad.norm_map x, hLy, LinearMap.sq_norm_apply_eq_sum_of_eigenbasis _ e'
    (fun r ↦ Matrix.toLin_diagonal_apply_self e' _ r) (V (P_top x)), hrep,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun r _ ↦ ?_
  by_cases hr : r.val < k
  · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (L.singularValues_nonneg r)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hc₀_pos.le (L.singularValues_antitone (by omega)) 2) (sq_nonneg _)
  · simp [pad, hr]

private lemma le_singularValues_of_subspace (hk : 1 ≤ k) (hkm : k ≤ Fintype.card ι₂)
    (M : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ)
    (V₀ : Submodule ℂ (EuclideanSpace ℂ (Fin k × ι₂))) (hV₀ : k ≤ finrank ℂ V₀)
    {α : ℝ} (hnorm : ∀ z ∈ V₀, α * ‖z‖ ≤ ‖M.toEuclideanLin z‖) :
    α ≤ (toEuclideanLin M).singularValues (k - 1) := by
  by_cases hpos : 0 ≤ α
  · let N := Fintype.card (Fin k × ι₂)
    have hN : finrank ℂ (EuclideanSpace ℂ (Fin k × ι₂)) = N := finrank_euclideanSpace
    have hk_lt_N : k - 1 < N := by
      have : N = k * Fintype.card ι₂ := by simp [N, Fintype.card_prod, Fintype.card_fin]
      rw [this]; exact lt_of_lt_of_le (Nat.sub_lt hk zero_lt_one)
        (Nat.le_mul_of_pos_right k (lt_of_lt_of_le hk hkm))
    let G := LinearMap.adjoint (toEuclideanLin M) ∘ₗ toEuclideanLin M
    have hG_symm : G.IsSymmetric := (toEuclideanLin M).isSymmetric_adjoint_comp_self
    obtain ⟨z, hz_V₀, hz_norm, hz_le⟩ :=
      hG_symm.exists_unit_vector_re_inner_le_eigenvalue_of_le_finrank hN ⟨k - 1, hk_lt_N⟩ V₀
        (by rw [show (⟨k - 1, hk_lt_N⟩ : Fin N).val + 1 = k by simp; omega]; exact hV₀)
    have h1 := hnorm z hz_V₀; rw [hz_norm, mul_one] at h1
    exact (sq_le_sq₀ hpos (LinearMap.singularValues_nonneg _ _)).mp <| by
      calc α ^ 2 ≤ ‖M.toEuclideanLin z‖ ^ 2 := pow_le_pow_left₀ hpos h1 2
        _ = RCLike.re ⟪G z, z⟫_ℂ := by
            dsimp only [G]; rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left,
              inner_self_eq_norm_sq]
        _ ≤ hG_symm.eigenvalues hN ⟨k - 1, hk_lt_N⟩ := hz_le
        _ = ((toEuclideanLin M).singularValues (k - 1)) ^ 2 :=
            ((toEuclideanLin M).sq_singularValues_fin hN ⟨k - 1, hk_lt_N⟩).symm
  · push Not at hpos; exact hpos.le.trans (LinearMap.singularValues_nonneg _ _)

private def blockSliceEmb (j₀ : Fin k) :
    EuclideanSpace ℂ ι₂ →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin k × ι₂) :=
  { toFun := fun y ↦ toLp 2 fun p : Fin k × ι₂ ↦ if p.1 = j₀ then y p.2 else 0
    map_add' := fun _ _ ↦ by ext ⟨j, s⟩; by_cases hj : j = j₀ <;> simp [hj]
    map_smul' := fun _ _ ↦ by ext ⟨j, s⟩; by_cases hj : j = j₀ <;> simp [hj]
    norm_map' := fun y ↦ (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
      simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
        (fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀)]
      exact Finset.sum_congr rfl fun s _ ↦ by simp }

private lemma norm_blk_toEuclideanLin_le_blockSliceEmb
    (M : Matrix (Fin k × ι₂) (Fin k × ι₂) ℂ) (i₀ j₀ : Fin k) (y : EuclideanSpace ℂ ι₂) :
    ‖(blk M i₀ j₀).toEuclideanLin y‖ ≤ ‖M.toEuclideanLin (blockSliceEmb j₀ y)‖ := by
  have hrow (p : ι₂) : (M.toEuclideanLin (blockSliceEmb j₀ y)) (i₀, p) =
      ((blk M i₀ j₀).toEuclideanLin y) p := by
    simp only [toEuclideanLin, toLpLin_apply, mulVec, dotProduct, Fintype.sum_prod_type,
      blockSliceEmb, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, blk, Matrix.of_apply]
    rw [Finset.sum_eq_single j₀ (fun j _ hj ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [hj])
      (fun hj₀ ↦ absurd (Finset.mem_univ j₀) hj₀)]; simp
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
    Finset.sum_congr rfl fun p _ ↦ by rw [← hrow p]]
  exact Finset.single_le_sum
    (f := fun j : Fin k ↦ ∑ p : ι₂, ‖(M.toEuclideanLin (blockSliceEmb j₀ y)).ofLp (j, p)‖ ^ 2)
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i₀)

open scoped Matrix.Norms.L2Operator in
private lemma coercive_reducedPencil_of_isUnit_diag (hk : 1 ≤ k) (hkm : k ≤ Fintype.card ι₂)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hM : ∀ i : Fin k, IsUnit (schurBlockDiag A B C D lam i))
    (hN : ∀ i j : Fin k, i < j → k ≤ (schurBlockCoupling A B C lam i j).rank)
    {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, ∀ γ : Fin k → Fin k → ℂ, (∀ i j : Fin k, ¬ i < j → γ i j = 0) →
      R ≤ ‖γ‖ → (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues
        (k * (Fintype.card ι₂ - 1)) < c := by
  let f : (Fin k → Fin k → ℂ) → ℝ := fun γ ↦
    (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1))
  let M_blk := schurBlockDiag A B C D lam
  by_contra hnot; push Not at hnot
  choose γ hγ_tri hγ_norm hγ_ge using fun n : ℕ ↦ hnot (n : ℝ)
  have hbdd_deg : ∀ d : ℕ, ∀ a b : Fin k, a < b → b.val - a.val ≤ d →
      ∃ B : ℝ, ∀ n : ℕ, ‖γ n a b‖ ≤ B := by
    intro d; induction d with
    | zero => intro a b hab hle; have : a.val < b.val := hab; omega
    | succ d ih =>
        intro i₀ j₀ hi₀j₀ hdist
        rcases Nat.of_le_succ hdist with hle_d | heq_d
        · exact ih i₀ j₀ hi₀j₀ hle_d
        · by_contra hnot_bdd; push Not at hnot_bdd
          let φ (r : ℕ) : ℕ := (hnot_bdd (r : ℝ)).choose
          have hφ_bound (r : ℕ) : (r : ℝ) < ‖γ (φ r) i₀ j₀‖ := (hnot_bdd (r : ℝ)).choose_spec
          let γ' (r : ℕ) := γ (φ r)
          let B_p (p : Fin k × Fin k) : ℝ := max 0
            (if hp : p.1 < p.2 ∧ p.2.val - p.1.val ≤ d then (ih p.1 p.2 hp.1 hp.2).choose else 0)
          let B₀ := ∑ p : Fin k × Fin k, B_p p
          have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
          have hB₀ (r : ℕ) (a b : Fin k) (hab : a < b) (hle : b.val - a.val ≤ d) :
              ‖γ' r a b‖ ≤ B₀ :=
            (le_trans (by have hd : a < b ∧ b.val - a.val ≤ d := ⟨hab, hle⟩
                          simpa [B_p, hd] using (ih a b hab hle).choose_spec (φ r))
              (le_max_right _ _)).trans (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _)
                (Finset.mem_univ (a, b)))
          obtain ⟨B_inv, hBinv_nn, hBinv⟩ := shiftedPencilInvBlock_norm_bound (A := A) (lam :=
            lam) d hB₀_nn
          obtain ⟨B_S, hBS_nn, hBS⟩ :=
            reducedPencil_block_norm_bound (B := B) (C := C) (D := D) hA d hB₀_nn hBinv_nn
          obtain ⟨B_Sinv, hBSinv_nn, hBSinv⟩ := reducedPencil_inv_block_norm_bound hA hM d hBS_nn
          let K_unit : Matrix ι₂ ι₂ ℂ :=
            -((M_blk i₀)⁻¹ * schurBlockCoupling A B C lam i₀ j₀ * (M_blk j₀)⁻¹)
          have hk_K : k ≤ K_unit.rank := (hN i₀ j₀ hi₀j₀).trans <| by
            have hdi := (Matrix.isUnit_iff_isUnit_det (M_blk i₀)).mp (hM i₀)
            have hdj := (Matrix.isUnit_iff_isUnit_det (M_blk j₀)).mp (hM j₀)
            rw [show schurBlockCoupling A B C lam i₀ j₀ = (-M_blk i₀) * (K_unit * M_blk j₀) from by
              dsimp only [K_unit]; simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
              rw [Matrix.nonsing_inv_mul _ hdj, Matrix.mul_one, ← Matrix.mul_assoc,
                Matrix.mul_nonsing_inv _ hdi, Matrix.one_mul]]
            exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)
          obtain ⟨hc₀_pos, P_top, hP_lower⟩ :=
            exists_isometry_singularValue_lower_of_rank_le hk hkm K_unit hk_K
          let c₀ := (toEuclideanLin K_unit).singularValues (k - 1)
          let M_Minv := ∑ i : Fin k, ‖(M_blk i)⁻¹‖
          have hMMinv_nn : 0 ≤ M_Minv := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
          have hMMinv_b (i : Fin k) : ‖(M_blk i)⁻¹‖ ≤ M_Minv :=
            Finset.single_le_sum (f := fun j : Fin k ↦ ‖(M_blk j)⁻¹‖)
              (fun j _ ↦ norm_nonneg (M_blk j)⁻¹) (Finset.mem_univ i)
          let B_rem :=
            ‖C‖ * ‖(A - lam i₀ • (1 : Matrix ι₁ ι₁ ℂ))⁻¹‖ * ((k : ℝ) * B₀ * B_inv) * ‖B‖
          let B_E := M_Minv * (B_rem * M_Minv + (k : ℝ) * B_S * B_Sinv)
          have hE_bound (r : ℕ) :
              ‖blk (reducedPencil A B C D lam (γ' r))⁻¹ i₀ j₀ - (γ' r i₀ j₀) • K_unit‖ ≤ B_E := by
            let S := reducedPencil A B C D lam (γ' r)
            let R_blk := C * (A - lam i₀ • (1 : Matrix ι₁ ι₁ ℂ))⁻¹ *
              (∑ u ∈ Finset.Ioo i₀ j₀, γ' r i₀ u • shiftedPencilInvBlock A lam (γ' r) u j₀) * B
            have hR_le : ‖R_blk‖ ≤ B_rem := reducedPencil_rem_norm_le (γ' r) hB₀_nn hBinv_nn
              (fun u hu ↦ hB₀ r i₀ u (Finset.mem_Ioo.mp hu).1 (mem_Ioo_sub_le hu heq_d.le).1)
              (fun u hu ↦ hBinv (γ' r) (hB₀ r) u j₀ (Finset.mem_Ioo.mp hu).2
                (mem_Ioo_sub_le hu heq_d.le).2)
            let mid := ∑ c ∈ Finset.Ioo i₀ j₀, blk S i₀ c * blk S⁻¹ c j₀
            have hmid_le : ‖mid‖ ≤ (k : ℝ) * B_S * B_Sinv := by
              rw [mul_assoc]; exact norm_sum_le_card_mul _ (mul_nonneg hBS_nn hBSinv_nn) fun c hc ↦
                (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul
                  (hBS (γ' r) (hB₀ r) (hBinv (γ' r) (hB₀ r)) i₀ c (Finset.mem_Ioo.mp hc).1
                    (mem_Ioo_sub_le hc heq_d.le).1)
                  (hBSinv (γ' r) (hBS (γ' r) (hB₀ r) (hBinv (γ' r) (hB₀ r))) c j₀
                    (Finset.mem_Ioo.mp hc).2 (mem_Ioo_sub_le hc heq_d.le).2)
                  (norm_nonneg _) hBS_nn)
            have hdiff_eq : blk S⁻¹ i₀ j₀ - (γ' r i₀ j₀) • K_unit =
                -((M_blk i₀)⁻¹ * (R_blk * (M_blk j₀)⁻¹ + mid)) := by
              have hs := blk_reducedPencil_inv_eq (γ' r) hA hM hi₀j₀
              rw [finset_Ioc_eq_insert_Ioo hi₀j₀, Finset.sum_insert
                  (fun h ↦ (Finset.mem_Ioo.mp h).2.false),
                reducedPencil_inv_diag_eq (γ' r) hA hM j₀,
                show blk S i₀ j₀ = (γ' r i₀ j₀) • schurBlockCoupling A B C lam i₀ j₀ + R_blk from
                  by ext p q; simp only [blk, Matrix.of_apply, S]
                     rw [reducedPencil_block_apply A B C D lam (γ' r) hA]
                     simp [hi₀j₀.ne, hi₀j₀, R_blk],
                Matrix.add_mul, add_assoc, Matrix.mul_add, neg_add] at hs
              rw [hs, sub_eq_add_neg]; dsimp only [K_unit, M_blk]
              rw [smul_neg, neg_neg, Matrix.smul_mul, Matrix.mul_smul]
              simp only [Matrix.mul_assoc]; abel
            rw [hdiff_eq, norm_neg]
            exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (hMMinv_b i₀)
              ((norm_add_le _ _).trans (add_le_add ((Matrix.l2_opNorm_mul _ _).trans
                (mul_le_mul hR_le (hMMinv_b j₀) (norm_nonneg _)
                  (by dsimp only [B_rem]; positivity))) hmid_le)) (norm_nonneg _) hMMinv_nn)
          let W_emb := (blockSliceEmb (ι₂ := ι₂) j₀).comp P_top
          let V₀ : Submodule ℂ (EuclideanSpace ℂ (Fin k × ι₂)) := LinearMap.range W_emb.toLinearMap
          have hV₀_dim : k ≤ finrank ℂ V₀ := by
            rw [W_emb.toLinearMap.finrank_range_of_inj W_emb.injective, finrank_euclideanSpace_fin]
          have hbound_r (r : ℕ) : c₀ * (r : ℝ) - B_E ≤
              (toEuclideanLin (reducedPencil A B C D lam (γ' r))⁻¹).singularValues (k - 1) := by
            let S := reducedPencil A B C D lam (γ' r)
            let E_r := blk S⁻¹ i₀ j₀ - (γ' r i₀ j₀) • K_unit
            refine le_singularValues_of_subspace hk hkm S⁻¹ V₀ hV₀_dim ?_
            rintro _ ⟨x, rfl⟩; let y := P_top x
            change (c₀ * (r : ℝ) - B_E) * ‖blockSliceEmb j₀ y‖ ≤
              ‖S⁻¹.toEuclideanLin (blockSliceEmb j₀ y)‖
            rw [(blockSliceEmb j₀).norm_map]
            have h1 : (c₀ * (r : ℝ)) * ‖y‖ ≤ ‖(γ' r i₀ j₀) • K_unit.toEuclideanLin y‖ := by
              rw [norm_smul, mul_comm c₀, mul_assoc]
              exact mul_le_mul (hφ_bound r).le
                (by dsimp only [y]; rw [P_top.norm_map]; exact hP_lower x)
                (by positivity) (norm_nonneg _)
            have h2 : ‖E_r.toEuclideanLin y‖ ≤ B_E * ‖y‖ :=
              (E_r.l2_opNorm_mulVec y).trans
                (mul_le_mul_of_nonneg_right (hE_bound r) (norm_nonneg _))
            have htri := norm_add_le ((blk S⁻¹ i₀ j₀).toEuclideanLin y) (-E_r.toEuclideanLin y)
            rw [show (blk S⁻¹ i₀ j₀).toEuclideanLin y + -E_r.toEuclideanLin y =
                (γ' r i₀ j₀) • K_unit.toEuclideanLin y from by
                rw [show blk S⁻¹ i₀ j₀ = (γ' r i₀ j₀) • K_unit + E_r by simp [E_r], map_add,
                  map_smul, LinearMap.add_apply, LinearMap.smul_apply, add_neg_cancel_right],
              norm_neg] at htri
            calc (c₀ * (r : ℝ) - B_E) * ‖y‖ = (c₀ * (r : ℝ)) * ‖y‖ - B_E * ‖y‖ := sub_mul _ _ _
              _ ≤ ‖(blk S⁻¹ i₀ j₀).toEuclideanLin y‖ := by linarith only [h1, h2, htri]
              _ ≤ ‖S⁻¹.toEuclideanLin (blockSliceEmb j₀ y)‖ :=
                  norm_blk_toEuclideanLin_le_blockSliceEmb S⁻¹ i₀ j₀ y
          have htend_sub : Tendsto (fun r : ℕ ↦ f (γ' r)) atTop (𝓝 0) := by
            rw [show (fun r : ℕ ↦ f (γ' r)) = fun r : ℕ ↦
                ((toEuclideanLin (reducedPencil A B C D lam (γ' r))⁻¹).singularValues (k -
                  1))⁻¹ from
              funext fun r ↦ singularValues_reducedPencil_eq_inv hk hkm (γ' r) hA hM]
            exact tendsto_inv_atTop_zero.comp (tendsto_atTop_mono hbound_r
              ((tendsto_natCast_atTop_atTop.const_mul_atTop hc₀_pos).atTop_add tendsto_const_nhds))
          obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp
            ((Metric.tendsto_nhds.mp htend_sub c hc).mono fun r hr ↦ by
              rwa [Real.dist_eq, sub_zero,
                abs_of_nonneg (LinearMap.singularValues_nonneg _ _)] at hr)
          linarith [hr₀ r₀ le_rfl, hγ_ge (φ r₀)]
  choose B_all hB_all using (fun p : Fin k × Fin k ↦ by
    by_cases hab : p.1 < p.2
    · exact hbdd_deg (p.2.val - p.1.val) p.1 p.2 hab le_rfl
    · exact ⟨0, fun n ↦ by simp [hγ_tri n p.1 p.2 (not_lt.mp hab)]⟩ :
    ∀ p : Fin k × Fin k, ∃ B : ℝ, ∀ n : ℕ, ‖γ n p.1 p.2‖ ≤ B)
  let B_sup := ∑ p : Fin k × Fin k, max 0 (B_all p)
  have hB_sup_nn : 0 ≤ B_sup := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hnorm_bdd (n : ℕ) : ‖γ n‖ ≤ B_sup := by
    rw [pi_norm_le_iff_of_nonneg hB_sup_nn]; intro i
    rw [pi_norm_le_iff_of_nonneg hB_sup_nn]; intro j
    exact (hB_all (i, j) n).trans ((le_max_right 0 _).trans
      (Finset.single_le_sum (fun _ _ ↦ le_max_left _ _) (Finset.mem_univ (i, j))))
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt B_sup; linarith [hγ_norm n₀, hnorm_bdd n₀]

end DecayHelpers

open scoped Matrix.Norms.L2Operator in
/-- **Repaired Lemma 3.3:** For `1 ≤ k ≤ Fintype.card ι₂`, assuming only
invertibility of `A - lam i • 1` and `k ≤ (schurBlockCoupling A B C lam i j).rank` for `i < j`,
`(toEuclideanLin (reducedPencil A B C D lam γ)).singularValues (k * (Fintype.card ι₂ - 1)) → 0`
as the strictly upper-triangular entries `(fun γ i j ↦ if i < j then γ i j else 0)` leave every
bounded set. -/
theorem tendsto_singularValues_reducedPencil_zero {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hN : ∀ i j : Fin k, i < j → k ≤ (schurBlockCoupling A B C lam i j).rank) :
    Tendsto
      (fun γ : Fin k → Fin k → ℂ ↦
        (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues
          (k * (Fintype.card ι₂ - 1)))
      (Filter.comap (fun γ i j ↦ if i < j then γ i j else 0)
        (Bornology.cobounded (Fin k → Fin k → ℂ)))
      (𝓝 0) := by
  let proj : (Fin k → Fin k → ℂ) → (Fin k → Fin k → ℂ) := fun γ i j ↦ if i < j then γ i j else 0
  let idx := k * (Fintype.card ι₂ - 1)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨z, hz_pos, hz_lt, hM⟩ :=
    exists_unit_schurBlockDiag_add_smul_one (A := A) (B := B) (C := C) (D := D) (lam := lam)
      (half_pos hε)
  obtain ⟨R, hR⟩ := coercive_reducedPencil_of_isUnit_diag hk hkm hA hM hN (half_pos hε)
  have h_ev : ∀ᶠ y in Bornology.cobounded (Fin k → Fin k → ℂ), R ≤ ‖y‖ := by
    simpa [dist_zero_right] using (Metric.tendsto_dist_right_cobounded_atTop
      (0 : Fin k → Fin k → ℂ)).eventually_ge_atTop R
  refine (tendsto_comap.eventually h_ev).mono fun γ hRγ ↦ ?_
  have hS_Dz_lt :
      (toEuclideanLin (reducedPencil A B C (D +
        (z : ℂ) • 1) lam γ)).singularValues idx < ε / 2 := by
    rw [← reducedPencil_congr_upper A B C (D + (z : ℂ) • 1) lam hA (γ₁ := proj γ) (γ₂ := γ)
      fun i j hij ↦ by simp [proj, hij]]
    exact hR (proj γ) (fun i j hnot ↦ by simp [proj, hnot]) hRγ
  have hweyl := LinearMap.abs_singularValues_sub_singularValues_le
    (toEuclideanLin (reducedPencil A B C D lam γ))
    (toEuclideanLin (reducedPencil A B C (D + (z : ℂ) • 1) lam γ)) idx
  have hdiff : reducedPencil A B C (D + (z : ℂ) • 1) lam γ - reducedPencil A B C D lam γ =
      (1 : Matrix (Fin k) (Fin k) ℂ) ⊗ₖ ((z : ℂ) • (1 : Matrix ι₂ ι₂ ℂ)) := by
    rw [reducedPencil_eq_sub_of_isUnit A B C (D + (z : ℂ) • 1) lam γ hA,
      reducedPencil_eq_sub_of_isUnit A B C D lam γ hA, sub_sub_sub_cancel_right,
      shiftedPencil_sub_shiftedPencil_left, add_sub_cancel_left]
  have h1_norm : ‖(1 : Matrix ι₂ ι₂ ℂ)‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    change ‖(toEuclideanLin (1 : Matrix ι₂ ι₂ ℂ)) x‖ ≤ 1 * ‖x‖
    rw [show (toEuclideanLin (1 : Matrix ι₂ ι₂ ℂ)) x = x by ext p; simp [toEuclideanLin], one_mul]
  have hclm : ‖LinearMap.toContinuousLinearMap (toEuclideanLin (reducedPencil A B C D lam γ) -
      toEuclideanLin (reducedPencil A B C (D + (z : ℂ) • 1) lam γ))‖ ≤ z := by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have hnorm_eq : ‖LinearMap.toContinuousLinearMap (toEuclideanLin
        (reducedPencil A B C D lam γ - reducedPencil A B C (D + (z : ℂ) • 1) lam γ))‖ =
        ‖reducedPencil A B C D lam γ - reducedPencil A B C (D + (z : ℂ) • 1) lam γ‖ :=
      (Matrix.l2_opNorm_def _).symm
    rw [← map_sub, hnorm_eq, norm_sub_rev, hdiff, l2_opNorm_one_kronecker,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hz_pos]
    simpa using mul_le_mul_of_nonneg_left h1_norm hz_pos.le
  have hlt : (toEuclideanLin (reducedPencil A B C D lam γ)).singularValues idx < ε := by
    linarith [(abs_le.mp (hweyl.trans hclm)).2]
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (LinearMap.singularValues_nonneg _ _)]

/-- **Ray specialization of Lemma 3.3:** For `1 ≤ k ≤ Fintype.card ι₂`, if
`A - lam i • 1` is invertible for every `i` and `k ≤ (schurBlockCoupling A B C lam i j).rank` for
all `i < j`, then along every nonzero upper-triangular ray `(t : ℂ) • γ₀`
(`∃ i j, i < j ∧ γ₀ i j ≠ 0`),
`(toEuclideanLin (reducedPencil A B C D lam ((t : ℂ) • γ₀))).singularValues
  (k * (Fintype.card ι₂ - 1)) → 0` as `t → ∞`. -/
theorem tendsto_singularValues_reducedPencil_ray_zero {k : ℕ} (hk : 1 ≤ k)
    (hkm : k ≤ Fintype.card ι₂) (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₁ ι₂ ℂ)
    (C : Matrix ι₂ ι₁ ℂ) (D : Matrix ι₂ ι₂ ℂ) (lam : Fin k → ℂ) (γ₀ : Fin k → Fin k → ℂ)
    (hA : ∀ i : Fin k, IsUnit (A - lam i • (1 : Matrix ι₁ ι₁ ℂ)))
    (hN : ∀ i j : Fin k, i < j → k ≤ (schurBlockCoupling A B C lam i j).rank)
    (hγ₀ : ∃ i j : Fin k, i < j ∧ γ₀ i j ≠ 0) :
    Tendsto
      (fun t : ℝ ↦
        (toEuclideanLin (reducedPencil A B C D lam ((t : ℂ) • γ₀))).singularValues
          (k * (Fintype.card ι₂ - 1)))
      atTop (𝓝 0) := by
  let proj : (Fin k → Fin k → ℂ) → (Fin k → Fin k → ℂ) := fun γ i j ↦ if i < j then γ i j else 0
  have hproj_ne : proj γ₀ ≠ 0 := by
    obtain ⟨i, j, hij, hne⟩ := hγ₀
    intro h0; exact hne (by simpa [proj, hij] using congrFun (congrFun h0 i) j)
  have htend : Tendsto (fun t : ℝ ↦ (t : ℂ) • γ₀) atTop
      (Filter.comap proj (Bornology.cobounded (Fin k → Fin k → ℂ))) := by
    rw [tendsto_comap_iff, ← Metric.tendsto_dist_right_atTop_iff 0,
      show (fun x : ℝ ↦ dist ((proj ∘ fun t : ℝ ↦ (t : ℂ) • γ₀) x) 0) =
          fun t : ℝ ↦ |t| * ‖proj γ₀‖ from
        funext fun t ↦ by
          have hsm : proj ((t : ℂ) • γ₀) = (t : ℂ) • proj γ₀ := by
            ext i j; by_cases hij : i < j <;> simp [proj, hij]
          rw [Function.comp_apply, hsm, dist_zero_right, norm_smul, Complex.norm_real,
            Real.norm_eq_abs]]
    exact tendsto_abs_atTop_atTop.atTop_mul_const (norm_pos_iff.mpr hproj_ne)
  exact (tendsto_singularValues_reducedPencil_zero hk hkm A B C D lam hA hN).comp htend

end UpperBoundAndDecay

end Papers.arxiv_2510_18486
