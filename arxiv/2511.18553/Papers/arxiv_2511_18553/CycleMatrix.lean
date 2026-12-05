module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya, Hemant Tyagi, "Matching
   correlated VAR time series", arXiv:2511.18553, https://arxiv.org/abs/2511.18553. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ernesto Araya and Hemant Tyagi,
"Matching correlated VAR time series", arXiv:2511.18553 (staged 2026-06-14 source),
https://arxiv.org/abs/2511.18553. Original paper copyright (c) 2026 Ernesto Araya and
Hemant Tyagi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of the CC BY 4.0 legal code at
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv-2511.18553/README.md.
-/

public import PaperLib.Analysis.Matrix.PseudoDeterminant
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2511_18553.Defs

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.PosSemidef.Determinant
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Cycle Matrices and Cycle Graph Laplacians for VAR(1) Augmenting Cycles

Block-matrix and cycle-Laplacian infrastructure for augmenting `t`-cycles under `VAR(1)`/`CVAR(1)`.

## Main declarations

* `Papers.«arxiv-2511.18553».cycleBlockVec`, `Papers.«arxiv-2511.18553».cycleEdgeB`,
  `Papers.«arxiv-2511.18553».trajBlockVec`: block vectors `P_r(A)`, edge matrices `B(α, β)`, and
  the `varTrajectory` quadratic bridge.
* `Papers.«arxiv-2511.18553».cycleNext`, `Papers.«arxiv-2511.18553».cyclePrev`,
  `Papers.«arxiv-2511.18553».cycleAlpha`, `Papers.«arxiv-2511.18553».cycleBeta`:
  cyclic indexing helpers.
* `Papers.«arxiv-2511.18553».cycleP`, `Papers.«arxiv-2511.18553».rank_cycleP`,
  `Papers.«arxiv-2511.18553».posDef_transpose_cycleP_mul_cycleP`:
  cycle block matrix `P`, rank `t * d`, and positive definiteness of `Pᵀ P`.
* `Papers.«arxiv-2511.18553».cycleIncidence`, `Papers.«arxiv-2511.18553».cycleLaplacian`,
  `Papers.«arxiv-2511.18553».posSemidef_cycleLaplacian`,
  `Papers.«arxiv-2511.18553».rank_cycleLaplacian`,
  `Papers.«arxiv-2511.18553».spectralPseudoDet_cycleLaplacian_eq_sq`,
  `Papers.«arxiv-2511.18553».spectralPseudoDet_cycleLaplacian_kronecker_one`:
  directed cycle incidence `D`, Laplacian `L_{C_t} = D Dᵀ`, rank `t - 1`, and pseudo-determinants
  `t^2` and `t^(2d)`.
* `Papers.«arxiv-2511.18553».cycleMatrixL`,
  `Papers.«arxiv-2511.18553».cycleMatrixL_eq_cycleP_mul_kronecker`,
  `Papers.«arxiv-2511.18553».posSemidef_cycleMatrixL`,
  `Papers.«arxiv-2511.18553».rank_cycleMatrixL`,
  `Papers.«arxiv-2511.18553».sum_norm_sq_varTrajectory_sub_eq_dotProduct_cycleMatrixL`:
  cycle Gram matrix `L`, factorization `P (L_{C_t} ⊗ I_d) Pᵀ`, positivity, rank `(t - 1) * d`,
  and `∑_k ‖y_k‖₂² = z ⬝ᵥ (L *ᵥ z)`.

## Source correspondence

* `analysis.tex`:
  * Section `\label{subsec:analsysis_LA_gen_cycle}` (`177-202`): `cycleAlpha`, `cycleBeta`,
    `cycleEdgeB`, `cycleMatrixL`.
  * Section `\label{subsec:proof_Prop_tcycles}` (`588-615`): `transpose_cycleEdgeB_block`,
    `transpose_cycleEdgeB_mulVec_eq_varTrajectory_sub_of_le`,
    `sum_norm_sq_varTrajectory_sub_eq_dotProduct_cycleMatrixL`.
  * Section `\label{subsec:proof_prop_det_bound}` (`626-677`, `738-803`): `cycleBlockVec`,
    `cycleP`, `cycleIncidence`, `cycleLaplacian`, `cycleMatrixL_eq_cycleP_mul_kronecker`,
    `rank_cycleP`, `rank_cycleMatrixL`, `pseudoDet_cycleLaplacian_eq_sq`,
    `pseudoDet_cycleLaplacian_kronecker_one`.

-/

@[expose] public section

open scoped Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2511_18553

/-! ### 1. Block column vectors `P_r(A)` and edge matrices `B(α, β)` -/

section BlockVectors

/-- Block column matrix `P_r(A) ∈ ℝ^{(m d) × d}` stacking `A^(r-1-b)` for `b < r`. -/
def cycleBlockVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m r : ℕ) :
    Matrix (Fin m × Fin d) (Fin d) ℝ :=
  Matrix.of fun p v ↦ if (p.1 : ℕ) < r then (A ^ (r - 1 - (p.1 : ℕ))) p.2 v else 0

lemma cycleBlockVec_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m r : ℕ) :
    cycleBlockVec A m r =
      Matrix.of fun p v ↦ if (p.1 : ℕ) < r then (A ^ (r - 1 - (p.1 : ℕ))) p.2 v else 0 := rfl

@[simp, grind =]
lemma cycleBlockVec_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m r : ℕ)
    (p : Fin m × Fin d) (v : Fin d) :
    cycleBlockVec A m r p v = if (p.1 : ℕ) < r then (A ^ (r - 1 - (p.1 : ℕ))) p.2 v else 0 := rfl

@[simp] lemma cycleBlockVec_zero_right {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) :
    cycleBlockVec A m 0 = 0 := by ext p v; simp

lemma cycleBlockVec_transpose_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m r : ℕ)
    (b : Fin m) (u v : Fin d) :
    cycleBlockVec Aᵀ m r (b, u) v =
      if (b : ℕ) < r then (A ^ (r - 1 - (b : ℕ))) v u else 0 := by
  simp only [cycleBlockVec_apply, ← Matrix.transpose_pow, Matrix.transpose_apply]

/-- Block-by-block formula for `(cycleBlockVec A m r₁)ᵀ * cycleBlockVec A m r₂`. -/
theorem transpose_cycleBlockVec_mul_cycleBlockVec {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (m r₁ r₂ : ℕ) :
    (cycleBlockVec A m r₁)ᵀ * cycleBlockVec A m r₂ =
      ∑ b ∈ Finset.univ.filter (fun b : Fin m ↦ (b : ℕ) < min r₁ r₂),
        (A ^ (r₁ - 1 - (b : ℕ)))ᵀ * A ^ (r₂ - 1 - (b : ℕ)) := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.transpose_apply, cycleBlockVec_apply, Fintype.sum_prod_type,
    Matrix.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h1 : (b : ℕ) < r₁ <;> by_cases h2 : (b : ℕ) < r₂
  · simp [h1, h2, lt_min h1 h2]
  · simp [h1, h2, show ¬ (b : ℕ) < min r₁ r₂ from fun hm ↦
      h2 (lt_of_lt_of_le hm (min_le_right _ _))]
  · simp [h1, h2, show ¬ (b : ℕ) < min r₁ r₂ from fun hm ↦
      h1 (lt_of_lt_of_le hm (min_le_left _ _))]
  · simp [h1, h2, show ¬ (b : ℕ) < min r₁ r₂ from fun hm ↦
      h1 (lt_of_lt_of_le hm (min_le_left _ _))]

/-- When `r ≤ m`, `(cycleBlockVec A m r)ᵀ * cycleBlockVec A m r = ∑ l < r, (A ^ l)ᵀ * A ^ l`. -/
theorem transpose_cycleBlockVec_mul_self_of_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {m r : ℕ} (hr : r ≤ m) :
    (cycleBlockVec A m r)ᵀ * cycleBlockVec A m r =
      ∑ l ∈ Finset.range r, (A ^ l)ᵀ * A ^ l := by
  rw [transpose_cycleBlockVec_mul_cycleBlockVec, min_self]
  refine Finset.sum_bij (fun b _ ↦ r - 1 - (b : ℕ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro b hb; rw [Finset.mem_filter] at hb; rw [Finset.mem_range]; omega
  · intro b₁ hb₁ b₂ hb₂ heq; rw [Finset.mem_filter] at hb₁ hb₂; exact Fin.ext (by omega)
  · intro l hl; rw [Finset.mem_range] at hl
    exact ⟨⟨r - 1 - l, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩,
      by simp only; omega⟩

/-- When `1 ≤ r ≤ m`, `(cycleBlockVec A m r)ᵀ * cycleBlockVec A m r - 1` is PSD. -/
theorem posSemidef_transpose_cycleBlockVec_mul_self_sub_one {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    ((cycleBlockVec A m r)ᵀ * cycleBlockVec A m r - 1).PosSemidef := by
  rw [transpose_cycleBlockVec_mul_self_of_le A hrm,
    ← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hr1)]
  simp only [pow_zero, Matrix.transpose_one, Matrix.mul_one, add_sub_cancel_left]
  refine Finset.sum_induction (fun l ↦ (A ^ l)ᵀ * A ^ l) Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun l _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (A ^ l)

/-- When `1 ≤ r ≤ m`, `1 ≤ ((cycleBlockVec A m r)ᵀ * cycleBlockVec A m r).det`. -/
theorem one_le_det_transpose_cycleBlockVec_mul_self {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {m r : ℕ} (hr1 : 1 ≤ r) (hrm : r ≤ m) :
    1 ≤ ((cycleBlockVec A m r)ᵀ * cycleBlockVec A m r).det := by
  have hle : (1 : Matrix (Fin d) (Fin d) ℝ) ≤ (cycleBlockVec A m r)ᵀ * cycleBlockVec A m r :=
    Matrix.le_iff.mpr (posSemidef_transpose_cycleBlockVec_mul_self_sub_one A hr1 hrm)
  simpa using Matrix.PosSemidef.det_le_det Matrix.PosSemidef.one hle

/-- Cycle edge matrix `B(α, β) = P_α(Aᵀ) - P_β(Aᵀ) ∈ ℝ^{(m d) × d}`. -/
def cycleEdgeB {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ) :
    Matrix (Fin m × Fin d) (Fin d) ℝ :=
  cycleBlockVec Aᵀ m α - cycleBlockVec Aᵀ m β

lemma cycleEdgeB_def {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ) :
    cycleEdgeB A m α β = cycleBlockVec Aᵀ m α - cycleBlockVec Aᵀ m β := rfl

@[simp, grind =]
lemma cycleEdgeB_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ)
    (p : Fin m × Fin d) (v : Fin d) :
    cycleEdgeB A m α β p v =
      (if (p.1 : ℕ) < α then (A ^ (α - 1 - (p.1 : ℕ))) v p.2 else 0) -
        (if (p.1 : ℕ) < β then (A ^ (β - 1 - (p.1 : ℕ))) v p.2 else 0) := by
  simp only [cycleEdgeB_def, Matrix.sub_apply, cycleBlockVec_apply, ← Matrix.transpose_pow,
    Matrix.transpose_apply]

lemma transpose_cycleEdgeB_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ)
    (v : Fin d) (b : Fin m) (u : Fin d) :
    (cycleEdgeB A m α β)ᵀ v (b, u) =
      ((if (b : ℕ) < α then A ^ (α - 1 - (b : ℕ)) else 0) -
        (if (b : ℕ) < β then A ^ (β - 1 - (b : ℕ)) else 0)) v u := by
  simp only [Matrix.transpose_apply, cycleEdgeB_apply, Matrix.sub_apply]
  congr 1 <;> split_ifs <;> rfl

/-- Block `(b, ·)` of `(cycleEdgeB A m α β)ᵀ` equals
`(if (b : ℕ) < α then A ^ (α - 1 - b) else 0) - (if (b : ℕ) < β then A ^ (β - 1 - b) else 0)`. -/
theorem transpose_cycleEdgeB_block {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ)
    (b : Fin m) :
    (Matrix.of fun v u ↦ (cycleEdgeB A m α β)ᵀ v (b, u)) =
      (if (b : ℕ) < α then A ^ (α - 1 - (b : ℕ)) else 0) -
        (if (b : ℕ) < β then A ^ (β - 1 - (b : ℕ)) else 0) := by
  ext v u; exact transpose_cycleEdgeB_apply A m α β v b u

lemma cycleEdgeB_swap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ) :
    cycleEdgeB A m β α = -cycleEdgeB A m α β := by simp [cycleEdgeB_def, neg_sub]

lemma cycleEdgeB_mul_transpose_swap {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m α β : ℕ) :
    cycleEdgeB A m β α * (cycleEdgeB A m β α)ᵀ =
      cycleEdgeB A m α β * (cycleEdgeB A m α β)ᵀ := by
  rw [cycleEdgeB_swap, Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

end BlockVectors

/-! ### 2. Flattened innovation blocks and `varTrajectory` bridge -/

section TrajectoryBridge

/-- Flattens `ξ : Fin m → EuclideanSpace ℝ (Fin d)` into `Fin m × Fin d → ℝ`. -/
def trajBlockVec {d m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin d)) : Fin m × Fin d → ℝ :=
  fun p ↦ ξ p.1 p.2

lemma trajBlockVec_def {d m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin d)) :
    trajBlockVec ξ = fun p ↦ ξ p.1 p.2 := rfl

@[simp, grind =]
lemma trajBlockVec_apply {d m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin d)) (p : Fin m × Fin d) :
    trajBlockVec ξ p = ξ p.1 p.2 := rfl

theorem dotProduct_self_trajBlockVec {d m : ℕ} (ξ : Fin m → EuclideanSpace ℝ (Fin d)) :
    trajBlockVec ξ ⬝ᵥ trajBlockVec ξ = ∑ t : Fin m, ‖ξ t‖ ^ 2 := by
  simp only [dotProduct, Fintype.sum_prod_type, trajBlockVec_apply]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq]

/-- `(cycleBlockVec Aᵀ m (t + 1))ᵀ *ᵥ trajBlockVec ξ` recovers `varTrajectory A ξ t`. -/
theorem transpose_cycleBlockVec_mulVec_eq_varTrajectory {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin m → EuclideanSpace ℝ (Fin d))
    (t : Fin m) (v : Fin d) :
    ((cycleBlockVec Aᵀ m ((t : ℕ) + 1))ᵀ *ᵥ trajBlockVec ξ) v = varTrajectory A ξ t v := by
  rw [varTrajectory_apply]
  change _ = (WithLp.ofLp (∑ s : Fin m,
    if (s : ℕ) ≤ (t : ℕ) then (A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin (ξ s) else 0)) v
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
    cycleBlockVec_transpose_apply, trajBlockVec_apply]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases hb : (b : ℕ) ≤ (t : ℕ)
  · simp only [hb, Nat.lt_succ_of_le hb, ↓reduceIte, Nat.add_sub_cancel]; rfl
  · simp [hb, show ¬ (b : ℕ) < (t : ℕ) + 1 by omega]

/-- Truncated-horizon version of `transpose_cycleBlockVec_mulVec_eq_varTrajectory`. -/
theorem transpose_cycleBlockVec_mulVec_eq_varTrajectory_of_le {d T m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin T → EuclideanSpace ℝ (Fin d))
    (hm : m ≤ T) {t : Fin T} (ht : (t : ℕ) + 1 ≤ m) (v : Fin d) :
    ((cycleBlockVec Aᵀ m ((t : ℕ) + 1))ᵀ *ᵥ
        trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))) v =
      varTrajectory A ξ t v := by
  let t' : Fin m := ⟨(t : ℕ), ht⟩
  have h1 := transpose_cycleBlockVec_mulVec_eq_varTrajectory A
    (fun b : Fin m ↦ ξ (Fin.castLE hm b)) t' v
  change ((cycleBlockVec Aᵀ m ((t : ℕ) + 1))ᵀ *ᵥ
      trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))) v = _ at h1
  rw [h1, varTrajectory_apply, varTrajectory_apply]
  simp_rw [WithLp.ofLp_sum, Finset.sum_apply]
  have hLHS :
      (∑ c : Fin m, (if (c : ℕ) ≤ (t' : ℕ) then
          (A ^ ((t' : ℕ) - (c : ℕ))).toEuclideanLin (ξ (Fin.castLE hm c)) else 0).ofLp v) =
      ∑ s ∈ Finset.univ.image (Fin.castLE hm), (if (s : ℕ) ≤ (t : ℕ) then
          (A ^ ((t : ℕ) - (s : ℕ))).toEuclideanLin (ξ s) else 0).ofLp v := by
    rw [Finset.sum_image (fun a _ b _ hab ↦ Fin.castLE_injective hm hab)]; rfl
  rw [hLHS]
  refine Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hm)))
    fun s _ hs ↦ ?_
  have hge : m ≤ (s : ℕ) := by
    by_contra hlt
    exact hs (Finset.mem_image.mpr ⟨(⟨(s : ℕ), Nat.lt_of_not_le hlt⟩ : Fin m), Finset.mem_univ _,
      Fin.ext rfl⟩)
  simp [show ¬ (s : ℕ) ≤ (t : ℕ) by omega]

theorem transpose_cycleEdgeB_mulVec_eq_varTrajectory_sub {d m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin m → EuclideanSpace ℝ (Fin d))
    (t₁ t₂ : Fin m) (v : Fin d) :
    ((cycleEdgeB A m ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))ᵀ *ᵥ trajBlockVec ξ) v =
      (varTrajectory A ξ t₁ - varTrajectory A ξ t₂) v := by
  rw [cycleEdgeB_def, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply, PiLp.sub_apply,
    transpose_cycleBlockVec_mulVec_eq_varTrajectory,
    transpose_cycleBlockVec_mulVec_eq_varTrajectory]

theorem transpose_cycleEdgeB_mulVec_eq_varTrajectory_sub_of_le {d T m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin T → EuclideanSpace ℝ (Fin d))
    (hm : m ≤ T) {t₁ t₂ : Fin T} (ht₁ : (t₁ : ℕ) + 1 ≤ m) (ht₂ : (t₂ : ℕ) + 1 ≤ m)
    (v : Fin d) :
    ((cycleEdgeB A m ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))ᵀ *ᵥ
        trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))) v =
      (varTrajectory A ξ t₁ - varTrajectory A ξ t₂) v := by
  rw [cycleEdgeB_def, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply, PiLp.sub_apply,
    transpose_cycleBlockVec_mulVec_eq_varTrajectory_of_le A ξ hm ht₁,
    transpose_cycleBlockVec_mulVec_eq_varTrajectory_of_le A ξ hm ht₂]

/-- Quadratic-form identity for `‖varTrajectory A ξ t₁ - varTrajectory A ξ t₂‖ ^ 2`. -/
theorem norm_sq_varTrajectory_sub_eq_dotProduct {d T m : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin T → EuclideanSpace ℝ (Fin d))
    (hm : m ≤ T) {t₁ t₂ : Fin T} (ht₁ : (t₁ : ℕ) + 1 ≤ m) (ht₂ : (t₂ : ℕ) + 1 ≤ m) :
    ‖varTrajectory A ξ t₁ - varTrajectory A ξ t₂‖ ^ 2 =
      let z := trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))
      let B := cycleEdgeB A m (max ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))
        (min ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))
      z ⬝ᵥ ((B * Bᵀ) *ᵥ z) := by
  dsimp only
  have hBB : cycleEdgeB A m (max ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))
        (min ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1)) *
      (cycleEdgeB A m (max ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))
        (min ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1)))ᵀ =
      cycleEdgeB A m ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1) *
        (cycleEdgeB A m ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1))ᵀ := by
    rcases le_total ((t₁ : ℕ) + 1) ((t₂ : ℕ) + 1) with hle | hle
    · rw [max_eq_right hle, min_eq_left hle]; exact cycleEdgeB_mul_transpose_swap A m _ _
    · rw [max_eq_left hle, min_eq_right hle]
  rw [hBB, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct, Real.norm_eq_abs]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [transpose_cycleEdgeB_mulVec_eq_varTrajectory_sub_of_le A ξ hm ht₁ ht₂ v, sq_abs, sq]

end TrajectoryBridge

/-! ### 3. Cycle indexing, `cycleP`, `cycleIncidence`, `cycleLaplacian`, and `cycleMatrixL` -/

section CycleObjects

/-- Cyclic successor modulo `t`. -/
def cycleNext {t : ℕ} (k : Fin t) : Fin t := ⟨(k.1 + 1) % t, Nat.mod_lt _ k.pos⟩
/-- Cyclic predecessor modulo `t`. -/
def cyclePrev {t : ℕ} (k : Fin t) : Fin t := ⟨(k.1 + (t - 1)) % t, Nat.mod_lt _ k.pos⟩
lemma cycleNext_def {t : ℕ} (k : Fin t) :
    cycleNext k = ⟨(k.1 + 1) % t, Nat.mod_lt _ k.pos⟩ := rfl
@[simp] lemma cycleNext_val {t : ℕ} (k : Fin t) :
    ((cycleNext k : Fin t) : ℕ) = (k.1 + 1) % t := rfl
lemma cycleNext_lt {t : ℕ} {k : Fin t} (hk : k.1 + 1 < t) :
    cycleNext k = ⟨k.1 + 1, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
lemma cycleNext_last {t : ℕ} (ht : 0 < t) {k : Fin t} (hk : k.1 = t - 1) :
    cycleNext k = ⟨0, ht⟩ := by ext; simp [cycleNext_val, hk, show t - 1 + 1 = t by omega]
lemma cycleNext_eq_add_one {n : ℕ} (k : Fin (n + 1)) : cycleNext k = k + 1 := by
  ext; simp [cycleNext_val, Fin.val_add]
@[simp] lemma cycleNext_cyclePrev {t : ℕ} (k : Fin t) : cycleNext (cyclePrev k) = k := by
  ext; simp only [cycleNext_val, cyclePrev, Nat.mod_add_mod]
  rw [show k.1 + (t - 1) + 1 = k.1 + t by have := k.pos; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
@[simp] lemma cyclePrev_cycleNext {t : ℕ} (k : Fin t) : cyclePrev (cycleNext k) = k := by
  ext; simp only [cyclePrev, cycleNext_val, Nat.mod_add_mod]
  rw [show k.1 + 1 + (t - 1) = k.1 + t by have := k.pos; omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
lemma cycleNext_injective (t : ℕ) : Function.Injective (cycleNext (t := t)) :=
  fun _ _ h ↦ by simpa using congrArg cyclePrev h
lemma cycleNext_bijective (t : ℕ) : Function.Bijective (cycleNext (t := t)) :=
  ⟨cycleNext_injective t, fun k ↦ ⟨cyclePrev k, cycleNext_cyclePrev k⟩⟩
lemma cycleNext_ne {t : ℕ} (ht : 2 ≤ t) (k : Fin t) : cycleNext k ≠ k := by
  intro h; have hv := congrArg Fin.val h; simp only [cycleNext_val] at hv; have hlt := k.isLt
  by_cases hlast : k.1 + 1 < t
  · rw [Nat.mod_eq_of_lt hlast] at hv; omega
  · rw [show k.1 = t - 1 by omega, show t - 1 + 1 = t by omega, Nat.mod_self] at hv; omega

/-- Upper 1-based endpoint `α_k = max ((c k).1 + 1) ((c (cycleNext k)).1 + 1)`. -/
def cycleAlpha {t T : ℕ} (c : Fin t → Fin T) (k : Fin t) : ℕ :=
  max ((c k).1 + 1) ((c (cycleNext k)).1 + 1)
/-- Lower 1-based endpoint `β_k = min ((c k).1 + 1) ((c (cycleNext k)).1 + 1)`. -/
def cycleBeta {t T : ℕ} (c : Fin t → Fin T) (k : Fin t) : ℕ :=
  min ((c k).1 + 1) ((c (cycleNext k)).1 + 1)
lemma cycleAlpha_def {t T : ℕ} (c : Fin t → Fin T) (k : Fin t) :
    cycleAlpha c k = max ((c k).1 + 1) ((c (cycleNext k)).1 + 1) := rfl
lemma cycleBeta_def {t T : ℕ} (c : Fin t → Fin T) (k : Fin t) :
    cycleBeta c k = min ((c k).1 + 1) ((c (cycleNext k)).1 + 1) := rfl
lemma cycleBeta_pos {t T : ℕ} (c : Fin t → Fin T) (k : Fin t) : 1 ≤ cycleBeta c k := by
  simp [cycleBeta_def]
lemma cycleBeta_le_cycleAlpha {t T : ℕ} (c : Fin t → Fin T) (k : Fin t) :
    cycleBeta c k ≤ cycleAlpha c k := min_le_max
lemma cycleAlpha_le_of_le {t T m : ℕ} (c : Fin t → Fin T) (hm : ∀ j, (c j).1 + 1 ≤ m)
    (k : Fin t) : cycleAlpha c k ≤ m := max_le (hm k) (hm (cycleNext k))
lemma cycleBeta_lt_cycleAlpha {t T : ℕ} (ht : 2 ≤ t) {c : Fin t → Fin T}
    (hc : Function.Injective c) (k : Fin t) : cycleBeta c k < cycleAlpha c k := by
  have hne : (c k).1 + 1 ≠ (c (cycleNext k)).1 + 1 := fun heq ↦
    cycleNext_ne ht k (hc (Fin.ext (by omega))).symm
  exact lt_of_le_of_ne min_le_max (by rw [cycleBeta_def, cycleAlpha_def]; omega)
lemma cycleAlpha_last_of_max {t T : ℕ} (ht : 0 < t) {c : Fin t → Fin T}
    (hmax : ∀ j : Fin t, c j ≤ c ⟨0, ht⟩) {k : Fin t} (hk : k.1 = t - 1) :
    cycleAlpha c k = (c ⟨0, ht⟩).1 + 1 ∧ cycleBeta c k = (c k).1 + 1 := by
  have hnxt : cycleNext k = ⟨0, ht⟩ := cycleNext_last ht hk
  have hle : (c k).1 + 1 ≤ (c ⟨0, ht⟩).1 + 1 := Nat.succ_le_succ (hmax k)
  simp [cycleAlpha_def, cycleBeta_def, hnxt, hle]

/-- Block matrix `P = [P_{r 0}(A) ⋯ P_{r (t-1)}(A)] ∈ ℝ^{(m d) × (t d)}`. -/
def cycleP {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (r : Fin t → ℕ) :
    Matrix (Fin m × Fin d) (Fin t × Fin d) ℝ :=
  Matrix.of fun p q ↦ cycleBlockVec A m (r q.1) p q.2
lemma cycleP_def {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (r : Fin t → ℕ) :
    cycleP A m r = Matrix.of fun p q ↦ cycleBlockVec A m (r q.1) p q.2 := rfl
@[simp, grind =]
lemma cycleP_apply {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (r : Fin t → ℕ)
    (p : Fin m × Fin d) (q : Fin t × Fin d) :
    cycleP A m r p q = cycleBlockVec A m (r q.1) p q.2 := rfl

theorem cycleP_comp_perm {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (r : Fin t → ℕ)
    (σ : Equiv.Perm (Fin t)) :
    cycleP A m (r ∘ σ) = cycleP A m r * ((permMat σ)ᵀ ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext p ⟨k, v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single (σ k)]
  · simp only [Function.comp_apply, cycleP_apply, Matrix.kronecker_apply, Matrix.transpose_apply,
      permMat_apply, ↓reduceIte, one_mul, Matrix.one_apply, mul_ite, mul_zero]
    rw [Finset.sum_eq_single v] <;> simp +contextual [eq_comm]
  · intro j _ hj; exact Finset.sum_eq_zero fun w _ ↦ by simp [permMat_apply, hj]
  · intro hm; exact absurd (Finset.mem_univ _) hm

theorem transpose_cycleP_mul_cycleP_apply {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (r : Fin t → ℕ) (k₁ k₂ : Fin t) (u v : Fin d) :
    ((cycleP A m r)ᵀ * cycleP A m r) (k₁, u) (k₂, v) =
      ((cycleBlockVec A m (r k₁))ᵀ * cycleBlockVec A m (r k₂)) u v := by simp [Matrix.mul_apply]

/-- When `1 ≤ r k ≤ m` and `r` is injective, `(cycleP A m r).mulVec` is injective. -/
theorem mulVec_injective_cycleP {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    {r : Fin t → ℕ} (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) (hr_inj : Function.Injective r) :
    Function.Injective (cycleP A m r).mulVec := by
  rw [← Matrix.coe_mulVecLin, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
  have hzero : ∀ s : ℕ, ∀ k : Fin t, m - r k = s → ∀ v : Fin d, x (k, v) = 0 := by
    intro s; induction s using Nat.strong_induction_on with
    | ind s ih =>
      intro k hk v
      let b : Fin m := ⟨r k - 1, by have := hr1 k; have := hrm k; omega⟩
      have hrow := congrFun hx (b, v)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Fintype.sum_prod_type,
        cycleP_apply, cycleBlockVec_apply] at hrow
      have hsum_k :
          (∑ k' : Fin t, ∑ w : Fin d,
            (if (b : ℕ) < r k' then (A ^ (r k' - 1 - (b : ℕ))) v w else 0) * x (k', w)) =
          x (k, v) := by
        rw [Finset.sum_eq_single k]
        · have hb : (b : ℕ) < r k := by dsimp [b]; have := hr1 k; omega
          have hexp : r k - 1 - (b : ℕ) = 0 := by dsimp [b]; omega
          simp [hb, hexp, Matrix.one_apply]
        · intro k' _ hne
          by_cases hlt : r k < r k'
          · exact Finset.sum_eq_zero fun w _ ↦ by
              rw [ih (m - r k') (by have := hrm k'; omega) k' rfl w, mul_zero]
          · have hle : r k' < r k := lt_of_le_of_ne (not_lt.mp hlt) fun heq ↦ hne (hr_inj heq)
            simp [show ¬ (b : ℕ) < r k' by dsimp [b]; omega]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      exact hsum_k.symm.trans hrow
  ext ⟨k, v⟩; exact hzero (m - r k) k rfl v

/-- Full column rank of `cycleP`: `(cycleP A m r).rank = t * d`. -/
theorem rank_cycleP {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {m : ℕ} {r : Fin t → ℕ}
    (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) (hr_inj : Function.Injective r) :
    (cycleP A m r).rank = t * d := by
  simpa [Fintype.card_prod] using
    (Matrix.rank_eq_card_iff_mulVec_injective (cycleP A m r)).mpr
      (mulVec_injective_cycleP A hr1 hrm hr_inj)

theorem posDef_transpose_cycleP_mul_cycleP {d t : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {m : ℕ}
    {r : Fin t → ℕ} (hr1 : ∀ k, 1 ≤ r k) (hrm : ∀ k, r k ≤ m) (hr_inj : Function.Injective r) :
    ((cycleP A m r)ᵀ * cycleP A m r).PosDef := by
  have hpsd : ((cycleP A m r)ᵀ * cycleP A m r).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self (cycleP A m r)
  refine hpsd.posDef_iff_rank_eq_card.mpr ?_
  have hrank : ((cycleP A m r)ᵀ * cycleP A m r).rank = (cycleP A m r).rank := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_conjTranspose_mul_self (cycleP A m r)
  rw [hrank, rank_cycleP A hr1 hrm hr_inj, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Incidence matrix `D ∈ ℝ^{t × t}` of the directed `t`-cycle (`k → cycleNext k`). -/
def cycleIncidence (t : ℕ) : Matrix (Fin t) (Fin t) ℝ :=
  Matrix.of fun i k ↦ (if i = k then (1 : ℝ) else 0) - (if i = cycleNext k then 1 else 0)
lemma cycleIncidence_def (t : ℕ) :
    cycleIncidence t =
      Matrix.of fun i k ↦ (if i = k then (1 : ℝ) else 0) - (if i = cycleNext k then 1 else 0) :=
  rfl
@[simp, grind =] lemma cycleIncidence_apply (t : ℕ) (i k : Fin t) :
    cycleIncidence t i k = (if i = k then (1 : ℝ) else 0) - (if i = cycleNext k then 1 else 0) :=
  rfl

/-- Undirected cycle graph Laplacian `L_{C_t} = D * Dᵀ`. -/
def cycleLaplacian (t : ℕ) : Matrix (Fin t) (Fin t) ℝ :=
  cycleIncidence t * (cycleIncidence t)ᵀ
lemma cycleLaplacian_def (t : ℕ) :
    cycleLaplacian t = cycleIncidence t * (cycleIncidence t)ᵀ := rfl

theorem cycleLaplacian_apply (t : ℕ) (i j : Fin t) :
    cycleLaplacian t i j =
      (if i = j then (2 : ℝ) else 0) - (if j = cycleNext i then 1 else 0) -
        (if i = cycleNext j then 1 else 0) := by
  rw [cycleLaplacian_def, Matrix.mul_apply]
  have h1 : (∑ k : Fin t, (if i = k then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
      if i = j then 1 else 0 := by rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  have h2 : (∑ k : Fin t, (if i = cycleNext k then (1 : ℝ) else 0) * (if j = k then 1 else 0)) =
      if i = cycleNext j then 1 else 0 := by
    rw [Finset.sum_eq_single j] <;> simp +contextual [eq_comm]
  have h3 : (∑ k : Fin t, (if i = k then (1 : ℝ) else 0) * (if j = cycleNext k then 1 else 0)) =
      if j = cycleNext i then 1 else 0 := by
    rw [Finset.sum_eq_single i] <;> simp +contextual [eq_comm]
  have h4 : (∑ k : Fin t, (if i = cycleNext k then (1 : ℝ) else 0) *
        (if j = cycleNext k then 1 else 0)) = if i = j then 1 else 0 := by
    rw [Finset.sum_eq_single (cyclePrev i)]
    · simp [eq_comm]
    · intro k _ hk; simp [show i ≠ cycleNext k from fun heq ↦ hk (by rw [heq, cyclePrev_cycleNext])]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  simp only [Matrix.transpose_apply, cycleIncidence_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [h1, h2, h3, h4]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte] <;> ring

theorem posSemidef_cycleLaplacian (t : ℕ) : (cycleLaplacian t).PosSemidef := by
  rw [cycleLaplacian_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (cycleIncidence t)

theorem isHermitian_cycleLaplacian (t : ℕ) : (cycleLaplacian t).IsHermitian :=
  (posSemidef_cycleLaplacian t).isHermitian
theorem isSymm_cycleLaplacian (t : ℕ) : (cycleLaplacian t).IsSymm :=
  (isHermitian_cycleLaplacian t).isSymm

theorem mem_ker_cycleLaplacian_iff {t : ℕ} (ht : 0 < t) (x : Fin t → ℝ) :
    x ∈ LinearMap.ker (cycleLaplacian t).mulVecLin ↔ ∀ k : Fin t, x k = x ⟨0, ht⟩ := by
  have hDT_apply : ∀ y : Fin t → ℝ, ∀ k : Fin t,
      ((cycleIncidence t)ᵀ *ᵥ y) k = y k - y (cycleNext k) := fun y k ↦ by
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, cycleIncidence_apply, sub_mul,
      Finset.sum_sub_distrib]
  constructor
  · intro hx; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
    have hdot : x ⬝ᵥ (cycleLaplacian t *ᵥ x) = 0 := by rw [hx, dotProduct_zero]
    rw [cycleLaplacian_def, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose] at hdot
    have hDT : (cycleIncidence t)ᵀ *ᵥ x = 0 := dotProduct_self_eq_zero.mp hdot
    have hstep : ∀ k : Fin t, x k = x (cycleNext k) := fun k ↦
      sub_eq_zero.mp ((hDT_apply x k).symm.trans (congrFun hDT k))
    have hmod : ∀ n : ℕ, x ⟨n % t, Nat.mod_lt _ ht⟩ = x ⟨0, ht⟩ := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        have hnxt : cycleNext ⟨n % t, Nat.mod_lt _ ht⟩ = ⟨(n + 1) % t, Nat.mod_lt _ ht⟩ := by
          ext; simp [cycleNext_val]
        rw [← ih, hstep ⟨n % t, Nat.mod_lt _ ht⟩, hnxt]
    intro k; simpa [Nat.mod_eq_of_lt k.isLt] using hmod k.1
  · intro hx
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, cycleLaplacian_def, ← Matrix.mulVec_mulVec]
    have hDT : (cycleIncidence t)ᵀ *ᵥ x = 0 := by
      ext k; rw [hDT_apply, hx k, hx (cycleNext k), sub_self]; rfl
    rw [hDT, Matrix.mulVec_zero]

theorem finrank_ker_cycleLaplacian {t : ℕ} (ht : 0 < t) :
    Module.finrank ℝ (LinearMap.ker (cycleLaplacian t).mulVecLin) = 1 := by
  let ones : Fin t → ℝ := fun _ ↦ 1
  have hker : LinearMap.ker (cycleLaplacian t).mulVecLin = Submodule.span ℝ {ones} := by
    ext x; rw [mem_ker_cycleLaplacian_iff ht, Submodule.mem_span_singleton]
    exact ⟨fun hx ↦ ⟨x ⟨0, ht⟩, by ext k; simp [ones, hx k]⟩,
      fun ⟨a, ha⟩ k ↦ by rw [← ha]; simp [ones]⟩
  rw [hker, finrank_span_singleton fun h ↦ by simpa [ones] using congrFun h ⟨0, ht⟩]

theorem rank_cycleLaplacian {t : ℕ} (ht : 0 < t) : (cycleLaplacian t).rank = t - 1 := by
  have h := LinearMap.finrank_range_add_finrank_ker (cycleLaplacian t).mulVecLin
  rw [finrank_ker_cycleLaplacian ht, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change (cycleLaplacian t).rank + 1 = t at h; omega

theorem rank_cycleLaplacian_kronecker_one (d : ℕ) {t : ℕ} (ht : 0 < t) :
    (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).rank = (t - 1) * d := by
  classical
  have hker_dim :
      Module.finrank ℝ
          (LinearMap.ker (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).mulVecLin) = d := by
    let e : (Fin d → ℝ) ≃ₗ[ℝ]
        LinearMap.ker (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).mulVecLin :=
      { toFun := fun v ↦ ⟨fun p ↦ v p.2, by
          rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; ext ⟨i, u⟩
          simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
            Matrix.one_apply, Pi.zero_apply]
          have hsum_i : (∑ j : Fin t, ∑ w : Fin d,
                cycleLaplacian t i j * (if u = w then (1 : ℝ) else 0) * v w) =
              (∑ j : Fin t, cycleLaplacian t i j) * v u := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_eq_single u] <;> simp +contextual [eq_comm]
          have hrow : ∑ j : Fin t, cycleLaplacian t i j = 0 := by
            have := (mem_ker_cycleLaplacian_iff ht (fun _ ↦ 1)).mpr (fun _ ↦ rfl)
            rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
            simpa [Matrix.mulVec, dotProduct] using congrFun this i
          rw [hsum_i, hrow, zero_mul]⟩
        invFun := fun x v ↦ x.1 (⟨0, ht⟩, v)
        left_inv := fun _ ↦ rfl
        right_inv := fun x ↦ by
          ext ⟨i, v⟩; have hx := x.2; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx
          have hrow (j : Fin t) : (cycleLaplacian t *ᵥ (fun k ↦ x.1 (k, v))) j = 0 := by
            have h := congrFun hx (j, v)
            simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
              Matrix.one_apply, Pi.zero_apply] at h
            have h' : (∑ i : Fin t, ∑ w : Fin d,
                  cycleLaplacian t j i * (if v = w then (1 : ℝ) else 0) * x.1 (i, w)) =
                ∑ i : Fin t, cycleLaplacian t j i * x.1 (i, v) := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [Ne.symm hw])
                (fun hm ↦ absurd (Finset.mem_univ _) hm)]
              simp
            simpa [Matrix.mulVec, dotProduct, h'] using h
          exact ((mem_ker_cycleLaplacian_iff ht (fun k ↦ x.1 (k, v))).mp
            (LinearMap.mem_ker.mpr (by ext j; exact hrow j)) i).symm
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [← LinearEquiv.finrank_eq e, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have h := LinearMap.finrank_range_add_finrank_ker
    (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).mulVecLin
  rw [hker_dim, Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at h
  change (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).rank + d = t * d at h
  have : t * d = (t - 1) * d + d := by calc t * d = ((t - 1) + 1) * d := by congr 1; omega
    _ = (t - 1) * d + d := by ring
  omega

private def pathTridiag (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0

private lemma pathTridiag_apply (n : ℕ) (i j : Fin n) :
    pathTridiag n i j =
      if i = j then 2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then -1 else 0 :=
  rfl

private lemma det_pathTridiag (n : ℕ) : (pathTridiag n).det = (n : ℝ) + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ m =>
      cases m with
      | zero =>
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_one]
        simp [pathTridiag_apply]; norm_num
      | succ k =>
        rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
        have h00 : pathTridiag (k + 2) 0 0 = 2 := by simp [pathTridiag_apply]
        have hsub0 : (pathTridiag (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove =
            pathTridiag (k + 1) := by ext i j; simp [pathTridiag_apply]
        let M₁ := (pathTridiag (k + 2)).submatrix Fin.succ (1 : Fin (k + 2)).succAbove
        have h10 : (1 : Fin (k + 2)).succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt _ _ (by simp)
        have hM1 : M₁.det = -(pathTridiag k).det := by
          rw [Matrix.det_succ_column_zero, Finset.sum_eq_single (0 : Fin (k + 1))]
          · have hM100 : M₁ 0 0 = -1 := by simp [M₁, Matrix.submatrix_apply, pathTridiag_apply]
            have hM1sub : M₁.submatrix (0 : Fin (k + 1)).succAbove Fin.succ = pathTridiag k := by
              ext a b
              have hsb : (1 : Fin (k + 2)).succAbove b.succ = b.succ.succ :=
                Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def])
              simp [M₁, Matrix.submatrix_apply, hsb, pathTridiag_apply]
            rw [Fin.val_zero, pow_zero, one_mul, hM100, hM1sub, neg_one_mul]
          · intro i _ hi
            have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
            have hzero : M₁ i 0 = 0 := by
              dsimp only [M₁]
              rw [Matrix.submatrix_apply, h10, pathTridiag_apply]
              have hne1 : i.succ ≠ 0 := Fin.succ_ne_zero i
              have hne2 : ¬ ((i.succ : ℕ) + 1 = (0 : Fin (k + 2)).val ∨
                  (0 : Fin (k + 2)).val + 1 = (i.succ : ℕ)) := by
                simp only [Fin.val_succ, Fin.val_zero]; omega
              simp only [hne1, hne2, ↓reduceIte]
            simp [hzero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        have htail :
            (∑ i : Fin (k + 1), (-1 : ℝ) ^ (i.succ : ℕ) * pathTridiag (k + 2) 0 i.succ *
              ((pathTridiag (k + 2)).submatrix Fin.succ i.succ.succAbove).det) =
            -(pathTridiag k).det := by
          rw [Finset.sum_eq_single (0 : Fin (k + 1))]
          · have h01 : pathTridiag (k + 2) 0 (0 : Fin (k + 1)).succ = -1 := by
              simp [pathTridiag_apply]
            simp only [Fin.succ_zero_eq_one, Fin.val_one, pow_one]
            change (-1 : ℝ) * pathTridiag (k + 2) 0 (0 : Fin (k + 1)).succ * M₁.det = _
            rw [h01, hM1]; ring
          · intro i _ hi
            have hi0 : (i : ℕ) ≠ 0 := fun h ↦ hi (Fin.ext h)
            have hzero : pathTridiag (k + 2) 0 i.succ = 0 := by
              rw [pathTridiag_apply]
              have hne1 : (0 : Fin (k + 2)) ≠ i.succ := (Fin.succ_ne_zero i).symm
              have hne2 : ¬ ((0 : Fin (k + 2)).val + 1 = (i.succ : ℕ) ∨
                  (i.succ : ℕ) + 1 = (0 : Fin (k + 2)).val) := by
                simp only [Fin.val_succ, Fin.val_zero]; omega
              simp only [hne1, hne2, ↓reduceIte]
            simp [hzero]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [Fin.val_zero, pow_zero, one_mul]
        change pathTridiag (k + 2) 0 0 *
            ((pathTridiag (k + 2)).submatrix Fin.succ (0 : Fin (k + 2)).succAbove).det +
            (∑ i : Fin (k + 1), (-1 : ℝ) ^ (i.succ : ℕ) * pathTridiag (k + 2) 0 i.succ *
              ((pathTridiag (k + 2)).submatrix Fin.succ i.succ.succAbove).det) = _
        rw [h00, hsub0, htail, ih (k + 1) (by omega), ih k (by omega)]
        push_cast; ring

private lemma cycleLaplacian_submatrix_castSucc (n : ℕ) :
    (cycleLaplacian (n + 1)).submatrix Fin.castSucc Fin.castSucc = pathTridiag n := by
  ext i j
  have hn1 : cycleNext i.castSucc = ⟨i.1 + 1, by omega⟩ :=
    cycleNext_lt (by rw [Fin.val_castSucc]; omega)
  have hn2 : cycleNext j.castSucc = ⟨j.1 + 1, by omega⟩ :=
    cycleNext_lt (by rw [Fin.val_castSucc]; omega)
  simp only [Matrix.submatrix_apply, cycleLaplacian_apply, pathTridiag_apply, hn1, hn2]
  have h1 : ∀ a b : Fin n,
      (b.castSucc = (⟨a.1 + 1, by omega⟩ : Fin (n + 1))) ↔ (a : ℕ) + 1 = (b : ℕ) := fun a b ↦ by
    simp only [Fin.ext_iff, Fin.val_castSucc]; exact eq_comm
  have h3 : (i.castSucc = j.castSucc) ↔ i = j := by
    simp only [Fin.ext_iff, Fin.val_castSucc]
  simp_rw [h3, h1]
  by_cases hij : i = j
  · simp [hij]
  · by_cases hij1 : (i : ℕ) + 1 = (j : ℕ)
    · simp [hij, hij1, show ¬ (j : ℕ) + 1 = (i : ℕ) from by omega]
    · by_cases hij2 : (j : ℕ) + 1 = (i : ℕ)
      · simp [hij, hij1, hij2]
      · simp [hij, hij1, hij2]

private lemma det_submatrix_erase_cycleLaplacian {n : ℕ} (r : Fin (n + 1)) :
    ((cycleLaplacian (n + 1)).submatrix
        (Subtype.val : Finset.univ.erase r → Fin (n + 1))
        (Subtype.val : Finset.univ.erase r → Fin (n + 1))).det = (n : ℝ) + 1 := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.addRight (r + 1)
  have he_next : ∀ i : Fin (n + 1), cycleNext (e i) = e (cycleNext i) := fun i ↦ by
    dsimp [e]; rw [cycleNext_eq_add_one, cycleNext_eq_add_one]; abel
  have hshift : (cycleLaplacian (n + 1)).submatrix e e = cycleLaplacian (n + 1) := by
    ext i j; simp only [Matrix.submatrix_apply, cycleLaplacian_apply, e.injective.eq_iff, he_next]
  have he_last : e (Fin.last n) = r := by
    dsimp [e]; have hlast : (Fin.last n : Fin (n + 1)) + 1 = 0 := by ext; simp
    rw [← add_assoc, add_comm (Fin.last n) r, add_assoc, hlast, add_zero]
  let φ : Fin n → Finset.univ.erase r := fun i ↦
    ⟨e i.castSucc, Finset.mem_erase.mpr
      ⟨fun heq ↦ Fin.castSucc_ne_last i (e.injective (heq.trans he_last.symm)), Finset.mem_univ _⟩⟩
  let ψ : Fin n ≃ Finset.univ.erase r :=
    Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨fun _ _ h ↦ Fin.castSucc_injective _ (e.injective (congrArg Subtype.val h)), by simp⟩)
  have hsub :
      ((cycleLaplacian (n + 1)).submatrix
          (Subtype.val : Finset.univ.erase r → Fin (n + 1))
          (Subtype.val : Finset.univ.erase r → Fin (n + 1))).submatrix ψ ψ =
        ((cycleLaplacian (n + 1)).submatrix e e).submatrix Fin.castSucc Fin.castSucc := rfl
  rw [← Matrix.det_submatrix_equiv_self ψ, hsub, hshift,
    cycleLaplacian_submatrix_castSucc, det_pathTridiag]

/-- For `1 ≤ t`, `(cycleLaplacian t).spectralPseudoDet = (t : ℝ) ^ 2`. -/
theorem pseudoDet_cycleLaplacian_eq_sq {t : ℕ} (ht : 1 ≤ t) :
    (cycleLaplacian t).spectralPseudoDet = (t : ℝ) ^ 2 := by
  classical
  rcases t with _ | n
  · omega
  · have hM := isHermitian_cycleLaplacian (n + 1)
    have hrank : (cycleLaplacian (n + 1)).rank = n := by
      simpa using rank_cycleLaplacian (Nat.succ_pos n)
    let s : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ hM.eigenvalues i ≠ 0)
    let z : Finset (Fin (n + 1)) := Finset.univ.filter (fun i ↦ hM.eigenvalues i = 0)
    have hs_card : s.card = n := by
      have h := hM.rank_eq_card_non_zero_eigs; rw [hrank, Fintype.card_subtype] at h; exact h.symm
    have hz_card : z.card = 1 := by
      have hadd := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (n + 1)))) (p := fun i ↦ hM.eigenvalues i ≠ 0)
      simp only [Finset.card_univ, Fintype.card_fin, ne_eq, not_not] at hadd
      change s.card + z.card = n + 1 at hadd; omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hz_card
    have hi₀_mem : i₀ ∈ z := by rw [hi₀]; exact Finset.mem_singleton_self i₀
    have hi₀_zero : hM.eigenvalues i₀ = 0 := (Finset.mem_filter.mp hi₀_mem).2
    have hs_eq : s = Finset.univ.erase i₀ := by
      ext i; simp only [s, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      exact ⟨fun hne ↦ ⟨fun heq ↦ hne (heq ▸ hi₀_zero), trivial⟩, fun ⟨hne, _⟩ heq ↦
        hne (Finset.mem_singleton.mp (hi₀ ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq⟩))⟩
    have hchar : (cycleLaplacian (n + 1)).charpoly =
        Polynomial.X * ∏ i ∈ s, (Polynomial.X - Polynomial.C (hM.eigenvalues i)) := by
      rw [hM.charpoly_eq]; simp only [RCLike.ofReal_real_eq_id, id_eq]
      rw [hs_eq, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀),
        hi₀_zero, map_zero, sub_zero]
    have hcoeff1 : (cycleLaplacian (n + 1)).charpoly.coeff 1 =
        (-1 : ℝ) ^ n * (cycleLaplacian (n + 1)).spectralPseudoDet := by
      rw [hchar, Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
      simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]
      rw [Finset.prod_neg, hs_card, hM.spectralPseudoDet_eq]
    have hminors := Matrix.charpoly_coeff_eq_sum_minors (cycleLaplacian (n + 1)) n (by simp)
    rw [Fintype.card_fin, show n + 1 - n = 1 by omega] at hminors
    have hpdet : (cycleLaplacian (n + 1)).spectralPseudoDet =
        ∑ u ∈ Finset.univ.powersetCard n,
          ((cycleLaplacian (n + 1)).submatrix
            (Subtype.val : u → Fin (n + 1)) (Subtype.val : u → Fin (n + 1))).det :=
      mul_left_cancel₀ (pow_ne_zero n (by norm_num : (-1 : ℝ) ≠ 0)) (hcoeff1.symm.trans hminors)
    have hbij :
        (∑ u ∈ Finset.univ.powersetCard n,
          ((cycleLaplacian (n + 1)).submatrix
            (Subtype.val : u → Fin (n + 1)) (Subtype.val : u → Fin (n + 1))).det) =
        ∑ r : Fin (n + 1),
          ((cycleLaplacian (n + 1)).submatrix
            (Subtype.val : Finset.univ.erase r → Fin (n + 1))
            (Subtype.val : Finset.univ.erase r → Fin (n + 1))).det := by
      refine (Finset.sum_bij (fun r _ ↦ Finset.univ.erase r) ?_ ?_ ?_ (fun _ _ ↦ rfl)).symm
      · intro r _; exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by simp⟩
      · intro r₁ _ r₂ _ heq; by_contra hne
        have hr1 : r₁ ∈ Finset.univ.erase r₂ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩
        rw [← heq] at hr1; exact Finset.notMem_erase _ _ hr1
      · intro u hu; rw [Finset.mem_powersetCard] at hu
        have hcomp : (Finset.univ \ u).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hu.1, Finset.card_univ,
            Fintype.card_fin, hu.2]; omega
        obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hcomp
        refine ⟨r, Finset.mem_univ _, ?_⟩
        ext x; simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        refine ⟨fun hne ↦ by_contra fun hx ↦ ?_, fun hx heq ↦ ?_⟩
        · have hm : x ∈ Finset.univ \ u := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩
          rw [hr, Finset.mem_singleton] at hm; exact hne hm
        · have hm : r ∈ Finset.univ \ u := by rw [hr]; exact Finset.mem_singleton_self r
          exact (Finset.mem_sdiff.mp hm).2 (heq ▸ hx)
    rw [hpdet, hbij]; simp_rw [det_submatrix_erase_cycleLaplacian]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring

theorem pseudoDet_cycleLaplacian_kronecker_one (d : ℕ) {t : ℕ} (ht : 1 ≤ t) :
    (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).spectralPseudoDet = (t : ℝ) ^ (2 * d) := by
  rw [(isHermitian_cycleLaplacian t).spectralPseudoDet_kronecker_one,
    pseudoDet_cycleLaplacian_eq_sq ht, Fintype.card_fin, ← pow_mul]

/-- Cycle Gram matrix `L = ∑ k : Fin t, B(α_k, β_k) * B(α_k, β_k)ᵀ ∈ ℝ^{(m d) × (m d)}`. -/
def cycleMatrixL {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ) (c : Fin t → Fin T) :
    Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ :=
  ∑ k : Fin t,
    cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k) *
      (cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k))ᵀ

lemma cycleMatrixL_def {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (c : Fin t → Fin T) :
    cycleMatrixL A m c =
      ∑ k : Fin t,
        cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k) *
          (cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k))ᵀ := rfl

/-- Factorization `cycleMatrixL A m c = P * (L_{C_t} ⊗ I_d) * Pᵀ` with
`P = cycleP Aᵀ m (fun k ↦ (c k).1 + 1)`. -/
theorem cycleMatrixL_eq_cycleP_mul_kronecker {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (c : Fin t → Fin T) :
    cycleMatrixL A m c =
      cycleP Aᵀ m (fun k ↦ (c k).1 + 1) *
        (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (cycleP Aᵀ m (fun k ↦ (c k).1 + 1))ᵀ := by
  let r : Fin t → ℕ := fun k ↦ (c k).1 + 1
  let P := cycleP Aᵀ m r
  let D := cycleIncidence t
  let I : Matrix (Fin d) (Fin d) ℝ := 1
  let M := P * (D ⊗ₖ I)
  have hM : ∀ p : Fin m × Fin d, ∀ k : Fin t, ∀ v : Fin d,
      M p (k, v) = cycleEdgeB A m (r k) (r (cycleNext k)) p v := fun p k v ↦ by
    simp only [M, P, D, I, Matrix.mul_apply, Fintype.sum_prod_type, cycleP_apply,
      Matrix.kronecker_apply, cycleIncidence_apply, Matrix.one_apply]
    have hsum_w (j : Fin t) :
        (∑ w : Fin d, cycleBlockVec Aᵀ m (r j) p w *
          (((if j = k then (1 : ℝ) else 0) - (if j = cycleNext k then 1 else 0)) *
            if w = v then 1 else 0)) =
        cycleBlockVec Aᵀ m (r j) p v *
          ((if j = k then (1 : ℝ) else 0) - (if j = cycleNext k then 1 else 0)) := by
      rw [Finset.sum_eq_single v (fun w _ hw ↦ by simp [hw])
        (fun hm ↦ absurd (Finset.mem_univ _) hm)]; simp
    simp_rw [hsum_w, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
    have h1 : (∑ j : Fin t, if j = k then cycleBlockVec Aᵀ m (r j) p v else 0) =
        cycleBlockVec Aᵀ m (r k) p v := by simp
    have h2 : (∑ j : Fin t, if j = cycleNext k then cycleBlockVec Aᵀ m (r j) p v else 0) =
        cycleBlockVec Aᵀ m (r (cycleNext k)) p v := by simp
    rw [h1, h2]; rfl
  have hMMT : M * Mᵀ = cycleMatrixL A m c := by
    ext p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, hM,
      cycleMatrixL_def, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hswap : cycleEdgeB A m (r k) (r (cycleNext k)) *
          (cycleEdgeB A m (r k) (r (cycleNext k)))ᵀ =
        cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k) *
          (cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k))ᵀ := by
      rcases le_total (r k) (r (cycleNext k)) with hle | hle
      · rw [show cycleAlpha c k = r (cycleNext k) from max_eq_right hle,
          show cycleBeta c k = r k from min_eq_left hle]
        exact cycleEdgeB_mul_transpose_swap A m _ _
      · rw [show cycleAlpha c k = r k from max_eq_left hle,
          show cycleBeta c k = r (cycleNext k) from min_eq_right hle]
    simpa [Matrix.mul_apply] using congrFun (congrFun hswap p) q
  calc cycleMatrixL A m c = M * Mᵀ := hMMT.symm
    _ = (P * (D ⊗ₖ I)) * ((D ⊗ₖ I)ᵀ * Pᵀ) := by simp [M, Matrix.transpose_mul]
    _ = P * ((D ⊗ₖ I) * (Dᵀ ⊗ₖ I)) * Pᵀ := by
        rw [← Matrix.kroneckerMap_transpose, show Iᵀ = I from Matrix.transpose_one]
        simp only [Matrix.mul_assoc]
    _ = P * (cycleLaplacian t ⊗ₖ I) * Pᵀ := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, ← cycleLaplacian_def]

theorem posSemidef_cycleMatrixL {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (c : Fin t → Fin T) : (cycleMatrixL A m c).PosSemidef := by
  rw [cycleMatrixL_def]
  refine Finset.sum_induction _ Matrix.PosSemidef
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun k _ ↦ ?_
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k))

theorem isHermitian_cycleMatrixL {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (c : Fin t → Fin T) : (cycleMatrixL A m c).IsHermitian :=
  (posSemidef_cycleMatrixL A m c).isHermitian

theorem isSymm_cycleMatrixL {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (m : ℕ)
    (c : Fin t → Fin T) : (cycleMatrixL A m c).IsSymm :=
  (isHermitian_cycleMatrixL A m c).isSymm

theorem rank_cycleP_mul_cycleLaplacian_kronecker_one {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {m : ℕ} {c : Fin t → Fin T} (hc : Function.Injective c)
    (hm : ∀ k : Fin t, (c k).1 + 1 ≤ m) :
    (cycleP Aᵀ m (fun k ↦ (c k).1 + 1) *
        (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ))).rank =
      (cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)).rank := by
  have hr_inj : Function.Injective (fun k : Fin t ↦ (c k).1 + 1) := fun _ _ h ↦
    hc (Fin.ext (Nat.succ.inj h))
  have hP : (cycleP Aᵀ m (fun k ↦ (c k).1 + 1)).rank = Fintype.card (Fin t × Fin d) := by
    rw [rank_cycleP Aᵀ (fun _ ↦ by omega) hm hr_inj, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  exact Matrix.rank_mul_eq_right_of_rank_eq_card _ _ hP

/-- Rank of `cycleMatrixL`: `(cycleMatrixL A m c).rank = (t - 1) * d`. -/
theorem rank_cycleMatrixL {d t T : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) {m : ℕ} (ht : 0 < t)
    {c : Fin t → Fin T} (hc : Function.Injective c) (hm : ∀ k : Fin t, (c k).1 + 1 ≤ m) :
    (cycleMatrixL A m c).rank = (t - 1) * d := by
  let P := cycleP Aᵀ m (fun k ↦ (c k).1 + 1)
  let K := cycleLaplacian t ⊗ₖ (1 : Matrix (Fin d) (Fin d) ℝ)
  have hr_inj : Function.Injective (fun k : Fin t ↦ (c k).1 + 1) := fun _ _ h ↦
    hc (Fin.ext (Nat.succ.inj h))
  have hP : P.rank = Fintype.card (Fin t × Fin d) := by
    rw [rank_cycleP Aᵀ (fun _ ↦ by omega) hm hr_inj, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin]
  rw [cycleMatrixL_eq_cycleP_mul_kronecker]
  change (P * K * Pᵀ).rank = (t - 1) * d
  rw [Matrix.mul_assoc, Matrix.rank_mul_eq_right_of_rank_eq_card P (K * Pᵀ) hP,
    ← Matrix.rank_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.rank_mul_eq_right_of_rank_eq_card P Kᵀ hP, Matrix.rank_transpose,
    rank_cycleLaplacian_kronecker_one d ht]

/-- Quadratic-form bridge: `∑ k : Fin t, ‖x_{c (next k)} - x_{c k}‖ ^ 2 = z ⬝ᵥ (L *ᵥ z)`. -/
theorem sum_norm_sq_varTrajectory_sub_eq_dotProduct_cycleMatrixL {d t T : ℕ}
    (A : Matrix (Fin d) (Fin d) ℝ) (ξ : Fin T → EuclideanSpace ℝ (Fin d)) {m : ℕ}
    (hm : m ≤ T) {c : Fin t → Fin T} (hc : ∀ k : Fin t, (c k).1 + 1 ≤ m) :
    ∑ k : Fin t, ‖varTrajectory A ξ (c (cycleNext k)) - varTrajectory A ξ (c k)‖ ^ 2 =
      let z := trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))
      z ⬝ᵥ (cycleMatrixL A m c *ᵥ z) := by
  dsimp only
  have hterm : ∀ k : Fin t,
      ‖varTrajectory A ξ (c (cycleNext k)) - varTrajectory A ξ (c k)‖ ^ 2 =
        trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b)) ⬝ᵥ
          ((cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k) *
            (cycleEdgeB A m (cycleAlpha c k) (cycleBeta c k))ᵀ) *ᵥ
              trajBlockVec (fun b : Fin m ↦ ξ (Fin.castLE hm b))) := by
    intro k
    have h := norm_sq_varTrajectory_sub_eq_dotProduct A ξ hm (hc (cycleNext k)) (hc k)
    simpa only [cycleAlpha_def, cycleBeta_def, max_comm, min_comm] using h
  simp_rw [hterm, cycleMatrixL_def, Matrix.sum_mulVec, dotProduct_sum]

end CycleObjects

end Papers.arxiv_2511_18553
