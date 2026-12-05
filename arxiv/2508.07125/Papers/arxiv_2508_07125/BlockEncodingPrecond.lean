module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Austin Pechan, John Golden, Daniel
   O'Malley, "Block encoding the 3D heterogeneous Poisson equation with application to fracture
   flow", arXiv:2508.07125, https://arxiv.org/abs/2508.07125, DOI:
   https://doi.org/10.1103/mx5c-8vqk. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import TauCeti.Analysis.Normed.Ring.StableSequence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Block Encodings, Effective Condition Number, and the Preconditioning No-Go Theorem

Formalizes block encodings (`eq:block_encoding_structure`, Section 4), composition of separate
block encodings, the effective condition number (`Section 5`), the preconditioning impossibility
theorem for separately block-encoded matrices including singular value amplification
(`Section 5.1`, `main.tex:317-350`), and the invariance of the normalized QLS solution state
under rescaling and preconditioning (`Appendix D`, `main.tex:566-573`) of `arXiv:2508.07125`.

## Main definitions

* `Papers.arxiv_2508_07125.BlockEncoding`: a unitary matrix `U` on `Anc × ι` whose `anc0` block
  equals `α⁻¹ • A` (`eq:block_encoding_structure`, `main.tex:241`).
* `Papers.arxiv_2508_07125.BlockEncoding.mul`: composition of separate block encodings `U_M` and
  `U_A` on disjoint ancilla registers into a block encoding of `M * A` with factor `α_M * α_A`
  (`main.tex:327`).
* `Papers.arxiv_2508_07125.effConditionNumber`: the effective condition number
  `κ(A, α) = α * ‖A⁻¹‖` (`main.tex:305`).
* `Papers.arxiv_2508_07125.normalizedSolutionState`: the normalized QLS output vector
  `A⁻¹ b / ‖A⁻¹ b‖` (`main.tex:570`).

## Main results

* `Papers.arxiv_2508_07125.BlockEncoding.norm_le_alpha`: any unitary block encoding of `A` with
  factor `α` satisfies `‖A‖ ≤ α` (`main.tex:243`).
* `Papers.arxiv_2508_07125.inv_mul_inv_norm_ge_div`: submultiplicativity inverse bound
  `‖B⁻¹ C⁻¹‖ ≥ ‖B⁻¹‖ / ‖C‖` (`eq:submult_2norm_bound`, `main.tex:337`).
* `Papers.arxiv_2508_07125.separate_blockEncoding_precond_no_improvement`: separately block
  encoding `M` and `A` never reduces the effective condition number below `K(A)`
  (`main.tex:340-347`).
* `Papers.arxiv_2508_07125.BlockEncoding.precond_effConditionNumber_ge`: the no-go theorem
  directly on `BlockEncoding` structures.
* `Papers.arxiv_2508_07125.sva_separate_blockEncoding_no_improvement`: singular value
  amplification on separate block encodings still satisfies `κ ≥ K(A)` (`main.tex:349`).
* `Papers.arxiv_2508_07125.normalizedSolutionState_rescale` and
  `normalizedSolutionState_precond`: QLS solution state invariance under rescaling and
  left-preconditioning (`main.tex:568-571`).
-/

public section

namespace Papers.arxiv_2508_07125

open Matrix Finset
open scoped Matrix.Norms.L2Operator

/-! ### 1. Block Encoding Structure and Spectral Norm Bound -/

/-- A unitary block encoding `U` of `A : Matrix ι ι ℂ` with subnormalization factor `α > 0` and
ancilla flag state `anc0 : Anc`: the `(anc0, anc0)` block of `U` equals `α⁻¹ • A`
(`eq:block_encoding_structure`, `main.tex:239-244`). -/
@[ext]
structure BlockEncoding {ι Anc : Type*} [Fintype ι] [DecidableEq ι] [Fintype Anc] [DecidableEq Anc]
    (A : Matrix ι ι ℂ) (α : ℝ) (anc0 : Anc) where
  /-- The ambient unitary matrix `U_A` on `Anc × ι`. -/
  unitary : Matrix.unitaryGroup (Anc × ι) ℂ
  /-- Positivity of the subnormalization factor `α > 0`. -/
  α_pos : 0 < α
  /-- Upper-left block condition `⟨anc0, i | U_A | anc0, j⟩ = A_{i,j} / α`. -/
  is_block : ∀ i j : ι,
    (unitary : Matrix (Anc × ι) (Anc × ι) ℂ) (anc0, i) (anc0, j) = (α : ℂ)⁻¹ * A i j

/-- Any unitary matrix has `ℓ²` operator norm at most `1`. -/
theorem unitary_l2_opNorm_le_one {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (U : Matrix.unitaryGroup ι 𝕜) :
    ‖(U : Matrix ι ι 𝕜)‖ ≤ 1 := by
  have hmul : ‖(U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜)‖ =
      ‖(U : Matrix ι ι 𝕜)‖ * ‖(U : Matrix ι ι 𝕜)‖ :=
    Matrix.l2_opNorm_conjTranspose_mul_self (U : Matrix ι ι 𝕜)
  have h1 : (U : Matrix ι ι 𝕜)ᴴ * (U : Matrix ι ι 𝕜) = 1 := Unitary.coe_star_mul_self U
  rw [h1] at hmul
  have hle : ‖(U : Matrix ι ι 𝕜)‖ * ‖(U : Matrix ι ι 𝕜)‖ ≤ 1 := by
    rw [← hmul]
    exact Matrix.l2_opNorm_one_le
  nlinarith [norm_nonneg (U : Matrix ι ι 𝕜)]

/-- **Block-encoding spectral norm condition (`main.tex:243`)**: any unitary block encoding of `A`
with subnormalization factor `α` forces `‖A / α‖ ≤ 1`, i.e., `‖A‖ ≤ α`. -/
theorem BlockEncoding.norm_le_alpha {ι Anc : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Anc] [DecidableEq Anc] {A : Matrix ι ι ℂ} {α : ℝ} {anc0 : Anc}
    (U : BlockEncoding A α anc0) :
    ‖A‖ ≤ α := by
  have hscaled : ‖((α : ℂ)⁻¹ • A)‖ ≤ 1 := by
    rw [Matrix.cstar_norm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    let xEmb : EuclideanSpace ℂ (Anc × ι) :=
      WithLp.toLp 2 fun p : Anc × ι ↦ if p.1 = anc0 then x.ofLp p.2 else 0
    have hxEmb_norm : ‖xEmb‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      rw [Fintype.sum_prod_type]
      trans ∑ a : Anc, if a = anc0 then ∑ i : ι, ‖x.ofLp i‖ ^ 2 else 0
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs with ha
        · refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [xEmb, ha]
        · refine Finset.sum_eq_zero fun i _ ↦ ?_
          simp [xEmb, ha]
      · simp
    let y : EuclideanSpace ℂ (Anc × ι) :=
      Matrix.toEuclideanCLM (n := Anc × ι) (𝕜 := ℂ) (U.unitary : Matrix (Anc × ι) (Anc × ι) ℂ) xEmb
    have hy_slice : ∀ i : ι,
        y.ofLp (anc0, i) = (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((α : ℂ)⁻¹ • A) x).ofLp i := by
      intro i
      simp only [y, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.smul_apply,
        smul_eq_mul, Fintype.sum_prod_type]
      trans ∑ a : Anc, if a = anc0 then ∑ j : ι, (α : ℂ)⁻¹ * A i j * x.ofLp j else 0
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        split_ifs with ha
        · subst ha
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [xEmb, U.is_block i j]
        · refine Finset.sum_eq_zero fun j _ ↦ ?_
          simp [xEmb, ha]
      · simp
    have hslice_le : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) ((α : ℂ)⁻¹ • A) x‖ ≤ ‖y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      rw [Fintype.sum_prod_type]
      have hterm : ∑ i : ι, ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)
            ((α : ℂ)⁻¹ • A) x).ofLp i‖ ^ 2 =
          ∑ i : ι, ‖y.ofLp (anc0, i)‖ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by rw [hy_slice i]
      rw [hterm]
      exact Finset.single_le_sum (f := fun a : Anc ↦ ∑ i : ι, ‖y.ofLp (a, i)‖ ^ 2)
        (fun a _ ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _) (Finset.mem_univ anc0)
    have hy_le : ‖y‖ ≤ ‖xEmb‖ := by
      have h1 := ContinuousLinearMap.le_opNorm
        (Matrix.toEuclideanCLM (n := Anc × ι) (𝕜 := ℂ) (U.unitary : Matrix (Anc × ι) (Anc × ι) ℂ))
        xEmb
      rw [Matrix.l2_opNorm_toEuclideanCLM] at h1
      exact h1.trans (by
        have hU := unitary_l2_opNorm_le_one U.unitary
        nlinarith [norm_nonneg xEmb])
    exact hslice_le.trans (hy_le.trans_eq hxEmb_norm)
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos U.α_pos] at hscaled
  rwa [inv_mul_le_iff₀ U.α_pos, mul_one] at hscaled

/-- Complexification does not decrease the `ℓ²` operator norm of a real matrix. -/
theorem l2_opNorm_le_map_ofReal {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    ‖A‖ ≤ ‖A.map Complex.ofReal‖ := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ ?_
  let xC : EuclideanSpace ℂ ι := WithLp.toLp 2 fun i ↦ (x.ofLp i : ℂ)
  have hxC_norm : ‖xC‖ = ‖x‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [xC]
  have hAx_norm : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x‖ =
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal) xC‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcoord :
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal) xC).ofLp i =
        ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x).ofLp i : ℂ) := by
      simp [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, xC]
    rw [hcoord, Complex.norm_real]
  rw [hAx_norm, ← hxC_norm]
  have hle := ContinuousLinearMap.le_opNorm
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (A.map Complex.ofReal)) xC
  rwa [Matrix.l2_opNorm_toEuclideanCLM] at hle

/-- Real-matrix specialization of `BlockEncoding.norm_le_alpha`: if `U` block-encodes the
complexification of `A : Matrix ι ι ℝ` with factor `α`, then `‖A‖ ≤ α`. -/
theorem BlockEncoding.real_norm_le_alpha {ι Anc : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype Anc] [DecidableEq Anc] {A : Matrix ι ι ℝ} {α : ℝ} {anc0 : Anc}
    (U : BlockEncoding (A.map Complex.ofReal) α anc0) :
    ‖A‖ ≤ α :=
  (l2_opNorm_le_map_ofReal A).trans U.norm_le_alpha

/-! ### 2. Product of Separate Block Encodings (`main.tex:327`) -/

private def liftLeftUnitary {ι AncM AncA : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype AncM] [DecidableEq AncM] [Fintype AncA] [DecidableEq AncA]
    (U : Matrix.unitaryGroup (AncM × ι) ℂ) :
    Matrix.unitaryGroup ((AncM × AncA) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1.2 = q.1.2 then (U : Matrix _ _ ℂ) (p.1.1, p.2) (q.1.1, q.2) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨⟨m₁, a₁⟩, i⟩ ⟨⟨m₂, a₂⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases ha : a₁ = a₂
    · subst ha
      have hstep :
          (∑ x : AncM, ∑ y : AncA, ∑ k : ι,
            (if a₁ = y then (U : Matrix _ _ ℂ) (m₁, i) (x, k) else 0) *
            star (if a₁ = y then (U : Matrix _ _ ℂ) (m₂, j) (x, k) else 0)) =
          ∑ x : AncM, ∑ k : ι,
            (U : Matrix _ _ ℂ) (m₁, i) (x, k) * star ((U : Matrix _ _ ℂ) (m₂, j) (x, k)) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        trans ∑ y : AncA, if a₁ = y then
            ∑ k : ι, (U : Matrix _ _ ℂ) (m₁, i) (x, k) * star ((U : Matrix _ _ ℂ) (m₂, j) (x, k))
          else 0
        · refine Finset.sum_congr rfl fun y _ ↦ ?_
          by_cases hy : a₁ = y
          · simp [hy]
          · simp [hy]
        · simp
      rw [hstep]
      have hU := congrFun (congrFun (Unitary.coe_mul_star_self U) (m₁, i)) (m₂, j)
      simp only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at hU
      rw [hU]
      simp [Prod.ext_iff]
    · have hzero :
          (∑ x : AncM, ∑ y : AncA, ∑ k : ι,
            (if a₁ = y then (U : Matrix _ _ ℂ) (m₁, i) (x, k) else 0) *
            star (if a₂ = y then (U : Matrix _ _ ℂ) (m₂, j) (x, k) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
          Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases h1 : a₁ = y
        · subst h1
          have h2 : a₂ ≠ a₁ := Ne.symm ha
          simp [h2]
        · simp [h1]
      rw [hzero]
      have hne : ((m₁, a₁), i) ≠ ((m₂, a₂), j) := fun h ↦
        ha (congrArg (fun t ↦ t.1.2) h)
      simp [hne]⟩

private def liftRightUnitary {ι AncM AncA : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype AncM] [DecidableEq AncM] [Fintype AncA] [DecidableEq AncA]
    (U : Matrix.unitaryGroup (AncA × ι) ℂ) :
    Matrix.unitaryGroup ((AncM × AncA) × ι) ℂ :=
  ⟨Matrix.of fun p q ↦ if p.1.1 = q.1.1 then (U : Matrix _ _ ℂ) (p.1.2, p.2) (q.1.2, q.2) else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨⟨m₁, a₁⟩, i⟩ ⟨⟨m₂, a₂⟩, j⟩
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
    by_cases hm : m₁ = m₂
    · subst hm
      have hstep :
          (∑ x : AncM, ∑ y : AncA, ∑ k : ι,
            (if m₁ = x then (U : Matrix _ _ ℂ) (a₁, i) (y, k) else 0) *
            star (if m₁ = x then (U : Matrix _ _ ℂ) (a₂, j) (y, k) else 0)) =
          ∑ y : AncA, ∑ k : ι,
            (U : Matrix _ _ ℂ) (a₁, i) (y, k) * star ((U : Matrix _ _ ℂ) (a₂, j) (y, k)) := by
        trans ∑ x : AncM, if m₁ = x then
            ∑ y : AncA, ∑ k : ι,
              (U : Matrix _ _ ℂ) (a₁, i) (y, k) * star ((U : Matrix _ _ ℂ) (a₂, j) (y, k))
          else 0
        · refine Finset.sum_congr rfl fun x _ ↦ ?_
          by_cases hx : m₁ = x
          · simp [hx]
          · simp [hx]
        · simp
      rw [hstep]
      have hU := congrFun (congrFun (Unitary.coe_mul_star_self U) (a₁, i)) (a₂, j)
      simp only [Matrix.mul_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_apply, Matrix.one_apply, Fintype.sum_prod_type] at hU
      rw [hU]
      simp [Prod.ext_iff]
    · have hzero :
          (∑ x : AncM, ∑ y : AncA, ∑ k : ι,
            (if m₁ = x then (U : Matrix _ _ ℂ) (a₁, i) (y, k) else 0) *
            star (if m₂ = x then (U : Matrix _ _ ℂ) (a₂, j) (y, k) else 0)) = 0 := by
        refine Finset.sum_eq_zero fun x _ ↦ Finset.sum_eq_zero fun y _ ↦
          Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases h1 : m₁ = x
        · subst h1
          have h2 : m₂ ≠ m₁ := Ne.symm hm
          simp [h2]
        · simp [h1]
      rw [hzero]
      have hne : ((m₁, a₁), i) ≠ ((m₂, a₂), j) := fun h ↦
        hm (congrArg (fun t ↦ t.1.1) h)
      simp [hne]⟩

/-- **Product of separate block encodings (`main.tex:327`)**: given unitary block encodings `U_M`
of `M` (with factor `α_M`) and `U_A` of `A` (with factor `α_A`), composing them on separate ancilla
registers produces a unitary block encoding of `M * A` with subnormalization factor `α_M * α_A`. -/
def BlockEncoding.mul {ι AncM AncA : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype AncM] [DecidableEq AncM] [Fintype AncA] [DecidableEq AncA]
    {M A : Matrix ι ι ℂ} {αM αA : ℝ} {ancM0 : AncM} {ancA0 : AncA}
    (UM : BlockEncoding M αM ancM0) (UA : BlockEncoding A αA ancA0) :
    BlockEncoding (M * A) (αM * αA) (ancM0, ancA0) where
  unitary := liftLeftUnitary UM.unitary * liftRightUnitary UA.unitary
  α_pos := mul_pos UM.α_pos UA.α_pos
  is_block i j := by
    simp only [Submonoid.coe_mul, Matrix.mul_apply, liftLeftUnitary, liftRightUnitary,
      Matrix.of_apply, Fintype.sum_prod_type]
    trans ∑ m : AncM, if m = ancM0 then
        ∑ a : AncA, if ancA0 = a then
          ∑ k : ι, (UM.unitary : Matrix _ _ ℂ) (ancM0, i) (ancM0, k) *
            (UA.unitary : Matrix _ _ ℂ) (ancA0, k) (ancA0, j)
        else 0
      else 0
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : m = ancM0
      · subst hm
        simp only [↓reduceIte]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        by_cases ha : ancA0 = a
        · subst ha; simp
        · simp [ha]
      · simp [hm]
    · simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, UM.is_block,
        UA.is_block, Complex.ofReal_mul, mul_inv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring

/-! ### 3. Effective Condition Number and Preconditioning No-Go Theorem (`Section 5.1`) -/

/-- Effective condition number `κ = α * ‖A⁻¹‖` of a matrix `A` block-encoded with subnormalization
factor `α` (`main.tex:305`). -/
noncomputable def effConditionNumber {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (α : ℝ) : ℝ :=
  α * ‖Ring.inverse A‖

/-- For invertible `A` and `α > 0`, `effConditionNumber A α = ‖(A / α)⁻¹‖` (`main.tex:305`). -/
theorem effConditionNumber_eq_norm_inv_scaled {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : IsUnit A) {α : ℝ} (hα : 0 < α) :
    effConditionNumber A α = ‖Ring.inverse ((α : 𝕜)⁻¹ • A)‖ := by
  have hαk : (α : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hα
  have hscaled_unit : IsUnit ((α : 𝕜)⁻¹ • A) :=
    hA.smul (Units.mk0 (α : 𝕜)⁻¹ (inv_ne_zero hαk))
  have hinv_eq : Ring.inverse ((α : 𝕜)⁻¹ • A) = (α : 𝕜) • Ring.inverse A := by
    apply (hscaled_unit.mul_left_cancel)
    rw [Ring.mul_inverse_cancel _ hscaled_unit]
    rw [smul_mul_smul_comm, inv_mul_cancel₀ hαk, one_smul, Ring.mul_inverse_cancel _ hA]
  rw [hinv_eq, norm_smul, RCLike.norm_ofReal, abs_of_pos hα]
  rfl

/-- Since `α ≥ ‖A‖`, the effective condition number always dominates the true condition number
`K(A) = TauCeti.conditionNumber A` (`main.tex:305`). -/
theorem conditionNumber_le_effConditionNumber {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} {α : ℝ} (hα : ‖A‖ ≤ α) :
    TauCeti.conditionNumber A ≤ effConditionNumber A α := by
  rw [TauCeti.conditionNumber_def, effConditionNumber]
  exact mul_le_mul_of_nonneg_right hα (norm_nonneg _)

/-- **Submultiplicativity inverse bound (`eq:submult_2norm_bound`, `main.tex:336-338`)**:
for any invertible matrices `B` and `C`, `‖B⁻¹ C⁻¹‖ · ‖C‖ ≥ ‖B⁻¹‖`. -/
theorem inv_mul_inv_norm_mul_ge {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {B C : Matrix ι ι 𝕜} (hC : IsUnit C) :
    ‖Ring.inverse B‖ ≤ ‖Ring.inverse B * Ring.inverse C‖ * ‖C‖ := by
  calc
    ‖Ring.inverse B‖ = ‖Ring.inverse B * 1‖ := by rw [mul_one]
    _ = ‖Ring.inverse B * (Ring.inverse C * C)‖ := by rw [Ring.inverse_mul_cancel _ hC]
    _ = ‖(Ring.inverse B * Ring.inverse C) * C‖ := by rw [mul_assoc]
    _ ≤ ‖Ring.inverse B * Ring.inverse C‖ * ‖C‖ := Matrix.l2_opNorm_mul _ _

/-- Quotient form of `eq:submult_2norm_bound` (`main.tex:337`):
`‖B⁻¹ C⁻¹‖ ≥ ‖B⁻¹‖ / ‖C‖` whenever `‖C‖ > 0` (in particular, for any invertible `C` on nonempty
index type `ι`). -/
theorem inv_mul_inv_norm_ge_div {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜] [Nonempty ι]
    {B C : Matrix ι ι 𝕜} (hC : IsUnit C) :
    ‖Ring.inverse B‖ / ‖C‖ ≤ ‖Ring.inverse B * Ring.inverse C‖ := by
  have hC_ne : C ≠ 0 := by
    intro h0
    subst h0
    obtain ⟨u, hu⟩ := hC
    have h1 : (1 : Matrix ι ι 𝕜) = 0 := by
      calc
        (1 : Matrix ι ι 𝕜) = (u : Matrix ι ι 𝕜) * (u⁻¹ : Matrix ι ι 𝕜) := by simp
        _ = 0 * (u⁻¹ : Matrix ι ι 𝕜) := by rw [hu]
        _ = 0 := zero_mul _
    obtain ⟨i⟩ := ‹Nonempty ι›
    have := congrFun (congrFun h1 i) i
    simp at this
  have hC_pos : 0 < ‖C‖ := norm_pos_iff.mpr hC_ne
  exact (div_le_iff₀ hC_pos).mpr (inv_mul_inv_norm_mul_ge hC)

/-- **Section 5.1 Preconditioning No-Go Theorem (`main.tex:339-347`)**:
separately block encoding a preconditioner `M` (with factor `α_M ≥ ‖M‖`) and the system matrix `A`
(with factor `α_A ≥ ‖A‖`) and multiplying them to encode `M * A` with factor `α_M * α_A` can never
reduce the effective condition number below `K(A) = ‖A‖ · ‖A⁻¹‖`. -/
theorem separate_blockEncoding_precond_no_improvement {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A M : Matrix ι ι 𝕜} (hA : IsUnit A) (hM : IsUnit M)
    {αA αM : ℝ} (hαA : ‖A‖ ≤ αA) (hαM : ‖M‖ ≤ αM) :
    TauCeti.conditionNumber A ≤ effConditionNumber (M * A) (αM * αA) := by
  have hinv_mul : Ring.inverse (M * A) = Ring.inverse A * Ring.inverse M := by
    obtain ⟨uA, rfl⟩ := hA
    obtain ⟨uM, rfl⟩ := hM
    rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      _root_.mul_inv_rev, Units.val_mul]
  rw [TauCeti.conditionNumber_def, effConditionNumber, hinv_mul]
  have hsub := inv_mul_inv_norm_mul_ge (B := A) hM
  have hαM0 : 0 ≤ αM := (norm_nonneg M).trans hαM
  have hαA0 : 0 ≤ αA := (norm_nonneg A).trans hαA
  calc
    ‖A‖ * ‖Ring.inverse A‖
      ≤ ‖A‖ * (‖Ring.inverse A * Ring.inverse M‖ * ‖M‖) :=
        mul_le_mul_of_nonneg_left hsub (norm_nonneg A)
    _ = (‖M‖ * ‖A‖) * ‖Ring.inverse A * Ring.inverse M‖ := by ring
    _ ≤ (αM * αA) * ‖Ring.inverse A * Ring.inverse M‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        exact mul_le_mul hαM hαA (norm_nonneg A) hαM0

/-- **Preconditioning No-Go Theorem on `BlockEncoding` structures (`main.tex:326-347`)**:
for any unitary block encodings `U_M` of `M` and `U_A` of `A` (with invertible `M` and `A`), the
effective condition number of the composed block encoding `U_M.mul U_A` is at least `K(A)`. -/
theorem BlockEncoding.precond_effConditionNumber_ge {ι AncM AncA : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype AncM] [DecidableEq AncM] [Fintype AncA] [DecidableEq AncA]
    {A M : Matrix ι ι ℂ} {αA αM : ℝ} {ancM0 : AncM} {ancA0 : AncA}
    (hA : IsUnit A) (hM : IsUnit M)
    (UM : BlockEncoding M αM ancM0) (UA : BlockEncoding A αA ancA0) :
    TauCeti.conditionNumber A ≤ effConditionNumber (M * A) (αM * αA) :=
  separate_blockEncoding_precond_no_improvement hA hM UA.norm_le_alpha UM.norm_le_alpha

/-- **SVA Preconditioning No-Go Corollary (`main.tex:349`)**:
even after applying singular value amplification individually to `U_A` (reducing `α_A` to
`α_A / γ_A ≥ ‖A‖`) and `U_M` (reducing `α_M` to `α_M / γ_M ≥ ‖M‖`), the effective condition number
of the composed block encoding `U_{MA}` still satisfies `κ ≥ K(A)`. -/
theorem sva_separate_blockEncoding_no_improvement {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [RCLike 𝕜] {A M : Matrix ι ι 𝕜} (hA : IsUnit A) (hM : IsUnit M)
    {αA αM γA γM : ℝ} (hA' : ‖A‖ ≤ αA / γA) (hM' : ‖M‖ ≤ αM / γM) :
    TauCeti.conditionNumber A ≤ effConditionNumber (M * A) ((αM * αA) / (γM * γA)) := by
  have hdiv : (αM * αA) / (γM * γA) = (αM / γM) * (αA / γA) := by ring
  rw [hdiv]
  exact separate_blockEncoding_precond_no_improvement hA hM hA' hM'

/-! ### 4. Appendix D: QLS Solution State Invariance and `log(1/ε)` Scaling -/

/-- The normalized QLS solution state `|x⟩ = A⁻¹ b / ‖A⁻¹ b‖` in `EuclideanSpace 𝕜 ι`
(`main.tex:570`). -/
noncomputable def normalizedSolutionState {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    (A : Matrix ι ι 𝕜) (b : ι → 𝕜) : EuclideanSpace 𝕜 ι :=
  let v : EuclideanSpace 𝕜 ι := WithLp.toLp 2 (Ring.inverse A *ᵥ b)
  (‖v‖ : 𝕜)⁻¹ • v

/-- Positive rescaling `A ↦ α⁻¹ • A` leaves the normalized QLS solution state unchanged
(`main.tex:568-571`). -/
theorem normalizedSolutionState_rescale {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A : Matrix ι ι 𝕜} (hA : IsUnit A) {α : ℝ} (hα : 0 < α) (b : ι → 𝕜) :
    normalizedSolutionState ((α : 𝕜)⁻¹ • A) b = normalizedSolutionState A b := by
  have hαk : (α : 𝕜) ≠ 0 := by exact_mod_cast ne_of_gt hα
  have hscaled_unit : IsUnit ((α : 𝕜)⁻¹ • A) :=
    hA.smul (Units.mk0 (α : 𝕜)⁻¹ (inv_ne_zero hαk))
  have hinv_eq : Ring.inverse ((α : 𝕜)⁻¹ • A) = (α : 𝕜) • Ring.inverse A := by
    apply hscaled_unit.mul_left_cancel
    rw [Ring.mul_inverse_cancel _ hscaled_unit, smul_mul_smul_comm, inv_mul_cancel₀ hαk,
      one_smul, Ring.mul_inverse_cancel _ hA]
  unfold normalizedSolutionState
  dsimp only
  rw [hinv_eq, Matrix.smul_mulVec, WithLp.toLp_smul, norm_smul, RCLike.norm_ofReal,
    abs_of_pos hα, RCLike.ofReal_mul, mul_inv, smul_smul]
  have hcancel : (α : 𝕜)⁻¹ * (‖WithLp.toLp 2 (Ring.inverse A *ᵥ b)‖ : 𝕜)⁻¹ * (α : 𝕜) =
      (‖WithLp.toLp 2 (Ring.inverse A *ᵥ b)‖ : 𝕜)⁻¹ := by
    rw [mul_comm (α : 𝕜)⁻¹, mul_assoc, inv_mul_cancel₀ hαk, mul_one]
  rw [hcancel]

/-- Left-preconditioning `(A, b) ↦ (M * A, M *ᵥ b)` leaves the normalized QLS solution state
unchanged (`main.tex:568-571`). -/
theorem normalizedSolutionState_precond {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι] [RCLike 𝕜]
    {A M : Matrix ι ι 𝕜} (hA : IsUnit A) (hM : IsUnit M) (b : ι → 𝕜) :
    normalizedSolutionState (M * A) (M *ᵥ b) = normalizedSolutionState A b := by
  have hinv_mul : Ring.inverse (M * A) = Ring.inverse A * Ring.inverse M := by
    obtain ⟨uA, rfl⟩ := hA
    obtain ⟨uM, rfl⟩ := hM
    rw [← Units.val_mul, Ring.inverse_unit, Ring.inverse_unit, Ring.inverse_unit,
      _root_.mul_inv_rev, Units.val_mul]
  unfold normalizedSolutionState
  dsimp only
  rw [hinv_mul, Matrix.mulVec_mulVec, mul_assoc, Ring.inverse_mul_cancel _ hM, mul_one]

/-- If the required accuracy satisfies `ε ≥ c⁻¹ · N⁻ᵖ` (`ε⁻¹ ≤ c · Nᵖ`), then
`log(1 / ε) ≤ log c + p · log N` (`main.tex:572`). -/
theorem log_inv_eps_le_of_poly_bound {ε c N : ℝ} {p : ℕ}
    (hε : 0 < ε) (hc : 0 < c) (hN : 0 < N) (hbound : ε⁻¹ ≤ c * N ^ p) :
    Real.log (1 / ε) ≤ Real.log c + p * Real.log N := by
  rw [one_div]
  calc
    Real.log ε⁻¹ ≤ Real.log (c * N ^ p) :=
      Real.log_le_log (inv_pos.mpr hε) hbound
    _ = Real.log c + Real.log (N ^ p) :=
      Real.log_mul (ne_of_gt hc) (pow_ne_zero p (ne_of_gt hN))
    _ = Real.log c + p * Real.log N := by rw [Real.log_pow]

end Papers.arxiv_2508_07125
