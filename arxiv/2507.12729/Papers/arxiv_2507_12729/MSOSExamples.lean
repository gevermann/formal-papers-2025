module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alex Dunbar, Elizabeth Newman, "Tensor-Tensor Products, Group Representations, and Semidefinite
Programming", arXiv:2507.12729 (2025-07-17), https://arxiv.org/abs/2507.12729. Original paper
copyright (c) 2025 Alex Dunbar and Elizabeth Newman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2507.12729/README.md. -/

public import Papers.arxiv_2507_12729.InvariantSDP
public import Papers.arxiv_2507_12729.MSOS

import Mathlib.Algebra.DirectSum.Internal
import Mathlib.Algebra.Order.Star.Real
import Mathlib.RepresentationTheory.Maschke
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# $M$-SOS Examples: $S_3$ Orthogonal Construction and $S_2$ Multiplicity Counterexample

Formalization of the two Section `\label{sec:MSOS}` examples from
`main.tex` (`arXiv:2507.12729v1`, lines 1517–1563), verified under
standard Lean axioms:

1. The $S_3$ orthogonal symmetry-adapted matrix $M \in \mathrm{O}_3(\mathbb{R})$, equivariant tube
   basis $\{\mathbf{q}_1, \mathbf{q}_2\}$, $M$-SOS Gram tensor $\mathcal{Q}$, explicit three-squares
   expansion of $f(x, y)$, and $S_3$-invariance (`main.tex:1517-1541`).
2. The $S_2$ multiplicity-two counterexample (`\label{ex:HighMult_not_MSOS}`, `main.tex:1545-1563`),
   showing that an $S_2$-invariant SOS quadratic form $f(x) = (x_1 + x_2 + x_3)^2 + (x_2 - x_3)^2$
   need not be $M$-SOS when the trivial representation has multiplicity $2$.

## Main declarations and source correspondence

* `main.tex` (`arXiv:2507.12729v1`, Section `\label{sec:MSOS}`):
  * $S_3$ orthogonal $M$-SOS example (`main.tex:1517-1541`): `sym3OrthM`,
    `sym3OrthM_mem_orthogonalGroup`, `sym3OrthQ1`, `sym3OrthQ2`,
    `isSymmetryAdaptedMatrix_sym3OrthM`, `isRepEquivariant_sym3OrthM_iff`,
    `sym3ExampleGramTensor`, `sym3ExamplePoly`, `isGramTensor_sym3Example`,
    `isMSOSPoly_sym3ExamplePoly`, `sym3ExamplePoly_eq_three_squares`,
    `kronPolyAction_sym3ExamplePoly`, `rename_sym3ExamplePoly`.
  * $S_2$ multiplicity-two counterexample (`\label{ex:HighMult_not_MSOS}`, `main.tex:1545-1563`):
    `isMSOSPoly_quadVarVec_one_iff_isDiag`, `sym2Swap23Rep`, `sym2Subrep`,
    `isInternal_sym2Subrep`, `isIrreducible_sym2Subrep`,
    `nonempty_equiv_sym2Subrep0_sym2Subrep1`, `sym2OrthM`, `sym2OrthM_mem_orthogonalGroup`,
    `isSymmetryAdaptedMatrix_sym2OrthM`, `sym2CounterexamplePoly`,
    `sym2CounterexamplePoly_eq_expanded`, `isSumSq_sym2CounterexamplePoly`,
    `kronPolyAction_sym2CounterexamplePoly`, `sym2GramMatrix`, `posSemidef_sym2GramMatrix`,
    `quadFormPoly_sym2GramMatrix`, `sym2OrthM_conj_sym2GramMatrix`,
    `not_isDiag_sym2OrthM_conj_sym2GramMatrix`, `not_isMSOSPoly_sym2CounterexamplePoly`.
-/

public section

open scoped Matrix Kronecker

namespace Papers.arxiv_2507_12729

private lemma isUnit_of_mem_orthogonalGroup_ex {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) : IsUnit M :=
  ⟨⟨M, Mᵀ, (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM,
    (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM⟩, rfl⟩

/-! ### 1. $S_3$ Orthogonal $M$-SOS Quadratic Form Example (`main.tex:1517-1541`) -/

section Sym3MSOSExample

/-- Orthogonal symmetry-adapted transformation matrix $M \in \mathrm{O}_3(\mathbb{R})$ for the $S_3$
permutation representation (`main.tex:1521`). -/
noncomputable def sym3OrthM : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, _ => -(1 / Real.sqrt 3)
    | 1, 0 => 1 / Real.sqrt 2
    | 1, 1 => 0
    | 1, _ => -(1 / Real.sqrt 2)
    | _, 1 => -(2 / Real.sqrt 6)
    | _, _ => 1 / Real.sqrt 6

theorem sym3OrthM_eq_matrix :
    sym3OrthM = !![-(1 / Real.sqrt 3), -(1 / Real.sqrt 3), -(1 / Real.sqrt 3);
      1 / Real.sqrt 2, 0, -(1 / Real.sqrt 2);
      1 / Real.sqrt 6, -(2 / Real.sqrt 6), 1 / Real.sqrt 6] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym3OrthM]

private lemma sq_inv_sqrt_two : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
  rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma sq_inv_sqrt_three : (Real.sqrt 3)⁻¹ ^ 2 = 1 / 3 := by
  rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma sq_inv_sqrt_six : (Real.sqrt 6)⁻¹ ^ 2 = 1 / 6 := by
  rw [sq, ← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]

private lemma sqrt_six_eq : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

private lemma sqrt_eighteen_eq : Real.sqrt 18 = 3 * Real.sqrt 2 := by
  have h18 : (18 : ℝ) = 3 ^ 2 * 2 := by norm_num
  rw [h18, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- `sym3OrthM` is an orthogonal $3 \times 3$ matrix. -/
theorem sym3OrthM_mem_orthogonalGroup : sym3OrthM ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.sum_univ_three, sym3OrthM, Matrix.transpose_apply, Matrix.of_apply, ↓reduceIte,
      Fin.reduceEq, one_div]
  · linear_combination 3 * sq_inv_sqrt_three
  · ring
  · ring
  · ring
  · linear_combination 2 * sq_inv_sqrt_two
  · ring
  · ring
  · ring
  · linear_combination 6 * sq_inv_sqrt_six

/-- First basis tube $\mathbf{q}_1 = (-\sqrt{3}) \mathrm{tube}(1, 1, 1)$
(`main.tex:1521`). -/
noncomputable def sym3OrthQ1 : Fin 1 → Fin 1 → Fin 3 → ℝ :=
  tube (fun _ ↦ -Real.sqrt 3)

theorem sym3OrthQ1_def : sym3OrthQ1 = tube (fun _ ↦ -Real.sqrt 3) := (rfl)

/-- Second basis tube $\mathbf{q}_2 = \sqrt{18} \mathrm{tube}(-1, \sqrt{3}, 1)$
(`main.tex:1521`). -/
noncomputable def sym3OrthQ2 : Fin 1 → Fin 1 → Fin 3 → ℝ :=
  tube (Real.sqrt 18 • ![-1, Real.sqrt 3, 1])

theorem sym3OrthQ2_def : sym3OrthQ2 = tube (Real.sqrt 18 • ![-1, Real.sqrt 3, 1]) := (rfl)

/-- Transform-domain vector $M \mathrm{vec}(\mathbf{q}_1) = (3, 0, 0)^\top$. -/
theorem sym3OrthM_mulVec_q1 : sym3OrthM *ᵥ vec sym3OrthQ1 = ![3, 0, 0] := by
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      sym3OrthM, sym3OrthQ1_def, vec_tube, Matrix.of_apply, Matrix.cons_val_zero]
    field_simp [hs3]; ring
  · simp only [Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sym3OrthM, sym3OrthQ1_def, vec_tube, Matrix.of_apply,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · simp only [Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sym3OrthM, sym3OrthQ1_def, vec_tube, Matrix.of_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    ring

/-- Transform-domain vector $M \mathrm{vec}(\mathbf{q}_2) = (-3\sqrt{2}, -6, -6)^\top$. -/
theorem sym3OrthM_mulVec_q2 :
    sym3OrthM *ᵥ vec sym3OrthQ2 = ![-(3 * Real.sqrt 2), -6, -6] := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.val_zero, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      sym3OrthM, sym3OrthQ2_def, vec_tube, Pi.smul_apply, smul_eq_mul, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, sqrt_eighteen_eq]
    field_simp [hs3]; ring
  · simp only [Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sym3OrthM, sym3OrthQ2_def, vec_tube, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sqrt_eighteen_eq]
    field_simp [hs2]; ring
  · simp only [Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, sym3OrthM, sym3OrthQ2_def, vec_tube, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, sqrt_eighteen_eq, sqrt_six_eq]
    field_simp [hs2, hs3]; ring

private lemma sym3OrthM_conj_apply (g : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    (sym3OrthM * (symGroupPermRep ℝ 3 g : Matrix (Fin 3) (Fin 3) ℝ) * sym3OrthMᵀ) i j =
      ∑ k : Fin 3, sym3OrthM i k * sym3OrthM j (g⁻¹ k) := by
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hent : ((symGroupPermRep ℝ 3 g : Matrix (Fin 3) (Fin 3) ℝ) * sym3OrthMᵀ) k j =
      sym3OrthM j (g⁻¹ k) := by
    have h1 := congrFun (symGroupPermRep_mulVec (𝕜 := ℝ) g (fun r ↦ sym3OrthMᵀ r j)) k
    simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply] using h1
  rw [hent]

private lemma sym3OrthM_row0_eq (k : Fin 3) : sym3OrthM 0 k = -(1 / Real.sqrt 3) := by
  fin_cases k <;> simp [sym3OrthM]

private lemma sym3OrthM_row_sum_eq_zero {i : Fin 3} (hi : i ≠ 0) :
    ∑ k : Fin 3, sym3OrthM i k = 0 := by
  fin_cases i
  · exact absurd rfl hi
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, sym3OrthM,
      Matrix.of_apply]
    ring
  · simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, sym3OrthM,
      Matrix.of_apply]
    ring

private lemma sym3OrthM_conj_zero_left (g : Equiv.Perm (Fin 3)) (j : Fin 3) (hj : j ≠ 0) :
    (sym3OrthM * (symGroupPermRep ℝ 3 g : Matrix (Fin 3) (Fin 3) ℝ) * sym3OrthMᵀ) 0 j = 0 := by
  rw [sym3OrthM_conj_apply]
  simp_rw [sym3OrthM_row0_eq, ← Finset.mul_sum, Equiv.sum_comp g⁻¹ (fun k ↦ sym3OrthM j k),
    sym3OrthM_row_sum_eq_zero hj, mul_zero]

private lemma sym3OrthM_conj_zero_right (g : Equiv.Perm (Fin 3)) (i : Fin 3) (hi : i ≠ 0) :
    (sym3OrthM * (symGroupPermRep ℝ 3 g : Matrix (Fin 3) (Fin 3) ℝ) * sym3OrthMᵀ) i 0 = 0 := by
  rw [sym3OrthM_conj_apply]
  simp_rw [sym3OrthM_row0_eq, ← Finset.sum_mul, sym3OrthM_row_sum_eq_zero hi, zero_mul]

/-- `sym3OrthM` is an orthogonal symmetry-adapted matrix for the $S_3$ permutation representation
with block dimensions `(1, 2)` (`main.tex:1521`). -/
theorem isSymmetryAdaptedMatrix_sym3OrthM :
    IsSymmetryAdaptedMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
      sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) := by
  have hb0 : blockEquiv sym3Dim sym3Dim_sum ⟨0, 0⟩ = 0 := rfl
  have hb1 : ∀ r : Fin 2, blockEquiv sym3Dim sym3Dim_sum ⟨1, r⟩ = r.succ := fun r ↦ by
    fin_cases r <;> rfl
  have hinv : (orthogonalToGL sym3OrthM_mem_orthogonalGroup : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ =
      sym3OrthMᵀ := by
    rw [coe_orthogonalToGL, Matrix.inv_eq_right_inv
      ((Matrix.mem_orthogonalGroup_iff (A := sym3OrthM)).mp sym3OrthM_mem_orthogonalGroup)]
  have hblock : ∀ g : Equiv.Perm (Fin 3), IsBlockDiagBy sym3Dim sym3Dim_sum
      ((orthogonalToGL sym3OrthM_mem_orthogonalGroup : Matrix (Fin 3) (Fin 3) ℝ) *
        (symGroupPermRep ℝ 3 g : Matrix (Fin 3) (Fin 3) ℝ) *
        (orthogonalToGL sym3OrthM_mem_orthogonalGroup : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) := by
    intro g; rw [isBlockDiagBy_iff]; intro j₁ j₂ hj r₁ r₂
    rw [hinv, coe_orthogonalToGL]
    fin_cases j₁ <;> fin_cases j₂
    · exact False.elim (hj rfl)
    · dsimp only [Fin.zero_eta, Fin.mk_one] at r₁ r₂ hj ⊢
      rw [Fin.fin_one_eq_zero r₁, hb0, hb1 r₂]
      exact sym3OrthM_conj_zero_left g r₂.succ (Fin.succ_ne_zero r₂)
    · dsimp only [Fin.zero_eta, Fin.mk_one] at r₁ r₂ hj ⊢
      rw [Fin.fin_one_eq_zero r₂, hb0, hb1 r₁]
      exact sym3OrthM_conj_zero_right g r₁.succ (Fin.succ_ne_zero r₁)
    · exact False.elim (hj rfl)
  have h_real1 : (adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
      sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 1).IsOfRealType := by
    rw [Representation.isOfRealType_iff]
    refine ⟨inferInstance, fun T ↦ ?_⟩
    let X : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix' T.1
    let σ₁ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    let σ₂ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    have hσ₁ : σ₁⁻¹ 0 = 2 ∧ σ₁⁻¹ 1 = 1 ∧ σ₁⁻¹ 2 = 0 := by decide
    have hσ₂ : σ₂⁻¹ 0 = 1 ∧ σ₂⁻¹ 1 = 0 ∧ σ₂⁻¹ 2 = 2 := by decide
    have hA1 : adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
        sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) σ₁ 1 = !![-1, 0; 0, 1] := by
      ext i j
      rw [adaptedBlockMatrix_def, Matrix.submatrix_apply, hinv, coe_orthogonalToGL, hb1 i, hb1 j,
        sym3OrthM_conj_apply, Fin.sum_univ_three]
      simp only [hσ₁.1, hσ₁.2.1, hσ₁.2.2]
      fin_cases i <;> fin_cases j
      · simp only [Fin.zero_eta, Fin.succ_zero_eq_one, Fin.val_zero, Fin.val_one, Fin.val_two,
          sym3OrthM, Matrix.of_apply, Matrix.cons_val_zero, one_div]
        linear_combination -(2 * sq_inv_sqrt_two)
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          Fin.val_zero, Fin.val_one, Fin.val_two, sym3OrthM, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          Fin.val_zero, Fin.val_one, Fin.val_two, sym3OrthM, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      · simp only [Fin.mk_one, Fin.succ_one_eq_two, Fin.val_zero, Fin.val_one, Fin.val_two,
          sym3OrthM, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, one_div]
        linear_combination 6 * sq_inv_sqrt_six
    have hA2_01 : adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
        sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) σ₂ 1 0 1 ≠ 0 := by
      rw [adaptedBlockMatrix_def, Matrix.submatrix_apply, hinv, coe_orthogonalToGL, hb1 0, hb1 1,
        sym3OrthM_conj_apply]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hval : (∑ k : Fin 3, sym3OrthM (0 : Fin 2).succ k *
          sym3OrthM (1 : Fin 2).succ (σ₂⁻¹ k)) = -(3 / (Real.sqrt 2 * Real.sqrt 6)) := by
        rw [Fin.sum_univ_three]
        simp only [hσ₂.1, hσ₂.2.1, hσ₂.2.2, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          Fin.val_zero, Fin.val_one, Fin.val_two, sym3OrthM, Matrix.of_apply]
        field_simp [hs2, hs6]; ring
      rw [hval]; exact neg_ne_zero.mpr (by positivity)
    have hcomm (g : Equiv.Perm (Fin 3)) :
        X * adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
            sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) g 1 =
          adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
            sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) g 1 * X := by
      apply LinearMap.toMatrix'.symm.injective
      apply LinearMap.ext; intro v; ext r
      have hTg := LinearMap.congr_fun ((Representation.mem_endSubalgebra_iff.mp T.2) g) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply] at hTg
      have hL : (LinearMap.toMatrix'.symm
          (X * adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
            sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) g 1)) v r =
          (T.1 (adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
            sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 1 g v)) r := by
        simp [X, adaptedBlockRep_apply]
      have hR : (LinearMap.toMatrix'.symm
          (adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
            sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) g 1 * X)) v r =
          (adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
            sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 1 g (T.1 v)) r := by
        simp [X, adaptedBlockRep_apply]
      rw [hL, hR]; exact congrFun hTg r
    have hc1 := hcomm σ₁; rw [hA1] at hc1
    have h01 : X 0 1 = 0 := by
      have h := congrFun (congrFun hc1 0) 1
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have h10 : X 1 0 = 0 := by
      have h := congrFun (congrFun hc1 1) 0
      simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one] at h
      linarith
    have h00_11 : X 0 0 = X 1 1 := by
      let A2 : Matrix (Fin 2) (Fin 2) ℝ :=
        adaptedBlockMatrix (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
          sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) σ₂ 1
      have h : (X * A2) 0 1 = (A2 * X) 0 1 := congrFun (congrFun (hcomm σ₂) 0) 1
      rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, h01] at h
      have h' : X 0 0 * A2 0 1 = X 1 1 * A2 0 1 := by linarith
      exact mul_right_cancel₀ hA2_01 h'
    let c : ℝ := X 0 0
    refine ⟨c, Subtype.ext <| LinearMap.ext fun v ↦ funext fun r ↦ ?_⟩
    have hX : X = c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [c, h01, h10, ← h00_11]
    have hv : T.1 v r = (X *ᵥ v) r := by simp [X]
    change c * v r = T.1 v r
    rw [hv, hX, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
  have hfin0 : Module.finrank ℝ (Fin (sym3Dim 0) → ℝ) = 1 :=
    Module.finrank_fin_fun (R := ℝ) (n := 1)
  have hirred0 : (adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
      sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 0).IsIrreducible :=
    Representation.isIrreducible_of_finrank_eq_one _ hfin0
  have hreal0 : (adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
      sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 0).IsOfRealType :=
    Representation.isOfRealType_of_finrank_eq_one _ hfin0
  have hirred1 : (adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
      sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 1).IsIrreducible := by
    have : NeZero (Nat.card (Equiv.Perm (Fin 3)) : ℝ) :=
      ⟨Nat.cast_ne_zero.mpr (Nat.card_pos.ne')⟩
    let ρ₁ := adaptedBlockRep (orthogonalToGL sym3OrthM_mem_orthogonalGroup)
      sym3Dim sym3Dim_sum (symGroupPermRep ℝ 3) hblock 1
    have hfin : Module.finrank ℝ (ρ₁.IntertwiningMap ρ₁) = 1 := by
      rw [ρ₁.intertwiningLinearEquivEndSubalgebra.finrank_eq]
      exact (Representation.isOfRealType_iff_finrank_eq_one ρ₁).mp h_real1
    exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one hfin
  refine ⟨hblock, fun j ↦ ?_, fun j ↦ ?_⟩ <;> fin_cases j <;>
    first | exact hirred0 | exact hirred1 | exact hreal0 | exact h_real1

/-- The equivariant tube subspace for `sym3OrthM` equals $\mathrm{span}_{\mathbb{R}}
\{\mathbf{q}_1, \mathbf{q}_2\}$ (`main.tex:1525`). -/
theorem sym3OrthEquivariantSubspace_eq_span :
    equivariantTubeSubspace ℝ sym3Dim sym3Dim_sum
      (orthogonalToGL sym3OrthM_mem_orthogonalGroup) =
      Submodule.span ℝ ({sym3OrthQ1, sym3OrthQ2} : Set (Fin 1 → Fin 1 → Fin 3 → ℝ)) := by
  have hb0 : blockEquiv sym3Dim sym3Dim_sum ⟨0, 0⟩ = 0 := rfl
  have hb10 : blockEquiv sym3Dim sym3Dim_sum ⟨1, 0⟩ = 1 := rfl
  have hb11 : blockEquiv sym3Dim sym3Dim_sum ⟨1, 1⟩ = 2 := rfl
  have hmem_iff (a : Fin 1 → Fin 1 → Fin 3 → ℝ) :
      a ∈ equivariantTubeSubspace ℝ sym3Dim sym3Dim_sum
        (orthogonalToGL sym3OrthM_mem_orthogonalGroup) ↔
        (sym3OrthM *ᵥ vec a) 1 = (sym3OrthM *ᵥ vec a) 2 := by
    rw [mem_equivariantTubeSubspace_iff]
    refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun h12 ↦ ?_⟩
    · have h1 := congrFun hc (blockEquiv sym3Dim sym3Dim_sum ⟨1, 0⟩)
      have h2 := congrFun hc (blockEquiv sym3Dim sym3Dim_sum ⟨1, 1⟩)
      rw [auxBlockOnesMatrix_mulVec_blockEquiv, coe_orthogonalToGL, hb10] at h1
      rw [auxBlockOnesMatrix_mulVec_blockEquiv, coe_orthogonalToGL, hb11] at h2
      exact h1.trans h2.symm
    · refine ⟨![(sym3OrthM *ᵥ vec a) 0, (sym3OrthM *ᵥ vec a) 1], ?_⟩
      ext k
      have hk := (blockEquiv sym3Dim sym3Dim_sum).apply_symm_apply k
      rw [← hk, auxBlockOnesMatrix_mulVec_blockEquiv, coe_orthogonalToGL]
      rcases (blockEquiv sym3Dim sym3Dim_sum).symm k with ⟨j, r⟩
      fin_cases j
      · dsimp only [Fin.zero_eta] at r ⊢; rw [Fin.fin_one_eq_zero r, hb0]; rfl
      · fin_cases r
        · dsimp only [Fin.zero_eta, Fin.mk_one]; rw [hb10]; rfl
        · dsimp only [Fin.mk_one]; rw [hb11]; exact h12.symm
  ext a
  rw [hmem_iff, Submodule.mem_span_pair]
  refine ⟨fun h12 ↦ ?_, fun ⟨α, β, hab⟩ ↦ ?_⟩
  · let v := sym3OrthM *ᵥ vec a
    let β : ℝ := -(v 1 / 6)
    let α : ℝ := (v 0 + 3 * Real.sqrt 2 * β) / 3
    refine ⟨α, β, ?_⟩
    apply vec_injective
    have hMmul : sym3OrthM *ᵥ vec (α • sym3OrthQ1 + β • sym3OrthQ2) = sym3OrthM *ᵥ vec a := by
      have hvec : vec (α • sym3OrthQ1 + β • sym3OrthQ2) =
          α • vec sym3OrthQ1 + β • vec sym3OrthQ2 := by ext k; rfl
      rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
        sym3OrthM_mulVec_q1, sym3OrthM_mulVec_q2]
      ext k; fin_cases k <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · simp only [α, v]; ring
      · simp only [β, v]; ring
      · simp only [β, v]; rw [← h12]; ring
    have hinv := congrArg (sym3OrthMᵀ *ᵥ ·) hMmul
    have hMT : sym3OrthMᵀ * sym3OrthM = 1 :=
      (Matrix.mem_orthogonalGroup_iff' (A := sym3OrthM)).mp sym3OrthM_mem_orthogonalGroup
    simpa only [Matrix.mulVec_mulVec, hMT, Matrix.one_mulVec] using hinv
  · subst hab
    have hvec : vec (α • sym3OrthQ1 + β • sym3OrthQ2) =
        α • vec sym3OrthQ1 + β • vec sym3OrthQ2 := by ext k; rfl
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      sym3OrthM_mulVec_q1, sym3OrthM_mulVec_q2]
    simp

/-- Equivariance characterization (`main.tex:1525`): $T_{\mathbf{a}} : \mathbb{R}_M \to
\mathbb{R}_M$ is $S_3$-equivariant iff $\mathbf{a} \in \mathrm{span}_{\mathbb{R}}
\{\mathbf{q}_1, \mathbf{q}_2\}$. -/
theorem isRepEquivariant_sym3OrthM_iff (a : Fin 1 → Fin 1 → Fin 3 → ℝ) :
    IsRepEquivariant (symGroupPermRep ℝ 3) (fun b ↦ tubeStarM sym3OrthM a b) ↔
      a ∈ Submodule.span ℝ ({sym3OrthQ1, sym3OrthQ2} : Set (Fin 1 → Fin 1 → Fin 3 → ℝ)) := by
  rw [← sym3OrthEquivariantSubspace_eq_span]
  simpa only [coe_orthogonalToGL] using
    isRepEquivariant_tubeStarM_iff_mem_equivariantTubeSubspace isSymmetryAdaptedMatrix_sym3OrthM a

/-- Explicit spatial tubal representative of $\mathbf{q}_1 + \mathbf{q}_2$ under `sym3OrthM`. -/
theorem tubalRep_sym3OrthM_q1_add_q2 :
    tubalRep sym3OrthM (sym3OrthQ1 + sym3OrthQ2) =
      !![-3 - Real.sqrt 2, 3 - Real.sqrt 2, 3 - Real.sqrt 2;
         3 - Real.sqrt 2, -3 - Real.sqrt 2, 3 - Real.sqrt 2;
         3 - Real.sqrt 2, 3 - Real.sqrt 2, -3 - Real.sqrt 2] := by
  have hinv : sym3OrthM⁻¹ = sym3OrthMᵀ :=
    Matrix.inv_eq_right_inv
      ((Matrix.mem_orthogonalGroup_iff (A := sym3OrthM)).mp sym3OrthM_mem_orthogonalGroup)
  have hvec : vec (sym3OrthQ1 + sym3OrthQ2) = vec sym3OrthQ1 + vec sym3OrthQ2 := by ext k; rfl
  rw [tubalRep_def, hinv, hvec, Matrix.mulVec_add, sym3OrthM_mulVec_q1, sym3OrthM_mulVec_q2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
      Pi.add_apply, sym3OrthM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte,
      Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, one_div] <;>
    first
    | linear_combination (3 - 3 * Real.sqrt 2) * sq_inv_sqrt_three - 6 * sq_inv_sqrt_two -
        6 * sq_inv_sqrt_six
    | linear_combination (3 - 3 * Real.sqrt 2) * sq_inv_sqrt_three + 6 * sq_inv_sqrt_two -
        6 * sq_inv_sqrt_six
    | linear_combination (3 - 3 * Real.sqrt 2) * sq_inv_sqrt_three + 12 * sq_inv_sqrt_six
    | linear_combination (3 - 3 * Real.sqrt 2) * sq_inv_sqrt_three - 24 * sq_inv_sqrt_six

/-- Explicit spatial tubal representative of $\mathbf{q}_2$ under `sym3OrthM`. -/
theorem tubalRep_sym3OrthM_q2 :
    tubalRep sym3OrthM sym3OrthQ2 =
      !![-(4 + Real.sqrt 2), 2 - Real.sqrt 2, 2 - Real.sqrt 2;
         2 - Real.sqrt 2, -(4 + Real.sqrt 2), 2 - Real.sqrt 2;
         2 - Real.sqrt 2, 2 - Real.sqrt 2, -(4 + Real.sqrt 2)] := by
  have hinv : sym3OrthM⁻¹ = sym3OrthMᵀ :=
    Matrix.inv_eq_right_inv
      ((Matrix.mem_orthogonalGroup_iff (A := sym3OrthM)).mp sym3OrthM_mem_orthogonalGroup)
  rw [tubalRep_def, hinv, sym3OrthM_mulVec_q2]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Fin.sum_univ_three,
      sym3OrthM, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, mul_zero,
      zero_mul, add_zero, zero_add, one_div] <;>
    first
    | linear_combination -(3 * Real.sqrt 2) * sq_inv_sqrt_three - 6 * sq_inv_sqrt_two -
        6 * sq_inv_sqrt_six
    | linear_combination -(3 * Real.sqrt 2) * sq_inv_sqrt_three + 6 * sq_inv_sqrt_two -
        6 * sq_inv_sqrt_six
    | linear_combination -(3 * Real.sqrt 2) * sq_inv_sqrt_three + 12 * sq_inv_sqrt_six
    | linear_combination -(3 * Real.sqrt 2) * sq_inv_sqrt_three - 24 * sq_inv_sqrt_six

/-- The $1 \times 2 \times 3$ factor tensor $\mathcal{B} = [\mathbf{q}_1 + \mathbf{q}_2,\;
\mathbf{q}_2]$ in the $S_3$ $M$-SOS quadratic form example (`main.tex:1529`). -/
noncomputable def sym3ExampleFactor : Fin 1 → Fin 2 → Fin 3 → ℝ :=
  fun _ j k ↦ match j.1 with
    | 0 => (sym3OrthQ1 + sym3OrthQ2) 0 0 k
    | _ => sym3OrthQ2 0 0 k

/-- The $2 \times 2 \times 3$ Gram tensor $\mathcal{Q} = \mathcal{B}^\top \star_M \mathcal{B}$
for the $S_3$ $M$-SOS quadratic form example (`main.tex:1529`). -/
noncomputable def sym3ExampleGramTensor : Fin 2 → Fin 2 → Fin 3 → ℝ :=
  starMProd sym3OrthM (starMConjTranspose sym3OrthM sym3ExampleFactor) sym3ExampleFactor

theorem sym3ExampleGramTensor_def :
    sym3ExampleGramTensor =
      starMProd sym3OrthM (starMConjTranspose sym3OrthM sym3ExampleFactor) sym3ExampleFactor :=
  (rfl)

/-- The $S_3$-invariant $M$-SOS quadratic form $f(x, y) \in \mathbb{R}[x_1, x_2, x_3, y_1, y_2,
y_3]$ (`main.tex:1529`). -/
noncomputable def sym3ExamplePoly : MvPolynomial (Fin 2 × Fin 3) ℝ :=
  gramTensorEval sym3OrthM sym3ExampleGramTensor (quadVarVec 2 3)

theorem sym3ExamplePoly_def :
    sym3ExamplePoly = gramTensorEval sym3OrthM sym3ExampleGramTensor (quadVarVec 2 3) := (rfl)

/-- Every tube of `sym3ExampleGramTensor` lies in the $S_3$-equivariant tube subspace. -/
theorem tubeOf_sym3ExampleGramTensor_mem (i j : Fin 2) :
    tubeOf sym3ExampleGramTensor i j ∈
      equivariantTubeSubspace ℝ sym3Dim sym3Dim_sum
        (orthogonalToGL sym3OrthM_mem_orthogonalGroup) := by
  have hM : IsUnit sym3OrthM := isUnit_of_mem_orthogonalGroup_ex sym3OrthM_mem_orthogonalGroup
  have hMM : sym3OrthM * sym3OrthM⁻¹ = 1 :=
    Matrix.mul_nonsing_inv sym3OrthM ((Matrix.isUnit_iff_isUnit_det sym3OrthM).mp hM)
  have hb0 : sym3OrthQ1 + sym3OrthQ2 ∈
      equivariantTubeSubspace ℝ sym3Dim sym3Dim_sum
        (orthogonalToGL sym3OrthM_mem_orthogonalGroup) := by
    rw [sym3OrthEquivariantSubspace_eq_span]
    exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _))
      (Submodule.subset_span (by simp))
  have hb1 : sym3OrthQ2 ∈
      equivariantTubeSubspace ℝ sym3Dim sym3Dim_sum
        (orthogonalToGL sym3OrthM_mem_orthogonalGroup) := by
    rw [sym3OrthEquivariantSubspace_eq_span]
    exact Submodule.subset_span (by simp)
  have hB : ∀ r : Fin 2, tubeOf sym3ExampleFactor 0 r ∈
      equivariantTubeSubspace ℝ sym3Dim sym3Dim_sum
        (orthogonalToGL sym3OrthM_mem_orthogonalGroup) := fun r ↦ by
    fin_cases r
    · convert hb0 using 1; ext a b k
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
    · convert hb1 using 1; ext a b k
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
  have htube : tubeOf sym3ExampleGramTensor i j =
      tubeStarM sym3OrthM (tubeOf sym3ExampleFactor 0 i) (tubeOf sym3ExampleFactor 0 j) := by
    rw [sym3ExampleGramTensor_def, tubeOf_starMProd, Fin.sum_univ_one]
    congr 1; ext a b k
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, tubeOf_apply,
      starMConjTranspose_real_eq hM]; rfl
  rw [htube, mem_equivariantTubeSubspace_iff]
  obtain ⟨c₁, hc₁⟩ := (mem_equivariantTubeSubspace_iff ..).mp (hB i)
  obtain ⟨c₂, hc₂⟩ := (mem_equivariantTubeSubspace_iff ..).mp (hB j)
  refine ⟨fun t ↦ c₁ t * c₂ t, ?_⟩
  ext k
  have hk := (blockEquiv sym3Dim sym3Dim_sum).apply_symm_apply k
  rw [← hk, auxBlockOnesMatrix_mulVec_blockEquiv, coe_orthogonalToGL]
  have h1 := congrFun hc₁ (blockEquiv sym3Dim sym3Dim_sum ((blockEquiv sym3Dim sym3Dim_sum).symm k))
  have h2 := congrFun hc₂ (blockEquiv sym3Dim sym3Dim_sum ((blockEquiv sym3Dim sym3Dim_sum).symm k))
  rw [auxBlockOnesMatrix_mulVec_blockEquiv, coe_orthogonalToGL] at h1 h2
  have hprod : sym3OrthM *ᵥ vec (tubeStarM sym3OrthM (tubeOf sym3ExampleFactor 0 i)
      (tubeOf sym3ExampleFactor 0 j)) =
      fun r ↦ (sym3OrthM *ᵥ vec (tubeOf sym3ExampleFactor 0 i)) r *
        (sym3OrthM *ᵥ vec (tubeOf sym3ExampleFactor 0 j)) r := by
    ext r
    have hm := congrFun (congrFun (congrFun
      (show mode3Prod (tubeStarM sym3OrthM (tubeOf sym3ExampleFactor 0 i)
          (tubeOf sym3ExampleFactor 0 j)) sym3OrthM =
          hadamardTube (mode3Prod (tubeOf sym3ExampleFactor 0 i) sym3OrthM)
            (mode3Prod (tubeOf sym3ExampleFactor 0 j) sym3OrthM) by
        rw [tubeStarM_def, mode3Prod_mode3Prod, hMM, mode3Prod_one]) 0) 0) r
    simpa [vec_def, mode3Prod_apply, hadamardTube_apply] using hm
  rw [hprod]; dsimp only; rw [h1, h2]

/-- `sym3ExampleGramTensor` is a $\star_M$-PSD Gram tensor for `sym3ExamplePoly`. -/
theorem isGramTensor_sym3Example :
    IsGramTensor sym3OrthM (quadVarVec 2 3) sym3ExampleGramTensor sym3ExamplePoly := by
  rw [isGramTensor_iff]
  exact ⟨isStarMPSD_starMConjTranspose_starMProd sym3OrthM_mem_orthogonalGroup sym3ExampleFactor,
    rfl⟩

/-- `sym3ExamplePoly` is an $M$-SOS polynomial for `sym3OrthM`. -/
theorem isMSOSPoly_sym3ExamplePoly :
    IsMSOSPoly sym3OrthM (quadVarVec 2 3) sym3ExamplePoly := by
  rw [isMSOSPoly_iff]
  exact ⟨sym3ExampleGramTensor, isGramTensor_sym3Example⟩

/-- Exact three-squares expansion of `sym3ExamplePoly` (`main.tex:1530-1532`). -/
theorem sym3ExamplePoly_eq_three_squares :
    let x1 : MvPolynomial (Fin 2 × Fin 3) ℝ := MvPolynomial.X (0, 0)
    let x2 : MvPolynomial (Fin 2 × Fin 3) ℝ := MvPolynomial.X (0, 1)
    let x3 : MvPolynomial (Fin 2 × Fin 3) ℝ := MvPolynomial.X (0, 2)
    let y1 : MvPolynomial (Fin 2 × Fin 3) ℝ := MvPolynomial.X (1, 0)
    let y2 : MvPolynomial (Fin 2 × Fin 3) ℝ := MvPolynomial.X (1, 1)
    let y3 : MvPolynomial (Fin 2 × Fin 3) ℝ := MvPolynomial.X (1, 2)
    sym3ExamplePoly =
      (MvPolynomial.C (-3 - Real.sqrt 2) * x1 + MvPolynomial.C (3 - Real.sqrt 2) * x2 +
        MvPolynomial.C (3 - Real.sqrt 2) * x3 - MvPolynomial.C (4 + Real.sqrt 2) * y1 +
        MvPolynomial.C (2 - Real.sqrt 2) * y2 + MvPolynomial.C (2 - Real.sqrt 2) * y3) ^ 2 +
      (MvPolynomial.C (3 - Real.sqrt 2) * x1 + MvPolynomial.C (-3 - Real.sqrt 2) * x2 +
        MvPolynomial.C (3 - Real.sqrt 2) * x3 + MvPolynomial.C (2 - Real.sqrt 2) * y1 -
        MvPolynomial.C (4 + Real.sqrt 2) * y2 + MvPolynomial.C (2 - Real.sqrt 2) * y3) ^ 2 +
      (MvPolynomial.C (3 - Real.sqrt 2) * x1 + MvPolynomial.C (3 - Real.sqrt 2) * x2 +
        MvPolynomial.C (-3 - Real.sqrt 2) * x3 + MvPolynomial.C (2 - Real.sqrt 2) * y1 +
        MvPolynomial.C (2 - Real.sqrt 2) * y2 - MvPolynomial.C (4 + Real.sqrt 2) * y3) ^ 2 := by
  dsimp only
  have hM : IsUnit sym3OrthM := isUnit_of_mem_orthogonalGroup_ex sym3OrthM_mem_orthogonalGroup
  have hkron : kronMatRep sym3OrthM sym3ExampleGramTensor =
      (kronMatRep sym3OrthM sym3ExampleFactor)ᵀ * kronMatRep sym3OrthM sym3ExampleFactor := by
    rw [sym3ExampleGramTensor_def, kronMatRep_starMProd hM,
      kronMatRep_starMConjTranspose_real sym3OrthM_mem_orthogonalGroup]
  have hsum_sq : sym3ExamplePoly =
      ∑ k : Fin 3, (∑ j : Fin 2 × Fin 3,
        MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) j) *
          MvPolynomial.X j) ^ 2 := by
    have hlin (k : Fin 3) :
        (∑ j : Fin 2 × Fin 3, MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) j) *
            MvPolynomial.X j) ^ 2 =
          ∑ p : Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 3,
            MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) p *
              kronMatRep sym3OrthM sym3ExampleFactor (0, k) q) *
              (MvPolynomial.X p * MvPolynomial.X q) := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul]; ring
    have hmul (p q : Fin 2 × Fin 3) :
        ((kronMatRep sym3OrthM sym3ExampleFactor)ᵀ *
            kronMatRep sym3OrthM sym3ExampleFactor) p q =
          ∑ k : Fin 3, kronMatRep sym3OrthM sym3ExampleFactor (0, k) p *
            kronMatRep sym3OrthM sym3ExampleFactor (0, k) q := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one]
      rfl
    simp_rw [hlin]
    rw [sym3ExamplePoly_def, gramTensorEval_eq_sum_kronMatRep, hkron]
    simp_rw [hmul, map_sum, Finset.sum_mul]
    calc ∑ p : Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 3, ∑ k : Fin 3,
            MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) p *
              kronMatRep sym3OrthM sym3ExampleFactor (0, k) q) *
            quadVarVec 2 3 p * quadVarVec 2 3 q
        = ∑ p : Fin 2 × Fin 3, ∑ k : Fin 3, ∑ q : Fin 2 × Fin 3,
            MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) p *
              kronMatRep sym3OrthM sym3ExampleFactor (0, k) q) *
            quadVarVec 2 3 p * quadVarVec 2 3 q :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ k : Fin 3, ∑ p : Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 3,
            MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) p *
              kronMatRep sym3OrthM sym3ExampleFactor (0, k) q) *
            quadVarVec 2 3 p * quadVarVec 2 3 q := Finset.sum_comm
      _ = ∑ k : Fin 3, ∑ p : Fin 2 × Fin 3, ∑ q : Fin 2 × Fin 3,
            MvPolynomial.C (kronMatRep sym3OrthM sym3ExampleFactor (0, k) p *
              kronMatRep sym3OrthM sym3ExampleFactor (0, k) q) *
            (MvPolynomial.X p * MvPolynomial.X q) := by
          refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ ?_
          rw [quadVarVec_apply, quadVarVec_apply]; ring
  have hB0 (k l : Fin 3) :
      kronMatRep sym3OrthM sym3ExampleFactor (0, k) (0, l) =
        tubalRep sym3OrthM (sym3OrthQ1 + sym3OrthQ2) k l := by
    rw [kronMatRep_apply, tubalRep_def]; rfl
  have hB1 (k l : Fin 3) :
      kronMatRep sym3OrthM sym3ExampleFactor (0, k) (1, l) =
        tubalRep sym3OrthM sym3OrthQ2 k l := by
    rw [kronMatRep_apply, tubalRep_def]; rfl
  rw [hsum_sq, Fin.sum_univ_three]
  congr 1
  · congr 1
    · congr 1
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [hB0, hB1, tubalRep_sym3OrthM_q1_add_q2, tubalRep_sym3OrthM_q2, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_neg]
      ring
    · congr 1
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
      simp only [hB0, hB1, tubalRep_sym3OrthM_q1_add_q2, tubalRep_sym3OrthM_q2, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, map_neg]
      ring
  · congr 1
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three]
    simp only [hB0, hB1, tubalRep_sym3OrthM_q1_add_q2, tubalRep_sym3OrthM_q2, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, map_neg]
    ring

/-- `sym3ExamplePoly` is invariant under $(I_2 \otimes \rho(g))$ for all $g \in S_3$
(`main.tex:1539`). -/
theorem kronPolyAction_sym3ExamplePoly (g : Equiv.Perm (Fin 3)) :
    kronPolyAction (symGroupPermRep ℝ 3) g sym3ExamplePoly = sym3ExamplePoly :=
  (isSumSq_and_invariant_of_gramTensor_equivariant sym3OrthM_mem_orthogonalGroup
    symGroupPermRep_mem_orthogonalGroup isSymmetryAdaptedMatrix_sym3OrthM
    isGramTensor_sym3Example tubeOf_sym3ExampleGramTensor_mem).2.2 g

/-- Explicit coordinate-permutation form of $S_3$-invariance (`main.tex:1539`): replacing
$(x_i, y_i) \mapsto (x_{g(i)}, y_{g(i)})$ leaves `sym3ExamplePoly` unchanged. -/
theorem rename_sym3ExamplePoly (g : Equiv.Perm (Fin 3)) :
    MvPolynomial.rename (fun p : Fin 2 × Fin 3 ↦ (p.1, g p.2)) sym3ExamplePoly =
      sym3ExamplePoly := by
  have hact : kronPolyAction (symGroupPermRep ℝ 3) g⁻¹ sym3ExamplePoly =
      MvPolynomial.rename (fun p : Fin 2 × Fin 3 ↦ (p.1, g p.2)) sym3ExamplePoly := by
    rw [kronPolyAction_def, MvPolynomial.rename_eq_aeval]
    refine congrFun (congrArg DFunLike.coe ?_) sym3ExamplePoly
    congr 1; funext ⟨i, k⟩
    have hent (l : Fin 3) :
        (symGroupPermRep ℝ 3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ) k l =
          if g k = l then (1 : ℝ) else 0 := by
      have h1 := congrFun (symGroupPermRep_mulVec (𝕜 := ℝ) g⁻¹ (Pi.single l (1 : ℝ))) k
      simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, inv_inv] using h1
    rw [Fintype.sum_prod_type]
    have hinner (j : Fin 2) :
        (∑ l : Fin 3, MvPolynomial.C
            (((1 : Matrix (Fin 2) (Fin 2) ℝ) ⊗ₖ
              (symGroupPermRep ℝ 3 g⁻¹ : Matrix (Fin 3) (Fin 3) ℝ)) (i, k) (j, l)) *
            MvPolynomial.X (j, l)) =
          if i = j then MvPolynomial.X (j, g k) else 0 := by
      rw [Finset.sum_eq_single (g k)]
      · rw [Matrix.kroneckerMap_apply, Matrix.one_apply, hent,
          ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
        split_ifs <;> simp
      · intro l _ hl
        rw [Matrix.kroneckerMap_apply, hent,
          ite_eq_right_iff.mpr fun h ↦ absurd h.symm hl, mul_zero, map_zero, zero_mul]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    simp only [hinner, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rfl
  rw [← hact]
  exact kronPolyAction_sym3ExamplePoly g⁻¹

end Sym3MSOSExample

/-! ### 2. $S_2$ Multiplicity-Two Counterexample (`\label{ex:HighMult_not_MSOS}`) -/

section HighMultCounterexample

/-- For a single variable block ($n = 1$) and orthogonal $M \in \mathrm{O}_{n_3}(\mathbb{R})$, a
quadratic form $x^\top Q x$ with symmetric Gram matrix $Q$ is $M$-SOS if and only if $Q \succeq 0$
and $M Q M^{-1}$ is diagonal (`main.tex:1552`). -/
theorem isMSOSPoly_quadVarVec_one_iff_isDiag {n₃ : ℕ} {M : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hM : M ∈ Matrix.orthogonalGroup (Fin n₃) ℝ) {Q : Matrix (Fin n₃) (Fin n₃) ℝ}
    (hQsymm : Q.IsSymm) :
    IsMSOSPoly M (quadVarVec 1 n₃) (quadFormPoly (Q.submatrix Prod.snd Prod.snd)) ↔
      Q.PosSemidef ∧ (M * Q * M⁻¹).IsDiag := by
  have hMMT : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (A := M)).mp hM
  have hMT : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (A := M)).mp hM
  have hMinv : M⁻¹ = Mᵀ := Matrix.inv_eq_right_inv hMMT
  have hsub_symm : (Q.submatrix (Prod.snd : Fin 1 × Fin n₃ → Fin n₃) Prod.snd).IsSymm := by
    ext ⟨_, i⟩ ⟨_, j⟩; exact congrFun (congrFun hQsymm i) j
  rw [isMSOSPoly_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨T, hT⟩
    rw [isGramTensor_iff] at hT
    rcases hT with ⟨hTpsd, hTfeq⟩
    rw [gramTensorEval_quadVarVec_eq_quadFormPoly] at hTfeq
    have hkron_psd : (kronMatRep M T).PosSemidef :=
      (isStarMPSD_iff_posSemidef_kronMatRep hM T).mp hTpsd
    have hkron_eq : kronMatRep M T = Q.submatrix Prod.snd Prod.snd :=
      (quadFormPoly_eq_iff_of_isSymm hkron_psd.isHermitian.isSymm hsub_symm).mp hTfeq.symm
    have hQeq : Q = tubalRep M (tubeOf T 0 0) := by
      ext i j
      have h := congrFun (congrFun hkron_eq (0, i)) (0, j)
      simpa only [kronMatRep_apply, Matrix.submatrix_apply, tubalRep_def, vec_def, tubeOf_apply]
        using h.symm
    refine ⟨?_, ?_⟩
    · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hQsymm, fun x ↦ ?_⟩
      have h0 := hkron_psd.dotProduct_mulVec_nonneg (fun p : Fin 1 × Fin n₃ ↦ x p.2)
      simpa only [hkron_eq, star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type,
        Fin.sum_univ_one, Matrix.submatrix_apply] using h0
    · rw [hQeq, tubalRep_def, hMinv]
      have hdiag : M * (Mᵀ * Matrix.diagonal (M *ᵥ vec (tubeOf T 0 0)) * M) * Mᵀ =
          Matrix.diagonal (M *ᵥ vec (tubeOf T 0 0)) := by
        calc M * (Mᵀ * Matrix.diagonal (M *ᵥ vec (tubeOf T 0 0)) * M) * Mᵀ
            = (M * Mᵀ) * Matrix.diagonal (M *ᵥ vec (tubeOf T 0 0)) * (M * Mᵀ) := by
                simp only [Matrix.mul_assoc]
          _ = Matrix.diagonal (M *ᵥ vec (tubeOf T 0 0)) := by
                rw [hMMT, Matrix.one_mul, Matrix.mul_one]
      rw [hdiag]; exact Matrix.isDiag_diagonal _
  · rintro ⟨hQpsd, hdiag⟩
    let d : Fin n₃ → ℝ := fun k ↦ (M * Q * Mᵀ) k k
    let T : Fin 1 → Fin 1 → Fin n₃ → ℝ := tube (Mᵀ *ᵥ d)
    have hMTd : M *ᵥ vec (tubeOf T 0 0) = d := by
      have htube0 : tubeOf T 0 0 = T := by
        ext a b k; rw [Subsingleton.elim a 0, Subsingleton.elim b 0]; rfl
      rw [htube0, vec_tube, Matrix.mulVec_mulVec, hMMT, Matrix.one_mulVec]
    have hMQMT : M * Q * Mᵀ = Matrix.diagonal d := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [d]
      · rw [Matrix.diagonal_apply_ne _ hij]; exact hMinv ▸ hdiag hij
    have htubal : tubalRep M (tubeOf T 0 0) = Q := by
      rw [tubalRep_def, hMinv, hMTd, ← hMQMT]
      calc Mᵀ * (M * Q * Mᵀ) * M
          = (Mᵀ * M) * Q * (Mᵀ * M) := by simp only [Matrix.mul_assoc]
        _ = Q := by rw [hMT, Matrix.one_mul, Matrix.mul_one]
    have hkron : kronMatRep M T = Q.submatrix Prod.snd Prod.snd := by
      ext ⟨a, i⟩ ⟨b, j⟩
      rw [Subsingleton.elim a 0, Subsingleton.elim b 0, kronMatRep_apply, Matrix.submatrix_apply]
      exact congrFun (congrFun htubal i) j
    refine ⟨T, ?_⟩
    rw [isGramTensor_iff]
    refine ⟨?_, ?_⟩
    · rw [isStarMPSD_iff_posSemidef_kronMatRep hM, hkron, Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hsub_symm, fun x ↦ ?_⟩
      simpa only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_one,
        Matrix.submatrix_apply] using hQpsd.dotProduct_mulVec_nonneg (fun k ↦ x (0, k))
    · rw [gramTensorEval_quadVarVec_eq_quadFormPoly, hkron]

/-- The $S_2$ representation $\rho : S_2 \to \mathrm{GL}_3(\mathbb{R})$ where the transposition
swaps the second and third coordinates (`\label{ex:HighMult_not_MSOS}`, `main.tex:1546`). -/
def sym2Swap23Rep : Equiv.Perm (Fin 2) →* Matrix.GeneralLinearGroup (Fin 3) ℝ where
  toFun g := symGroupPermRep ℝ 3 (if g = 1 then 1 else Equiv.swap 1 2)
  map_one' := by simp
  map_mul' g₁ g₂ := by
    have h2 : ∀ g : Equiv.Perm (Fin 2), g = 1 ∨ g = Equiv.swap 0 1 := by decide
    have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    rcases h2 g₁ with rfl | rfl <;> rcases h2 g₂ with rfl | rfl
    · simp
    · simp [hne]
    · simp [hne]
    · simp [hne, ← map_mul]

/-- Explicit matrix of the non-identity element $\sigma \in S_2$ under `sym2Swap23Rep`. -/
theorem sym2Swap23Rep_swap :
    (sym2Swap23Rep (Equiv.swap 0 1) : Matrix (Fin 3) (Fin 3) ℝ) =
      !![1, 0, 0; 0, 0, 1; 0, 1, 0] := by
  have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
  change (symGroupPermRep ℝ 3 (if Equiv.swap (0 : Fin 2) 1 = 1 then 1 else Equiv.swap 1 2) :
      Matrix (Fin 3) (Fin 3) ℝ) = _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne]; ext i j
  have h := congrFun (symGroupPermRep_mulVec (𝕜 := ℝ) (Equiv.swap (1 : Fin 3) 2)
    (Pi.single j 1)) i
  simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
  rw [h]; fin_cases i <;> fin_cases j <;> simp [Equiv.swap_apply_def]

/-- Every matrix in `sym2Swap23Rep` is orthogonal. -/
theorem sym2Swap23Rep_mem_orthogonalGroup (g : Equiv.Perm (Fin 2)) :
    (sym2Swap23Rep g : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
  symGroupPermRep_mem_orthogonalGroup _

private lemma sym2Swap23Rep_mulVec (g : Equiv.Perm (Fin 2)) (v : Fin 3 → ℝ) :
    (sym2Swap23Rep g : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v =
      if g = 1 then v else ![v 0, v 2, v 1] := by
  have h2 : g = 1 ∨ g = Equiv.swap 0 1 := by revert g; decide
  rcases h2 with rfl | rfl
  · simp [sym2Swap23Rep]
  · have hne : (Equiv.swap (0 : Fin 2) 1) ≠ 1 := by decide
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, sym2Swap23Rep_swap]
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The 1-dimensional subrepresentations $\mathrm{span}\{(1,0,0)\}$,
$\mathrm{span}\{(0,1,1)\}$, and $\mathrm{span}\{(0,1,-1)\}$ of `sym2Swap23Rep`
(`main.tex:1548`). -/
def sym2Subrep (j : Fin 3) : Subrepresentation (matrixGLRep sym2Swap23Rep) where
  toSubmodule := Submodule.span ℝ {match j.1 with
    | 0 => ![(1 : ℝ), 0, 0]
    | 1 => ![(0 : ℝ), 1, 1]
    | _ => ![(0 : ℝ), 1, -1]}
  apply_mem_toSubmodule g v hv := by
    rw [Submodule.mem_span_singleton] at hv ⊢
    rcases hv with ⟨c, rfl⟩
    rw [matrixGLRep_apply, Matrix.mulVec_smul, sym2Swap23Rep_mulVec]
    fin_cases j
    · refine ⟨c, ?_⟩; split_ifs
      · rfl
      · ext i; fin_cases i <;> simp
    · refine ⟨c, ?_⟩; split_ifs
      · rfl
      · ext i; fin_cases i <;> simp
    · refine ⟨if g = 1 then c else -c, ?_⟩; split_ifs
      · rfl
      · ext i; fin_cases i <;> simp

private lemma sym2Subrep_toSubmodule (j : Fin 3) :
    (sym2Subrep j).toSubmodule = Submodule.span ℝ {match j.1 with
      | 0 => ![(1 : ℝ), 0, 0]
      | 1 => ![(0 : ℝ), 1, 1]
      | _ => ![(0 : ℝ), 1, -1]} := rfl

/-- Internal direct-sum decomposition $\mathbb{R}^3 = \mathrm{span}\{(1,0,0)\} \oplus
\mathrm{span}\{(0,1,1)\} \oplus \mathrm{span}\{(0,1,-1)\}$ (`main.tex:1548`). -/
theorem isInternal_sym2Subrep :
    DirectSum.IsInternal (fun j : Fin 3 ↦ (sym2Subrep j).toSubmodule) := by
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  refine ⟨?_, ?_⟩
  · rw [iSupIndep_def]
    intro j
    rw [Submodule.disjoint_def]; intro v hvj hvrest
    rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hvj
    rcases hvj with ⟨c, rfl⟩
    have hrest_eq (a b : Fin 3) (hab : ∀ i : Fin 3, i ≠ j ↔ i = a ∨ i = b) :
        (⨆ (i : Fin 3) (_ : i ≠ j), (sym2Subrep i).toSubmodule) =
          (sym2Subrep a).toSubmodule ⊔ (sym2Subrep b).toSubmodule := by
      apply le_antisymm
      · refine iSup₂_le fun i hi ↦ ?_
        rcases (hab i).mp hi with rfl | rfl
        · exact le_sup_left
        · exact le_sup_right
      · exact sup_le (le_iSup₂_of_le a ((hab a).mpr (Or.inl rfl)) le_rfl)
          (le_iSup₂_of_le b ((hab b).mpr (Or.inr rfl)) le_rfl)
    fin_cases j
    · rw [hrest_eq 1 2 (by decide), Submodule.mem_sup] at hvrest
      rcases hvrest with ⟨u, hu, w, hw, hsum⟩
      rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hu hw
      rcases hu with ⟨a, rfl⟩; rcases hw with ⟨b, rfl⟩
      have h0 : c = 0 := by simpa using (congrFun hsum 0).symm
      subst h0; simp
    · rw [hrest_eq 0 2 (by decide), Submodule.mem_sup] at hvrest
      rcases hvrest with ⟨u, hu, w, hw, hsum⟩
      rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hu hw
      rcases hu with ⟨a, rfl⟩; rcases hw with ⟨b, rfl⟩
      have h1 : b = c := by simpa using congrFun hsum 1
      have h2 : -b = c := by simpa using congrFun hsum 2
      have hc : c = 0 := by linarith
      subst hc; simp
    · rw [hrest_eq 0 1 (by decide), Submodule.mem_sup] at hvrest
      rcases hvrest with ⟨u, hu, w, hw, hsum⟩
      rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hu hw
      rcases hu with ⟨a, rfl⟩; rcases hw with ⟨b, rfl⟩
      have h1 : b = c := by simpa using congrFun hsum 1
      have h2 : b = -c := by simpa using congrFun hsum 2
      have hc : c = 0 := by linarith
      subst hc; simp
  · rw [eq_top_iff]; intro v _
    have hdecomp : v = v 0 • ![(1 : ℝ), 0, 0] + ((v 1 + v 2) / 2) • ![(0 : ℝ), 1, 1] +
        ((v 1 - v 2) / 2) • ![(0 : ℝ), 1, -1] := by
      ext i; fin_cases i <;> simp <;> ring
    rw [hdecomp]
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.mem_iSup_of_mem 0
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    · exact Submodule.mem_iSup_of_mem 1
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))
    · exact Submodule.mem_iSup_of_mem 2
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _)))

/-- Each of the three 1-dimensional subrepresentations in `sym2Subrep` is irreducible. -/
theorem isIrreducible_sym2Subrep (j : Fin 3) : (sym2Subrep j).toRepresentation.IsIrreducible := by
  have hne : (match j.1 with | 0 => ![(1 : ℝ), 0, 0] | 1 => ![0, 1, 1] | _ => ![0, 1, -1]) ≠ 0 := by
    fin_cases j
    · intro h; simpa using congrFun h 0
    · intro h; simpa using congrFun h 1
    · intro h; simpa using congrFun h 1
  exact Representation.isIrreducible_of_finrank_eq_one _
    ((sym2Subrep_toSubmodule j) ▸ finrank_span_singleton hne)

/-- The first two summands $\mathrm{span}\{(1,0,0)\}$ and $\mathrm{span}\{(0,1,1)\}$
are isomorphic copies of the trivial representation of $S_2$, witnessing multiplicity $2$
(`main.tex:1550`). -/
theorem nonempty_equiv_sym2Subrep0_sym2Subrep1 :
    Nonempty ((sym2Subrep 0).toRepresentation.Equiv (sym2Subrep 1).toRepresentation) := by
  refine ⟨{
    toFun := fun u ↦ ⟨u.1 0 • ![0, 1, 1],
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
    map_add' := fun u v ↦ Subtype.ext (by simp [add_smul])
    map_smul' := fun c u ↦ Subtype.ext (by simp [mul_smul])
    invFun := fun w ↦ ⟨w.1 1 • ![1, 0, 0],
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩
    left_inv := fun ⟨u, hu⟩ ↦ by
      rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hu; rcases hu with ⟨c, rfl⟩
      apply Subtype.ext; ext i; fin_cases i <;> simp
    right_inv := fun ⟨w, hw⟩ ↦ by
      rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hw; rcases hw with ⟨c, rfl⟩
      apply Subtype.ext; ext i; fin_cases i <;> simp
    isIntertwining' := fun g ↦ LinearMap.ext fun ⟨u, hu⟩ ↦ by
      rw [sym2Subrep_toSubmodule, Submodule.mem_span_singleton] at hu; rcases hu with ⟨c, rfl⟩
      apply Subtype.ext; ext i
      have hact0 : (((sym2Subrep 0).toRepresentation g ⟨c • ![1, 0, 0], hu⟩ :
          (sym2Subrep 0).toSubmodule) : Fin 3 → ℝ) = c • ![1, 0, 0] := by
        rw [Subrepresentation.toRepresentation_apply]
        change (matrixGLRep sym2Swap23Rep g) (c • ![(1 : ℝ), 0, 0]) = _
        rw [matrixGLRep_apply, Matrix.mulVec_smul, sym2Swap23Rep_mulVec]
        split_ifs
        · rfl
        · ext k; fin_cases k <;> simp
      have hact1 : (((sym2Subrep 1).toRepresentation g
          ⟨(c • ![(1 : ℝ), 0, 0]) 0 • ![0, 1, 1],
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩ :
          (sym2Subrep 1).toSubmodule) : Fin 3 → ℝ) = c • ![0, 1, 1] := by
        rw [Subrepresentation.toRepresentation_apply]
        change (matrixGLRep sym2Swap23Rep g) ((c • ![(1 : ℝ), 0, 0]) 0 • ![(0 : ℝ), 1, 1]) = _
        rw [matrixGLRep_apply, Matrix.mulVec_smul, sym2Swap23Rep_mulVec]
        split_ifs
        · ext k; fin_cases k <;> simp
        · ext k; fin_cases k <;> simp
      change ((((sym2Subrep 0).toRepresentation g ⟨c • ![1, 0, 0], hu⟩ :
          (sym2Subrep 0).toSubmodule) : Fin 3 → ℝ) 0 • ![(0 : ℝ), 1, 1]) i =
        (((sym2Subrep 1).toRepresentation g
          ⟨(c • ![(1 : ℝ), 0, 0]) 0 • ![0, 1, 1],
            Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))⟩ :
          (sym2Subrep 1).toSubmodule) : Fin 3 → ℝ) i
      rw [hact0, hact1]; simp
  }⟩

/-- Orthogonal symmetry-adapted matrix $M = \begin{bmatrix} 1 & 0 & 0 \\ 0 & \alpha & \alpha \\
0 & \alpha & -\alpha \end{bmatrix}$ with $\alpha = 1/\sqrt{2}$ (`main.tex:1552`). -/
noncomputable def sym2OrthM : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => 1
    | 0, _ => 0
    | _, 0 => 0
    | 2, 2 => -(1 / Real.sqrt 2)
    | _, _ => 1 / Real.sqrt 2

theorem sym2OrthM_eq_matrix :
    sym2OrthM = !![1, 0, 0; 0, 1 / Real.sqrt 2, 1 / Real.sqrt 2;
      0, 1 / Real.sqrt 2, -(1 / Real.sqrt 2)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OrthM]

/-- `sym2OrthM` is symmetric. -/
theorem sym2OrthM_transpose : sym2OrthMᵀ = sym2OrthM := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2OrthM]

/-- `sym2OrthM` is orthogonal. -/
theorem sym2OrthM_mem_orthogonalGroup : sym2OrthM ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, sym2OrthM_transpose]; ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Fin.sum_univ_three, sym2OrthM, Matrix.of_apply, ↓reduceIte, Fin.reduceEq, one_div]
  · ring
  · ring
  · ring
  · ring
  · linear_combination 2 * sq_inv_sqrt_two
  · ring
  · ring
  · ring
  · linear_combination 2 * sq_inv_sqrt_two

private lemma sym2OrthM_mul_self : sym2OrthM * sym2OrthM = 1 := by
  have h := (Matrix.mem_orthogonalGroup_iff (A := sym2OrthM)).mp sym2OrthM_mem_orthogonalGroup
  rwa [sym2OrthM_transpose] at h

/-- Block dimensions `(1, 1, 1)` for the $S_2$ decomposition on $\mathbb{R}^3$. -/
abbrev sym2Dim3 : Fin 3 → ℕ := fun _ ↦ 1

theorem sym2Dim3_sum : ∑ j : Fin 3, sym2Dim3 j = 3 := by decide

/-- `sym2OrthM` is an orthogonal symmetry-adapted matrix for `sym2Swap23Rep` with block dimensions
`(1, 1, 1)`. -/
theorem isSymmetryAdaptedMatrix_sym2OrthM :
    IsSymmetryAdaptedMatrix (orthogonalToGL sym2OrthM_mem_orthogonalGroup)
      sym2Dim3 sym2Dim3_sum sym2Swap23Rep := by
  have hinv : (orthogonalToGL sym2OrthM_mem_orthogonalGroup : Matrix (Fin 3) (Fin 3) ℝ)⁻¹ =
      sym2OrthM := by
    rw [coe_orthogonalToGL, Matrix.inv_eq_right_inv sym2OrthM_mul_self]
  have hconj_swap : sym2OrthM * (sym2Swap23Rep (Equiv.swap 0 1) : Matrix (Fin 3) (Fin 3) ℝ) *
      sym2OrthM = Matrix.diagonal ![1, 1, -1] := by
    rw [sym2Swap23Rep_swap]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
        Matrix.mul_apply, Fin.sum_univ_three, sym2OrthM, Matrix.diagonal_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, ↓reduceIte, Fin.reduceEq, one_div]
    · ring
    · ring
    · ring
    · ring
    · linear_combination 2 * sq_inv_sqrt_two
    · ring
    · ring
    · ring
    · linear_combination -(2 * sq_inv_sqrt_two)
  have hblock : ∀ g : Equiv.Perm (Fin 2), IsBlockDiagBy sym2Dim3 sym2Dim3_sum
      ((orthogonalToGL sym2OrthM_mem_orthogonalGroup : Matrix (Fin 3) (Fin 3) ℝ) *
        (sym2Swap23Rep g : Matrix (Fin 3) (Fin 3) ℝ) *
        (orthogonalToGL sym2OrthM_mem_orthogonalGroup : Matrix (Fin 3) (Fin 3) ℝ)⁻¹) := by
    intro g; rw [hinv, coe_orthogonalToGL]
    have h2 : g = 1 ∨ g = Equiv.swap 0 1 := by revert g; decide
    rcases h2 with rfl | rfl
    · rw [map_one, Units.val_one, Matrix.mul_one, sym2OrthM_mul_self, ← Matrix.diagonal_one]
      exact isBlockDiagBy_diagonal sym2Dim3 sym2Dim3_sum (fun _ ↦ 1)
    · rw [hconj_swap]; exact isBlockDiagBy_diagonal sym2Dim3 sym2Dim3_sum _
  refine ⟨hblock, fun j ↦ ?_, fun j ↦ ?_⟩
  · exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_fin_fun (R := ℝ))
  · exact Representation.isOfRealType_of_finrank_eq_one _ (Module.finrank_fin_fun (R := ℝ))

/-- The $S_2$-invariant SOS quadratic form $f(x) = (x_1 + x_2 + x_3)^2 + (x_2 - x_3)^2$
(`\label{ex:HighMult_not_MSOS}`, `main.tex:1556`). -/
noncomputable def sym2CounterexamplePoly : MvPolynomial (Fin 1 × Fin 3) ℝ :=
  (MvPolynomial.X (0, 0) + MvPolynomial.X (0, 1) + MvPolynomial.X (0, 2)) ^ 2 +
    (MvPolynomial.X (0, 1) - MvPolynomial.X (0, 2)) ^ 2

theorem sym2CounterexamplePoly_def :
    sym2CounterexamplePoly =
      (MvPolynomial.X (0, 0) + MvPolynomial.X (0, 1) + MvPolynomial.X (0, 2)) ^ 2 +
        (MvPolynomial.X (0, 1) - MvPolynomial.X (0, 2)) ^ 2 := (rfl)

/-- Expanded form $f(x) = x_1^2 + 2x_2^2 + 2x_3^2 + 2x_1 x_2 + 2x_1 x_3$ (`main.tex:1556`). -/
theorem sym2CounterexamplePoly_eq_expanded :
    sym2CounterexamplePoly =
      MvPolynomial.X (0, 0) ^ 2 + 2 * MvPolynomial.X (0, 1) ^ 2 + 2 * MvPolynomial.X (0, 2) ^ 2 +
        2 * MvPolynomial.X (0, 0) * MvPolynomial.X (0, 1) +
        2 * MvPolynomial.X (0, 0) * MvPolynomial.X (0, 2) := by
  rw [sym2CounterexamplePoly_def]; ring

/-- `sym2CounterexamplePoly` is a sum of squares. -/
theorem isSumSq_sym2CounterexamplePoly : IsSumSq sym2CounterexamplePoly := by
  rw [sym2CounterexamplePoly_def, sq, sq]
  exact IsSumSq.add (IsSumSq.mul_self _) (IsSumSq.mul_self _)

/-- `sym2CounterexamplePoly` is $S_2$-invariant under `kronPolyAction sym2Swap23Rep`. -/
theorem kronPolyAction_sym2CounterexamplePoly (g : Equiv.Perm (Fin 2)) :
    kronPolyAction sym2Swap23Rep g sym2CounterexamplePoly = sym2CounterexamplePoly := by
  have h2 : g = 1 ∨ g = Equiv.swap 0 1 := by revert g; decide
  rcases h2 with rfl | rfl
  · rw [sym2CounterexamplePoly_def]
    simp only [map_add, map_sub, map_pow, kronPolyAction_X, map_one, Units.val_one,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp
  · rw [sym2CounterexamplePoly_def]
    simp only [map_add, map_sub, map_pow, kronPolyAction_X, sym2Swap23Rep_swap,
      Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    simp; ring

/-- The unique symmetric Gram matrix $Q = \begin{bmatrix} 1 & 1 & 1 \\ 1 & 2 & 0 \\ 1 & 0 & 2
\end{bmatrix}$ for `sym2CounterexamplePoly` (`main.tex:1558`). -/
def sym2GramMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, _ => 1
    | _, 0 => 1
    | 1, 1 => 2
    | 2, 2 => 2
    | _, _ => 0

theorem sym2GramMatrix_eq_matrix : sym2GramMatrix = !![1, 1, 1; 1, 2, 0; 1, 0, 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2GramMatrix]

/-- `sym2GramMatrix` is symmetric. -/
theorem isSymm_sym2GramMatrix : sym2GramMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sym2GramMatrix]

/-- `sym2GramMatrix` is positive semidefinite. -/
theorem posSemidef_sym2GramMatrix : sym2GramMatrix.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_sym2GramMatrix, fun x ↦ ?_⟩
  have hval : star x ⬝ᵥ sym2GramMatrix *ᵥ x =
      (x 0 + x 1 + x 2) ^ 2 + (x 1 - x 2) ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.val_zero,
      Fin.val_one, Fin.val_two, sym2GramMatrix, Matrix.of_apply]
    ring
  rw [hval]; positivity

/-- `sym2GramMatrix` represents `sym2CounterexamplePoly` as a quadratic form. -/
theorem quadFormPoly_sym2GramMatrix :
    quadFormPoly (sym2GramMatrix.submatrix Prod.snd Prod.snd :
      Matrix (Fin 1 × Fin 3) (Fin 1 × Fin 3) ℝ) = sym2CounterexamplePoly := by
  rw [quadFormPoly_def, sym2CounterexamplePoly_eq_expanded]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
    Fin.val_two, Matrix.submatrix_apply, sym2GramMatrix, Matrix.of_apply, map_zero, map_one,
    map_ofNat, zero_mul, one_mul, add_zero]
  ring

/-- Transform-domain conjugation $M Q M^{-1} = \begin{bmatrix} 1 & \sqrt{2} & 0 \\ \sqrt{2} & 2 & 0
\\ 0 & 0 & 2 \end{bmatrix}$ (`main.tex:1560`). -/
theorem sym2OrthM_conj_sym2GramMatrix :
    sym2OrthM * sym2GramMatrix * sym2OrthM⁻¹ =
      !![1, Real.sqrt 2, 0; Real.sqrt 2, 2, 0; 0, 0, 2] := by
  have hinv : sym2OrthM⁻¹ = sym2OrthM := Matrix.inv_eq_right_inv sym2OrthM_mul_self
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [hinv]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.mul_apply, Fin.sum_univ_three, sym2OrthM, sym2GramMatrix, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, one_div]
  · ring
  · field_simp [hs2]; linarith
  · ring
  · field_simp [hs2]; linarith
  · linear_combination 4 * sq_inv_sqrt_two
  · ring
  · ring
  · ring
  · linear_combination 4 * sq_inv_sqrt_two

/-- $M Q M^{-1}$ is not diagonal (`main.tex:1562`). -/
theorem not_isDiag_sym2OrthM_conj_sym2GramMatrix :
    ¬ (sym2OrthM * sym2GramMatrix * sym2OrthM⁻¹).IsDiag := by
  rw [sym2OrthM_conj_sym2GramMatrix]
  intro hdiag
  have h01 := hdiag (show (0 : Fin 3) ≠ 1 by decide)
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h01
  exact (Real.sqrt_pos.mpr (by norm_num)).ne' h01

/-- Conclusion of `\label{ex:HighMult_not_MSOS}` (`main.tex:1562`): `sym2CounterexamplePoly` is an
$S_2$-invariant SOS quadratic form that is not $M$-SOS for `sym2OrthM`. -/
theorem not_isMSOSPoly_sym2CounterexamplePoly :
    ¬ IsMSOSPoly sym2OrthM (quadVarVec 1 3) sym2CounterexamplePoly := by
  rw [← quadFormPoly_sym2GramMatrix,
    isMSOSPoly_quadVarVec_one_iff_isDiag sym2OrthM_mem_orthogonalGroup isSymm_sym2GramMatrix]
  exact fun ⟨_, hdiag⟩ ↦ not_isDiag_sym2OrthM_conj_sym2GramMatrix hdiag

end HighMultCounterexample

end Papers.arxiv_2507_12729
