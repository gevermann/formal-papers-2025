module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdenacer Makhlouf, Andrés
   Pérez-Rodríguez, "On formal deformations and degenerations of evolution algebras",
   arXiv:2512.07002, https://arxiv.org/abs/2512.07002v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07002.DegenerationDefs
public import Papers.arxiv_2512_07002.Degenerations

import PaperLib.Algebra.EvolutionAlgebra.Basic
import Mathlib.Tactic.FinCases

/-!
# Explicit Nilpotent Degeneration Edges in Dimensions Two to Four

Explicit formal degenerations and `LaurentBasisChange` constructions realizing every Hasse-diagram
edge in $\mathcal{N}_2(\mathbb{C})$ (Section 5.1.1), $\mathcal{N}_3(\mathbb{C})$ (Theorem 5.12,
Table 3, Appendix B), and $\mathcal{N}_4(\mathbb{C})$ (Proposition 5.15, Table 4, Appendix C),
together with Remark 5.16 on the deformation of $\mu_{4,10}$ to $\mu_{4,12}$, formalized under
standard Lean axioms.

## Main declarations

- **$\mathcal{N}_2(\mathbb{C})$ Hasse edge**: `degen_mu2_2_to_mu2_1`.
- **$\mathcal{N}_3(\mathbb{C})$ Table 3 and Appendix B edges**:
  `degen_mu3_3_to_mu3_2`, `degen_mu3_2_to_mu3_1`, `degen_mu3_3_to_mu3_1`, `degen_mu3_to_mu3_0`.
- **$\mathcal{N}_4(\mathbb{C})$ Table 4 and Appendix C edges**:
  `degen_mu4_11_to_10`, `degen_mu4_11_to_9`, `degen_mu4_11_to_7`, `degen_mu4_10_to_6`,
  `degen_mu4_9_to_8`, `degen_mu4_8_to_5`, `degen_mu4_7_to_5`, `degen_mu4_6_to_5`,
  `degen_mu4_6_to_4`, `degen_mu4_5_to_2`, `degen_mu4_4_to_3`, `degen_mu4_3_to_2`,
  `degen_mu4_2_to_1`, `degen_mu4_to_0`, `degen_mu4_1_to_0`.
- **Remark 5.16**: `laurent_mu4_11_to_9`, `laurent_mu4_11_to_9_poly`,
  `remark5_16_structureCoeff_zero`, `remark5_16_structureCoeff_one`, `remark5_16_term_eq_zero`,
  `remark5_16_nonempty_algEquiv_of_mem_Ioc`, `remark5_16_nonempty_algEquiv_ne_zero`.

## Source correspondence

- `deformation_evolution.tex` (`arXiv:2512.07002`):
  - Section 5.1.1 (line 812): `degen_mu2_2_to_mu2_1`.
  - Theorem 5.12, Table 3, & Appendix B:
    `degen_mu3_3_to_mu3_2`, `degen_mu3_2_to_mu3_1`, `degen_mu3_3_to_mu3_1`, `degen_mu3_to_mu3_0`.
  - Proposition 5.15, Table 4, & Appendix C:
    `degen_mu4_11_to_10` through `degen_mu4_2_to_1`, `degen_mu4_to_0`, `degen_mu4_1_to_0`.
  - Remark 5.16 (lines 895–913): `laurent_mu4_11_to_9` and `remark5_16_*`.

## Formalization notes

All 13 transformations in Table 4 and all 3 in Table 3 hold (using basis-permutation
equivalence on $\mu_{3,3} \to \mu_{3,2}$, $\mu_{4,6} \to \mu_{4,3}$, $\mu_{4,4} \to \mu_{4,3}$,
and $\mu_{4,3} \to \mu_{4,2}$).
-/

public section

open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2512_07002

open EvolutionAlgebra

/-! ### 1. Hasse edges in dimensions two and three (Section 5.1.1, Table 3, Appendix B) -/

section Dim2And3

/-- Hasse edge $\mu_{2,2} \to \mu_{2,1}$ in $\mathcal{N}_2(\mathbb{C})$ (Section 5.1.1). -/
theorem degen_mu2_2_to_mu2_1 :
    FormalDegeneration ℂ (OfMatrix (mu2_2 ℂ)) (OfMatrix (mu2_1 ℂ)) :=
  (show (0 : Matrix (Fin 2) (Fin 2) ℂ) = mu2_1 ℂ from rfl) ▸
    (matrixDegeneratesTo_zero (mu2_2 ℂ)).formalDegeneration

/-- Degeneration $\mu_{3,4} \to \mu_{3,3}$ via $g_t = \mathrm{diag}(1, t, t^2) + E_{32}$
(Table 3 and Appendix B). -/
theorem degen_mu3_3_to_mu3_2 :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 3)) (OfMatrix (mu3 ℂ 2)) :=
  (rowLowerLaurent (mu3 ℂ 3) (mu3 ℂ 2) 2 (fun m ↦ by fin_cases m <;> rfl)
    ![1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![0, 1, 2]
    ![0, 1, 0] ![0, 0, 0] rfl
    (Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then Polynomial.X
      else if (i = 0 ∨ i = 1) ∧ j = 2 then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;> simp; field_simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{3,3} \to \mu_{3,2}$ via $g_t = \mathrm{diag}(t, 1, t^2)$ followed by
reindexing $(1 \leftrightarrow 2)$ (Table 3 and Appendix B). -/
theorem degen_mu3_2_to_mu3_1 :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 2)) (OfMatrix (mu3 ℂ 1)) := by
  let L : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  have hd : MatrixDegeneratesTo (mu3 ℂ 2) L :=
    (diagLaurent (mu3 ℂ 2) L ![1, 0, 2]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L])).matrixDegeneratesTo
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hsub : L.submatrix σ.symm σ.symm = mu3 ℂ 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, σ, Equiv.swap_apply_def]
  exact (FormalDegeneration.congr (NonUnitalAlgEquiv.refl ℂ _)
    (hsub ▸ ofMatrixReindexEquiv L σ)).mp hd.formalDegeneration

/-- Degeneration $\mu_{3,4} \to \mu_{3,2}$ via $g_t = \mathrm{diag}(1, t, t^2)$
(Table 3, Remark 5.9, and Appendix B). -/
theorem degen_mu3_3_to_mu3_1 :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ 3)) (OfMatrix (mu3 ℂ 1)) :=
  remark5_9_formalDegeneration_mu3_4_mu3_2

/-- Every $\mu_{3,k+1} \in \mathcal{N}_3(\mathbb{C})$ degenerates to $\mu_{3,1}$
(Example 5.5 and Theorem 5.12). -/
theorem degen_mu3_to_mu3_0 (k : Fin 4) :
    FormalDegeneration ℂ (OfMatrix (mu3 ℂ k)) (OfMatrix (mu3 ℂ 0)) :=
  (show (0 : Matrix (Fin 3) (Fin 3) ℂ) = mu3 ℂ 0 from rfl) ▸
    (matrixDegeneratesTo_zero (mu3 ℂ k)).formalDegeneration

end Dim2And3

/-! ### 2. Hasse edges in dimension four (Proposition 5.15, Table 4, Appendix C) -/

section Dim4

/-- Degeneration $\mu_{4,12} \to \mu_{4,11}$ via $g_t = \mathrm{diag}(t, t^2, t^4, t^8)$
(Table 4 and Appendix C). -/
theorem degen_mu4_11_to_10 :
    FormalDegeneration ℂ (OfMatrix (mu4 11)) (OfMatrix (mu4 10)) :=
  (diagLaurent (mu4 11) (mu4 10) ![1, 2, 4, 8]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

private theorem vec4_ones_ne_zero (i : Fin 4) : (![1, 1, 1, 1] : Fin 4 → ℂ) i ≠ 0 := by
  fin_cases i <;> exact one_ne_zero

private theorem vec4_rc_3_zero : (![0, -1, 1, 0] : Fin 4 → ℂ) 3 = 0 := rfl

private theorem mu4_11_row3_zero (m : Fin 4) : mu4 11 3 m = 0 := by
  fin_cases m <;> rfl

/-- Explicit `LaurentBasisChange (mu4 11) (mu4 9)` given by
$g_t = \mathrm{diag}(t^{-1}, t^{-1}, t^{-2}, t^{-4}) - t^{-2} E_{42} + t^{-2} E_{43}$
(Table 4, Remark 5.16, and Appendix C). -/
noncomputable def laurent_mu4_11_to_9 : LaurentBasisChange (mu4 11) (mu4 9) where
  g := rowLowerMonomialGL 3 ![1, 1, 1, 1] vec4_ones_ne_zero
    ![-1, -1, -2, -4] ![0, -1, 1, 0] ![0, -2, -2, 0] vec4_rc_3_zero
  coeff := Matrix.of fun i j ↦
    if i = j then (1 : ℂ) else if i = 3 then (![0, -1, 1, 0] : Fin 4 → ℂ) j else 0
  exp := Matrix.of fun i j ↦
    if i = j then (![-1, -1, -2, -4] : Fin 4 → ℤ) i
    else if i = 3 then (![0, -2, -2, 0] : Fin 4 → ℤ) j else 0
  entry_eq t ht i j := by
    have ht0 : t ≠ 0 := ht.1.ne'
    rw [rowLowerMonomialGL_of_ne_zero ht0, coe_rowLowerGL]
    fin_cases i <;> fin_cases j <;> simp
  natural t ht := by
    have ht0 : t ≠ 0 := ht.1.ne'
    rw [rowLowerMonomialGL_of_ne_zero ht0]
    exact isNaturalBasisChange_rowLowerGL (mu4 11) _ 3 _
      (by simp [vec4_rc_3_zero]) mu4_11_row3_zero
  poly := Matrix.of fun i j ↦ Polynomial.C (mu4 9 i j) + if i = 0 ∧ j = 1 then Polynomial.X else 0
  basisChange_eq_eval t ht i j := by
    have ht0 : t ≠ 0 := ht.1.ne'
    have hrow0 : (fun j ↦ (![0, -1, 1, 0] : Fin 4 → ℂ) j *
        algebraMap ℝ ℂ t ^ (![0, -2, -2, 0] : Fin 4 → ℤ) j) 3 = 0 := by
      simp [vec4_rc_3_zero]
    rw [rowLowerMonomialGL_of_ne_zero ht0,
      basisChangeMatrix_rowLowerGL (mu4 11) _ 3 _ hrow0 mu4_11_row3_zero]
    have hc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht0
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> field_simp
  coeff_zero i j := by fin_cases i <;> fin_cases j <;> simp

@[simp] theorem laurent_mu4_11_to_9_poly (i j : Fin 4) :
    laurent_mu4_11_to_9.poly i j =
      Polynomial.C (mu4 9 i j) + if i = 0 ∧ j = 1 then Polynomial.X else 0 := by
  simp [laurent_mu4_11_to_9]

/-- Degeneration $\mu_{4,12} \to \mu_{4,10}$ (Table 4 and Appendix C). -/
theorem degen_mu4_11_to_9 :
    FormalDegeneration ℂ (OfMatrix (mu4 11)) (OfMatrix (mu4 9)) :=
  laurent_mu4_11_to_9.matrixDegeneratesTo.formalDegeneration

private noncomputable def sqrtI : ℂ := (1 + Complex.I) / (Real.sqrt 2 : ℂ)

private theorem sqrtI_ne_zero : sqrtI ≠ 0 := by
  have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have h1 : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this
  exact div_ne_zero h1 h2

private theorem sqrtI_sq : sqrtI ^ 2 = Complex.I := by
  have h2 : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  rw [sqrtI, div_pow, h2]
  calc ((1 + Complex.I) ^ 2 : ℂ) / 2 = (2 * Complex.I) / 2 := by ring_nf; simp [Complex.I_sq]
    _ = Complex.I := by ring

/-- Degeneration $\mu_{4,12} \to \mu_{4,8}$ via
$g_t = \mathrm{diag}(\sqrt{i} t^{-1}, i t^{-2}, -t^{-2}, t^{-4}) + t^{-4} E_{42} - t^{-4} E_{43}$
(Table 4 and Appendix C). -/
theorem degen_mu4_11_to_7 :
    FormalDegeneration ℂ (OfMatrix (mu4 11)) (OfMatrix (mu4 7)) :=
  (rowLowerLaurent (mu4 11) (mu4 7) 3 (fun m ↦ by fin_cases m <;> rfl)
    ![sqrtI, Complex.I, -1, 1]
    (fun i ↦ by
      fin_cases i
      · exact sqrtI_ne_zero
      · exact Complex.I_ne_zero
      · exact neg_ne_zero.mpr one_ne_zero
      · exact one_ne_zero)
    ![-1, -2, -2, -4]
    ![0, 1, -1, 0] ![0, -4, -4, 0] rfl
    (Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then 1
      else if i = 0 ∧ j = 2 then Polynomial.C Complex.I
      else if i = 1 ∧ j = 2 then Polynomial.X ^ 2
      else if (i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_four, mul_pow, Complex.I_sq] <;> field_simp
      · rw [sqrtI_sq]; exact div_self Complex.I_ne_zero
      · rw [sqrtI_sq, one_div, Complex.inv_I, neg_neg])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,11} \to \mu_{4,7}$ via $g_t = \mathrm{diag}(1, 1, t, t^2) + E_{43}$
(Table 4 and Appendix C). -/
theorem degen_mu4_10_to_6 :
    FormalDegeneration ℂ (OfMatrix (mu4 10)) (OfMatrix (mu4 6)) :=
  (rowLowerLaurent (mu4 10) (mu4 6) 3 (fun m ↦ by fin_cases m <;> rfl)
    ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![0, 0, 1, 2]
    ![0, 0, 1, 0] ![0, 0, 0, 0] rfl
    (Matrix.of fun i j ↦
      if i = 1 ∧ j = 2 then Polynomial.X
      else if (i = 0 ∧ j = 1) ∨ ((i = 1 ∨ i = 2) ∧ j = 3) then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;> simp; field_simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,10} \to \mu_{4,9}$ via $g_t = \mathrm{diag}(t, t, t^2, t^4)$
(Table 4 and Appendix C). -/
theorem degen_mu4_9_to_8 :
    FormalDegeneration ℂ (OfMatrix (mu4 9)) (OfMatrix (mu4 8)) :=
  (diagLaurent (mu4 9) (mu4 8) ![1, 1, 2, 4]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,9} \to \mu_{4,6}$ via $g_t = \mathrm{diag}(1, 1, t, t^2) + E_{43}$
(Table 4 and Appendix C). -/
theorem degen_mu4_8_to_5 :
    FormalDegeneration ℂ (OfMatrix (mu4 8)) (OfMatrix (mu4 5)) :=
  (rowLowerLaurent (mu4 8) (mu4 5) 3 (fun m ↦ by fin_cases m <;> rfl)
    ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![0, 0, 1, 2]
    ![0, 0, 1, 0] ![0, 0, 0, 0] rfl
    (Matrix.of fun i j ↦
      if (i = 0 ∨ i = 1) ∧ j = 2 then Polynomial.X
      else if (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;> simp; field_simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,8} \to \mu_{4,6}$ via
$g_t = \mathrm{diag}(t, t^3, t^3, t^6) - i t^2 E_{43}$ (Table 4 and Appendix C). -/
theorem degen_mu4_7_to_5 :
    FormalDegeneration ℂ (OfMatrix (mu4 7)) (OfMatrix (mu4 5)) :=
  (rowLowerLaurent (mu4 7) (mu4 5) 3 (fun m ↦ by fin_cases m <;> rfl)
    ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![1, 3, 3, 6]
    ![0, 0, -Complex.I, 0] ![0, 0, 2, 0] rfl
    (Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then Polynomial.X
      else if i = 0 ∧ j = 2 then Polynomial.C Complex.I * Polynomial.X
      else if (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four] <;> field_simp
      ring_nf; simp [Complex.I_sq])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,7} \to \mu_{4,6}$ via $g_t = \mathrm{diag}(1, t, t, t^2) + E_{42}$
(Table 4 and Appendix C). -/
theorem degen_mu4_6_to_5 :
    FormalDegeneration ℂ (OfMatrix (mu4 6)) (OfMatrix (mu4 5)) :=
  (rowLowerLaurent (mu4 6) (mu4 5) 3 (fun m ↦ by fin_cases m <;> rfl)
    ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![0, 1, 1, 2]
    ![0, 1, 0, 0] ![0, 0, 0, 0] rfl
    (Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then Polynomial.X
      else if (i = 0 ∨ i = 1 ∨ i = 2) ∧ j = 3 then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;> simp <;> field_simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,7} \to \mu_{4,5}$ via $g_t = \mathrm{diag}(t, t^2, 1, t^4)$
(Table 4 and Appendix C). -/
theorem degen_mu4_6_to_4 :
    FormalDegeneration ℂ (OfMatrix (mu4 6)) (OfMatrix (mu4 4)) :=
  (diagLaurent (mu4 6) (mu4 4) ![1, 2, 0, 4]
    (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,6} \to \mu_{4,3}$ via $g_t = \mathrm{diag}(t^2, t^2, 1, t^4)$ followed
by reindexing $(2 \leftrightarrow 3)$ (Table 4 and Appendix C). -/
theorem degen_mu4_5_to_2 :
    FormalDegeneration ℂ (OfMatrix (mu4 5)) (OfMatrix (mu4 2)) := by
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 3 then 1 else 0
  have hd : MatrixDegeneratesTo (mu4 5) L :=
    (diagLaurent (mu4 5) L ![2, 2, 0, 4]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L])).matrixDegeneratesTo
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hsub : L.submatrix σ.symm σ.symm = mu4 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, σ, Equiv.swap_apply_def]
  exact (FormalDegeneration.congr (NonUnitalAlgEquiv.refl ℂ _)
    (hsub ▸ ofMatrixReindexEquiv L σ)).mp hd.formalDegeneration

/-- Degeneration $\mu_{4,5} \to \mu_{4,4}$ via $g_t = \mathrm{diag}(1, t, 1, t^2) + E_{32}$
(Table 4 and Appendix C). -/
theorem degen_mu4_4_to_3 :
    FormalDegeneration ℂ (OfMatrix (mu4 4)) (OfMatrix (mu4 3)) :=
  (rowLowerLaurent (mu4 4) (mu4 3) 2 (fun m ↦ by fin_cases m <;> rfl)
    ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![0, 1, 0, 2]
    ![0, 1, 0, 0] ![0, 0, 0, 0] rfl
    (Matrix.of fun i j ↦
      if i = 0 ∧ j = 1 then Polynomial.X
      else if (i = 0 ∧ j = 2) ∨ (i = 1 ∧ j = 3) then 1 else 0)
    (fun c hc i j ↦ by
      fin_cases i <;> fin_cases j <;> simp; field_simp)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)).matrixDegeneratesTo.formalDegeneration

/-- Degeneration $\mu_{4,4} \to \mu_{4,3}$ via
$g_t = \mathrm{diag}(t^{-3}, t^{-1}, t^{-4}, t^{-2}) + t^{-6} E_{43}$ followed by reindexing
$(2 \leftrightarrow 3)$ (Table 4 and Appendix C). -/
theorem degen_mu4_3_to_2 :
    FormalDegeneration ℂ (OfMatrix (mu4 3)) (OfMatrix (mu4 2)) := by
  let L : Matrix (Fin 4) (Fin 4) ℂ :=
    Matrix.of fun i j ↦ if (i = 0 ∨ i = 1) ∧ j = 3 then 1 else 0
  have hd : MatrixDegeneratesTo (mu4 3) L :=
    (rowLowerLaurent (mu4 3) L 3 (fun m ↦ by fin_cases m <;> rfl)
      ![1, 1, 1, 1] (fun i ↦ by fin_cases i <;> exact one_ne_zero) ![-3, -1, -4, -2]
      ![0, 0, 1, 0] ![0, 0, -6, 0] rfl
      (Matrix.of fun i j ↦
        if i = 0 ∧ j = 2 then Polynomial.X ^ 2
        else if (i = 0 ∨ i = 1) ∧ j = 3 then 1 else 0)
      (fun c hc i j ↦ by
        fin_cases i <;> fin_cases j <;> simp <;> field_simp)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L])).matrixDegeneratesTo
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 2 3
  have hsub : L.submatrix σ.symm σ.symm = mu4 2 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, σ, Equiv.swap_apply_def]
  exact (FormalDegeneration.congr (NonUnitalAlgEquiv.refl ℂ _)
    (hsub ▸ ofMatrixReindexEquiv L σ)).mp hd.formalDegeneration

/-- Degeneration $\mu_{4,3} \to \mu_{4,2}$ via $g_t = \mathrm{diag}(1, t^{-1}, 1, 1)$ followed
by reindexing $(1 \leftrightarrow 2)$ (Table 4 and Appendix C). -/
theorem degen_mu4_2_to_1 :
    FormalDegeneration ℂ (OfMatrix (mu4 2)) (OfMatrix (mu4 1)) := by
  let L : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 2 then 1 else 0
  have hd : MatrixDegeneratesTo (mu4 2) L :=
    (diagLaurent (mu4 2) L ![0, -1, 0, 0]
      (fun i j h ↦ by fin_cases i <;> fin_cases j <;> simp_all)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [L])).matrixDegeneratesTo
  let σ : Equiv.Perm (Fin 4) := Equiv.swap 1 2
  have hsub : L.submatrix σ.symm σ.symm = mu4 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [L, σ, Equiv.swap_apply_def]
  exact (FormalDegeneration.congr (NonUnitalAlgEquiv.refl ℂ _)
    (hsub ▸ ofMatrixReindexEquiv L σ)).mp hd.formalDegeneration

/-- Every $\mu_{4,k+1} \in \mathcal{N}_4(\mathbb{C})$ degenerates to $\mu_{4,1}$
(Example 5.5 and Proposition 5.15). -/
theorem degen_mu4_to_0 (k : Fin 12) :
    FormalDegeneration ℂ (OfMatrix (mu4 k)) (OfMatrix (mu4 0)) :=
  (show (0 : Matrix (Fin 4) (Fin 4) ℂ) = mu4 0 from rfl) ▸
    (matrixDegeneratesTo_zero (mu4 k)).formalDegeneration

/-- Hasse edge $\mu_{4,2} \to \mu_{4,1}$ in $\mathcal{N}_4(\mathbb{C})$. -/
theorem degen_mu4_1_to_0 :
    FormalDegeneration ℂ (OfMatrix (mu4 1)) (OfMatrix (mu4 0)) :=
  degen_mu4_to_0 1

end Dim4

/-! ### 3. Remark 5.16: Deformation of $\mu_{4,10}$ to $\mu_{4,12}$ -/

section Remark5_16

/-- Zeroth-order structure matrix of `laurent_mu4_11_to_9.toFormalDeformation` equals
$\mu_{4,10}$ (`mu4 9`, Remark 5.16). -/
theorem remark5_16_structureCoeff_zero :
    laurent_mu4_11_to_9.toFormalDeformation.structureCoeff 0 = mu4 9 :=
  FormalDeformation.structureCoeff_zero _ |>.trans (structureMatrix_stdBasis (mu4 9))

/-- First-order structure matrix of `laurent_mu4_11_to_9.toFormalDeformation` equals $E_{12}$
(Remark 5.16). -/
theorem remark5_16_structureCoeff_one :
    laurent_mu4_11_to_9.toFormalDeformation.structureCoeff 1 =
      Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0 := by
  ext i j
  rw [LaurentBasisChange.toFormalDeformation_structureCoeff, Matrix.of_apply, Matrix.of_apply,
    laurent_mu4_11_to_9_poly, Polynomial.coeff_add, Polynomial.coeff_C]
  by_cases h : i = 0 ∧ j = 1 <;> simp [h, Polynomial.coeff_X]

/-- `laurent_mu4_11_to_9.toFormalDeformation` is a first-order formal deformation of
$\mu_{4,10}$: all terms of order $k \ge 2$ vanish (Remark 5.16). -/
theorem remark5_16_term_eq_zero {k : ℕ} (hk : 2 ≤ k) :
    laurent_mu4_11_to_9.toFormalDeformation.term k = 0 := by
  have hmat : laurent_mu4_11_to_9.toFormalDeformation.structureCoeff k = 0 := by
    ext i j
    rw [LaurentBasisChange.toFormalDeformation_structureCoeff, Matrix.of_apply,
      laurent_mu4_11_to_9_poly]
    have hk0 : k ≠ 0 := by omega
    have hk1 : (1 : ℕ) ≠ k := by omega
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    by_cases h : i = 0 ∧ j = 1 <;> simp [h, hk0, hk1, Polynomial.coeff_X]
  let θ : cocycleSubmodule (stdBasis (mu4 9)) :=
    ⟨laurent_mu4_11_to_9.toFormalDeformation.term k,
      laurent_mu4_11_to_9.toFormalDeformation.term_mem_cocycleSubmodule k⟩
  have hθ0 : cocycleMatrixEquiv (stdBasis (mu4 9)) θ = 0 := by
    ext i j
    rw [cocycleMatrixEquiv_apply]
    simpa [θ] using congrFun (congrFun hmat i) j
  exact congrArg Subtype.val ((map_eq_zero_iff (cocycleMatrixEquiv (stdBasis (mu4 9)))
    (cocycleMatrixEquiv (stdBasis (mu4 9))).injective).mp hθ0)

/-- Evaluation of `laurent_mu4_11_to_9.toFormalDeformation` at any $t \in (0, 1]$ produces the
deformed structure matrix $\mu_{4,10} + t E_{12}$, which is isomorphic to $\mu_{4,12}$
(Remark 5.16 via Proposition 5.6). -/
theorem remark5_16_nonempty_algEquiv_of_mem_Ioc {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Nonempty (OfMatrix (mu4 11) ≃ₙₐ[ℂ] OfMatrix (mu4 9 + (algebraMap ℝ ℂ t) •
      (Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0))) := by
  obtain ⟨N, hN, hiso⟩ := laurent_mu4_11_to_9.nonempty_algEquiv_of_mem_Ioc ht
  have hN1 : 1 ≤ N := by
    by_contra hlt
    have hterm1 : laurent_mu4_11_to_9.toFormalDeformation.term 1 = 0 := hN 1 (by omega)
    have hc1 := congrFun (congrFun remark5_16_structureCoeff_one 0) 1
    rw [FormalDeformation.structureCoeff_apply, hterm1] at hc1
    simp at hc1
  have hsum : (Matrix.of fun i j : Fin 4 ↦ ∑ k ∈ Finset.range (N + 1),
      laurent_mu4_11_to_9.toFormalDeformation.structureCoeff k i j * (algebraMap ℝ ℂ t) ^ k) =
      mu4 9 + (algebraMap ℝ ℂ t) •
        (Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) := by
    ext i j
    rw [Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    have htail : ∀ k ∈ Finset.range (N + 1), k ∉ ({0, 1} : Finset ℕ) →
        laurent_mu4_11_to_9.toFormalDeformation.structureCoeff k i j *
          (algebraMap ℝ ℂ t) ^ k = 0 := fun k _ hk ↦ by
      have hk2 : 2 ≤ k := by simp only [Finset.mem_insert, Finset.mem_singleton] at hk; omega
      rw [FormalDeformation.structureCoeff_apply, remark5_16_term_eq_zero hk2]
      simp
    rw [← Finset.sum_subset (Finset.subset_iff.mpr fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_range]; omega) htail]
    rw [Finset.sum_pair (by decide), pow_zero, mul_one, pow_one,
      remark5_16_structureCoeff_zero, remark5_16_structureCoeff_one, Matrix.of_apply]
    ring
  exact hsum ▸ hiso

/-- For every nonzero $t \in \mathbb{C}^*$, the deformed evolution algebra
$\mu_{4,10} + t E_{12}$ is isomorphic to $\mu_{4,12}$ (Remark 5.16). -/
theorem remark5_16_nonempty_algEquiv_ne_zero {t : ℂ} (ht : t ≠ 0) :
    Nonempty (OfMatrix (mu4 11) ≃ₙₐ[ℂ] OfMatrix (mu4 9 + t •
      (Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0))) := by
  let d : Fin 4 → ℂˣ := ![
    (Units.mk0 t ht) ^ (-1 : ℤ),
    (Units.mk0 t ht) ^ (-1 : ℤ),
    (Units.mk0 t ht) ^ (-2 : ℤ),
    (Units.mk0 t ht) ^ (-4 : ℤ)]
  let row : Fin 4 → ℂ := ![0, -t ^ (-2 : ℤ), t ^ (-2 : ℤ), 0]
  have hrow : row 3 = 0 := rfl
  let g := rowLowerGL d 3 row hrow
  have hnat : IsNaturalBasisChange (mu4 11) g :=
    isNaturalBasisChange_rowLowerGL (mu4 11) d 3 row hrow (fun m ↦ by fin_cases m <;> rfl)
  have hmat : basisChangeMatrix (mu4 11) g = mu4 9 + t •
      (Matrix.of fun i j : Fin 4 ↦ if i = 0 ∧ j = 1 then (1 : ℂ) else 0) := by
    ext i j
    dsimp only [g]
    rw [basisChangeMatrix_rowLowerGL (mu4 11) d 3 row hrow (fun m ↦ by fin_cases m <;> rfl)]
    fin_cases i <;> fin_cases j <;> simp [d, row, Fin.sum_univ_four] <;> field_simp
  exact ⟨hmat ▸ basisChangeAlgEquiv (mu4 11) g hnat⟩

end Remark5_16

end Papers.arxiv_2512_07002
