module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hajir Al Zadjali, Farrukh Mukhamedov,
   "Unital Kadison-Schwarz Maps", arXiv:2509.16368 (v1), https://arxiv.org/abs/2509.16368, DOI:
   https://doi.org/10.1142/S1230161225500076. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16368.DiagonalKadisonSchwarz
public import Papers.arxiv_2509_16368.EntanglementWitness

/-!
# Section 5–6 Examples, Non-Trace-Preserving Entanglement Witnesses, and Errata

Formalization of Section 5 (global Examples 2 and 3, Eqs. 5.1–5.5, Figures 1–3) and Section 6
(concrete non-trace-preserving unital Kadison–Schwarz entanglement witness and analysis of global
Example 4), together with formal counterexample theorems certifying every source discrepancy in
`arXiv:2509.16368v1`.

## Main declarations

- `Papers.arxiv_2509_16368.example2M4`, `Papers.arxiv_2509_16368.example2M4_lt_paperM1`,
  `Papers.arxiv_2509_16368.example2_isKadisonSchwarz_iff`: Section 5, Example 3 ($a = 1/2$,
  Eqs. 5.4–5.5, Figures 2 & 3), proving $m_4(k) < m_1(1/2, k) = k^2 + 1/2$ on
  $[0, 3\sqrt{2}/4]$ and the exact Kadison–Schwarz threshold $k \le 1/2$.
- `Papers.arxiv_2509_16368.nonTPKSWitnessMap`,
  `Papers.arxiv_2509_16368.isUnitalMap_nonTPKSWitnessMap`,
  `Papers.arxiv_2509_16368.isKadisonSchwarz_nonTPKSWitnessMap`,
  `Papers.arxiv_2509_16368.not_isTracePreserving_nonTPKSWitnessMap`,
  `Papers.arxiv_2509_16368.not_isCompletelyPositive_nonTPKSWitnessMap`,
  `Papers.arxiv_2509_16368.isEntanglementWitness_choiWitness_nonTPKSWitnessMap`: genuine
  non-trace-preserving unital Kadison–Schwarz map ($\lambda = 1/2, k = 1/2$) that fails complete
  positivity and produces an entanglement witness $W_\Phi$ under Proposition 6.1.
- `Papers.arxiv_2509_16368.isSymm_pauliMatrix_oneSided_unitaryConj_diagonal`,
  `Papers.arxiv_2509_16368.not_exists_oneSided_unitaryConj_diagonal_nonSymm`: column-orthogonality
  and symmetry obstructions to single-unitary SVD diagonalization on a certified Kadison–Schwarz map
  (Section 4, compiled Eqs. 4.10–4.13).
- `Papers.arxiv_2509_16368.exists_paperF_gt_one_sub_sq_of_isKadisonSchwarz`: over-relaxation of
  simultaneously setting $\sin \gamma_1 = 1$ in Eqs. (4.15), (4.17)–(4.20).
- `Papers.arxiv_2509_16368.paperCase2Subcase1_lt_actual`,
  `Papers.arxiv_2509_16368.paperM1_lt_paperM3_at_zero_half`,
  `Papers.arxiv_2509_16368.case3_quadratic_constant_term_ne_paperQ`: algebraic discrepancies in
  Cases 2–3 on certified Kadison–Schwarz maps (compiled Eqs. 4.28–4.30, line 532, compiled
  Eqs. 4.34, 4.36, 4.38).
- `Papers.arxiv_2509_16368.example1M4`, `Papers.arxiv_2509_16368.example1M4_ne_paperM4_one`,
  `Papers.arxiv_2509_16368.not_isPositiveMap_of_abs_lam_eq_one_pos_k`,
  `Papers.arxiv_2509_16368.not_isKadisonSchwarz_of_abs_lam_eq_one_pos_k`,
  `Papers.arxiv_2509_16368.example2M4_ne_paperM4_half`: Section 5 Examples 2 & 3 errata.
- `Papers.arxiv_2509_16368.sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.not_isPositiveMap_sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.not_isKadisonSchwarz_sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.not_isEntanglementWitness_choiWitness_sec6PaperExampleMap`,
  `Papers.arxiv_2509_16368.mtrace_choiWitness_unital_eq_one`,
  `Papers.arxiv_2509_16368.mtrace_choiWitness_sec6PaperExampleMap_eq_one`: Section 6 Example 4
  ($\lambda = 1, k = 3/5$) refutation and missing $1/2$ normalization factor.

## Source correspondence

- `hzmf-KS-19.7.2025.tex` (`arXiv:2509.16368v1`):
  - Section 5, Example 2 (lines 544–565, `2.png`): `example1M4`,
    `not_isPositiveMap_of_abs_lam_eq_one_pos_k`, `not_isKadisonSchwarz_of_abs_lam_eq_one_pos_k`.
  - Section 5, Example 3 (lines 566–589, `3.png`, `4.png`): `example2M4`,
    `example2M4_lt_paperM1`, `example2_isKadisonSchwarz_iff`.
  - Section 6, Example 4 (lines 634–653): `nonTPKSWitnessMap`,
    `isEntanglementWitness_choiWitness_nonTPKSWitnessMap`, `sec6PaperExampleMap`,
    `not_isEntanglementWitness_choiWitness_sec6PaperExampleMap`.

## Formalization Notes

- Every source discrepancy documented in `README.md#formalization-notes` is verified by a
  dedicated theorem in this module or `PositiveUnitalMaps.lean`.
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2509_16368

/-! ### Section 5, Example 3 ($a = 1/2$, Eqs. 5.4–5.5, Figures 2 & 3) -/

section Section5Example3

/-- Specialized boundary curve $m_4(k)$ at $a = 1/2$:
$$m_4(k) = \frac{3k^3}{\sqrt{(k^2+\frac{1}{4})^2+k^2(6-k^2)}}
  + \frac{2\sqrt{\frac{\frac{3}{4}((k^2+\frac{1}{4})^2+k^2(2-k^2))+\frac{3}{2}k^4}
    {(k^2+\frac{1}{4})^2+k^2(6-k^2)}} + 3(k^2+\frac{1}{4})}{k^2-6} + \frac{1}{4} - k^2.$$ -/
def example2M4 (k : ℝ) : ℝ :=
  let D := (k ^ 2 + 1 / 4) ^ 2 + k ^ 2 * (6 - k ^ 2)
  let N := (3 / 4) * ((k ^ 2 + 1 / 4) ^ 2 + k ^ 2 * (2 - k ^ 2)) + (3 / 2) * k ^ 4
  3 * k ^ 3 / √D + (2 * √(N / D) + 3 * (k ^ 2 + 1 / 4)) / (k ^ 2 - 6) + 1 / 4 - k ^ 2

/-- For every $k \in [0, \frac{3\sqrt{2}}{4}]$, `example2M4 k < paperM1 (1 / 2) k = k^2 + 1/2`, so
$\max\{m_1, m_4\} = k^2 + \frac{1}{2}$. -/
theorem example2M4_lt_paperM1 {k : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 3 * √2 / 4) :
    example2M4 k < paperM1 (1 / 2) k := by
  rw [example2M4, paperM1_def]
  set D : ℝ := (k ^ 2 + 1 / 4) ^ 2 + k ^ 2 * (6 - k ^ 2)
  set N : ℝ := (3 / 4) * ((k ^ 2 + 1 / 4) ^ 2 + k ^ 2 * (2 - k ^ 2)) + (3 / 2) * k ^ 4
  have hk2_ub : k ^ 2 ≤ 9 / 8 := by
    have hbound : (3 * √2 / 4) ^ 2 = 9 / 8 := by
      calc (3 * √2 / 4) ^ 2 = 9 * (√2) ^ 2 / 16 := by ring
        _ = 9 * 2 / 16 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 9 / 8 := by norm_num
    nlinarith [sq_le_sq' (by linarith [Real.sqrt_nonneg 2]) hk1]
  have hD_eq : D = (13 / 2) * k ^ 2 + 1 / 16 := by dsimp [D]; ring
  have hD_ge : (2 * k) ^ 2 ≤ D := by rw [hD_eq]; nlinarith [sq_nonneg k]
  have hD_pos : 0 < D := by rw [hD_eq]; positivity
  have hsqrtD_ge : 2 * k ≤ √D := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 * k)]
    exact Real.sqrt_le_sqrt hD_ge
  have hterm1 : 3 * k ^ 3 / √D ≤ (3 / 2) * k ^ 2 := by
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hD_pos)]
    have hmul := mul_le_mul_of_nonneg_left hsqrtD_ge (by positivity : 0 ≤ (3 / 2) * k ^ 2)
    linarith
  have hterm2 : (2 * √(N / D) + 3 * (k ^ 2 + 1 / 4)) / (k ^ 2 - 6) ≤ 0 := by
    have hnum : 0 ≤ 2 * √(N / D) + 3 * (k ^ 2 + 1 / 4) := by positivity
    exact div_nonpos_of_nonneg_of_nonpos hnum (by linarith)
  linarith

/-- For $|\lambda| = \frac{1}{2}$ and $|k_2| = |k_3| = k \ge 0$, the unital qubit map
$\Phi_{(\lambda, 0, 0), \mathrm{diag}(0, k_2, k_3)}$ is Kadison–Schwarz if and only if
$k^2 + \frac{1}{2} \le 1 - k^2$, equivalently $0 \le k \le \frac{1}{2}$. -/
theorem example2_isKadisonSchwarz_iff {lam k₂ k₃ k : ℝ}
    (hlam : |lam| = 1 / 2) (hk₂ : |k₂| = k) (hk₃ : |k₃| = k) :
    IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃])) ↔
      k ≤ 1 / 2 := by
  have hk0 : 0 ≤ k := hk₂ ▸ abs_nonneg k₂
  rw [isKadisonSchwarz_lambda1_diag023_iff hk₂ hk₃, hlam]
  constructor
  · intro h
    have hsq : k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by linarith
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  · intro hk
    have hsq : k ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := sq_le_sq' (by linarith) hk
    linarith

end Section5Example3

/-! ### Section 6: Genuine non-trace-preserving unital KS entanglement witness -/

section NonTPKSWitness

/-- Boundary non-trace-preserving unital qubit map with $\boldsymbol{\lambda} = (1/2, 0, 0)$ and
$T = \mathrm{diag}(0, 1/2, 1/2)$. -/
def nonTPKSWitnessMap : QubitMat →ₗ[ℂ] QubitMat :=
  realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 2, 0, 0])
    (Matrix.diagonal ![0, 1 / 2, 1 / 2])

/-- `nonTPKSWitnessMap` is unital. -/
theorem isUnitalMap_nonTPKSWitnessMap : IsUnitalMap nonTPKSWitnessMap :=
  isUnitalMap_realUnitalPauliMap _ _

/-- `nonTPKSWitnessMap` is a Kadison–Schwarz map ($2(1/2)^2 + |1/2| = 1 \le 1$). -/
theorem isKadisonSchwarz_nonTPKSWitnessMap : IsKadisonSchwarz nonTPKSWitnessMap := by
  rw [nonTPKSWitnessMap,
    isKadisonSchwarz_lambda1_diag023_iff (k := 1 / 2) (by norm_num) (by norm_num)]
  norm_num

/-- `nonTPKSWitnessMap` is **not** trace-preserving ($\lambda_1 = 1/2 \ne 0$). -/
theorem not_isTracePreserving_nonTPKSWitnessMap : ¬ IsTracePreserving nonTPKSWitnessMap := by
  rw [nonTPKSWitnessMap, realUnitalPauliMap_def, isTracePreserving_unitalPauliMap_iff]
  intro h
  have h0 := congrFun h 0
  simp at h0

private lemma stdBasis_00_eq_pauliCombine :
    CStarMatrix.stdBasis (0 : Fin 2) 0 = pauliCombine (1 / 2) ![0, 0, 1 / 2] := by
  ext a b
  fin_cases a <;> fin_cases b
  · simp [CStarMatrix.stdBasis_apply]; norm_num
  · simp [CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.stdBasis_apply]

private lemma stdBasis_01_eq_pauliCombine :
    CStarMatrix.stdBasis (0 : Fin 2) 1 = pauliCombine 0 ![1 / 2, Complex.I / 2, 0] := by
  ext a b
  fin_cases a <;> fin_cases b
  · simp [CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.stdBasis_apply]; ring_nf; rw [Complex.I_sq]; norm_num
  · simp [CStarMatrix.stdBasis_apply]; ring_nf; rw [Complex.I_sq]; norm_num
  · simp [CStarMatrix.stdBasis_apply]

private lemma stdBasis_10_eq_pauliCombine :
    CStarMatrix.stdBasis (1 : Fin 2) 0 = pauliCombine 0 ![1 / 2, -Complex.I / 2, 0] := by
  ext a b
  fin_cases a <;> fin_cases b
  · simp [CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.stdBasis_apply]; ring_nf; rw [Complex.I_sq]; norm_num
  · simp [CStarMatrix.stdBasis_apply]; ring_nf; rw [Complex.I_sq]; norm_num
  · simp [CStarMatrix.stdBasis_apply]

private lemma stdBasis_11_eq_pauliCombine :
    CStarMatrix.stdBasis (1 : Fin 2) 1 = pauliCombine (1 / 2) ![0, 0, -1 / 2] := by
  ext a b
  fin_cases a <;> fin_cases b
  · simp [CStarMatrix.stdBasis_apply]; norm_num
  · simp [CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.stdBasis_apply]
  · simp [CStarMatrix.stdBasis_apply]; norm_num

/-- `nonTPKSWitnessMap` is **not** completely positive: its Choi witness $W_\Phi$ has negative
expectation $-1/2 < 0$ on the entangled vector $(1, -3, -3, 1)$. -/
theorem not_isCompletelyPositive_nonTPKSWitnessMap : ¬ IsCompletelyPositive nonTPKSWitnessMap := by
  rw [← choiWitness_nonneg_iff_isCompletelyPositive]
  intro hpos
  have hpsd := CStarMatrix.nonneg_iff_posSemidef.mp hpos
  let v : BipartiteVec := fun p ↦ if p.1 = p.2 then (1 : ℂ) else (-3 : ℂ)
  have hquad := hpsd.dotProduct_mulVec_nonneg v
  have hc2_0 : (![(1 / 2 : ℝ), 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hc2_k : (![(0 : ℝ), 1 / 2, 1 / 2] : Fin 3 → ℝ) 2 = 1 / 2 := rfl
  have hval : dotProduct (star v)
      ((CStarMatrix.ofMatrix.symm (choiWitness nonTPKSWitnessMap)).mulVec v) = (-1 / 2 : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two,
      Pi.star_apply, CStarMatrix.ofMatrix_symm_apply, choiWitness_apply, nonTPKSWitnessMap,
      stdBasis_00_eq_pauliCombine, stdBasis_01_eq_pauliCombine, stdBasis_10_eq_pauliCombine,
      stdBasis_11_eq_pauliCombine, realUnitalPauliMap_pauliCombine, Fin.sum_univ_three,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hc2_0, hc2_k,
      Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.isValue, one_ne_zero,
      not_false_eq_true, Fin.reduceEq, pauliCombine_apply_zero_zero, pauliCombine_apply_zero_one,
      pauliCombine_apply_one_zero, pauliCombine_apply_one_one, v, ↓reduceIte, zero_ne_one]
    ring_nf
    rw [Complex.I_sq]
    norm_num
  rw [hval] at hquad
  have hre := (Complex.le_def.mp hquad).1
  norm_num at hre

/-- The Choi operator `choiWitness nonTPKSWitnessMap` of the non-trace-preserving unital
Kadison–Schwarz map `nonTPKSWitnessMap` is a genuine entanglement witness on
$M_2(\mathbb{C}) \otimes M_2(\mathbb{C})$. -/
theorem isEntanglementWitness_choiWitness_nonTPKSWitnessMap :
    IsEntanglementWitness (choiWitness nonTPKSWitnessMap) :=
  choiWitness_isEntanglementWitness
    isKadisonSchwarz_nonTPKSWitnessMap not_isCompletelyPositive_nonTPKSWitnessMap

end NonTPKSWitness

/-! ### Formal counterexamples for source discrepancies in `arXiv:2509.16368v1` -/

section SourceErrataCounterexamples

/-- For any single-unitary conjugation
$x \mapsto U \Phi_{\boldsymbol{\lambda}, D_{\mathbf{k}}}(U^* x U) U^*$ of a diagonal-Bloch map, the
resulting real Bloch matrix $R_U D_{\mathbf{k}} R_U^{\mathsf{T}}$ is symmetric. -/
theorem isSymm_pauliMatrix_oneSided_unitaryConj_diagonal (U : unitary QubitMat)
    (lam : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℝ) :
    let RU : Matrix (Fin 3) (Fin 3) ℝ :=
      TauCeti.pauliRotation ⟨CStarMatrix.ofMatrix.symm (U : QubitMat),
        mem_unitaryGroup_ofMatrix_symm U⟩
    let Φ₁ := unitaryConjMap U (star U) (realUnitalPauliMap lam (Matrix.diagonal k))
    pauliMatrix Φ₁ = (RU * Matrix.diagonal k * Matrix.transpose RU).map Complex.ofReal ∧
      (RU * Matrix.diagonal k * Matrix.transpose RU).IsSymm := by
  intro RU Φ₁
  let Ug : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨CStarMatrix.ofMatrix.symm (U : QubitMat), mem_unitaryGroup_ofMatrix_symm U⟩
  let Usg : Matrix.unitaryGroup (Fin 2) ℂ :=
    ⟨CStarMatrix.ofMatrix.symm ((star U : unitary QubitMat) : QubitMat),
      mem_unitaryGroup_ofMatrix_symm (star U)⟩
  have hprod : Ug * Usg = 1 := by
    ext i j
    change (CStarMatrix.ofMatrix.symm (U : QubitMat) *
      CStarMatrix.ofMatrix.symm (star (U : QubitMat))) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    rw [← CStarMatrix.ofMatrix_symm_mul, Unitary.mul_star_self_of_mem U.2]
    rfl
  have hmul : RU * TauCeti.pauliRotation Usg = 1 := by
    change TauCeti.pauliRotation Ug * TauCeti.pauliRotation Usg = 1
    rw [← TauCeti.pauliRotation_mul, hprod, TauCeti.pauliRotation_one]
  have hRU_orth : RU ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
    TauCeti.pauliRotation_mem_orthogonalGroup (U := Ug)
  have hRU_T : Matrix.transpose RU * RU = 1 := by
    rwa [← Matrix.mem_orthogonalGroup_iff']
  have hRV_eq : TauCeti.pauliRotation Usg = Matrix.transpose RU := by
    calc TauCeti.pauliRotation Usg
        = (Matrix.transpose RU * RU) * TauCeti.pauliRotation Usg := by rw [hRU_T, Matrix.one_mul]
      _ = Matrix.transpose RU * (RU * TauCeti.pauliRotation Usg) := by rw [Matrix.mul_assoc]
      _ = Matrix.transpose RU := by rw [hmul, Matrix.mul_one]
  have hconj := realUnitalPauliMap_unitaryConj U (star U) lam (Matrix.diagonal k)
  dsimp only at hconj
  have hΦ₁ : Φ₁ = realUnitalPauliMap
      ((WithLp.equiv 2 (Fin 3 → ℝ)).symm
        ((Matrix.transpose (TauCeti.pauliRotation Usg)).mulVec lam))
      (RU * Matrix.diagonal k * Matrix.transpose RU) := by
    dsimp only [Φ₁]
    rw [hconj, hRV_eq]
  refine ⟨?_, ?_⟩
  · rw [hΦ₁, realUnitalPauliMap_def, pauliMatrix_unitalPauliMap]
  · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]

/-- Certified Kadison–Schwarz map (`T = (1/4)(E_{00} + E_{01})`, $\boldsymbol{\lambda} = 0$) that
admits neither the literal output-only unitary factorization
$\Phi(x) = U \Phi_{\boldsymbol{\lambda}, D_{\mathbf{k}}}(x) U^*$ of compiled Eq. (4.12) nor the
single-unitary conjugation $x \mapsto U \Phi_{\boldsymbol{\lambda}, D_{\mathbf{k}}}(U^* x U) U^*$
(two-sided $U \Phi(V x V^*) U^*$ is required). -/
theorem not_exists_oneSided_unitaryConj_diagonal_nonSymm :
    ∃ T : Matrix (Fin 3) (Fin 3) ℝ,
      IsKadisonSchwarz (realUnitalPauliMap 0 T) ∧
      (¬ ∃ (U : unitary QubitMat) (lam : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℝ),
        realUnitalPauliMap 0 T =
          unitaryConjMap U 1 (realUnitalPauliMap lam (Matrix.diagonal k))) ∧
      (¬ ∃ (U : unitary QubitMat) (lam : EuclideanSpace ℝ (Fin 3)) (k : Fin 3 → ℝ),
        realUnitalPauliMap 0 T =
          unitaryConjMap U (star U) (realUnitalPauliMap lam (Matrix.diagonal k))) := by
  let T : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ (j = 0 ∨ j = 1) then (1 / 4 : ℝ) else 0
  refine ⟨T, ?_, ?_, ?_⟩
  · rw [isKadisonSchwarz_bistochastic_iff]
    intro w
    set Tw : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * w j
    set wbar : Fin 3 → ℂ := fun i ↦ star (w i)
    set Twbar : Fin 3 → ℂ := fun i ↦ ∑ j : Fin 3, (T i j : ℂ) * wbar j
    have hT00 : T 0 0 = 1 / 4 := by simp [T]
    have hT01 : T 0 1 = 1 / 4 := by simp [T]
    have hT02 : T 0 2 = 0 := by simp [T]
    have hTw0 : Tw 0 = (1 / 4 : ℂ) * (w 0 + w 1) := by
      simp only [Tw, Fin.sum_univ_three, hT00, hT01, hT02]
      push_cast
      ring
    have hTw1 : Tw 1 = 0 := by simp [Tw, Fin.sum_univ_three, T]
    have hTw2 : Tw 2 = 0 := by simp [Tw, Fin.sum_univ_three, T]
    have hTwb0 : Twbar 0 = (1 / 4 : ℂ) * (wbar 0 + wbar 1) := by
      simp only [Twbar, Fin.sum_univ_three, hT00, hT01, hT02]
      push_cast
      ring
    have hTwb1 : Twbar 1 = 0 := by simp [Twbar, Fin.sum_univ_three, T]
    have hTwb2 : Twbar 2 = 0 := by simp [Twbar, Fin.sum_univ_three, T]
    have hTw_le : cvecNormSq Tw ≤ (1 / 8) * cvecNormSq w := by
      rw [cvecNormSq_def, cvecNormSq_def, Fin.sum_univ_three, Fin.sum_univ_three,
        hTw0, hTw1, hTw2]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        norm_mul]
      have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
      rw [h14]
      have htri : ‖w 0 + w 1‖ ≤ ‖w 0‖ + ‖w 1‖ := norm_add_le _ _
      have hsq : ‖w 0 + w 1‖ ^ 2 ≤ 2 * (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2) := by
        have h1 : ‖w 0 + w 1‖ ^ 2 ≤ (‖w 0‖ + ‖w 1‖) ^ 2 :=
          sq_le_sq' (by linarith [norm_nonneg (w 0 + w 1), norm_nonneg (w 0), norm_nonneg (w 1)])
            htri
        nlinarith [sq_nonneg (‖w 0‖ - ‖w 1‖)]
      nlinarith [sq_nonneg ‖w 2‖]
    have hw_nn : 0 ≤ cvecNormSq w := by
      rw [cvecNormSq_def]
      exact Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    refine ⟨by linarith, ?_⟩
    set dc : Fin 3 → ℂ := fun i ↦
      Complex.I * (crossProduct Tw Twbar i - ∑ j : Fin 3, (T i j : ℂ) * crossProduct w wbar j)
    have hdc0 : dc 0 = -(Complex.I / 4) * (crossProduct w wbar 0 + crossProduct w wbar 1) := by
      simp only [dc, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        hTw1, hTw2, hTwb1, hTwb2, Fin.sum_univ_three, hT00, hT01, hT02]
      push_cast
      ring
    have hdc1 : dc 1 = 0 := by
      simp [dc, cross_apply, hTw0, hTw1, hTw2, hTwb0, hTwb1, hTwb2, Fin.sum_univ_three, T]
    have hdc2 : dc 2 = 0 := by
      simp [dc, cross_apply, hTw0, hTw1, hTw2, hTwb0, hTwb1, hTwb2, Fin.sum_univ_three, T]
    have hc0 : ‖crossProduct w wbar 0‖ ≤ ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 := by
      simp only [cross_apply, Matrix.cons_val_zero, wbar]
      calc ‖w 1 * star (w 2) - w 2 * star (w 1)‖
          ≤ ‖w 1 * star (w 2)‖ + ‖w 2 * star (w 1)‖ := norm_sub_le _ _
        _ = 2 * (‖w 1‖ * ‖w 2‖) := by rw [norm_mul, norm_mul, norm_star, norm_star]; ring
        _ ≤ ‖w 1‖ ^ 2 + ‖w 2‖ ^ 2 := by nlinarith [sq_nonneg (‖w 1‖ - ‖w 2‖)]
    have hc1 : ‖crossProduct w wbar 1‖ ≤ ‖w 2‖ ^ 2 + ‖w 0‖ ^ 2 := by
      simp only [cross_apply, Matrix.cons_val_one, wbar]
      calc ‖w 2 * star (w 0) - w 0 * star (w 2)‖
          ≤ ‖w 2 * star (w 0)‖ + ‖w 0 * star (w 2)‖ := norm_sub_le _ _
        _ = 2 * (‖w 2‖ * ‖w 0‖) := by rw [norm_mul, norm_mul, norm_star, norm_star]; ring
        _ ≤ ‖w 2‖ ^ 2 + ‖w 0‖ ^ 2 := by nlinarith [sq_nonneg (‖w 2‖ - ‖w 0‖)]
    have hdc_norm : ‖dc 0‖ ≤ (1 / 2) * cvecNormSq w := by
      rw [hdc0, norm_mul]
      have hI4 : ‖-(Complex.I / 4 : ℂ)‖ = 1 / 4 := by
        rw [norm_neg, norm_div, Complex.norm_I]
        norm_num
      rw [hI4, cvecNormSq_def, Fin.sum_univ_three]
      have hsum : ‖crossProduct w wbar 0 + crossProduct w wbar 1‖ ≤
          ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + 2 * ‖w 2‖ ^ 2 :=
        calc ‖crossProduct w wbar 0 + crossProduct w wbar 1‖
            ≤ ‖crossProduct w wbar 0‖ + ‖crossProduct w wbar 1‖ := norm_add_le _ _
          _ ≤ (‖w 1‖ ^ 2 + ‖w 2‖ ^ 2) + (‖w 2‖ ^ 2 + ‖w 0‖ ^ 2) := add_le_add hc0 hc1
          _ = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 + 2 * ‖w 2‖ ^ 2 := by ring
      nlinarith [sq_nonneg ‖w 0‖, sq_nonneg ‖w 1‖]
    have hdc_sq : √(cvecNormSq dc) = ‖dc 0‖ := by
      rw [cvecNormSq_def, Fin.sum_univ_three, hdc1, hdc2]
      simp [Real.sqrt_sq (norm_nonneg (dc 0))]
    rw [hdc_sq]
    linarith
  · rintro ⟨U, lam, k, heq⟩
    have hconj := realUnitalPauliMap_unitaryConj U 1 lam (Matrix.diagonal k)
    dsimp only at hconj
    let Ug : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨CStarMatrix.ofMatrix.symm (U : QubitMat), mem_unitaryGroup_ofMatrix_symm U⟩
    let RU : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.pauliRotation Ug
    have hR1 :
        TauCeti.pauliRotation
          ⟨CStarMatrix.ofMatrix.symm ((1 : unitary QubitMat) : QubitMat),
            mem_unitaryGroup_ofMatrix_symm 1⟩ = 1 :=
      TauCeti.pauliRotation_one
    have hmat : pauliMatrix (realUnitalPauliMap 0 T) =
        (RU * Matrix.diagonal k).map Complex.ofReal := by
      rw [heq, hconj, hR1, Matrix.mul_one, realUnitalPauliMap_def, pauliMatrix_unitalPauliMap]
    rw [realUnitalPauliMap_def, pauliMatrix_unitalPauliMap] at hmat
    have hT_eq : T = RU * Matrix.diagonal k :=
      Matrix.map_injective Complex.ofReal_injective hmat
    have hRU_orth : RU ∈ Matrix.orthogonalGroup (Fin 3) ℝ :=
      TauCeti.pauliRotation_mem_orthogonalGroup (U := Ug)
    have hRU_T : Matrix.transpose RU * RU = 1 := by
      rwa [← Matrix.mem_orthogonalGroup_iff']
    have hprod : Matrix.transpose T * T = Matrix.diagonal k * Matrix.diagonal k := by
      calc Matrix.transpose T * T
          = (Matrix.diagonal k * Matrix.transpose RU) * (RU * Matrix.diagonal k) := by
            rw [hT_eq, Matrix.transpose_mul, Matrix.diagonal_transpose]
        _ = Matrix.diagonal k * (Matrix.transpose RU * RU) * Matrix.diagonal k := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal k * Matrix.diagonal k := by rw [hRU_T, Matrix.mul_one]
    have h01 := congrFun (congrFun hprod 0) 1
    have hlhs : (Matrix.transpose T * T) 0 1 = 1 / 16 := by
      simp [Matrix.mul_apply, T]
      norm_num
    have hrhs : (Matrix.diagonal k * Matrix.diagonal k) 0 1 = 0 := by
      simp
    rw [hlhs, hrhs] at h01
    norm_num at h01
  · rintro ⟨U, lam, k, heq⟩
    obtain ⟨hmat, hsymm⟩ := isSymm_pauliMatrix_oneSided_unitaryConj_diagonal U lam k
    have hT_map : pauliMatrix (realUnitalPauliMap 0 T) = T.map Complex.ofReal := by
      rw [realUnitalPauliMap_def, pauliMatrix_unitalPauliMap]
    rw [← heq, hT_map] at hmat
    have hT_eq : T = _ := Matrix.map_injective Complex.ofReal_injective hmat
    rw [← hT_eq] at hsymm
    have h01 : T 0 1 = T 1 0 := hsymm.apply 1 0
    simp [T] at h01

/-- At $a = 1/2$ and $k = 1/2$, the map $\Phi_{(1/2, 0, 0), \mathrm{diag}(0, 1/2, 1/2)}$ is
Kadison–Schwarz, yet the polar objective `paperF` satisfies
`paperF (1 / 2) (1 / 2) (1 / 2) (1 / 2) > 1 - (1 / 2) ^ 2`. -/
theorem exists_paperF_gt_one_sub_sq_of_isKadisonSchwarz :
    IsKadisonSchwarz nonTPKSWitnessMap ∧
      1 - (1 / 2 : ℝ) ^ 2 < paperF (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  refine ⟨isKadisonSchwarz_nonTPKSWitnessMap, ?_⟩
  rw [paperF_def]
  have hrad : ((1 / 2 : ℝ) ^ 2 / 4) * (1 / 2) ^ 2 +
      (1 / 2) * (1 - 1 / 2 + (1 / 2) * (1 / 2)) = (5 / 8) ^ 2 := by norm_num
  rw [hrad, Real.sqrt_sq (by norm_num)]
  norm_num

/-- At $a = 1/2$ and $k = 1/4$ (a certified non-trace-preserving Kadison–Schwarz map with
$0 < a^2 - k^2 = 3/16 < a$), `paperF (1 / 2) (1 / 4) (4 / 5) 0 = 7 / 20` strictly exceeds the
claimed maximum $m_2 = a^2 - k^2 = 3/16$ (compiled Eq. 4.29). -/
theorem paperCase2Subcase1_lt_actual :
    IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1 / 2, 0, 0])
        (Matrix.diagonal ![0, 1 / 4, 1 / 4])) ∧
    0 < (1 / 2 : ℝ) ^ 2 - (1 / 4) ^ 2 ∧
    (1 / 2 : ℝ) ^ 2 - (1 / 4) ^ 2 < 1 / 2 ∧
    (1 / 2 : ℝ) ^ 2 - (1 / 4) ^ 2 < paperF (1 / 2) (1 / 4) (4 / 5) 0 := by
  refine ⟨?_, by norm_num, by norm_num, ?_⟩
  · rw [isKadisonSchwarz_lambda1_diag023_iff (k := 1 / 4) (by norm_num) (by norm_num)]
    norm_num
  · rw [paperF_def]
    have hrad : ((1 / 4 : ℝ) ^ 2 / 4) * 0 ^ 2 + (4 / 5) * (1 - 4 / 5 + (1 / 2) * 0) =
        (2 / 5) ^ 2 := by norm_num
    rw [hrad, Real.sqrt_sq (by norm_num)]
    norm_num

/-- At $a = 0$ and $k = 1/2$ (a certified Kadison–Schwarz map with $a^2 - k^2 = -1/4 < 0$),
`paperM1 0 (1 / 2) < paperM3 0 (1 / 2)` (refuting $m_1 > m_3$ on line 532) and
`paperM3 0 (1 / 2) < paperF 0 (1 / 2) (1 / 5) 0` (refuting compiled Eq. 4.30). -/
theorem paperM1_lt_paperM3_at_zero_half :
    IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 0, 0])
        (Matrix.diagonal ![0, 1 / 2, 1 / 2])) ∧
    (0 : ℝ) ^ 2 - (1 / 2) ^ 2 < 0 ∧
    paperM1 0 (1 / 2) < paperM3 0 (1 / 2) ∧
    paperM3 0 (1 / 2) < paperF 0 (1 / 2) (1 / 5) 0 := by
  refine ⟨?_, by norm_num, ?_, ?_⟩
  · rw [isKadisonSchwarz_lambda1_diag023_iff (k := 1 / 2) (by norm_num) (by norm_num)]
    norm_num
  · rw [paperM1_def, paperM3_def]
    have harg : (4 * (1 / 2 : ℝ) ^ 2 + ((0 : ℝ) ^ 2 - (1 / 2) ^ 2) ^ 2) ^ 3 = 4913 / 4096 := by
      norm_num
    have hlt : √(4913 / 4096 : ℝ) < 71 / 64 := by
      have h71 : √((71 / 64 : ℝ) ^ 2) = 71 / 64 := Real.sqrt_sq (by norm_num)
      rw [← h71]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hpos : 0 < √(4913 / 4096 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    rw [harg]
    have hdiv : (169 / 568 : ℝ) + 1 / 8 <
        (4 * (1 / 2 : ℝ) ^ 2 - ((0 : ℝ) ^ 2 - (1 / 2) ^ 2) ^ 2) /
          (2 * √(4913 / 4096 : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  · rw [paperM3_def, paperF_def]
    have harg : (4 * (1 / 2 : ℝ) ^ 2 + ((0 : ℝ) ^ 2 - (1 / 2) ^ 2) ^ 2) ^ 3 = 4913 / 4096 := by
      norm_num
    have hgt : (35 / 32 : ℝ) < √(4913 / 4096 : ℝ) := by
      have h35 : √((35 / 32 : ℝ) ^ 2) = 35 / 32 := Real.sqrt_sq (by norm_num)
      rw [← h35]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrad : ((1 / 2 : ℝ) ^ 2 / 4) * 0 ^ 2 + (1 / 5) * (1 - 1 / 5 + 0 * 0) =
        (2 / 5) ^ 2 := by norm_num
    rw [harg, hrad, Real.sqrt_sq (by norm_num)]
    have hdiv : (4 * (1 / 2 : ℝ) ^ 2 - ((0 : ℝ) ^ 2 - (1 / 2) ^ 2) ^ 2) /
        (2 * √(4913 / 4096 : ℝ)) < 3 / 7 := by
      rw [div_lt_iff₀ (by linarith)]
      linarith
    linarith

/-- Squaring the critical-point relation
$$k\Bigl(\frac{k^2}{2}y + (1+a)(1-2y)\Bigr) = \sqrt{y\Bigl(\frac{k^2}{4}y + (1-y)(1+a)\Bigr)}
  (a^2 - k^2 - a)$$
and dividing by $D = (a^2 - k^2 - a)^2 + k^2(4a + 4 - k^2)$ yields the quadratic
$(\frac{k^2}{4} - (1+a)) y^2 + (1+a) y - q_{\text{true}} = 0$ with
$q_{\text{true}} = k^2(1+a)^2 / D \ne k^2(1+a) / D$ at $a = 1/2, k = 1/2$. -/
theorem case3_quadratic_constant_term_ne_paperQ :
    let a : ℝ := 1 / 2
    let k : ℝ := 1 / 2
    let D : ℝ := (a ^ 2 - k ^ 2 - a) ^ 2 + k ^ 2 * (4 * a + 4 - k ^ 2)
    let qTrue : ℝ := k ^ 2 * (1 + a) ^ 2 / D
    let qPaper : ℝ := k ^ 2 * (1 + a) / D
    (∀ y : ℝ,
      (k * ((k ^ 2 / 2) * y + (1 + a) * (1 - 2 * y))) ^ 2 -
        y * ((k ^ 2 / 4) * y + (1 - y) * (1 + a)) * (a ^ 2 - k ^ 2 - a) ^ 2 =
        -D * ((k ^ 2 / 4 - (1 + a)) * y ^ 2 + (1 + a) * y - qTrue)) ∧
      qTrue ≠ qPaper := by
  refine ⟨fun y ↦ ?_, by norm_num⟩
  norm_num
  ring

/-- Specialized boundary expression $m_4(k)$ at $a = 1$:
$$m_4(k) = \frac{(k^2 - 8)(\sqrt{2} k^2 + 2) + 4(2k^2 + 2^{-1/4}\sqrt{k(8 + k^2)})}{2(k^2 - 8)}.$$
-/
def example1M4 (k : ℝ) : ℝ :=
  ((k ^ 2 - 8) * (√2 * k ^ 2 + 2) +
    4 * (2 * k ^ 2 + (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √(k * (8 + k ^ 2)))) /
    (2 * (k ^ 2 - 8))

/-- Substituting $a = 1$ into `paperM4` does not agree with `example1M4`, verified at
$k = 1 / 10 \in (0, \sqrt{2}]$ inside the domain $1^2 - (1 / 10)^2 < 1$
(`example1M4 (1 / 10) ≠ paperM4 1 (1 / 10)`). -/
theorem example1M4_ne_paperM4_one :
    (1 / 10 : ℝ) ≤ (1 / √2) * (1 + 1) ∧ (1 : ℝ) ^ 2 - (1 / 10) ^ 2 < 1 ∧
      example1M4 (1 / 10) ≠ paperM4 1 (1 / 10) := by
  have hk_ub : (1 / 10 : ℝ) ≤ (1 / √2) * (1 + 1) := by
    have hsqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
    have hsqrt2_lt : √(2 : ℝ) < 2 := by
      have h2 : √((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
      rw [← h2]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [one_div_mul_eq_div, le_div_iff₀ hsqrt2_pos]
    linarith
  refine ⟨hk_ub, by norm_num, ?_⟩
  have he_gt : 3 / 4 < example1M4 (1 / 10) := by
    rw [example1M4]
    have hsqrt_lt : √((1 / 10 : ℝ) * (8 + (1 / 10) ^ 2)) < 19 / 20 := by
      have h19 : √((19 / 20 : ℝ) ^ 2) = 19 / 20 := Real.sqrt_sq (by norm_num)
      rw [← h19]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hrpow_lt : (2 : ℝ) ^ (-(1 / 4 : ℝ)) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
    have hprod : (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √((1 / 10 : ℝ) * (8 + (1 / 10) ^ 2)) ≤ 19 / 20 :=
      calc (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √((1 / 10 : ℝ) * (8 + (1 / 10) ^ 2))
          ≤ 1 * (19 / 20) := mul_le_mul hrpow_lt.le hsqrt_lt.le (Real.sqrt_nonneg _) (by norm_num)
        _ = 19 / 20 := one_mul _
    have hsqrt2_nn : 0 ≤ √(2 : ℝ) := Real.sqrt_nonneg _
    have hsimp : (((1 / 10 : ℝ) ^ 2 - 8) * (√2 * (1 / 10) ^ 2 + 2) +
        4 * (2 * (1 / 10) ^ 2 +
          (2 : ℝ) ^ (-(1 / 4 : ℝ)) * √((1 / 10 : ℝ) * (8 + (1 / 10) ^ 2)))) /
        (2 * ((1 / 10) ^ 2 - 8)) =
        √2 / 200 + 795 / 799 -
          (200 / 799) * ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * √((1 / 10 : ℝ) * (8 + (1 / 10) ^ 2))) := by
      ring
    rw [hsimp]
    linarith
  have hp_lt : paperM4 1 (1 / 10) < 3 / 4 := by
    rw [paperM4_def]
    dsimp only
    have hD_gt : (1 / 4 : ℝ) < √(((1 : ℝ) ^ 2 - (1 / 10) ^ 2 - 1) ^ 2 +
        (1 / 10) ^ 2 * (4 + 4 * 1 - (1 / 10) ^ 2)) := by
      have h14 : √((1 / 4 : ℝ) ^ 2) = 1 / 4 := Real.sqrt_sq (by norm_num)
      rw [← h14]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hdiv1 : 2 * (1 / 10 : ℝ) ^ 3 * (1 + 1) /
        √(((1 : ℝ) ^ 2 - (1 / 10) ^ 2 - 1) ^ 2 + (1 / 10) ^ 2 * (4 + 4 * 1 - (1 / 10) ^ 2)) <
        2 / 125 := by
      rw [div_lt_iff₀ (lt_trans (by norm_num) hD_gt)]
      linarith
    have hN_gt : (7 / 5 : ℝ) < √(((1 : ℝ) * (1 * (1 - 1) ^ 2 + 2 * (1 / 10) ^ 2 * (3 - 1)) *
        (1 + 1) ^ 2 + (1 / 10) ^ 4 * (1 + 1)) /
        (((1 : ℝ) ^ 2 - (1 / 10) ^ 2 - 1) ^ 2 + (1 / 10) ^ 2 * (4 + 4 * 1 - (1 / 10) ^ 2))) := by
      have h75 : √((7 / 5 : ℝ) ^ 2) = 7 / 5 := Real.sqrt_sq (by norm_num)
      rw [← h75]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hB : 2 * ((1 / 10 : ℝ) ^ 2 / 4 - (1 + 1)) = -799 / 200 := by norm_num
    have hconst : ((1 : ℝ) + 1) * (1 ^ 2 - (1 / 10) ^ 2 - 1) / (-799 / 200) = 4 / 799 := by
      norm_num
    rw [hB, hconst]
    have hdiv2 : √(((1 : ℝ) * (1 * (1 - 1) ^ 2 + 2 * (1 / 10) ^ 2 * (3 - 1)) * (1 + 1) ^ 2 +
        (1 / 10) ^ 4 * (1 + 1)) /
        (((1 : ℝ) ^ 2 - (1 / 10) ^ 2 - 1) ^ 2 + (1 / 10) ^ 2 * (4 + 4 * 1 - (1 / 10) ^ 2))) /
        (-799 / 200 : ℝ) < -280 / 799 := by
      rw [div_lt_iff_of_neg (by norm_num)]
      linarith
    linarith
  exact (ne_of_lt (lt_trans hp_lt he_gt)).symm

/-- Substituting $a = 1/2$ into `paperM4` does not agree with `example2M4`, verified at $k = 0$
(`example2M4 0 ≠ paperM4 (1 / 2) 0`). -/
theorem example2M4_ne_paperM4_half :
    example2M4 0 ≠ paperM4 (1 / 2) 0 := by
  have he : example2M4 0 = 1 / 8 - √3 / 6 := by
    rw [example2M4]
    have h1 : √(((3 / 4 : ℝ) * (((0 : ℝ) ^ 2 + 1 / 4) ^ 2 + 0 ^ 2 * (2 - 0 ^ 2)) +
        (3 / 2) * 0 ^ 4) / ((0 ^ 2 + 1 / 4) ^ 2 + 0 ^ 2 * (6 - 0 ^ 2))) = √3 / 2 := by
      have harg : (((3 / 4 : ℝ) * (((0 : ℝ) ^ 2 + 1 / 4) ^ 2 + 0 ^ 2 * (2 - 0 ^ 2)) +
          (3 / 2) * 0 ^ 4) / ((0 ^ 2 + 1 / 4) ^ 2 + 0 ^ 2 * (6 - 0 ^ 2))) =
          3 * (1 / 2) ^ 2 := by norm_num
      rw [harg, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
      ring
    rw [h1]
    have h0 : 3 * (0 : ℝ) ^ 3 / √(((0 : ℝ) ^ 2 + 1 / 4) ^ 2 + 0 ^ 2 * (6 - 0 ^ 2)) = 0 := by
      simp
    rw [h0]
    ring
  have hp : paperM4 (1 / 2) 0 = -3 / 8 := by
    rw [paperM4_def]
    dsimp only
    have h2 : √(((1 / 2 : ℝ) * ((1 / 2) * (1 / 2 - 1) ^ 2 + 2 * 0 ^ 2 * (3 - 1 / 2)) *
        (1 + 1 / 2) ^ 2 + 0 ^ 4 * (1 + 1 / 2)) /
        (((1 / 2) ^ 2 - 0 ^ 2 - 1 / 2) ^ 2 + 0 ^ 2 * (4 + 4 * (1 / 2) - 0 ^ 2))) =
        3 / 2 := by
      have harg : (((1 / 2 : ℝ) * ((1 / 2) * (1 / 2 - 1) ^ 2 + 2 * 0 ^ 2 * (3 - 1 / 2)) *
          (1 + 1 / 2) ^ 2 + 0 ^ 4 * (1 + 1 / 2)) /
          (((1 / 2) ^ 2 - 0 ^ 2 - 1 / 2) ^ 2 + 0 ^ 2 * (4 + 4 * (1 / 2) - 0 ^ 2))) =
          (3 / 2) ^ 2 := by norm_num
      rw [harg, Real.sqrt_sq (by norm_num)]
    rw [h2]
    have h0 : 2 * (0 : ℝ) ^ 3 * (1 + 1 / 2) /
        √((((1 / 2 : ℝ) ^ 2 - 0 ^ 2 - 1 / 2) ^ 2 + 0 ^ 2 * (4 + 4 * (1 / 2) - 0 ^ 2))) = 0 := by
      simp
    rw [h0]
    norm_num
  rw [he, hp]
  have hlt3 : √(3 : ℝ) < 2 := by
    have h2 : √((2 : ℝ) ^ 2) = 2 := Real.sqrt_sq (by norm_num)
    rw [← h2]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Whenever $|\lambda| = 1$ and $|k_2| = k > 0$, the unital map
$\Phi_{(\lambda, 0, 0), \mathrm{diag}(0, k_2, k_3)}$ is **not** positive. -/
theorem not_isPositiveMap_of_abs_lam_eq_one_pos_k {lam k₂ k₃ k : ℝ}
    (hlam : |lam| = 1) (hk₂ : |k₂| = k) (hk_pos : 0 < k) :
    ¬ IsPositiveMap
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃])) := by
  intro hpos
  have hball := (isPositiveMap_realUnitalPauliMap_iff _ _).mp hpos
  let sgn : ℝ := if 0 ≤ lam then -1 else 1
  have hsgn_sq : sgn ^ 2 = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hsgn_lam : lam * sgn = -1 := by
    dsimp [sgn]
    split_ifs with h
    · have hl1 : lam = 1 := by rwa [abs_of_nonneg h] at hlam
      rw [hl1]; norm_num
    · have hl1 : lam = -1 := by
        have := abs_of_neg (not_le.mp h)
        linarith
      rw [hl1]; norm_num
  let t : ℝ := min (1 / 2) (k ^ 2 / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
  have ht_le_k2 : t ≤ k ^ 2 / 2 := min_le_right _ _
  have hrad_pos : 0 < 2 * t - t ^ 2 := by nlinarith
  let w : EuclideanSpace ℝ (Fin 3) :=
    (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![sgn * (1 - t), √(2 * t - t ^ 2), 0]
  have hw2 : (![sgn * (1 - t), √(2 * t - t ^ 2), 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hw_norm : ‖w‖ ≤ 1 := by
    have hsq : ‖w‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp only [w, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hw2,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt hrad_pos.le]
      have heq : (sgn * (1 - t)) ^ 2 + (2 * t - t ^ 2) + 0 ^ 2 = 1 ^ 2 := by
        linear_combination (1 - t) ^ 2 * hsgn_sq
      exact heq.le
    exact (abs_le_of_sq_le_sq' hsq zero_le_one).2
  have hbound := hball w hw_norm
  have hlhs_sq : ‖Matrix.toEuclideanLin (Matrix.diagonal ![0, k₂, k₃]) w‖ ^ 2 =
      k ^ 2 * (2 * t - t ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have hd0 : (Matrix.toEuclideanLin (Matrix.diagonal ![0, k₂, k₃]) w) 0 = 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, w]
    have hd1 : (Matrix.toEuclideanLin (Matrix.diagonal ![0, k₂, k₃]) w) 1 =
        k₂ * √(2 * t - t ^ 2) := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, w]
    have hd2 : (Matrix.toEuclideanLin (Matrix.diagonal ![0, k₂, k₃]) w) 2 = 0 := by
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, w, hw2]
    rw [hd0, hd1, hd2]
    simp only [Real.norm_eq_abs, sq_abs]
    have hk2_sq : k₂ ^ 2 = k ^ 2 := by rw [← sq_abs k₂, hk₂]
    rw [mul_pow, Real.sq_sqrt hrad_pos.le, hk2_sq]
    ring
  have hrhs : 1 + inner ℝ ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0]) w = t := by
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have hl2 : (![lam, 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
    simp only [w, WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hw2, hl2,
      RCLike.inner_apply, conj_trivial]
    linear_combination (1 - t) * hsgn_lam
  rw [hrhs] at hbound
  have hsq_le : ‖Matrix.toEuclideanLin (Matrix.diagonal ![0, k₂, k₃]) w‖ ^ 2 ≤ t ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (Matrix.toEuclideanLin (Matrix.diagonal ![0, k₂, k₃]) w)])
      hbound
  rw [hlhs_sq] at hsq_le
  have hgt1 : (3 / 2) * t ≤ 2 * t - t ^ 2 := by nlinarith
  have hgt2 : 2 * t * ((3 / 2) * t) ≤ k ^ 2 * (2 * t - t ^ 2) :=
    mul_le_mul (by linarith) hgt1 (by positivity) (by positivity)
  nlinarith [sq_pos_of_pos ht_pos]

/-- Whenever $|\lambda| = 1$ and $|k_2| = |k_3| = k > 0$, the unital map
$\Phi_{(\lambda, 0, 0), \mathrm{diag}(0, k_2, k_3)}$ is not a Kadison–Schwarz map. -/
theorem not_isKadisonSchwarz_of_abs_lam_eq_one_pos_k {lam k₂ k₃ k : ℝ}
    (hlam : |lam| = 1) (hk₂ : |k₂| = k) (hk₃ : |k₃| = k) (hk_pos : 0 < k) :
    ¬ IsKadisonSchwarz
      (realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![lam, 0, 0])
        (Matrix.diagonal ![0, k₂, k₃])) := by
  intro hKS
  have hle := two_mul_sq_add_abs_le_one_of_isKadisonSchwarz hk₂ hk₃ hKS
  nlinarith [sq_pos_of_pos hk_pos]

/-- Unital qubit map $\Phi_{(1, 0, 0), \mathrm{diag}(0, 3/5, 3/5)}$ with $\lambda = 1$ and
$k = 3/5$. -/
def sec6PaperExampleMap : QubitMat →ₗ[ℂ] QubitMat :=
  realUnitalPauliMap ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![1, 0, 0])
    (Matrix.diagonal ![0, 3 / 5, 3 / 5])

/-- The map `sec6PaperExampleMap` ($\lambda = 1, k = 3/5$) is **not** a positive map. -/
theorem not_isPositiveMap_sec6PaperExampleMap : ¬ IsPositiveMap sec6PaperExampleMap :=
  not_isPositiveMap_of_abs_lam_eq_one_pos_k (k := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num)

/-- The map `sec6PaperExampleMap` ($\lambda = 1, k = 3/5$) is **not** a Kadison–Schwarz map. -/
theorem not_isKadisonSchwarz_sec6PaperExampleMap : ¬ IsKadisonSchwarz sec6PaperExampleMap :=
  not_isKadisonSchwarz_of_abs_lam_eq_one_pos_k (k := 3 / 5)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The Choi operator `choiWitness sec6PaperExampleMap` ($\lambda = 1, k = 3/5$) is **not** an
entanglement witness: its trace pairing with the separable product state
$\rho_A \otimes \rho_B$ for $\rho_A = \frac{1}{2}\mathbb{I} - \frac{2}{5}\sigma_1 +
\frac{3}{10}\sigma_2$ and $\rho_B = \frac{1}{2}\mathbb{I} + \frac{1}{2}\sigma_2$ equals
$-1/25 < 0$. -/
theorem not_isEntanglementWitness_choiWitness_sec6PaperExampleMap :
    ¬ IsEntanglementWitness (choiWitness sec6PaperExampleMap) := by
  intro hEW
  let rA : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![-2 / 5, 3 / 10, 0]
  let rB : EuclideanSpace ℝ (Fin 3) := (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![0, 1 / 2, 0]
  let ρA : QubitMat := realPauli (1 / 2) rA
  let ρB : QubitMat := realPauli (1 / 2) rB
  have hA0 : 0 ≤ ρA := by
    rw [realPauli_nonneg_iff]
    have hsq : ‖rA‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [rA]
      norm_num
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hAtr : mtrace ρA = 1 := by
    simp [ρA, realPauli_def]
  have hB0 : 0 ≤ ρB := by
    rw [realPauli_nonneg_iff]
    have hsq : ‖rB‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [rB]
    exact (abs_le_of_sq_le_sq' hsq (by norm_num)).2
  have hBtr : mtrace ρB = 1 := by
    simp [ρB, realPauli_def]
  have hsep : IsSeparableState (kronProd ρA ρB) := isSeparableState_kronProd hA0 hAtr hB0 hBtr
  have hnonneg := hEW.2.1 (kronProd ρA ρB) hsep
  have hAt : ρA.transpose = pauliCombine (1 / 2) ![-2 / 5, -3 / 10, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [CStarMatrix.transpose_apply, ρA, realPauli_def, rA] <;>
      ring
  have hc2_0 : (![(1 : ℝ), 0, 0] : Fin 3 → ℝ) 2 = 0 := rfl
  have hc2_k : (![(0 : ℝ), 3 / 5, 3 / 5] : Fin 3 → ℝ) 2 = 3 / 5 := rfl
  have hval : mtrace (choiWitness sec6PaperExampleMap * kronProd ρA ρB) = (-1 / 25 : ℂ) := by
    rw [mtrace_choiWitness_mul_kronProd, hAt]
    simp only [sec6PaperExampleMap, realUnitalPauliMap_pauliCombine, ρB, realPauli_def, rB,
      pauliCombine_mul_pauliCombine, mtrace_pauliCombine, dotProduct, Fin.sum_univ_three,
      WithLp.equiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      hc2_0, hc2_k, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne, ne_eq, Fin.isValue,
      one_ne_zero, not_false_eq_true, Fin.reduceEq]
    norm_num
  rw [hval] at hnonneg
  have hre := (Complex.le_def.mp hnonneg).1
  norm_num at hre

/-- For **every** unital map $\Phi : M_2(\mathbb{C}) \to M_2(\mathbb{C})$, the Choi matrix
$W_\Phi = (\mathrm{id} \otimes \Phi)(|\psi^+\rangle\langle\psi^+|)$ has unit trace
$\mathrm{Tr}(W_\Phi) = 1$. -/
theorem mtrace_choiWitness_unital_eq_one {Φ : QubitMat →ₗ[ℂ] QubitMat} (h1 : IsUnitalMap Φ) :
    mtrace (choiWitness Φ) = 1 := by
  have hid : (1 : QubitMat) = CStarMatrix.stdBasis 0 0 + CStarMatrix.stdBasis 1 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [CStarMatrix.stdBasis_apply]
  have hΦ1 : Φ (CStarMatrix.stdBasis 0 0) + Φ (CStarMatrix.stdBasis 1 1) = 1 := by
    rw [← map_add, ← hid, h1.map_one]
  rw [mtrace_def]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    CStarMatrix.ofMatrix_symm_apply, choiWitness_apply]
  have htr : Φ (CStarMatrix.stdBasis 0 0) 0 0 + Φ (CStarMatrix.stdBasis 1 1) 0 0 +
      (Φ (CStarMatrix.stdBasis 0 0) 1 1 + Φ (CStarMatrix.stdBasis 1 1) 1 1) = 2 := by
    have h00 := congrFun (congrFun hΦ1 0) 0
    have h11 := congrFun (congrFun hΦ1 1) 1
    simp only [CStarMatrix.add_apply, CStarMatrix.one_apply, ↓reduceIte] at h00 h11
    calc Φ (CStarMatrix.stdBasis 0 0) 0 0 + Φ (CStarMatrix.stdBasis 1 1) 0 0 +
          (Φ (CStarMatrix.stdBasis 0 0) 1 1 + Φ (CStarMatrix.stdBasis 1 1) 1 1)
        = (1 : ℂ) + 1 := by rw [h00, h11]
      _ = 2 := by norm_num
  linear_combination (1 / 2 : ℂ) * htr

/-- The Choi matrix `choiWitness sec6PaperExampleMap` satisfies $\mathrm{Tr}(W_\Phi) = 1$ and
$\mathrm{Tr}(2 W_\Phi) = 2$. -/
theorem mtrace_choiWitness_sec6PaperExampleMap_eq_one :
    mtrace (choiWitness sec6PaperExampleMap) = 1 ∧
      mtrace ((2 : ℂ) • choiWitness sec6PaperExampleMap) = 2 := by
  have h1 : mtrace (choiWitness sec6PaperExampleMap) = 1 :=
    mtrace_choiWitness_unital_eq_one (isUnitalMap_realUnitalPauliMap _ _)
  refine ⟨h1, ?_⟩
  rw [mtrace_smul, h1, mul_one]

end SourceErrataCounterexamples

end Papers.arxiv_2509_16368
