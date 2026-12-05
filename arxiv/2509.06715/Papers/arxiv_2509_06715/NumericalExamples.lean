module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debraj Banerjee, Kunal Narayan Chaudhury,
   "On the Schur Stability of Some Image Reconstruction Operators", arXiv:2509.06715v1,
   https://arxiv.org/abs/2509.06715v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_06715.Counterexamples
public import Papers.arxiv_2509_06715.Defs

/-!
# Numerical Examples and Exact Schur Stability Thresholds (`arXiv:2509.06715`)

This module formalizes the `2 × 2` numerical examples from Section 1 of Banerjee and Chaudhury
(`arXiv:2509.06715`) with exact Jury stability thresholds under standard Lean axioms:

- Remark 1.5 (`rmk:B_blur`, `eq:example_W_B_blur`): the primitive row-stochastic matrix `wBlur`
  with normalized left Perron eigenvector `π = ![6 / 13, 7 / 13]`, the symmetric blur matrix
  `bBlur = hBlurᵀ * hBlur` with spectrum `{1, 170569 / 250000}` and `ϱ(bBlur) = 1`, exact
  stability of `opP wBlur bBlur t` on `(0, 2)`, and exact stability of `opR wBlur bBlur t` on
  `(0, 3250000 / 511707)` extending beyond `(0, 2)`.
- Example 1.2 (`ex:admm`, `eq:exampleADMM`): the matrices `bAdmm1` (`ϱ(B₁) = 3`,
  `0.66 < 2 / ϱ(B₁) < 0.67`) and `bAdmm2` (`ϱ(B₂) = (3 + √2) / 10`,
  `4.5308 < 2 / ϱ(B₂) < 4.5309`) satisfying the hypotheses of `SchurStabilityConjecture`, with
  exact `opR` stability thresholds `43 / 9 ∈ (4.777, 4.778)` and `250 / 21 ∈ (11.904, 11.905)`
  strictly exceeding `2 / ϱ(B₁)` and `2 / ϱ(B₂)`.
-/

namespace Papers.arxiv_2509_06715

open Matrix Complex

public section

/-! ### Matrix Definitions and Entry Expansions -/

/-- Primitive row-stochastic matrix `W` from Remark 1.5 (`eq:example_W_B_blur`) and Example 1.2
(`ex:admm`). -/
noncomputable def wBlur : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![3, 7; 6, 4]

/-- Symmetric blur matrix `H` from Remark 1.5 (`eq:example_W_B_blur`). -/
noncomputable def hBlur : Matrix (Fin 2) (Fin 2) ℝ := (1 / 1000 : ℝ) • !![913, 87; 87, 913]

/-- Positive semidefinite blur Gram matrix `B = Hᵀ H` from Remark 1.5 (`eq:example_W_B_blur`). -/
noncomputable def bBlur : Matrix (Fin 2) (Fin 2) ℝ := hBlurᵀ * hBlur

/-- Diagonal positive definite matrix `B₁` from Example 1.2 (`eq:exampleADMM`). -/
noncomputable def bAdmm1 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![30, 0; 0, 5]

/-- Symmetric positive definite matrix `B₂` with negative off-diagonal entries from Example 1.2
(`eq:exampleADMM`). -/
noncomputable def bAdmm2 : Matrix (Fin 2) (Fin 2) ℝ := (1 / 10 : ℝ) • !![4, -1; -1, 2]

/-- Definitional expansion of `wBlur`. -/
lemma wBlur_def : wBlur = (1 / 10 : ℝ) • !![3, 7; 6, 4] := by rw [wBlur]

/-- Definitional expansion of `hBlur`. -/
lemma hBlur_def : hBlur = (1 / 1000 : ℝ) • !![913, 87; 87, 913] := by rw [hBlur]

/-- Definitional expansion of `bBlur`. -/
lemma bBlur_def : bBlur = hBlurᵀ * hBlur := by rw [bBlur]

/-- Definitional expansion of `bAdmm1`. -/
lemma bAdmm1_def : bAdmm1 = (1 / 10 : ℝ) • !![30, 0; 0, 5] := by rw [bAdmm1]

/-- Definitional expansion of `bAdmm2`. -/
lemma bAdmm2_def : bAdmm2 = (1 / 10 : ℝ) • !![4, -1; -1, 2] := by rw [bAdmm2]

/-- Explicit entrywise form of `wBlur`. -/
lemma wBlur_eq : wBlur = !![3 / 10, 7 / 10; 6 / 10, 4 / 10] := by
  refine fin_two_matrix_eq _ (3 / 10) (7 / 10) (6 / 10) (4 / 10) ?_ ?_ ?_ ?_ <;>
    norm_num [wBlur_def]

/-- Explicit entrywise form of `hBlur`. -/
lemma hBlur_eq : hBlur = !![913 / 1000, 87 / 1000; 87 / 1000, 913 / 1000] := by
  refine fin_two_matrix_eq _ (913 / 1000) (87 / 1000) (87 / 1000) (913 / 1000) ?_ ?_ ?_ ?_ <;>
    norm_num [hBlur_def]

/-- Explicit entrywise form of `bBlur`. -/
lemma bBlur_eq :
    bBlur = !![420569 / 500000, 79431 / 500000; 79431 / 500000, 420569 / 500000] := by
  refine fin_two_matrix_eq _ (420569 / 500000) (79431 / 500000)
    (79431 / 500000) (420569 / 500000) ?_ ?_ ?_ ?_ <;>
    simp [bBlur_def, hBlur_eq, Matrix.mul_apply] <;> norm_num

/-- Explicit entrywise form of `bAdmm1`. -/
lemma bAdmm1_eq : bAdmm1 = !![3, 0; 0, 1 / 2] := by
  refine fin_two_matrix_eq _ 3 0 0 (1 / 2) ?_ ?_ ?_ ?_ <;> norm_num [bAdmm1_def]

/-- Explicit entrywise form of `bAdmm2`. -/
lemma bAdmm2_eq : bAdmm2 = !![4 / 10, -1 / 10; -1 / 10, 2 / 10] := by
  refine fin_two_matrix_eq _ (4 / 10) (-1 / 10) (-1 / 10) (2 / 10) ?_ ?_ ?_ ?_ <;>
    norm_num [bAdmm2_def]

/-! ### Remark 1.5: Blur Example and Stability Thresholds for `P(t)` and `R(t)` -/

/-- Remark 1.5 (`rmk:B_blur`) and Example 1.2 (`ex:admm`): `wBlur` is primitive and
row-stochastic with normalized left Perron eigenvector `π = ![6 / 13, 7 / 13]`. -/
theorem wBlur_perron :
    ∃ (hPrim : wBlur.IsPrimitive) (hStoch : wBlur ∈ Matrix.rowStochastic ℝ (Fin 2)),
      leftPerronVec hPrim.isIrreducible hStoch = ![6 / 13, 7 / 13] := by
  have hnn : ∀ i j, 0 ≤ wBlur i j := fun i j ↦ by
    rw [wBlur_eq]
    fin_cases i <;> fin_cases j <;> norm_num
  have hPrim : wBlur.IsPrimitive := ⟨hnn, 1, by omega, fun i j ↦ by
    rw [pow_one, wBlur_eq]
    fin_cases i <;> fin_cases j <;> norm_num⟩
  have hStoch : wBlur ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    refine Matrix.mem_rowStochastic.mpr ⟨hnn, ?_⟩
    rw [wBlur_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  have hπ : leftPerronVec hPrim.isIrreducible hStoch = ![6 / 13, 7 / 13] := by
    refine (leftPerronVec_unique hPrim.isIrreducible hStoch
      (fun i ↦ by fin_cases i <;> norm_num) ?_ (by simp [dotProduct]; norm_num)).symm
    rw [wBlur_eq]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> norm_num
  exact ⟨hPrim, hStoch, hπ⟩

/-- Remark 1.5 (`rmk:B_blur`): the spectrum of `bBlur` is `{1, 170569 / 250000}`. -/
theorem bBlur_spectrum :
    spectrum ℂ (bBlur.map Complex.ofRealHom) =
      {(1 : ℂ), ((170569 / 250000 : ℝ) : ℂ)} := by
  rw [bBlur_eq]
  ext μ
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    charpoly_det_fin_two]
  have hfac :
      (μ - ((420569 / 500000 : ℝ) : ℂ)) * (μ - ((420569 / 500000 : ℝ) : ℂ)) -
        ((79431 / 500000 : ℝ) : ℂ) * ((79431 / 500000 : ℝ) : ℂ) =
        (μ - (1 : ℂ)) * (μ - ((170569 / 250000 : ℝ) : ℂ)) := by
    push_cast
    ring
  rw [hfac, mul_eq_zero, sub_eq_zero, sub_eq_zero]
  simp [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Remark 1.5 (`rmk:B_blur`): `bBlur` is positive semidefinite, entrywise nonnegative, nonzero,
satisfies `πᵀ bBlur e > 0`, and has spectral radius `ϱ(bBlur) = 1`. -/
theorem bBlur_props :
    ∃ (hPrim : wBlur.IsPrimitive) (hStoch : wBlur ∈ Matrix.rowStochastic ℝ (Fin 2)),
      bBlur.PosSemidef ∧
        MatNonneg bBlur ∧
        bBlur ≠ 0 ∧
        0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bBlur *ᵥ (1 : Fin 2 → ℝ)) ∧
        bBlur.realSpectralRadius = 1 := by
  obtain ⟨hPrim, hStoch, hπ⟩ := wBlur_perron
  have hPSD : bBlur.PosSemidef := by
    rw [bBlur_eq]
    exact posSemidef_fin_two_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hMat : MatNonneg bBlur := matNonneg_iff.mpr fun i j ↦ by
    rw [bBlur_eq]
    fin_cases i <;> fin_cases j <;> norm_num
  have hne : bBlur ≠ 0 := by
    intro h0
    have h00 := congrFun (congrFun h0 0) 0
    rw [bBlur_eq] at h00
    norm_num at h00
  have hπBe : 0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bBlur *ᵥ (1 : Fin 2 → ℝ)) := by
    rw [hπ, bBlur_eq]
    simp [Matrix.mulVec, dotProduct]
    norm_num
  have hρB : bBlur.realSpectralRadius = 1 := by
    apply le_antisymm
    · refine realSpectralRadius_le_of_forall_mem_spectrum zero_le_one fun μ hμ ↦ ?_
      rw [bBlur_spectrum] at hμ
      rcases hμ with rfl | rfl <;> norm_num
    · have hmem : ((1 : ℝ) : ℂ) ∈ spectrum ℂ (bBlur.map Complex.ofRealHom) := by
        rw [bBlur_spectrum]
        exact Set.mem_insert _ _
      have hle := norm_le_realSpectralRadius hmem
      simpa using hle
  exact ⟨hPrim, hStoch, hPSD, hMat, hne, hπBe, hρB⟩

/-- Remark 1.5 (`rmk:B_blur`): for `t > 0`, `opP wBlur bBlur t` is Schur stable if and only if
`t < 2` (matching `2 / ϱ(bBlur) = 2`). -/
theorem remark_blur_opP_stable_iff {t : ℝ} (ht : 0 < t) :
    (opP wBlur bBlur t).IsSchurStable ↔ t < 2 := by
  have hP_eq :
      opP wBlur bBlur t =
        !![3 / 10 - (454431 / 1250000) * t, 7 / 10 - (795569 / 1250000) * t;
           6 / 10 - (1420569 / 2500000) * t, 4 / 10 - (1079431 / 2500000) * t] := by
    rw [opP_def, wBlur_eq, bBlur_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply] <;> ring
  rw [hP_eq, isSchurStable_fin_two_iff]
  have hJ1 :
      (1 - (3 / 10 - (454431 / 1250000) * t)) * (1 - (4 / 10 - (1079431 / 2500000) * t)) -
        (7 / 10 - (795569 / 1250000) * t) * (6 / 10 - (1420569 / 2500000) * t) =
        t * (3250000 - 511707 * t) / 2500000 := by
    ring
  have hJ2 :
      (-1 - (3 / 10 - (454431 / 1250000) * t)) * (-1 - (4 / 10 - (1079431 / 2500000) * t)) -
        (7 / 10 - (795569 / 1250000) * t) * (6 / 10 - (1420569 / 2500000) * t) =
        7 * (2 - t) * (73101 * t + 250000) / 2500000 := by
    ring
  have hJ3 :
      (3 / 10 - (454431 / 1250000) * t) * (4 / 10 - (1079431 / 2500000) * t) -
        (7 / 10 - (795569 / 1250000) * t) * (6 / 10 - (1420569 / 2500000) * t) =
        -(3 / 10) * (1 - t) * (1 - (170569 / 250000) * t) := by
    ring
  rw [hJ1, hJ2, hJ3]
  constructor
  · rintro ⟨_, h2, _⟩
    have hpos : 0 < 7 * (2 - t) * (73101 * t + 250000) := by linarith
    have hfac : 0 < 73101 * t + 250000 := by linarith
    nlinarith
  · intro ht2
    refine ⟨?_, ?_, ?_⟩
    · have hnum : 0 < t * (3250000 - 511707 * t) := mul_pos ht (by linarith)
      linarith
    · have hnum : 0 < 7 * (2 - t) * (73101 * t + 250000) := by
        exact mul_pos (mul_pos (by norm_num) (by linarith)) (by linarith)
      linarith
    · have hbound : -(3 / 10 : ℝ) * (1 - t) * (1 - (170569 / 250000) * t) < 1 := by
        nlinarith [sq_nonneg (t - 1)]
      exact hbound

private lemma opR_wBlur_bBlur_inv {t : ℝ} (ht : 0 < t) :
    let d : ℝ := (1 + t) * (1 + (170569 / 250000) * t)
    IsUnit (1 + t • bBlur) ∧
      (1 + t • bBlur)⁻¹ =
        (1 / d) • !![1 + (420569 / 500000) * t, -(79431 / 500000) * t;
                     -(79431 / 500000) * t, 1 + (420569 / 500000) * t] := by
  dsimp only
  set c : ℝ := 170569 / 250000
  set d : ℝ := (1 + t) * (1 + c * t)
  have hd_pos : 0 < d := mul_pos (by linarith) (by dsimp only [c]; linarith)
  have h1B_eq :
      1 + t • bBlur =
        !![1 + (420569 / 500000) * t, (79431 / 500000) * t;
           (79431 / 500000) * t, 1 + (420569 / 500000) * t] := by
    rw [bBlur_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring
  have hdet_eq : (1 + t • bBlur).det = d := by
    rw [h1B_eq, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    dsimp only [d, c]
    ring
  have hdet : IsUnit (1 + t • bBlur).det := by
    rw [hdet_eq, isUnit_iff_ne_zero]
    exact hd_pos.ne'
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    (1 / d) • !![1 + (420569 / 500000) * t, -(79431 / 500000) * t;
                 -(79431 / 500000) * t, 1 + (420569 / 500000) * t]
  have hmul : (1 + t • bBlur) * C = 1 := by
    rw [h1B_eq]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, C]
    fin_cases i <;> fin_cases j <;>
      (simp; dsimp only [d, c]; field_simp; ring)
  exact ⟨(Matrix.isUnit_iff_isUnit_det _).mpr hdet, Matrix.inv_eq_right_inv hmul⟩

/-- Remark 1.5 (`rmk:B_blur`): for all `t > 0`, `1 + t bBlur` is invertible and
`opR wBlur bBlur t` is Schur stable if and only if `t < 3250000 / 511707` (strictly larger than
the `opP` threshold `2`). -/
theorem remark_blur_opR_stable_iff :
    (2 : ℝ) < 3250000 / 511707 ∧
      ∀ {t : ℝ}, 0 < t →
        IsUnit (1 + t • bBlur) ∧
          ((opR wBlur bBlur t).IsSchurStable ↔ t < 3250000 / 511707) := by
  refine ⟨by norm_num, fun {t} ht ↦ ?_⟩
  obtain ⟨hUnit, hinv⟩ := opR_wBlur_bBlur_inv ht
  refine ⟨hUnit, ?_⟩
  set c : ℝ := 170569 / 250000
  set d : ℝ := (1 + t) * (1 + c * t)
  have hd_pos : 0 < d := mul_pos (by linarith) (by dsimp only [c]; linarith)
  have hR_eq :
      opR wBlur bBlur t =
        !![(7 / 10 * d + (-2 / 5 - (1317724 / 2500000) * t)) / d,
           (-7 / 10 * d + (7 / 5 + (3023414 / 2500000) * t)) / d;
           (-6 / 10 * d + (6 / 5 + (2682276 / 2500000) * t)) / d,
           (6 / 10 * d + (-1 / 5 - (976586 / 2500000) * t)) / d] := by
    rw [opR_def, hinv, wBlur_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      · simp only [two_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
          Fin.reduceEq, ite_true, ite_false, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
        dsimp only [d, c]
        field_simp
        ring
  rw [hR_eq, isSchurStable_fin_two_iff]
  have hJ1 :
      (1 - (7 / 10 * d + (-2 / 5 - (1317724 / 2500000) * t)) / d) *
          (1 - (6 / 10 * d + (-1 / 5 - (976586 / 2500000) * t)) / d) -
        ((-7 / 10 * d + (7 / 5 + (3023414 / 2500000) * t)) / d) *
          ((-6 / 10 * d + (6 / 5 + (2682276 / 2500000) * t)) / d) =
        t * (3250000 - 511707 * t) / (2500000 * d) := by
    dsimp only [d, c]
    field_simp
    ring
  have hJ2 :
      (-1 - (7 / 10 * d + (-2 / 5 - (1317724 / 2500000) * t)) / d) *
          (-1 - (6 / 10 * d + (-1 / 5 - (976586 / 2500000) * t)) / d) -
        ((-7 / 10 * d + (7 / 5 + (3023414 / 2500000) * t)) / d) *
          ((-6 / 10 * d + (6 / 5 + (2682276 / 2500000) * t)) / d) =
        (2 + t) * (1750000 + 3923087 * t) / (2500000 * d) := by
    dsimp only [d, c]
    field_simp
    ring
  have hJ3 :
      1 - ((7 / 10 * d + (-2 / 5 - (1317724 / 2500000) * t)) / d *
          ((6 / 10 * d + (-1 / 5 - (976586 / 2500000) * t)) / d) -
        (-7 / 10 * d + (7 / 5 + (3023414 / 2500000) * t)) / d *
          ((-6 / 10 * d + (6 / 5 + (2682276 / 2500000) * t)) / d)) =
        (3250000 + 1988293 * t + 1705690 * t ^ 2) / (2500000 * d) := by
    dsimp only [d, c]
    field_simp
    ring
  have hJ2_pos :
      0 < (2 + t) * (1750000 + 3923087 * t) / (2500000 * d) :=
    div_pos (mul_pos (by linarith) (by linarith)) (mul_pos (by norm_num) hd_pos)
  have hJ3_pos :
      0 < (3250000 + 1988293 * t + 1705690 * t ^ 2) / (2500000 * d) := by
    have hnum : 0 < 3250000 + 1988293 * t + 1705690 * t ^ 2 := by
      nlinarith [sq_nonneg t]
    exact div_pos hnum (mul_pos (by norm_num) hd_pos)
  rw [hJ1, hJ2]
  constructor
  · rintro ⟨h1, _, _⟩
    have hnum : 0 < t * (3250000 - 511707 * t) := by
      by_contra hle
      push Not at hle
      have hnonpos : t * (3250000 - 511707 * t) / (2500000 * d) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (mul_pos (by norm_num) hd_pos).le
      linarith
    have hpos : 0 < 3250000 - 511707 * t := by nlinarith
    linarith
  · intro ht_lt
    refine ⟨?_, hJ2_pos, ?_⟩
    · exact div_pos (mul_pos ht (by linarith)) (mul_pos (by norm_num) hd_pos)
    · linarith

/-! ### Example 1.2: ADMM Stability Thresholds Beyond `2 / ϱ(B)` -/

/-- Example 1.2 (`ex:admm`, `eq:exampleADMM`): `bAdmm1` satisfies all assumptions of
`SchurStabilityConjecture` with `ϱ(B₁) = 3` and `66 / 100 < 2 / ϱ(B₁) < 67 / 100`. -/
theorem bAdmm1_conjecture_assumptions :
    ∃ (hPrim : wBlur.IsPrimitive) (hStoch : wBlur ∈ Matrix.rowStochastic ℝ (Fin 2)),
      bAdmm1.PosSemidef ∧
        (∀ i, (bAdmm1 *ᵥ (1 : Fin 2 → ℝ)) i ≤ bAdmm1.realSpectralRadius) ∧
        0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bAdmm1 *ᵥ (1 : Fin 2 → ℝ)) ∧
        bAdmm1.realSpectralRadius = 3 ∧
        (66 / 100 : ℝ) < 2 / bAdmm1.realSpectralRadius ∧
        2 / bAdmm1.realSpectralRadius < 67 / 100 := by
  obtain ⟨hPrim, hStoch, hπ⟩ := wBlur_perron
  have hPSD : bAdmm1.PosSemidef := by
    rw [bAdmm1_eq]
    exact posSemidef_fin_two_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  have hρB : bAdmm1.realSpectralRadius = 3 := by
    rw [bAdmm1_eq]
    apply le_antisymm
    · refine realSpectralRadius_le_of_forall_mem_spectrum (by norm_num) fun μ hμ ↦ ?_
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        charpoly_det_fin_two] at hμ
      push_cast at hμ
      have hchar : (μ - 3) * (μ - (1 / 2 : ℂ)) = 0 := by linear_combination hμ
      rcases mul_eq_zero.mp hchar with h1 | h2
      · rw [sub_eq_zero.mp h1]
        norm_num
      · rw [sub_eq_zero.mp h2]
        norm_num
    · have hmem :
          ((3 : ℝ) : ℂ) ∈
            spectrum ℂ ((!![3, 0; 0, 1 / 2] : Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) :=
        real_eig_mem_spectrum (by rw [det_sub_fin_two_entries]; norm_num)
      have hle := norm_le_realSpectralRadius hmem
      rw [Complex.norm_real] at hle
      norm_num at hle
      exact hle
  have hBe_le : ∀ i, (bAdmm1 *ᵥ (1 : Fin 2 → ℝ)) i ≤ bAdmm1.realSpectralRadius := by
    rw [hρB, bAdmm1_eq]
    intro i
    fin_cases i
    · simp [Matrix.mulVec, dotProduct]
    · simp [Matrix.mulVec, dotProduct]; norm_num
  have hπBe : 0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bAdmm1 *ᵥ (1 : Fin 2 → ℝ)) := by
    rw [hπ, bAdmm1_eq]
    simp [Matrix.mulVec, dotProduct]
    norm_num
  refine ⟨hPrim, hStoch, hPSD, hBe_le, hπBe, hρB, ?_, ?_⟩
  · rw [hρB]; norm_num
  · rw [hρB]; norm_num

/-- Example 1.2 (`ex:admm`): for all `t > 0`, `1 + t bAdmm1` is invertible and
`opR wBlur bAdmm1 t` is Schur stable if and only if `t < 43 / 9` (where `4.777 < 43 / 9 < 4.778`
and `2 / ϱ(B₁) < 43 / 9`). -/
theorem example_admm1_opR_stable_iff :
    (4777 / 1000 : ℝ) < 43 / 9 ∧ (43 / 9 : ℝ) < 4778 / 1000 ∧
      2 / bAdmm1.realSpectralRadius < 43 / 9 ∧
      ∀ {t : ℝ}, 0 < t →
        IsUnit (1 + t • bAdmm1) ∧
          ((opR wBlur bAdmm1 t).IsSchurStable ↔ t < 43 / 9) := by
  obtain ⟨_, _, _, _, _, hρB, _, _⟩ := bAdmm1_conjecture_assumptions
  refine ⟨by norm_num, by norm_num, by rw [hρB]; norm_num, fun {t} ht ↦ ?_⟩
  have h1t : 1 + 3 * t ≠ 0 := by linarith
  have h2t : 2 + t ≠ 0 := by linarith
  have h1B_eq : 1 + t • bAdmm1 = !![1 + 3 * t, 0; 0, 1 + t / 2] := by
    rw [bAdmm1_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring
  have hdet : IsUnit (1 + t • bAdmm1).det := by
    rw [h1B_eq, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    nlinarith
  let C : Matrix (Fin 2) (Fin 2) ℝ := !![1 / (1 + 3 * t), 0; 0, 2 / (2 + t)]
  have hmul : (1 + t • bAdmm1) * C = 1 := by
    rw [h1B_eq]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, C]
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, one_div, Matrix.cons_val_one, mul_zero,
        add_zero, ite_true]
      exact mul_inv_cancel₀ h1t
    · simp
    · simp
    · simp; field_simp
  have hUnit : IsUnit (1 + t • bAdmm1) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv : (1 + t • bAdmm1)⁻¹ = C := Matrix.inv_eq_right_inv hmul
  have hR_eq :
      opR wBlur bAdmm1 t =
        !![(3 + 21 * t) / (10 * (1 + 3 * t)), (7 - 21 * t) / (10 * (1 + 3 * t));
           (12 - 6 * t) / (10 * (2 + t)), (8 + 6 * t) / (10 * (2 + t))] := by
    rw [opR_def, hinv, wBlur_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      · simp only [two_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_two, C, Fin.isValue, Fin.reduceEq, ite_true,
          ite_false, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one]
        field_simp
        ring
  refine ⟨hUnit, ?_⟩
  rw [hR_eq, isSchurStable_fin_two_iff]
  have hdenom_pos : 0 < 10 * (1 + 3 * t) * (2 + t) := by nlinarith
  have hJ1 :
      (1 - (3 + 21 * t) / (10 * (1 + 3 * t))) * (1 - (8 + 6 * t) / (10 * (2 + t))) -
        ((7 - 21 * t) / (10 * (1 + 3 * t))) * ((12 - 6 * t) / (10 * (2 + t))) =
        t * (43 - 9 * t) / (10 * (1 + 3 * t) * (2 + t)) := by
    field_simp
    ring
  have hJ2 :
      (-1 - (3 + 21 * t) / (10 * (1 + 3 * t))) * (-1 - (8 + 6 * t) / (10 * (2 + t))) -
        ((7 - 21 * t) / (10 * (1 + 3 * t))) * ((12 - 6 * t) / (10 * (2 + t))) =
        (28 + 193 * t + 69 * t ^ 2) / (10 * (1 + 3 * t) * (2 + t)) := by
    field_simp
    ring
  have hJ3 :
      1 - ((3 + 21 * t) / (10 * (1 + 3 * t)) * ((8 + 6 * t) / (10 * (2 + t))) -
        (7 - 21 * t) / (10 * (1 + 3 * t)) * ((12 - 6 * t) / (10 * (2 + t)))) =
        (26 + 22 * t + 30 * t ^ 2) / (10 * (1 + 3 * t) * (2 + t)) := by
    field_simp
    ring
  have hJ2_pos : 0 < (28 + 193 * t + 69 * t ^ 2) / (10 * (1 + 3 * t) * (2 + t)) :=
    div_pos (by nlinarith [sq_nonneg t]) hdenom_pos
  have hJ3_pos : 0 < (26 + 22 * t + 30 * t ^ 2) / (10 * (1 + 3 * t) * (2 + t)) :=
    div_pos (by nlinarith [sq_nonneg t]) hdenom_pos
  rw [hJ1, hJ2]
  constructor
  · rintro ⟨h1, _, _⟩
    have hnum : 0 < t * (43 - 9 * t) := by
      by_contra hle
      push Not at hle
      have hnonpos : t * (43 - 9 * t) / (10 * (1 + 3 * t) * (2 + t)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle hdenom_pos.le
      linarith
    have hpos : 0 < 43 - 9 * t := by nlinarith
    linarith
  · intro ht_lt
    refine ⟨?_, hJ2_pos, ?_⟩
    · exact div_pos (mul_pos ht (by linarith)) hdenom_pos
    · linarith

/-- Example 1.2 (`ex:admm`, `eq:exampleADMM`): `bAdmm2` satisfies all assumptions of
`SchurStabilityConjecture` with `ϱ(B₂) = (3 + √2) / 10` and
`45308 / 10000 < 2 / ϱ(B₂) < 45309 / 10000`. -/
theorem bAdmm2_conjecture_assumptions :
    ∃ (hPrim : wBlur.IsPrimitive) (hStoch : wBlur ∈ Matrix.rowStochastic ℝ (Fin 2)),
      bAdmm2.PosSemidef ∧
        bAdmm2.realSpectralRadius = (3 + Real.sqrt 2) / 10 ∧
        (∀ i, (bAdmm2 *ᵥ (1 : Fin 2 → ℝ)) i ≤ bAdmm2.realSpectralRadius) ∧
        0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bAdmm2 *ᵥ (1 : Fin 2 → ℝ)) ∧
        (45308 / 10000 : ℝ) < 2 / bAdmm2.realSpectralRadius ∧
        2 / bAdmm2.realSpectralRadius < 45309 / 10000 := by
  obtain ⟨hPrim, hStoch, hπ⟩ := wBlur_perron
  have hPSD : bAdmm2.PosSemidef := by
    rw [bAdmm2_eq]
    exact posSemidef_fin_two_of_nonneg (by norm_num) (by norm_num) (by norm_num)
  let r₂ : ℝ := (3 + Real.sqrt 2) / 10
  have hsqrt_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqrt_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hr₂_sq : r₂ ^ 2 - (6 / 10) * r₂ + 7 / 100 = 0 := by
    dsimp only [r₂]
    linear_combination hsqrt_sq / 100
  have hr₂_pos : 0 < r₂ := by
    dsimp only [r₂]
    linarith
  have hρB : bAdmm2.realSpectralRadius = r₂ := by
    rw [bAdmm2_eq]
    apply le_antisymm
    · refine realSpectralRadius_le_of_forall_mem_spectrum hr₂_pos.le fun μ hμ ↦ ?_
      rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
        charpoly_det_fin_two] at hμ
      push_cast at hμ
      have hchar : μ ^ 2 - (6 / 10 : ℂ) * μ + (7 / 100 : ℂ) = 0 := by linear_combination hμ
      have hre : μ.re ^ 2 - μ.im ^ 2 - (6 / 10) * μ.re + 7 / 100 = 0 := by
        have := congrArg Complex.re hchar
        simp [sq] at this
        linarith
      have him : μ.im * (2 * μ.re - 6 / 10) = 0 := by
        have := congrArg Complex.im hchar
        simp [sq] at this
        linarith
      have hy0 : μ.im = 0 := by
        rcases mul_eq_zero.mp him with h0 | hx
        · exact h0
        · exfalso
          nlinarith
      have hquad : (10 * μ.re - 3) ^ 2 = 2 := by
        rw [hy0] at hre
        linarith
      have habs : |10 * μ.re - 3| = Real.sqrt 2 := by
        rw [← Real.sqrt_sq_eq_abs, hquad]
      have hnorm : ‖μ‖ = |μ.re| := by
        rw [← Complex.re_add_im μ, hy0]
        simp [Complex.norm_real]
      rw [hnorm]
      have h10 : 10 * |μ.re| ≤ 3 + Real.sqrt 2 := by
        rcases abs_cases μ.re with ⟨_, _⟩ | ⟨_, _⟩ <;>
          rcases abs_cases (10 * μ.re - 3) with ⟨_, _⟩ | ⟨_, _⟩ <;> linarith
      dsimp only [r₂]
      linarith
    · have hmem :
          (r₂ : ℂ) ∈
            spectrum ℂ ((!![4 / 10, -1 / 10; -1 / 10, 2 / 10] :
              Matrix (Fin 2) (Fin 2) ℝ).map Complex.ofRealHom) :=
        real_eig_mem_spectrum (by rw [det_sub_fin_two_entries]; linear_combination hr₂_sq)
      have hle := norm_le_realSpectralRadius hmem
      rwa [Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le] at hle
  have hsqrt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hBe_le : ∀ i, (bAdmm2 *ᵥ (1 : Fin 2 → ℝ)) i ≤ bAdmm2.realSpectralRadius := by
    rw [hρB, bAdmm2_eq]
    intro i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct] <;> dsimp only [r₂] <;> linarith
  have hπBe : 0 < leftPerronVec hPrim.isIrreducible hStoch ⬝ᵥ (bAdmm2 *ᵥ (1 : Fin 2 → ℝ)) := by
    rw [hπ, bAdmm2_eq]
    simp [Matrix.mulVec, dotProduct]
    norm_num
  have hsqrt_lo : (64073 / 45309 : ℝ) < Real.sqrt 2 := by nlinarith
  have hsqrt_hi : Real.sqrt 2 < (64076 / 45308 : ℝ) := by nlinarith
  have hlo : (45308 / 10000 : ℝ) < 2 / bAdmm2.realSpectralRadius := by
    rw [hρB, lt_div_iff₀ hr₂_pos]
    dsimp only [r₂]
    linarith
  have hhi : 2 / bAdmm2.realSpectralRadius < (45309 / 10000 : ℝ) := by
    rw [hρB, div_lt_iff₀ hr₂_pos]
    dsimp only [r₂]
    linarith
  exact ⟨hPrim, hStoch, hPSD, hρB, hBe_le, hπBe, hlo, hhi⟩

/-- Example 1.2 (`ex:admm`): for all `t > 0`, `1 + t bAdmm2` is invertible and
`opR wBlur bAdmm2 t` is Schur stable if and only if `t < 250 / 21` (where
`11.904 < 250 / 21 < 11.905` and `2 / ϱ(B₂) < 250 / 21`). -/
theorem example_admm2_opR_stable_iff :
    (11904 / 1000 : ℝ) < 250 / 21 ∧ (250 / 21 : ℝ) < 11905 / 1000 ∧
      2 / bAdmm2.realSpectralRadius < 250 / 21 ∧
      ∀ {t : ℝ}, 0 < t →
        IsUnit (1 + t • bAdmm2) ∧
          ((opR wBlur bAdmm2 t).IsSchurStable ↔ t < 250 / 21) := by
  obtain ⟨_, _, _, hρB, _, _, _, hhi⟩ := bAdmm2_conjecture_assumptions
  refine ⟨by norm_num, by norm_num, by linarith, fun {t} ht ↦ ?_⟩
  set d : ℝ := 100 + 60 * t + 7 * t ^ 2
  have hd_pos : 0 < d := by dsimp only [d]; nlinarith [sq_nonneg t]
  have h1B_eq :
      1 + t • bAdmm2 =
        !![1 + (4 / 10) * t, (-1 / 10) * t; (-1 / 10) * t, 1 + (2 / 10) * t] := by
    rw [bAdmm2_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;> simp <;> ring
  have hdet : IsUnit (1 + t • bAdmm2).det := by
    rw [h1B_eq, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Matrix.cons_val_one]
    nlinarith [sq_nonneg t]
  let C : Matrix (Fin 2) (Fin 2) ℝ :=
    (10 / d) • !![10 + 2 * t, t; t, 10 + 4 * t]
  have hmul : (1 + t • bAdmm2) * C = 1 := by
    rw [h1B_eq]
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply, Matrix.smul_apply,
      smul_eq_mul, C]
    fin_cases i <;> fin_cases j <;> (simp; dsimp only [d]; field_simp; ring)
  have hUnit : IsUnit (1 + t • bAdmm2) := (Matrix.isUnit_iff_isUnit_det _).mpr hdet
  have hinv : (1 + t • bAdmm2)⁻¹ = C := Matrix.inv_eq_right_inv hmul
  have hR_eq :
      opR wBlur bAdmm2 t =
        !![(300 + 460 * t + 49 * t ^ 2) / (10 * d),
           (700 - 160 * t - 49 * t ^ 2) / (10 * d);
           (600 + 80 * t - 42 * t ^ 2) / (10 * d),
           (400 + 420 * t + 42 * t ^ 2) / (10 * d)] := by
    rw [opR_def, hinv, wBlur_eq]
    refine fin_two_matrix_eq _ _ _ _ _ ?_ ?_ ?_ ?_ <;>
      · simp only [two_smul, Matrix.add_apply, Matrix.sub_apply, Matrix.one_apply,
          Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, C, Fin.isValue,
          Fin.reduceEq, ite_true, ite_false, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one]
        dsimp only [d]
        field_simp
        ring
  refine ⟨hUnit, ?_⟩
  rw [hR_eq, isSchurStable_fin_two_iff]
  have hJ1 :
      (1 - (300 + 460 * t + 49 * t ^ 2) / (10 * d)) *
          (1 - (400 + 420 * t + 42 * t ^ 2) / (10 * d)) -
        ((700 - 160 * t - 49 * t ^ 2) / (10 * d)) *
          ((600 + 80 * t - 42 * t ^ 2) / (10 * d)) =
        t * (250 - 21 * t) / (10 * d) := by
    dsimp only [d]
    field_simp
    ring
  have hJ2 :
      (-1 - (300 + 460 * t + 49 * t ^ 2) / (10 * d)) *
          (-1 - (400 + 420 * t + 42 * t ^ 2) / (10 * d)) -
        ((700 - 160 * t - 49 * t ^ 2) / (10 * d)) *
          ((600 + 80 * t - 42 * t ^ 2) / (10 * d)) =
        (1400 + 2010 * t + 161 * t ^ 2) / (10 * d) := by
    dsimp only [d]
    field_simp
    ring
  have hJ3 :
      1 - ((300 + 460 * t + 49 * t ^ 2) / (10 * d) *
          ((400 + 420 * t + 42 * t ^ 2) / (10 * d)) -
        (700 - 160 * t - 49 * t ^ 2) / (10 * d) *
          ((600 + 80 * t - 42 * t ^ 2) / (10 * d))) =
        (130 + 7 * t + 7 * t ^ 2) / d := by
    dsimp only [d]
    field_simp
    ring
  have hJ2_pos : 0 < (1400 + 2010 * t + 161 * t ^ 2) / (10 * d) :=
    div_pos (by nlinarith [sq_nonneg t]) (mul_pos (by norm_num) hd_pos)
  have hJ3_pos : 0 < (130 + 7 * t + 7 * t ^ 2) / d :=
    div_pos (by nlinarith [sq_nonneg t]) hd_pos
  rw [hJ1, hJ2]
  constructor
  · rintro ⟨h1, _, _⟩
    have hnum : 0 < t * (250 - 21 * t) := by
      by_contra hle
      push Not at hle
      have hnonpos : t * (250 - 21 * t) / (10 * d) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle (mul_pos (by norm_num) hd_pos).le
      linarith
    have hpos : 0 < 250 - 21 * t := by nlinarith
    linarith
  · intro ht_lt
    refine ⟨?_, hJ2_pos, ?_⟩
    · exact div_pos (mul_pos ht (by linarith)) (mul_pos (by norm_num) hd_pos)
    · linarith

end

end Papers.arxiv_2509_06715
