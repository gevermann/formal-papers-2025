module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chang Sun, Zhenghe Zhang, "Equivalent
   Conditions for Domination of $\mathrm{M}(2,\mathbb{C})$-sequences", arXiv:2501.15940,
   https://arxiv.org/abs/2501.15940, DOI: https://doi.org/10.3934/dcds.2025128. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15940.AvalancheInduction
public import Papers.arxiv_2501_15940.CocycleDomination
public import Papers.arxiv_2501_15940.SeparationAndMain

/-!
# The Avalanche Principle for $\mathrm{M}(2, \mathbb{C})$-Sequences

This module assembles Theorem `\label{t:APSingular}` (Section 1, L208–220; proof in Section 5,
L1203–1298 of `main.tex`, `arXiv:2501.15940`) from the inductive
estimates of `AvalancheInduction` and the main domination equivalence of `SeparationAndMain`:

- `avalanche_principle_singular`: explicit-threshold ($\mu \ge 2^{24}$, $C = 48$) form of
  Theorem `\label{t:APSingular}`, deducing both `HasDominatedSplitting B` and the quantitative
  log-norm expansion `\eqref{eq:AP}`.
- `avalanche_principle_singular_exists`: existential-threshold form matching the statement of
  Theorem `\label{t:APSingular}` for large $\mu > 1$.
- `nonvacuity_ap_invertible` and `nonvacuity_ap_singular_and_cocycle`: joint non-vacuity
  verifications on genuine non-degenerate invertible, singular ($\det = 0$), and
  compact-cocycle inputs.
-/

namespace Papers.arxiv_2501_15940

open scoped Matrix.Norms.L2Operator

public section

/-- Theorem `\label{t:APSingular}` (Avalanche Principle for $\mathrm{M}(2, \mathbb{C})$-sequences,
Section 1, L208–220; proof in Section 5, L1203–1298) with explicit universal threshold
$\mu \ge 2^{24}$ and constant $C = 48$: if $B : \mathbb{Z} \to \mathrm{M}(2, \mathbb{C})$
satisfies $0 < c_{\min} < \|B(j)\| < M$, `\eqref{condition-AP3}`, and `\eqref{condition-AP4}`
(with $B(j+1) B(j) \neq 0$) for all $j \in \mathbb{Z}$, then $B$ has a dominated splitting and
satisfies the Avalanche Principle log-norm expansion `\eqref{eq:AP}` for every $n \ge 3$ and
$j \in \mathbb{Z}$. -/
theorem avalanche_principle_singular {B : ℤ → Mat2ℂ} {c_min M μ : ℝ} (hc : 0 < c_min)
    (hB : ∀ j : ℤ, c_min < ‖B j‖ ∧ ‖B j‖ < M) (hμ : (2 : ℝ) ^ 24 ≤ μ)
    (hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹)
    (hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4)) :
    HasDominatedSplitting B ∧
      ∀ (n : ℕ) (j : ℤ), 3 ≤ n →
        |Real.log ‖seqProd B n j‖ + ∑ k ∈ Finset.Ico 1 (n - 1), Real.log ‖B (j + k)‖ -
            ∑ k ∈ Finset.range (n - 1), Real.log ‖B (j + k + 1) * B (j + k)‖| ≤
          48 * (n : ℝ) * μ ^ (-(1 : ℝ) / 2) := by
  have hsvg_fi := avalanche_principle_svg_fi hc hB hμ hgap hpair
  have hB_ne : ∀ j : ℤ, B j ≠ 0 := fun j ↦ norm_pos_iff.1 (lt_trans hc (hB j).1)
  refine ⟨hasDominatedSplitting_of_svg_fi hsvg_fi.1 hsvg_fi.2, fun n j hn ↦ ?_⟩
  exact avalanche_principle_log_bound hμ hB_ne hgap hpair hn j

/-- Existential-threshold form of Theorem `\label{t:APSingular}` (Section 1, L208–220): there exist
universal constants $\mu_0 > 1$ and $C > 0$ such that every sequence
$B : \mathbb{Z} \to \mathrm{M}(2, \mathbb{C})$ satisfying the hypotheses of Theorem
`\label{t:APSingular}` for any $\mu \ge \mu_0$ has a dominated splitting and satisfies
`\eqref{eq:AP}` with constant $C$. -/
theorem avalanche_principle_singular_exists :
    ∃ μ₀ C : ℝ, 1 < μ₀ ∧ 0 < C ∧
      ∀ {B : ℤ → Mat2ℂ} {c_min M μ : ℝ}, 0 < c_min →
        (∀ j : ℤ, c_min < ‖B j‖ ∧ ‖B j‖ < M) → μ₀ ≤ μ →
        (∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹) →
        (∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
          sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4)) →
        HasDominatedSplitting B ∧
          ∀ (n : ℕ) (j : ℤ), 3 ≤ n →
            |Real.log ‖seqProd B n j‖ + ∑ k ∈ Finset.Ico 1 (n - 1), Real.log ‖B (j + k)‖ -
                ∑ k ∈ Finset.range (n - 1), Real.log ‖B (j + k + 1) * B (j + k)‖| ≤
              C * (n : ℝ) * μ ^ (-(1 : ℝ) / 2) :=
  ⟨(2 : ℝ) ^ 24, 48, by norm_num, by norm_num, fun hc hB hμ hgap hpair ↦
    avalanche_principle_singular hc hB hμ hgap hpair⟩

/-! ### Joint non-vacuity checks on genuine invertible, singular, and cocycle inputs -/

/-- Joint non-vacuity of Theorem `\label{t:APSingular}` and Theorem `\label{t:main}` on an explicit
invertible $\mathrm{GL}(2, \mathbb{C})$-sequence. -/
theorem nonvacuity_ap_invertible :
    ∃ B : ℤ → Mat2ℂ, (∀ j : ℤ, (B j).det ≠ 0) ∧ IsBoundedSeq B ∧ HasSVGAndFI B ∧
      HasDominatedSplitting B := by
  let μ : ℝ := (2 : ℝ) ^ 24
  have hμ_pos : 0 < μ := by positivity
  have hμ_inv_le : μ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by norm_num [μ])
  let A : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), ((μ⁻¹ : ℝ) : ℂ)]
  let B : ℤ → Mat2ℂ := fun _ ↦ A
  have hA_norm : ‖A‖ = 1 := by
    rw [← sigma1_def]
    simpa [A] using sigma1_diagonal_of_ge (inv_nonneg.2 hμ_pos.le) hμ_inv_le
  have hA_det : A.det = ((μ⁻¹ : ℝ) : ℂ) := by
    simp [A, Matrix.det_diagonal]
  have hA_det_ne : A.det ≠ 0 := by
    rw [hA_det]
    exact Complex.ofReal_ne_zero.2 (inv_ne_zero hμ_pos.ne')
  have hA_mul : A * A = Matrix.diagonal ![(1 : ℂ), (((μ⁻¹ ^ 2 : ℝ)) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two, sq]
  have hA_mul_norm : ‖A * A‖ = 1 := by
    rw [hA_mul, ← sigma1_def]
    simpa using sigma1_diagonal_of_ge (sq_nonneg μ⁻¹)
      (by nlinarith [inv_nonneg.2 hμ_pos.le] : μ⁻¹ ^ 2 ≤ 1)
  have hA_mul_ne : A * A ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hA_mul_norm; norm_num at hA_mul_norm
  have hB_norm : ∀ j : ℤ, (1 / 2 : ℝ) < ‖B j‖ ∧ ‖B j‖ < 2 := by
    intro j; simp only [B, hA_norm]; constructor <;> norm_num
  have hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ μ⁻¹ := by
    intro j
    have hs2 : sigma2 A = μ⁻¹ := by
      simpa [A] using sigma2_diagonal_of_ge (inv_nonneg.2 hμ_pos.le) hμ_inv_le
    simp only [B, hs2, sigma1_def, hA_norm, div_one, le_refl]
  have hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤ μ ^ ((1 : ℝ) / 4) := by
    intro j
    simp only [B, sigma1_def, hA_norm, hA_mul_norm]
    refine ⟨hA_mul_ne, ?_⟩
    have h64 : (64 : ℝ) ≤ μ ^ ((1 : ℝ) / 4) := by
      have h1 : μ = (64 : ℝ) ^ (4 : ℕ) := by norm_num [μ]
      rw [h1, ← Real.rpow_natCast (64 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    linarith
  have hsvg_fi := avalanche_principle_svg_fi (by norm_num : (0 : ℝ) < 1 / 2) hB_norm le_rfl
    hgap hpair
  exact ⟨B, fun _ ↦ hA_det_ne, hsvg_fi.1, hsvg_fi.2,
    hasDominatedSplitting_of_svg_fi hsvg_fi.1 hsvg_fi.2⟩

/-- Joint non-vacuity of Theorem `\label{t:APSingular}`, Theorem `\label{t:main}`, and
Theorem `\label{t:domination=svg_fi:cocycles}` on a genuinely singular ($\det = 0$) rank-1
$\mathrm{M}(2, \mathbb{C})$-sequence and its compact hull cocycle. -/
theorem nonvacuity_ap_singular_and_cocycle :
    ∃ B : ℤ → Mat2ℂ, (∀ j : ℤ, (B j).det = 0) ∧ IsBoundedSeq B ∧ HasSVGAndFI B ∧
      HasDominatedSplitting B ∧
      CocycleHasDominatedSplitting (hullShift B) (hullEvalOn B) ∧
      CocycleHasSVGAndFI (hullShift B) (hullEvalOn B) := by
  let A : Mat2ℂ := Matrix.diagonal ![(1 : ℂ), 0]
  let B : ℤ → Mat2ℂ := fun _ ↦ A
  have hA_norm : ‖A‖ = 1 := by
    rw [← sigma1_def]
    simpa [A] using sigma1_diagonal_of_ge (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
  have hA_det : A.det = 0 := by
    simp [A, Matrix.det_diagonal]
  have hA_mul : A * A = A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]
  have hA_ne : A ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hA_norm
    norm_num at hA_norm
  have hB_norm : ∀ j : ℤ, (1 / 2 : ℝ) < ‖B j‖ ∧ ‖B j‖ < 2 := by
    intro j; simp only [B, hA_norm]; constructor <;> norm_num
  have hgap : ∀ j : ℤ, sigma2 (B j) / sigma1 (B j) ≤ ((2 : ℝ) ^ 24)⁻¹ := by
    intro j
    have hs2 : sigma2 (B j) = 0 := sigma2_eq_zero_iff.2 hA_det
    rw [hs2, zero_div]
    positivity
  have hpair : ∀ j : ℤ, B (j + 1) * B j ≠ 0 ∧
      sigma1 (B (j + 1)) * sigma1 (B j) / sigma1 (B (j + 1) * B j) ≤
        ((2 : ℝ) ^ 24) ^ ((1 : ℝ) / 4) := by
    intro j
    simp only [B, hA_mul, sigma1_def, hA_norm]
    refine ⟨hA_ne, ?_⟩
    have h64 : (64 : ℝ) ≤ ((2 : ℝ) ^ 24) ^ ((1 : ℝ) / 4) := by
      have h1 : ((2 : ℝ) ^ 24) = (64 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h1, ← Real.rpow_natCast (64 : ℝ) 4, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 64)]
      norm_num
    linarith
  have hsvg_fi := avalanche_principle_svg_fi (by norm_num : (0 : ℝ) < 1 / 2) hB_norm le_rfl
    hgap hpair
  have hds := hasDominatedSplitting_of_svg_fi hsvg_fi.1 hsvg_fi.2
  have : CompactSpace (seqHull B) := isCompact_iff_compactSpace.1 (seqHull_isCompact hsvg_fi.1)
  have hcoc_svg_fi : CocycleHasSVGAndFI (hullShift B) (hullEvalOn B) :=
    (cocycleHasSVGAndFI_hull_iff B).1 hsvg_fi.2
  have hcoc_ds : CocycleHasDominatedSplitting (hullShift B) (hullEvalOn B) :=
    (cocycleHasDominatedSplitting_iff_svg_fi (continuous_hullEvalOn B)).2 hcoc_svg_fi
  exact ⟨B, fun _ ↦ hA_det, hsvg_fi.1, hsvg_fi.2, hds, hcoc_ds, hcoc_svg_fi⟩

end

end Papers.arxiv_2501_15940
