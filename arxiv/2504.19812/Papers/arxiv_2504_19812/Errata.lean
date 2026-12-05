module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Hart, Bart van Bloemen Waanders,
   Jixian Li, Timbwaoga A. J. Ouermi, Chris R. Johnson, "Hyper-differential sensitivity analysis
   with respect to model discrepancy: Prior distributions", arXiv:2504.19812,
   https://arxiv.org/abs/2504.19812. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19812.Calibration
public import Papers.arxiv_2504_19812.SensitivityAndStats

/-!
# Compiled-Source Discrepancy Counterexamples and Sharp Repairs

This module provides compiling genuine-carrier counterexamples demonstrating minor mathematical
discrepancies in `main.tex` (`arXiv:2504.19812`) together with the
corresponding sharp repairs, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), for Joseph Hart, Bart van Bloemen Waanders, Jixian Li, Timbwaoga A. J. Ouermi, and
Chris R. Johnson, *Hyper-differential sensitivity analysis with respect to model discrepancy: Prior
distributions* (`arXiv:2504.19812`, `main.tex`).

## Main declarations

* `Papers.arxiv-2504.19812.erratum_omitted_alphaZ_counterexamples`: non-diagonal SPD counterexample
  showing that the omitted scalar `α_z` in Appendix B (`main.tex:771–773`) and `√α_z` in
  Appendix F (`main.tex:864–870`) falsify the unscaled equalities for `α_z = 2`, while the sharp
  identities hold with `α_z` restored.
* `Papers.arxiv-2504.19812.erratum_algorithm1_constantShift_nontermination`: concrete nodal
  dataset on `Ω = (0, 1)` showing that the literal shift `x_i + Δκ` in Algorithm 1 Line 10
  (`main.tex:850`) remains above `0.1` (`3 / 8`), whereas the repaired cumulative shift
  `x_i + k * Δκ` crosses at step `k = 2` (`-9 / 10 ≤ 1 / 10`) with `inDomainNodes.card = 2`.
* `Papers.arxiv-2504.19812.erratum_appendixD_missingTranspose_counterexample`: non-symmetric
  orthogonal `Q = M_z^{1/2} V` counterexample showing that `ν_z = Q ω_z` (`main.tex:822`) fails
  pointwise equality in Theorem 4 (`main.tex:820`) at `ω = (3, 4)`, while `ν_z = Qᵀ ω_z` restores
  pointwise equality.
* `Papers.arxiv-2504.19812.erratum_twoPoint_not_linearIndependent`: verification that the
  two-point illustration `z₁ = (0, 0), z₂ = (1, 0)` (`main.tex:268`) is not linearly independent
  (`¬ LinearIndependent ℝ z`) while satisfying `AffineIndependent ℝ z`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2504.19812`) and
`README.md#formalization-notes`:
* Section 3 (`main.tex:268`): `erratum_twoPoint_not_linearIndependent`.
* Appendix B (`main.tex:771–773`) & Appendix F (`main.tex:864–870`):
  `erratum_omitted_alphaZ_counterexamples`.
* Appendix D (`main.tex:822`): `erratum_appendixD_missingTranspose_counterexample`.
* Appendix E (`main.tex:850, 855`): `erratum_algorithm1_constantShift_nontermination`.

## Formalization Notes

Companion formal verification for `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_19812

open scoped Matrix MatrixOrder

/-- Genuine non-diagonal SPD counterexample to the omitted scalar `α_z` in Appendix B
(`main.tex:771–773`) and omitted `√α_z` in Appendix F (`main.tex:864–870`): for `α_z = 2`,
non-diagonal `M_z = ![![2, 3], ![3, 5]]`, rank-1 PSD `K_z`, `E_z = stationaryOperator 1 K_z M_z`,
and nonzero `z_tilde = ![1, 1]`, both unscaled equalities fail (`2 * q ≠ q` for `q > 0`), whereas
the repaired identities retain `α_z = 2`. -/
theorem erratum_omitted_alphaZ_counterexamples :
    let M_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 3], ![3, 5]]
    let K_z : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![19, 38], ![38, 76]]
    let E_z : Matrix (Fin 2) (Fin 2) ℝ := stationaryOperator 1 K_z M_z
    let z_tilde : Fin 2 → ℝ := ![1, 1]
    let T_z := ellipticFactor 2 E_z M_z
    M_z.PosDef ∧ E_z.PosDef ∧ z_tilde ≠ 0 ∧
      0 < weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) ∧
      z_tilde ⬝ᵥ (M_z * ellipticCov 2 E_z M_z * M_z).mulVec z_tilde ≠
        weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) ∧
      z_tilde ⬝ᵥ (M_z * ellipticCov 2 E_z M_z * M_z).mulVec z_tilde =
        2 * weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) ∧
      (T_zᵀ.mulVec (M_z.mulVec z_tilde)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec z_tilde)) ≠
        z_tilde ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec z_tilde ∧
      (T_zᵀ.mulVec (M_z.mulVec z_tilde)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec z_tilde)) =
        2 * (z_tilde ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec z_tilde) := by
  intro M_z K_z E_z z_tilde T_z
  have hMz : M_z.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [M_z]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, M_z, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (2 * x 0 + 3 * x 1) + x 1 * (3 * x 0 + 5 * x 1) =
          (x 0 + x 1) ^ 2 + (x 0 + 2 * x 1) ^ 2 := by ring
      rw [hsq]
      by_cases hx1 : x 0 + x 1 = 0
      · have hx2 : x 0 + 2 * x 1 ≠ 0 := fun h2 ↦ hx (by ext i; fin_cases i <;> simp <;> linarith)
        rw [hx1]; linarith [sq_pos_of_ne_zero hx2]
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx1) (sq_nonneg _)
  have hKz : K_z.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm]
      ext i j; fin_cases i <;> fin_cases j <;> simp [K_z]
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, K_z, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsq : x 0 * (19 * x 0 + 38 * x 1) + x 1 * (38 * x 0 + 76 * x 1) =
          19 * (x 0 + 2 * x 1) ^ 2 := by ring
      rw [hsq]; positivity
  have hEz : E_z.PosDef := posDef_stationaryOperator zero_le_one hKz hMz
  have hEz_unit : IsUnit E_z.det := (Matrix.isUnit_iff_isUnit_det _).1 hEz.isUnit
  have hMz_unit : IsUnit M_z.det := (Matrix.isUnit_iff_isUnit_det _).1 hMz.isUnit
  have hz_ne : z_tilde ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [z_tilde] at this
  have hvec_ne : (E_z⁻¹ * M_z).mulVec z_tilde ≠ 0 := fun h0 ↦ by
    have h1 := congrArg E_z.mulVec h0
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hEz_unit,
      Matrix.one_mul, Matrix.mulVec_zero] at h1
    have h2 := congrArg M_z⁻¹.mulVec h1
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hMz_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h2
    exact hz_ne h2
  have hq_pos : 0 < weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) :=
    weightedNormSq_pos hMz hvec_ne
  have hB : z_tilde ⬝ᵥ (M_z * ellipticCov 2 E_z M_z * M_z).mulVec z_tilde =
      2 * weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) :=
    quadForm_ellipticCov 2 hEz.isHermitian.isSymm hMz.isHermitian.isSymm z_tilde
  have hF1 : (T_zᵀ.mulVec (M_z.mulVec z_tilde)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec z_tilde)) =
      2 * (z_tilde ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec z_tilde) := by
    have hT := ellipticFactor_mul_transpose (by norm_num : (0 : ℝ) ≤ 2)
      hEz.isHermitian.isSymm hMz.posSemidef
    have hstep : (T_zᵀ.mulVec (M_z.mulVec z_tilde)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec z_tilde)) =
        z_tilde ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec z_tilde := by
      calc (T_zᵀ.mulVec (M_z.mulVec z_tilde)) ⬝ᵥ (T_zᵀ.mulVec (M_z.mulVec z_tilde))
          = ((M_z.mulVec z_tilde) ᵥ* T_z) ⬝ᵥ T_zᵀ.mulVec (M_z.mulVec z_tilde) := by
            rw [← Matrix.mulVec_transpose]
        _ = (M_z.mulVec z_tilde) ⬝ᵥ T_z.mulVec (T_zᵀ.mulVec (M_z.mulVec z_tilde)) :=
            (Matrix.dotProduct_mulVec _ T_z _).symm
        _ = (z_tilde ᵥ* M_z) ⬝ᵥ (T_z * T_zᵀ).mulVec (M_z.mulVec z_tilde) := by
            rw [Matrix.mulVec_mulVec, ← Matrix.mulVec_transpose, hMz.isHermitian.isSymm.eq]
        _ = z_tilde ⬝ᵥ (M_z * (T_z * T_zᵀ) * M_z).mulVec z_tilde := by
            rw [← Matrix.dotProduct_mulVec z_tilde M_z, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    rw [hstep, hT, ellipticCov_def, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have hF2 : z_tilde ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec z_tilde =
      weightedNormSq M_z ((E_z⁻¹ * M_z).mulVec z_tilde) := by
    simpa [ellipticCov_def, Matrix.mul_assoc] using
      quadForm_ellipticCov 1 hEz.isHermitian.isSymm hMz.isHermitian.isSymm z_tilde
  exact ⟨hMz, hEz, hz_ne, hq_pos, by linarith, hB, by linarith, hF1⟩

/-- Concrete nodal counterexample showing why Algorithm 1 Line 10 (`main.tex:850`) must shift by
`x_i + κ` (here `x_i + k * Δκ`) rather than constant `x_i + Δκ`: on `Ω = (0, 1)`, `x = (1/5,
2/5, 3/5, 4/5)`, `f = (1, 2, 3, 4)`, `f_hat t = 5 * t`, and `Δκ = 1/5`, step `1` (`x_i + Δκ`) has
autocorrelation `3 / 8 > 1 / 10` (so constant-shift iteration never terminates), whereas step `2`
(`x_i + 2 * Δκ`) retains `2` in-domain nodes and crosses at `-9 / 10 ≤ 1 / 10`, yielding
`nodalCorrelationLength = 2 / 5`. -/
theorem erratum_algorithm1_constantShift_nontermination :
    let Ω : Set ℝ := Set.Ioo (0 : ℝ) 1
    let x : Fin 4 → ℝ := ![1 / 5, 2 / 5, 3 / 5, 4 / 5]
    let f : Fin 4 → ℝ := ![1, 2, 3, 4]
    let f_hat : ℝ → ℝ := fun t ↦ 5 * t
    let Δκ : ℝ := 1 / 5
    2 ≤ Fintype.card (Fin 4) ∧ (∃ i j, f i ≠ f j) ∧ (∀ i, x i ∈ Ω) ∧
      (∀ i, f_hat (x i) = f i) ∧ Δκ ∈ Set.Ioo (0 : ℝ) 1 ∧
      nodalAutocorrelationStep Ω x f f_hat Δκ 1 = 3 / 8 ∧
      (1 / 10 : ℝ) < nodalAutocorrelationStep Ω x f f_hat Δκ 1 ∧
      ∃ hcross : ∃ k : ℕ, 2 ≤ (inDomainNodes Ω x ((k : ℝ) * Δκ)).card ∧
          nodalAutocorrelationStep Ω x f f_hat Δκ k ≤ 1 / 10,
        (inDomainNodes Ω x ((2 : ℕ) * Δκ)).card = 2 ∧
        nodalAutocorrelationStep Ω x f f_hat Δκ 2 = -9 / 10 ∧
        nodalCorrelationLength Ω x f f_hat Δκ hcross = 2 / 5 := by
  intro Ω x f f_hat Δκ
  have hcard : 2 ≤ Fintype.card (Fin 4) := by decide
  have hf_ne : ∃ i j : Fin 4, f i ≠ f j := ⟨0, 1, by norm_num [f]⟩
  have hx_in : ∀ i : Fin 4, x i ∈ Ω := by intro i; fin_cases i <;> norm_num [Ω, x]
  have hinterp : ∀ i : Fin 4, f_hat (x i) = f i := by
    intro i; fin_cases i <;> norm_num [f_hat, x, f]
  have hΔκ : Δκ ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [Δκ]
  have hin1 : inDomainNodes Ω x ((1 : ℕ) * Δκ) = {0, 1, 2} := by
    ext i; rw [mem_inDomainNodes_iff]; fin_cases i <;> simp [Ω, x, Δκ] <;> norm_num
  have hstep1 : nodalAutocorrelationStep Ω x f f_hat Δκ 1 = 3 / 8 := by
    rw [nodalAutocorrelationStep_def, hin1, subsetShiftedAutocorrelation_def,
      subsetShiftedCovariance_def, ProbabilityTheory.unbiasedSampleVariance_def,
      ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [x, f, f_hat, Δκ]
  have hin2 : inDomainNodes Ω x ((2 : ℕ) * Δκ) = {0, 1} := by
    ext i; rw [mem_inDomainNodes_iff]; fin_cases i <;> simp [Ω, x, Δκ] <;> norm_num
  have hcard2 : (inDomainNodes Ω x ((2 : ℕ) * Δκ)).card = 2 := by rw [hin2]; decide
  have hstep2 : nodalAutocorrelationStep Ω x f f_hat Δκ 2 = -9 / 10 := by
    rw [nodalAutocorrelationStep_def, hin2, subsetShiftedAutocorrelation_def,
      subsetShiftedCovariance_def, ProbabilityTheory.unbiasedSampleVariance_def,
      ProbabilityTheory.sampleMean_apply, Fin.sum_univ_four, Fin.sum_univ_four]
    norm_num [x, f, f_hat, Δκ]
  have hcross : ∃ k : ℕ, 2 ≤ (inDomainNodes Ω x ((k : ℝ) * Δκ)).card ∧
      nodalAutocorrelationStep Ω x f f_hat Δκ k ≤ 1 / 10 :=
    ⟨2, by rw [hcard2], by rw [hstep2]; norm_num⟩
  have hn_spec := nodalCorrelationLength_spec hcard hf_ne hx_in hinterp hΔκ hcross
  have hfind_eq2 : Nat.find hcross = 2 := by
    refine le_antisymm (Nat.find_min' hcross ⟨by rw [hcard2], by rw [hstep2]; norm_num⟩) ?_
    by_contra hlt
    have hk_lt : Nat.find hcross < 2 := Nat.lt_of_not_ge hlt
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk_lt with h0 | h1
    · have hk0 : Nat.find hcross = 0 := Nat.lt_one_iff.mp h0
      exact hn_spec.1.ne' hk0
    · have hle := hn_spec.2.2.2
      rw [h1, hstep1] at hle
      norm_num at hle
  refine ⟨hcard, hf_ne, hx_in, hinterp, hΔκ, hstep1, by rw [hstep1]; norm_num,
    hcross, hcard2, hstep2, ?_⟩
  rw [nodalCorrelationLength_def, hfind_eq2]
  norm_num [Δκ]

/-- Genuine orthogonal-eigenvector counterexample to the missing transpose in Appendix D
(`main.tex:822`), where `ν_z = M_z^{1/2} V ω_z` is written instead of `(M_z^{1/2} V)ᵀ ω_z`:
for `M_z = I₂`, orthogonal `Q = (1/5) ![![3, -4], ![4, 3]]`, `lam = ![1, 2]`, and `ω = ![3, 4]`,
the repaired coordinate `ν_rep = (M_z^{1/2} Q)ᵀ ω` matches the exact quadratic form (`= 1`), whereas
the literal un-transposed `ν_lit = (M_z^{1/2} Q) ω` gives a strictly smaller ratio (`< 1`). -/
theorem erratum_appendixD_missingTranspose_counterexample :
    let M_z : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 / 5 : ℝ) • Matrix.of ![![3, -4], ![4, 3]]
    let lam : Fin 2 → ℝ := ![1, 2]
    let E_z : Matrix (Fin 2) (Fin 2) ℝ := M_z * Q * Matrix.diagonal lam * Qᵀ * M_z
    let z_tilde : Fin 2 → ℝ := ![1, 0]
    let ω : Fin 2 → ℝ := ![3, 4]
    let Δz := rescaledPerturbation M_z E_z z_tilde ω
    let ν_rep := (CFC.sqrt M_z * Q)ᵀ.mulVec ω
    let ν_lit := (CFC.sqrt M_z * Q).mulVec ω
    M_z.PosDef ∧ Qᵀ * M_z * Q = 1 ∧ (∀ i, lam i ≠ 0) ∧ E_z.PosDef ∧ ω ≠ 0 ∧
      Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz =
        weightedNormSq M_z z_tilde *
          ((ν_rep ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν_rep) /
            (ν_rep ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν_rep)) ∧
      Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz ≠
        weightedNormSq M_z z_tilde *
          ((ν_lit ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν_lit) /
            (ν_lit ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν_lit)) := by
  intro M_z Q lam E_z z_tilde ω Δz ν_rep ν_lit
  have hMz : M_z.PosDef := Matrix.PosDef.one
  have hQ_orth : Qᵀ * M_z * Q = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, M_z, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hlam : ∀ i : Fin 2, lam i ≠ 0 := by intro i; fin_cases i <;> norm_num [lam]
  have hEz_pd : E_z.PosDef := by
    have hdiag_pd : (Matrix.diagonal lam).PosDef :=
      Matrix.PosDef.diagonal (by intro i; fin_cases i <;> norm_num [lam])
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm]
      simp only [E_z, M_z, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
    · have hQ_unit : IsUnit Q.det := by
        have hdet : Qᵀ.det * Q.det = 1 := by
          have := congrArg Matrix.det hQ_orth
          simpa [M_z, Matrix.det_mul] using this
        exact isUnit_iff_exists_inv.mpr ⟨Qᵀ.det, by simpa [mul_comm] using hdet⟩
      have hy : Qᵀ.mulVec x ≠ 0 := fun h0 ↦ hx <| by
        have h1 := congrArg (Qᵀ)⁻¹.mulVec h0
        rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (by simpa using hQ_unit),
          Matrix.one_mulVec, Matrix.mulVec_zero] at h1
      have heq : star x ⬝ᵥ E_z.mulVec x =
          star (Qᵀ.mulVec x) ⬝ᵥ (Matrix.diagonal lam).mulVec (Qᵀ.mulVec x) := by
        simp only [star_trivial, E_z, M_z, Matrix.one_mul, Matrix.mul_one]
        rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
          ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      rw [heq]
      exact (Matrix.posDef_iff_dotProduct_mulVec.1 hdiag_pd).2 hy
  have hω : ω ≠ 0 := fun h ↦ by have := congrFun h 0; norm_num [ω] at this
  have hrep_raw := rescaledPerturbation_quadForm_eq_spectralRatio hMz hQ_orth hlam rfl z_tilde hω
  have hrep :
      Δz ⬝ᵥ (M_z * E_z⁻¹ * M_z * E_z⁻¹ * M_z).mulVec Δz =
        weightedNormSq M_z z_tilde *
          ((ν_rep ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν_rep) /
            (ν_rep ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν_rep)) := by
    simpa only [Δz, ν_rep] using hrep_raw
  have hsqrt : CFC.sqrt M_z = 1 := by dsimp only [M_z]; simp
  have hz_norm : weightedNormSq M_z z_tilde = 1 := by
    simp [weightedNormSq_def, M_z, z_tilde, dotProduct, Fin.sum_univ_two]
  have hrep_val :
      (ν_rep ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν_rep) /
        (ν_rep ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν_rep) = 1 := by
    have hν : ν_rep = ![5, 0] := by
      ext i
      dsimp only [ν_rep]; rw [hsqrt]
      fin_cases i <;>
        simp [Q, ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    rw [hν]
    simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_two, lam]
  have hlit_lt :
      (ν_lit ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-4 : ℤ))).mulVec ν_lit) /
        (ν_lit ⬝ᵥ (Matrix.diagonal (fun i ↦ (lam i) ^ (-2 : ℤ))).mulVec ν_lit) < 1 := by
    have hν1 : ν_lit 1 ≠ 0 := by
      dsimp only [ν_lit]; rw [hsqrt]
      simp [Q, ω, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    exact spectralRatio_lt_one (fun i ↦ by fin_cases i <;> norm_num [lam]) ν_lit
      ⟨1, by norm_num [lam], hν1⟩
  refine ⟨hMz, hQ_orth, hlam, hEz_pd, hω, hrep, ?_⟩
  rw [hrep, hrep_val, hz_norm, mul_one, one_mul]
  exact ne_of_gt hlit_lt

/-- Verification that the paper's two-point example `z₁ = (0, 0), z₂ = (1, 0)` (`main.tex:268`)
is linearly dependent (`¬ LinearIndependent ℝ z`, because `z 0 = 0`) while satisfying
`AffineIndependent ℝ z`, confirming that Theorem 1's interpolation property relies on affine
independence (`exists_interp_subspace_of_affineIndependent`). -/
theorem erratum_twoPoint_not_linearIndependent :
    let z : Fin 2 → Fin 2 → ℝ := ![![0, 0], ![1, 0]]
    ¬ LinearIndependent ℝ z ∧ AffineIndependent ℝ z := by
  intro z
  refine ⟨fun hli ↦ ?_, ?_⟩
  · have hzero : z 0 = 0 := by ext i; fin_cases i <;> simp [z]
    exact hli.ne_zero 0 hzero
  · rw [affineIndependent_iff_linearIndependent_vsub ℝ z 0, Fintype.linearIndependent_iff]
    intro g hg ⟨i, hi⟩
    have hi1 : i = 1 := by fin_cases i <;> simp_all
    subst hi1
    have h0 := congrFun hg 0
    have huniv : (Finset.univ : Finset {x : Fin 2 // x ≠ 0}) = {⟨1, by decide⟩} := by decide
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vsub_eq_sub, Pi.sub_apply,
      Pi.zero_apply] at h0
    rw [huniv, Finset.sum_singleton] at h0
    simpa [z] using h0

end Papers.arxiv_2504_19812
