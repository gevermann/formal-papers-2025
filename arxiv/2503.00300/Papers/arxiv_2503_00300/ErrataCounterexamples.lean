module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chunyang Liao, Deanna Needell, Hayden
   Schaeffer, "Cauchy Random Features for Operator Learning in Sobolev Space", arXiv:2503.00300
   (v2), https://arxiv.org/abs/2503.00300. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00300.CauchyFeatureSpace
public import Papers.arxiv_2503_00300.MatrixConcentration
public import Papers.arxiv_2503_00300.EstimationAndGeneralization
public import Papers.arxiv_2503_00300.OperatorLearning

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Counterexamples for Source Statement Discrepancies

Formalizes concrete, genuine-carrier counterexamples verifying the counterexample-backed
statement discrepancies documented in `Papers/arxiv_2503_00300/README.md#formalization-notes`
for Chunyang Liao, Deanna Needell, and Hayden Schaeffer, *Cauchy Random Features for Operator
Learning in Sobolev Space* (`arXiv:2503.00300v2`). All results are proved under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2503_00300.counterexample_gamma_one_rhoNormSq_ne_mixedSobolevNormSq`
- `Papers.arxiv_2503_00300.counterexample_gram_singular_at_eta_half`
- `Papers.arxiv_2503_00300.two_mul_euclideanUnitBallVol_one`
- `Papers.arxiv_2503_00300.two_mul_euclideanUnitBallVol_two`
- `Papers.arxiv_2503_00300.two_mul_euclideanUnitBallVol_three`
- `Papers.arxiv_2503_00300.counterexample_voronoi_prefactor_dim_one`
- `Papers.arxiv_2503_00300.counterexample_moorePenrose_norm_sq_gt_inv_one_sub_eta`
- `Papers.arxiv_2503_00300.counterexample_cauchy_rf_unbounded_lipschitz`

## Source correspondence

- `Papers/arxiv_2503_00300/README.md#formalization-notes`, referencing
  `main.tex` (`arXiv:2503.00300v2`):
  - Section 3.1 (`\label{Sec:RF}`, line 255):
    `counterexample_gamma_one_rhoNormSq_ne_mixedSobolevNormSq`.
  - Theorem `\ref{main_RF}` (lines 331–349), Theorem `\ref{Thm_concentration}` (lines 436–455),
    and Theorem `\ref{rf_term2}` (lines 514–533): `counterexample_gram_singular_at_eta_half`.
  - Lemma `\ref{lem_second_term}` (lines 537–574, Eq. `\eqref{riemann_error}`):
    `two_mul_euclideanUnitBallVol_one`, `two_mul_euclideanUnitBallVol_two`,
    `two_mul_euclideanUnitBallVol_three`, and `counterexample_voronoi_prefactor_dim_one`.
  - Lemma `\ref{operator_lemma2}` (lines 716–767) and Theorem `\ref{OL_error}` (lines 769–787):
    `counterexample_moorePenrose_norm_sq_gt_inv_one_sub_eta`.
  - Assumptions `\ref{Assmps:Lipschitz_RF}` (lines 317–322) and `\ref{Assmps:Lipschitz_f_bar}`
    (lines 695–698): `counterexample_cauchy_rf_unbounded_lipschitz`.

## Formalization notes

- All five counterexamples use genuine carriers (`CauchyFeatureSpec`, `randomFeatureMatrix` on
  `IsSeparatedPoints` collocation points in compact `D = [0, 1]` or `[-1, 1]`, `voronoiCell`,
  `moorePenroseMatrix`, and i.i.d. `tensorCauchyMeasure` random features) confirming the sharp
  hypotheses and constants recorded in `Papers/arxiv_2503_00300/README.md#formalization-notes`:
  1. Unit-scale `γ = 1` normalization `‖f‖_ρ² = π^d ‖f‖_{H¹_mix(ℝ^d)}²` in Section 3.1.
  2. Singularity of `A A*` at `η = 1 / 2` for `m = 2, N = 2` separated random features
     (`xs = ![0, 1]`, `ωs = ![0, 0]`), confirming `η ∈ (0, 1 / 2)` in Theorems `\ref{main_RF}`
     and `\ref{rf_term2}`.
  3. Exact Voronoi volume prefactor `C = 2 ω_d` (`4`, `2 π`, `8 π / 3`) in `d = 1, 2, 3` for
     Lemma `\ref{lem_second_term}` and Eq. `\eqref{riemann_error}`.
  4. Sharp pseudoinverse bound `‖A†‖₂² = (N (1 - 2 η))⁻¹ > (N (1 - η))⁻¹` at `η = 1 / 4` for
     `m = 2, N = 4` separated random features (`xs = ![0, 1]`, `ωs = ![0, 0, π/2, -π/2]`) in
     Lemma `\ref{operator_lemma2}` and Theorem `\ref{OL_error}`.
  5. Event-level conditioning of the uniform random-feature Lipschitz assumptions
     `\ref{Assmps:Lipschitz_RF}` and `\ref{Assmps:Lipschitz_f_bar}`.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal Matrix Matrix.Norms.L2Operator

namespace Papers.arxiv_2503_00300

/-- Unit-scale (`γ = 1`) norm comparison counterexample: for `d = 1`, `γ = 1`, and the non-zero
frequency density `fHat(ω) = (1 + ω₀²)⁻¹`, the mixed Sobolev norm squared `‖f‖_{H¹_mix(ℝ)}²` is
strictly positive and finite, while `‖f‖_ρ² = π · ‖f‖_{H¹_mix(ℝ)}² ≠ ‖f‖_{H¹_mix(ℝ)}²`. -/
theorem counterexample_gamma_one_rhoNormSq_ne_mixedSobolevNormSq :
    ∃ fHat : (Fin 1 → ℝ) → ℂ,
      Integrable (fun ω : Fin 1 → ℝ ↦
        ‖fHat ω‖ ^ 2 * ∏ j : Fin 1, (1 + (ω j) ^ 2) ^ (1 : ℝ)) ∧
      0 < mixedSobolevNormSq 1 1 fHat ∧
      rhoNormSq 1 1 fHat = Real.pi * mixedSobolevNormSq 1 1 fHat ∧
      rhoNormSq 1 1 fHat ≠ mixedSobolevNormSq 1 1 fHat := by
  let fHat : (Fin 1 → ℝ) → ℂ := fun ω ↦ (((1 + (ω 0) ^ 2)⁻¹ : ℝ) : ℂ)
  have hint1 : Integrable (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have hmp : MeasurePreserving (MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ))
      (volume : Measure (Fin 1 → ℝ)) (volume : Measure ℝ) :=
    volume_preserving_piUnique (fun _ : Fin 1 ↦ ℝ)
  have hfn_eq :
      (fun ω : Fin 1 → ℝ ↦ ‖fHat ω‖ ^ 2 * ∏ j : Fin 1, (1 + (ω j) ^ 2) ^ (1 : ℝ)) =
      (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ∘ MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ) := by
    ext ω
    have hpos : 0 < 1 + (ω 0) ^ 2 := by positivity
    simp only [fHat, Function.comp_apply, MeasurableEquiv.piUnique_apply, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), Finset.univ_unique, Fin.default_eq_zero,
      Finset.prod_singleton, Real.rpow_one]
    field_simp [hpos.ne']
  have hint : Integrable (fun ω : Fin 1 → ℝ ↦
      ‖fHat ω‖ ^ 2 * ∏ j : Fin 1, (1 + (ω j) ^ 2) ^ (1 : ℝ)) := by
    rw [hfn_eq]
    exact (hmp.integrable_comp_emb (MeasurableEquiv.piUnique _).measurableEmbedding).mpr hint1
  have hcont : Continuous
      ((fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ∘ MeasurableEquiv.piUnique (fun _ : Fin 1 ↦ ℝ)) := by
    have h1 : Continuous fun x : ℝ ↦ (1 + x ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun x ↦ by positivity
    exact h1.comp (continuous_apply 0)
  have hpos_sobolev : 0 < mixedSobolevNormSq 1 1 fHat := by
    rw [mixedSobolevNormSq_def, hfn_eq]
    refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := fun _ ↦ 0)
      hcont
      ((hmp.integrable_comp_emb (MeasurableEquiv.piUnique _).measurableEmbedding).mpr hint1)
      (fun ω ↦ by simp only [Function.comp_apply, MeasurableEquiv.piUnique_apply]; positivity)
      (by norm_num)
  have hrel : rhoNormSq 1 1 fHat = Real.pi * mixedSobolevNormSq 1 1 fHat := by
    simpa using rhoNormSq_eq_pi_pow_mul_mixedSobolevNormSq_one 1 fHat
  have hpi_gt : 1 < Real.pi := by linarith [Real.pi_gt_three]
  refine ⟨fHat, hint, hpos_sobolev, hrel, ?_⟩
  rw [hrel]
  nlinarith

/-- Critical Gram-concentration counterexample at `η = 1 / 2`: for compact `D = [0, 1] ⊂ ℝ`,
`1`-separated collocation points `xs = ![0, 1]`, and frequencies `ωs = ![0, 0]` (`m = 2, N = 2`),
the random feature matrix `A = randomFeatureMatrix xs ωs` satisfies
`‖(2 : ℂ)⁻¹ • (A * Aᴴ) - 1‖₂ ≤ 2 * η = 1` while `A * Aᴴ` is singular (`¬IsUnit (A * Aᴴ)`). -/
theorem counterexample_gram_singular_at_eta_half :
    let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
    let η : ℝ := 1 / 2
    let xs : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ 1]
    let ωs : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 0
    let A : Matrix (Fin 2) (Fin 2) ℂ := randomFeatureMatrix xs ωs
    0 < η ∧ η < 1 ∧
    (∀ j, xs j ∈ D) ∧
    IsSeparatedPoints 1 xs ∧
    matrixL2Norm ((2 : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η ∧
    ¬IsUnit (A * Aᴴ) := by
  intro D η xs ωs A
  have hmem : ∀ j : Fin 2, xs j ∈ D := fun j i _ ↦ by
    fin_cases j <;> simp [xs]
  have hsep : IsSeparatedPoints 1 xs := by
    rw [isSeparatedPoints_iff]
    intro j j' hne
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hne
    · simp [xs, euclidVecNorm_def, euclidVecNormSq_def]
    · simp [xs, euclidVecNorm_def, euclidVecNormSq_def]
    · exact absurd rfl hne
  have hA : A = Matrix.of fun _ _ : Fin 2 ↦ (1 : ℂ) := by
    ext j k
    simp [A, randomFeatureMatrix_apply, ωs]
  have hAA : A * Aᴴ = Matrix.of fun _ _ : Fin 2 ↦ (2 : ℂ) := by
    rw [hA]
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hgram : matrixL2Norm ((2 : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η := by
    let H : Matrix (Fin 2) (Fin 2) ℂ := (2 : ℂ)⁻¹ • (A * Aᴴ) - 1
    have hH : H.IsHermitian := by
      simpa [H] using (isHermitian_scaledGram A).sub Matrix.isHermitian_one
    refine matrixL2Norm_le_of_isHermitian_gershgorin hH (by positivity) fun j ↦ ?_
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ ‖H j k‖) (Finset.mem_univ j), Fin.sum_univ_two]
    fin_cases j <;> simp [H, hAA, η]
  have hnotunit : ¬IsUnit (A * Aᴴ) := by
    intro hunit
    have hdet := (Matrix.isUnit_iff_isUnit_det (A * Aᴴ)).mp hunit
    have hzero : (A * Aᴴ).det = 0 := by rw [hAA, Matrix.det_fin_two]; simp
    exact hdet.ne_zero hzero
  exact ⟨by norm_num, by norm_num, hmem, hsep, hgram, hnotunit⟩

/-- Exact dimensional Voronoi prefactor evaluation for `d = 1`:
`2 * euclideanUnitBallVol 1 = 4` (exceeding `2`). -/
theorem two_mul_euclideanUnitBallVol_one : 2 * euclideanUnitBallVol 1 = 4 := by
  rw [euclideanUnitBallVol_def, pow_one, Nat.cast_one]
  have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  rw [hgamma]
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp [hpi_ne]
  norm_num

/-- Exact dimensional Voronoi prefactor evaluation for `d = 2`:
`2 * euclideanUnitBallVol 2 = 2 * π` (exceeding `π`). -/
theorem two_mul_euclideanUnitBallVol_two : 2 * euclideanUnitBallVol 2 = 2 * Real.pi := by
  rw [euclideanUnitBallVol_def, Real.sq_sqrt Real.pi_pos.le, Nat.cast_ofNat]
  have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    rw [show (2 : ℝ) / 2 + 1 = (1 : ℝ) + 1 by norm_num, Real.Gamma_add_one one_ne_zero,
      Real.Gamma_one, mul_one]
  rw [hgamma]
  ring

/-- Exact dimensional Voronoi prefactor evaluation for `d = 3`:
`2 * euclideanUnitBallVol 3 = 8 * π / 3 ≠ 4 * π / 3`. -/
theorem two_mul_euclideanUnitBallVol_three :
    2 * euclideanUnitBallVol 3 = 8 * Real.pi / 3 ∧
    2 * euclideanUnitBallVol 3 ≠ 4 * Real.pi / 3 := by
  have hval : 2 * euclideanUnitBallVol 3 = 8 * Real.pi / 3 := by
    rw [euclideanUnitBallVol_def, pow_succ, Real.sq_sqrt Real.pi_pos.le, Nat.cast_ofNat]
    have harg : (3 : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 := by norm_num
    have hgamma : Real.Gamma ((3 / 2 : ℝ) + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num),
        show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
        Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
      ring
    rw [harg, hgamma]
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    field_simp [hpi_ne]
    norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  linarith

/-- One-dimensional Voronoi cell volume counterexample on `D = [-1, 1]` with single collocation
point `x₀ = 0`: the fill-in distance is `h_X = 1` and `2 * vol(D₀) = 4 * h_X^1 > 2 * h_X^1`. -/
theorem counterexample_voronoi_prefactor_dim_one :
    let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1
    let xs : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ 0
    fillInDistance D xs = 1 ∧
    2 * volume.real (voronoiCell D xs 0) = 4 * fillInDistance D xs ^ 1 ∧
    2 * fillInDistance D xs ^ 1 < 2 * volume.real (voronoiCell D xs 0) := by
  intro D xs
  have hcell : voronoiCell D xs 0 = D := by
    ext x
    simp only [mem_voronoiCell_iff, and_iff_left_iff_imp]
    intro _
    refine ⟨fun k ↦ by fin_cases k; exact le_rfl, fun k hk ↦ ?_⟩
    fin_cases k
    exact absurd hk (lt_irrefl _)
  have hD_vol : volume D = 2 := by
    change (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))) D = 2
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
    norm_num
  have hD_real : volume.real D = 2 := by simp [Measure.real, hD_vol]
  have hhX : fillInDistance D xs = 1 := by
    rw [fillInDistance_def]
    split_ifs
    · refine le_antisymm ?_ ?_
      · refine Real.sSup_le ?_ zero_le_one
        rintro _ ⟨x, hx, rfl⟩
        have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := hx 0 (Set.mem_univ 0)
        have habs : |x 0| ≤ 1 := abs_le.mpr hx0
        have hnorm : euclidVecNorm (x - xs 0) = |x 0| := by
          simp [xs, euclidVecNorm_def, euclidVecNormSq_def, Real.sqrt_sq_eq_abs]
        calc
          (Finset.univ.inf' _ fun j : Fin 1 ↦ euclidVecNorm (x - xs j))
            ≤ euclidVecNorm (x - xs 0) := Finset.inf'_le _ (Finset.mem_univ 0)
          _ ≤ 1 := by rw [hnorm]; exact habs
      · let x₁ : Fin 1 → ℝ := fun _ ↦ 1
        have hx₁ : x₁ ∈ D := fun j _ ↦ by simp [x₁]
        have hbdd : BddAbove ((fun x : Fin 1 → ℝ ↦ Finset.univ.inf'
            (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.one_pos⟩⟩)
            fun j ↦ euclidVecNorm (x - xs j)) '' D) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          have hx0 : x 0 ∈ Set.Icc (-1 : ℝ) 1 := hx 0 (Set.mem_univ 0)
          calc
            (Finset.univ.inf' _ fun j : Fin 1 ↦ euclidVecNorm (x - xs j))
              ≤ euclidVecNorm (x - xs 0) := Finset.inf'_le _ (Finset.mem_univ 0)
            _ ≤ 1 := by
                simp only [xs, euclidVecNorm_def, euclidVecNormSq_def, Finset.univ_unique,
                  Fin.default_eq_zero, Finset.sum_singleton, Pi.sub_apply, sub_zero,
                  Real.sqrt_sq_eq_abs]
                exact abs_le.mpr hx0
        have hinf1 : (Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.one_pos⟩⟩) fun j ↦
            euclidVecNorm (x₁ - xs j)) = 1 := by
          simp [x₁, xs, euclidVecNorm_def, euclidVecNormSq_def]
        calc
          (1 : ℝ) = Finset.univ.inf' _ (fun j ↦ euclidVecNorm (x₁ - xs j)) := hinf1.symm
          _ ≤ sSup _ := le_csSup hbdd ⟨x₁, hx₁, rfl⟩
    · omega
  rw [hcell, hD_real, hhX]
  norm_num

/-- Sharp pseudoinverse norm counterexample distinguishing `(N (1 - 2 η))⁻¹` from
`(N (1 - η))⁻¹`: for compact `D = [0, 1] ⊂ ℝ`, `1`-separated collocation points `xs = ![0, 1]`,
frequencies `ωs = ![0, 0, π/2, -π/2]` (`m = 2, N = 4`), and `η = 1 / 4`, the random feature
matrix `A = randomFeatureMatrix xs ωs` satisfies `‖4⁻¹ • (A * Aᴴ) - 1‖₂ ≤ 2 * η = 1 / 2`, while
`‖A†‖₂² = 1 / 2 = (4 * (1 - 2 * η))⁻¹ > (4 * (1 - η))⁻¹ = 1 / 3`. -/
theorem counterexample_moorePenrose_norm_sq_gt_inv_one_sub_eta :
    let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
    let η : ℝ := 1 / 4
    let xs : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ 1]
    let ωs : Fin 4 → Fin 1 → ℝ :=
      ![fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ Real.pi / 2, fun _ ↦ -Real.pi / 2]
    let A : Matrix (Fin 2) (Fin 4) ℂ := randomFeatureMatrix xs ωs
    0 < η ∧ 2 * η < 1 ∧
    (∀ j, xs j ∈ D) ∧
    IsSeparatedPoints 1 xs ∧
    matrixL2Norm ((4 : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η ∧
    ((4 : ℝ) * (1 - η))⁻¹ < matrixL2Norm (moorePenroseMatrix A) ^ 2 ∧
    matrixL2Norm (moorePenroseMatrix A) ^ 2 = ((4 : ℝ) * (1 - 2 * η))⁻¹ := by
  intro D η xs ωs A
  have hmem : ∀ j : Fin 2, xs j ∈ D := fun j i _ ↦ by
    fin_cases j <;> simp [xs]
  have hsep : IsSeparatedPoints 1 xs := by
    rw [isSeparatedPoints_iff]
    intro j j' hne
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hne
    · simp [xs, euclidVecNorm_def, euclidVecNormSq_def]
    · simp [xs, euclidVecNorm_def, euclidVecNormSq_def]
    · exact absurd rfl hne
  have hA0 : ∀ k : Fin 4, A 0 k = 1 := fun k ↦ by
    simp [A, randomFeatureMatrix_apply, xs]
  have hA10 : A 1 0 = 1 := by simp [A, randomFeatureMatrix_apply, xs, ωs]
  have hA11 : A 1 1 = 1 := by simp [A, randomFeatureMatrix_apply, xs, ωs]
  have hA12 : A 1 2 = Complex.I := by
    have hω : ωs 2 0 = Real.pi / 2 := rfl
    have hx : xs 1 0 = 1 := rfl
    simp only [A, randomFeatureMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hω, hx, Complex.ofReal_one, mul_one, Complex.ofReal_div,
      Complex.ofReal_ofNat]
    rw [mul_comm Complex.I, Complex.exp_pi_div_two_mul_I]
  have hA13 : A 1 3 = -Complex.I := by
    have hω : ωs 3 0 = -Real.pi / 2 := rfl
    have hx : xs 1 0 = 1 := rfl
    simp only [A, randomFeatureMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, hω, hx, Complex.ofReal_one, mul_one, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat]
    rw [neg_div, mul_neg, mul_comm Complex.I, Complex.exp_neg, Complex.exp_pi_div_two_mul_I,
      Complex.inv_I]
  have hAA : A * Aᴴ = Matrix.of fun i j : Fin 2 ↦ if i = j then (4 : ℂ) else 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        hA0, hA10, hA11, hA12, hA13, Complex.I_mul_I] <;>
      norm_num
  have hgram : matrixL2Norm ((4 : ℂ)⁻¹ • (A * Aᴴ) - 1) ≤ 2 * η := by
    let H : Matrix (Fin 2) (Fin 2) ℂ := (4 : ℂ)⁻¹ • (A * Aᴴ) - 1
    have hH : H.IsHermitian := by
      simpa [H] using (isHermitian_scaledGram A).sub Matrix.isHermitian_one
    refine matrixL2Norm_le_of_isHermitian_gershgorin hH (by positivity) fun j ↦ ?_
    rw [Finset.add_sum_erase Finset.univ (fun k ↦ ‖H j k‖) (Finset.mem_univ j), Fin.sum_univ_two]
    fin_cases j <;> simp [H, hAA, η] <;> norm_num
  have hAA_inv : (A * Aᴴ)⁻¹ =
      Matrix.of fun i j : Fin 2 ↦ if i = j then (1 / 3 : ℂ) else (-1 / 6 : ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      norm_num
  have hMP_ub : matrixL2Norm (moorePenroseMatrix A) ^ 2 ≤ ((4 : ℝ) * (1 - 2 * η))⁻¹ :=
    matrixL2Norm_moorePenroseMatrix_sq_le (by dsimp only [η]; norm_num) hgram
  have hMP_lb : 1 / 2 ≤ matrixL2Norm (moorePenroseMatrix A) ^ 2 := by
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hv_norm : ‖v‖ = Real.sqrt 2 := by
      rw [EuclideanSpace.norm_eq]
      simp [v, Fin.sum_univ_two]
      norm_num
    have hMP_mulVec : moorePenroseMatrix A *ᵥ v.ofLp =
        ![0, 0, (1 + Complex.I) / 2, (1 - Complex.I) / 2] := by
      rw [moorePenroseMatrix_def, hAA_inv, ← Matrix.mulVec_mulVec]
      have hmid : (Matrix.of fun i j : Fin 2 ↦
          if i = j then (1 / 3 : ℂ) else (-1 / 6 : ℂ)) *ᵥ v.ofLp = ![1 / 2, -1 / 2] := by
        ext i
        fin_cases i <;> simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
      rw [hmid]
      ext k
      fin_cases k <;>
        simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Fin.sum_univ_two,
          hA0, hA10, hA11, hA12, hA13] <;>
        ring
    have hMPv_norm : ‖Matrix.toEuclideanLin (moorePenroseMatrix A) v‖ = 1 := by
      rw [Matrix.toLpLin_apply, hMP_mulVec, EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_four, Complex.sq_norm]
      have h0 : (![0, 0, (1 + Complex.I) / 2, (1 - Complex.I) / 2] : Fin 4 → ℂ) 0 = 0 := rfl
      have h1 : (![0, 0, (1 + Complex.I) / 2, (1 - Complex.I) / 2] : Fin 4 → ℂ) 1 = 0 := rfl
      have h2 : (![0, 0, (1 + Complex.I) / 2, (1 - Complex.I) / 2] : Fin 4 → ℂ) 2 =
          (1 + Complex.I) / 2 := rfl
      have h3 : (![0, 0, (1 + Complex.I) / 2, (1 - Complex.I) / 2] : Fin 4 → ℂ) 3 =
          (1 - Complex.I) / 2 := rfl
      rw [h0, h1, h2, h3]
      have hn0 : Complex.normSq 0 = 0 := Complex.normSq_zero
      have hn2 : Complex.normSq ((1 + Complex.I) / 2) = 1 / 2 := by
        norm_num [Complex.normSq_div, Complex.normSq_add]
      have hn3 : Complex.normSq ((1 - Complex.I) / 2) = 1 / 2 := by
        norm_num [Complex.normSq_div, Complex.normSq_sub]
      rw [hn0, hn2, hn3]
      norm_num
    have hbound := norm_toEuclideanLin_le_matrixL2Norm (moorePenroseMatrix A) v
    rw [hMPv_norm, hv_norm] at hbound
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), matrixL2Norm_nonneg (moorePenroseMatrix A)]
  have hMP_eq : matrixL2Norm (moorePenroseMatrix A) ^ 2 = ((4 : ℝ) * (1 - 2 * η))⁻¹ := by
    have hval : ((4 : ℝ) * (1 - 2 * η))⁻¹ = 1 / 2 := by dsimp only [η]; norm_num
    linarith [hMP_ub, hMP_lb]
  refine ⟨by norm_num, by norm_num, hmem, hsep, hgram, ?_, hMP_eq⟩
  rw [hMP_eq]
  dsimp only [η]
  norm_num

private noncomputable def laplaceOriginSpec1 : CauchyFeatureSpec 1 1 where
  toFun x := (laplaceKernel 1 1 x 0 : ℂ)
  fourierDensity ω := (tensorCauchyPDFReal 1 1 ω : ℂ)
  measurable_fourierDensity := by fun_prop
  integrable_ratio_sq := by
    have hcongr : (fun ω : Fin 1 → ℝ ↦
        ‖featureRatio 1 1 (fun ω' ↦ (tensorCauchyPDFReal 1 1 ω' : ℂ)) ω‖ ^ 2) =
        fun _ ↦ (1 : ℝ) := funext fun ω ↦ by
      rw [featureRatio_def, div_self
        (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) one_ne_zero ω).ne')]
      simp
    rw [hcongr]
    exact integrable_const _
  repr_eq x := by
    have hcongr : (fun ω : Fin 1 → ℝ ↦
        featureRatio 1 1 (fun ω' ↦ (tensorCauchyPDFReal 1 1 ω' : ℂ)) ω *
          Complex.exp (Complex.I * ∑ j : Fin 1, (ω j : ℂ) * (x j : ℂ))) =
        fun ω ↦ Complex.exp (Complex.I * ∑ j : Fin 1,
          (ω j : ℂ) * ((x j : ℂ) - ((0 : Fin 1 → ℝ) j : ℂ))) := funext fun ω ↦ by
      rw [featureRatio_def, div_self
        (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) one_ne_zero ω).ne'),
        one_mul]
      simp
    rw [hcongr, integral_exp_inner_sub_tensorCauchyMeasure one_ne_zero x (0 : Fin 1 → ℝ)]

private lemma laplaceOriginSpec1_apply (x : Fin 1 → ℝ) :
    laplaceOriginSpec1 x = (laplaceKernel 1 1 x 0 : ℂ) := rfl

private lemma featureRatio_laplaceOriginSpec1 (ω : Fin 1 → ℝ) :
    featureRatio 1 1 laplaceOriginSpec1.fourierDensity ω = 1 := by
  dsimp only [laplaceOriginSpec1]
  rw [featureRatio_def, div_self
    (Complex.ofReal_ne_zero.mpr (tensorCauchyPDFReal_pos (d := 1) one_ne_zero ω).ne')]

private lemma truncLe_laplaceOriginSpec1 (ω : Fin 1 → ℝ) :
    truncLe 1 1 laplaceOriginSpec1.fourierDensity 1 ω = 1 := by
  simp [truncLe_apply, featureRatio_laplaceOriginSpec1]

private lemma rhoNormSq_laplaceOriginSpec1 :
    rhoNormSq 1 1 laplaceOriginSpec1.fourierDensity = 1 := by
  have hcongr : (fun ω : Fin 1 → ℝ ↦
      ‖featureRatio 1 1 laplaceOriginSpec1.fourierDensity ω‖ ^ 2) = fun _ ↦ (1 : ℝ) :=
    funext fun ω ↦ by rw [featureRatio_laplaceOriginSpec1, norm_one, one_pow]
  rw [rhoNormSq_def, hcongr, integral_const, probReal_univ, one_smul]

private lemma exp_I_two_pi_mul_nat (k : ℕ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
  rw [show Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_nat_mul_two_pi_mul_I]

private lemma exp_I_two_pi_mul_nat_add_pi (k : ℕ) :
    Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) + Real.pi : ℝ) : ℂ)) = -1 := by
  rw [show Complex.I * ((2 * Real.pi * (k : ℝ) + Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by push_cast; ring,
    Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

private lemma not_uniform_isLipschitzOnSet_laplaceOriginSpec1 (L_f : ℝ) :
    let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
    let xs : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ 1 / 2]
    ¬ ∀ ω : Fin 2 → Fin 1 → ℝ, IsLipschitzOnSet D L_f
      (fun x ↦ bestRFModel 1 1 laplaceOriginSpec1.fourierDensity 1 2 ω x -
        trainedRFModel ω (minNormInterpolant (randomFeatureMatrix xs ω)
          (fun j ↦ laplaceOriginSpec1 (xs j))) x) := by
  intro D xs h
  let e : ℝ := Real.exp (-1 / 2)
  have he_pos : 0 < e := Real.exp_pos _
  obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (L_f / (4 * e)))
  have hn1 : (1 : ℝ) < n := (le_max_left _ _).trans_lt hn
  have hn_pos : (0 : ℝ) < n := by linarith
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hLf_lt : L_f < 4 * (n : ℝ) * e := by
    have hdiv : L_f / (4 * e) < (n : ℝ) := (le_max_right _ _).trans_lt hn
    have hmul := (div_lt_iff₀ (by positivity : 0 < 4 * e)).mp hdiv
    linarith
  let ω : Fin 2 → Fin 1 → ℝ :=
    ![fun _ ↦ 4 * Real.pi * (n : ℝ), fun _ ↦ 4 * Real.pi * (n : ℝ) + 2 * Real.pi]
  let A : Matrix (Fin 2) (Fin 2) ℂ := randomFeatureMatrix xs ω
  have hA10 : A 1 0 = 1 := by
    simp only [A, randomFeatureMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hmul : (ω 0 0 : ℂ) * (xs 1 0 : ℂ) = ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) := by
      simp only [ω, xs, Matrix.cons_val_zero, Matrix.cons_val_one]
      push_cast; ring
    rw [hmul, exp_I_two_pi_mul_nat n]
  have hA11 : A 1 1 = -1 := by
    simp only [A, randomFeatureMatrix_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hmul : (ω 1 0 : ℂ) * (xs 1 0 : ℂ) = ((2 * Real.pi * (n : ℝ) + Real.pi : ℝ) : ℂ) := by
      simp only [ω, xs, Matrix.cons_val_one]
      push_cast; ring
    rw [hmul, exp_I_two_pi_mul_nat_add_pi n]
  have hA_eq : A = Matrix.of fun i j : Fin 2 ↦ if i = 1 ∧ j = 1 then (-1 : ℂ) else 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [A, randomFeatureMatrix_apply, xs]
    · simp [A, randomFeatureMatrix_apply, xs]
    · simp [hA10]
    · simp [hA11]
  have hAA : A * Aᴴ = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hA_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; norm_num
  have hAA_inv : (A * Aᴴ)⁻¹ = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hAA, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hMP : moorePenroseMatrix A = ((1 / 2 : ℝ) : ℂ) • Aᴴ := by
    rw [moorePenroseMatrix_def, hAA_inv, Matrix.mul_smul, Matrix.mul_one]
  let y : Fin 2 → ℂ := fun j ↦ laplaceOriginSpec1 (xs j)
  have hy0 : y 0 = 1 := by
    simp [y, xs, laplaceOriginSpec1_apply, laplaceKernel_def]
  have hy1 : y 1 = (e : ℂ) := by
    simp only [y, xs, laplaceOriginSpec1_apply, laplaceKernel_def, Matrix.cons_val_one,
      Matrix.cons_val_zero, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Pi.zero_apply, sub_zero, NNReal.coe_one, one_mul, e]
    norm_num
  let cSharp : Fin 2 → ℂ := minNormInterpolant A y
  have hc0 : cSharp 0 = (((1 + e) / 2 : ℝ) : ℂ) := by
    dsimp only [cSharp]
    rw [minNormInterpolant_def, hMP, hA_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0, hy1]
    ring
  have hc1 : cSharp 1 = (((1 - e) / 2 : ℝ) : ℂ) := by
    dsimp only [cSharp]
    rw [minNormInterpolant_def, hMP, hA_eq]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy0, hy1]
    ring
  let g : (Fin 1 → ℝ) → ℂ := fun x ↦
    bestRFModel 1 1 laplaceOriginSpec1.fourierDensity 1 2 ω x - trainedRFModel ω cSharp x
  have hg_eq : ∀ x : Fin 1 → ℝ, g x =
      ((-(e / 2) : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω 0 0 * x 0 : ℝ) : ℂ)) +
        ((e / 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((ω 1 0 * x 0 : ℝ) : ℂ)) := fun x ↦ by
    dsimp only [g]
    rw [bestRFModel_apply, trainedRFModel_apply]
    simp only [Fin.sum_univ_two, truncLe_laplaceOriginSpec1, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, hc0, hc1, ← Complex.ofReal_mul]
    push_cast; ring
  let x₁ : Fin 1 → ℝ := fun _ ↦ 1 / 2
  let x₂ : Fin 1 → ℝ := fun _ ↦ 1 / 2 + 1 / (4 * (n : ℝ))
  have hx₁ : x₁ ∈ D := fun i _ ↦ by simp [x₁]; norm_num
  have hx₂ : x₂ ∈ D := fun i _ ↦ by
    simp only [x₂, Set.mem_Icc]
    exact ⟨by positivity, by
      have h4n : (4 : ℝ) ≤ 4 * (n : ℝ) := by linarith
      have hdiv : 1 / (4 * (n : ℝ)) ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4n
      linarith⟩
  have hg₁ : g x₁ = ((-e : ℝ) : ℂ) := by
    rw [hg_eq x₁]
    have h0 : ω 0 0 * x₁ 0 = 2 * Real.pi * (n : ℝ) := by simp [ω, x₁]; ring
    have h1 : ω 1 0 * x₁ 0 = 2 * Real.pi * (n : ℝ) + Real.pi := by simp [ω, x₁]; ring
    rw [h0, h1, exp_I_two_pi_mul_nat n, exp_I_two_pi_mul_nat_add_pi n]
    push_cast; ring
  have hg₂ : g x₂ =
      ((e / 2 : ℝ) : ℂ) *
        (1 + Complex.exp (Complex.I * ((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ))) := by
    rw [hg_eq x₂]
    have h0 : ω 0 0 * x₂ 0 = 2 * Real.pi * (n : ℝ) + Real.pi := by
      simp [ω, x₂]; field_simp [hn_ne]; ring
    have h1 : ω 1 0 * x₂ 0 =
        2 * Real.pi * ((n + 1 : ℕ) : ℝ) + Real.pi / (2 * (n : ℝ)) := by
      simp [ω, x₂]; field_simp [hn_ne]; ring
    have hexp1 : Complex.exp (Complex.I * ((ω 1 0 * x₂ 0 : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ)) := by
      rw [h1, Complex.ofReal_add, mul_add, Complex.exp_add, exp_I_two_pi_mul_nat (n + 1), one_mul]
    rw [h0, exp_I_two_pi_mul_nat_add_pi n, hexp1]
    push_cast; ring
  have hdiff_re : (g x₂ - g x₁).re = (e / 2) * (3 + Real.cos (Real.pi / (2 * (n : ℝ)))) := by
    have hdiff : g x₂ - g x₁ =
        ((e / 2 : ℝ) : ℂ) *
          (3 + Complex.exp (Complex.I * ((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ))) := by
      rw [hg₂, hg₁]; push_cast; ring
    have hexp_re :
        (Complex.exp (Complex.I * ((Real.pi / (2 * (n : ℝ)) : ℝ) : ℂ))).re =
          Real.cos (Real.pi / (2 * (n : ℝ))) := by
      let θ : ℝ := Real.pi / (2 * (n : ℝ))
      change (Complex.exp (Complex.I * (θ : ℂ))).re = Real.cos θ
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im]
      ring
    rw [hdiff, Complex.re_ofReal_mul, Complex.add_re, Complex.re_ofNat, hexp_re]
  have hnorm_lb : e ≤ ‖g x₂ - g x₁‖ := by
    have hcos : -1 ≤ Real.cos (Real.pi / (2 * (n : ℝ))) := Real.neg_one_le_cos _
    have h3 : (2 : ℝ) ≤ 3 + Real.cos (Real.pi / (2 * (n : ℝ))) := by linarith
    have hre_lb : e ≤ (g x₂ - g x₁).re := by
      rw [hdiff_re]
      nlinarith
    exact hre_lb.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hdist : euclidVecNorm (x₂ - x₁) = 1 / (4 * (n : ℝ)) := by
    have hsub : x₂ - x₁ = fun _ ↦ 1 / (4 * (n : ℝ)) := by ext i; simp [x₁, x₂]
    rw [hsub, euclidVecNorm_def, euclidVecNormSq_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.sqrt_sq_eq_abs]
    rw [abs_of_pos (by positivity)]
  have hlip := h ω x₂ hx₂ x₁ hx₁
  change ‖g x₂ - g x₁‖ ≤ L_f * euclidVecNorm (x₂ - x₁) at hlip
  rw [hdist] at hlip
  have hlt : L_f * (1 / (4 * (n : ℝ))) < e := by
    have hmul := mul_lt_mul_of_pos_right hLf_lt (by positivity : 0 < 1 / (4 * (n : ℝ)))
    refine hmul.trans_eq ?_
    field_simp [hn_ne]
  linarith

private lemma not_uniform_isComponentLipschitzOnReal_unit (L_bar : Fin 1 → ℝ) :
    let C : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    ¬ ∀ ω : Fin 1 → Fin 1 → ℝ, IsComponentLipschitzOnReal L_bar (vecRFModel ω C) := by
  intro C h
  let R : ℝ := max 1 (|L_bar 0| * Real.pi) + 1
  have hR_gt_one : 1 < R := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hR_pos : 0 < R := by linarith
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hL_lt : |L_bar 0| * Real.pi < R := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  let ω : Fin 1 → Fin 1 → ℝ := fun _ _ ↦ R
  let u₁ : EuclideanSpace ℂ (Fin 1) := 0
  let u₂ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ ((Real.pi / R : ℝ) : ℂ)
  have hu₁ : ∀ i : Fin 1, (u₁.ofLp i).im = 0 := fun i ↦ by simp [u₁]
  have hu₂ : ∀ i : Fin 1, (u₂.ofLp i).im = 0 := fun i ↦ by simp [u₂]
  have hv₁ : (vecRFModel ω C u₁).ofLp 0 = 1 := by
    simp [vecRFModel_ofLp_apply, C, u₁]
  have hv₂ : (vecRFModel ω C u₂).ofLp 0 = -1 := by
    rw [vecRFModel_ofLp_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, C, one_mul, ω, u₂,
      ← Complex.ofReal_mul]
    rw [mul_div_cancel₀ _ hR_ne, mul_comm Complex.I, Complex.exp_pi_mul_I]
  have hnorm_lhs : ‖(vecRFModel ω C u₁).ofLp 0 - (vecRFModel ω C u₂).ofLp 0‖ = 2 := by
    rw [hv₁, hv₂]
    norm_num
  have hnorm_u : ‖u₁ - u₂‖ = Real.pi / R := by
    have hsub : u₁ - u₂ = WithLp.toLp 2 fun _ : Fin 1 ↦ ((-Real.pi / R : ℝ) : ℂ) := by
      ext i
      simp [u₁, u₂, neg_div]
    rw [hsub, EuclideanSpace.norm_eq]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [Real.sqrt_sq_eq_abs, abs_div, abs_neg, abs_of_nonneg Real.pi_pos.le, abs_of_pos hR_pos]
  have hlip := h ω 0 u₁ u₂ hu₁ hu₂
  rw [hnorm_lhs, hnorm_u] at hlip
  have hlt : L_bar 0 * (Real.pi / R) < 2 := by
    have h1 : L_bar 0 * (Real.pi / R) ≤ |L_bar 0| * (Real.pi / R) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (div_nonneg Real.pi_pos.le hR_pos.le)
    have h2 : |L_bar 0| * (Real.pi / R) = (|L_bar 0| * Real.pi) / R := by ring
    have h3 : (|L_bar 0| * Real.pi) / R < 1 := (div_lt_one hR_pos).mpr hL_lt
    linarith
  linarith

/-- Unbounded Lipschitz counterexample under i.i.d. tensor-product Cauchy random features
(`γ = 1`): no deterministic constant `L_f` makes `f^* - f^\sharp` uniformly `L_f`-Lipschitz on
`D = [0, 1]` over all realizations `ω`, and no deterministic vector `L_bar` makes `vecRFModel ω C`
uniformly component-wise `L_bar`-Lipschitz on `ℝ` over all `ω` (even when
`C = barCoeffMatrix ...` for a `1`-Lipschitz operator). -/
theorem counterexample_cauchy_rf_unbounded_lipschitz :
    let D : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1
    let xs : Fin 2 → Fin 1 → ℝ := ![fun _ ↦ (0 : ℝ), fun _ ↦ 1 / 2]
    let Ω := Fin 2 → Fin 1 → ℝ
    let P : Measure Ω := Measure.pi fun _ : Fin 2 ↦ tensorCauchyMeasure 1 1
    let ωs : Fin 2 → Ω → Fin 1 → ℝ := fun k ω ↦ ω k
    let C : Fin 1 → Fin 1 → ℂ := fun _ _ ↦ 1
    let Ω₁ := Fin 1 → Fin 1 → ℝ
    let P₁ : Measure Ω₁ := Measure.pi fun _ : Fin 1 ↦ tensorCauchyMeasure 1 1
    let ωs₁ : Fin 1 → Ω₁ → Fin 1 → ℝ := fun k ω ↦ ω k
    let G : EuclideanSpace ℂ (Fin 1) → EuclideanSpace ℂ (Fin 1) :=
      fun u ↦ WithLp.toLp 2 fun _ ↦ ((1 + Real.sin ‖u‖ : ℝ) : ℂ)
    let u_train : Fin 1 → EuclideanSpace ℂ (Fin 1) := fun _ ↦ 0
    (∃ f : CauchyFeatureSpec 1 1,
      (∀ x : Fin 1 → ℝ, f x = (laplaceKernel 1 1 x 0 : ℂ)) ∧
      f.fourierDensity = (fun ω ↦ (tensorCauchyPDFReal 1 1 ω : ℂ)) ∧
      IsCompact D ∧ MeasurableSet D ∧ 0 < volume.real D ∧
      (∀ j : Fin 2, xs j ∈ D) ∧
      IsSeparatedPoints (1 / 2) xs ∧
      0 < rhoNormSq 1 1 f.fourierDensity ∧
      iIndepFun ωs P ∧
      (∀ k : Fin 2, HasLaw (ωs k) (tensorCauchyMeasure 1 1) P) ∧
      ∀ L_f : ℝ, ¬ ∀ ω : Ω, IsLipschitzOnSet D L_f
        (fun x ↦ bestRFModel 1 1 f.fourierDensity 1 2 (fun k ↦ ωs k ω) x -
          trainedRFModel (fun k ↦ ωs k ω)
            (minNormInterpolant (randomFeatureMatrix xs (fun k ↦ ωs k ω))
              (fun j ↦ f (xs j))) x)) ∧
    (iIndepFun ωs₁ P₁ ∧
      (∀ k : Fin 1, HasLaw (ωs₁ k) (tensorCauchyMeasure 1 1) P₁) ∧
      IsLipschitzOperator 1 G ∧
      (∀ ω : Ω₁, barCoeffMatrix G id id id u_train (fun k ↦ ωs₁ k ω) = C) ∧
      ∀ L_bar : Fin 1 → ℝ, ¬ ∀ ω : Ω₁,
        IsComponentLipschitzOnReal L_bar (vecRFModel (fun k ↦ ωs₁ k ω) C)) := by
  intro D xs Ω P ωs C Ω₁ P₁ ωs₁ G u_train
  have hD_comp : IsCompact D := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc
  have hD_vol : volume D = 1 := by
    change (Measure.pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))) D = 1
    rw [Measure.pi_pi]
    simp [Real.volume_Icc]
  have hD_pos : 0 < volume.real D := by simp [Measure.real, hD_vol]
  have hxs_mem : ∀ j : Fin 2, xs j ∈ D := fun j i _ ↦ by
    fin_cases j <;> simp [xs]
    norm_num
  have hsep : IsSeparatedPoints (1 / 2) xs := by
    rw [isSeparatedPoints_iff]
    intro j j' hne
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    fin_cases j <;> fin_cases j'
    · exact absurd rfl hne
    · simp only [xs, euclidVecNorm_def, euclidVecNormSq_def, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      norm_num [hsqrt4]
    · simp only [xs, euclidVecNorm_def, euclidVecNormSq_def, Finset.univ_unique,
        Fin.default_eq_zero, Finset.sum_singleton]
      norm_num [hsqrt4]
    · exact absurd rfl hne
  have hind : iIndepFun ωs P := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw : ∀ k : Fin 2, HasLaw (ωs k) (tensorCauchyMeasure 1 1) P := fun k ↦
    (measurePreserving_eval (fun _ : Fin 2 ↦ tensorCauchyMeasure 1 1) k).hasLaw
  have hind₁ : iIndepFun ωs₁ P₁ := iIndepFun_pi fun _ ↦ aemeasurable_id
  have hlaw₁ : ∀ k : Fin 1, HasLaw (ωs₁ k) (tensorCauchyMeasure 1 1) P₁ := fun k ↦
    (measurePreserving_eval (fun _ : Fin 1 ↦ tensorCauchyMeasure 1 1) k).hasLaw
  have hG_lip : IsLipschitzOperator 1 G := fun u₁ u₂ ↦ by
    have hsub : G u₁ - G u₂ =
        WithLp.toLp 2 fun _ : Fin 1 ↦ ((Real.sin ‖u₁‖ - Real.sin ‖u₂‖ : ℝ) : ℂ) := by
      ext i
      simp [G]
    rw [hsub, EuclideanSpace.norm_eq, one_mul]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
    have hsin := Real.lipschitzWith_sin.dist_le_mul ‖u₁‖ ‖u₂‖
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hsin
    exact hsin.trans (abs_norm_sub_norm_le u₁ u₂)
  have hbar : ∀ ω : Ω₁, barCoeffMatrix G id id id u_train (fun k ↦ ωs₁ k ω) = C := fun ω ↦ by
    ext j k
    fin_cases j; fin_cases k
    rw [barCoeffMatrix_apply]
    have hmat : complexFeatureMatrix (fun ℓ i ↦ (id (u_train ℓ)).ofLp i) (fun k ↦ ωs₁ k ω) =
        (1 : Matrix (Fin 1) (Fin 1) ℂ) := by
      ext r c
      fin_cases r; fin_cases c
      simp [complexFeatureMatrix_apply, u_train]
    have hmp : moorePenroseMatrix (1 : Matrix (Fin 1) (Fin 1) ℂ) = 1 := by
      rw [moorePenroseMatrix_def]
      simp
    rw [hmat, hmp, Matrix.one_mulVec]
    simp [reducedOperatorMap_apply, G, u_train, C]
  refine ⟨⟨laplaceOriginSpec1, fun _ ↦ rfl, rfl, hD_comp, hD_meas, hD_pos, hxs_mem, hsep,
      by rw [rhoNormSq_laplaceOriginSpec1]; norm_num, hind, hlaw, fun L_f ↦ ?_⟩,
    hind₁, hlaw₁, hG_lip, hbar, fun L_bar ↦ ?_⟩
  · dsimp only [ωs]
    exact not_uniform_isLipschitzOnSet_laplaceOriginSpec1 L_f
  · dsimp only [ωs₁]
    exact not_uniform_isComponentLipschitzOnReal_unit L_bar

end Papers.arxiv_2503_00300
