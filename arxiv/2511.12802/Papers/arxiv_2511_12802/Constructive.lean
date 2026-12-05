module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John M. Mango and Ronald Katende, "Preserving Extreme Singular Values with One Oblivious Sketch",
arXiv:2511.12802 (v1), https://arxiv.org/abs/2511.12802v1, arXiv math.NA (2025). Original paper
copyright (c) 2025 John M. Mango, Ronald Katende, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (CC BY 4.0 Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.Balancing
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.CountSketchOSE
public import PaperLib.NumericalAnalysis.LinearAlgebra.ObliviousSketch.GaussianOSE

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Constructive Geometric Balancing Sketch (Theorem 1)

This module formalizes Section 2.1 (Constructive Route, Theorem 1) of John M. Mango and
Ronald Katende, *Preserving Extreme Singular Values with One Oblivious Sketch*
(`arXiv:2511.12802v1`), unconditionally under standard Lean axioms:

1. **General OSE Balancing (`Papers.arxiv_2511_12802.thm1_constructive_balanced_of_ose`,
   `Papers.arxiv_2511_12802.thm1_constructive_balanced_arbitrary_svd`,
   `Papers.arxiv_2511_12802.thm1_constructive_balanced_arbitrary_svd_of_ose`)**:
   For `A : Matrix (Fin m) (Fin n) ℝ` of rank `r ≥ 1` with `A.rankCondNumber ≤ κ₀` (`κ₀ ≥ 1`),
   `ε ∈ (0, 1 / 4)`, `δ ∈ (0, 1 / 10)`, and any `(r, ε, δ)`-oblivious subspace embedding `μ`, with
   `μ`-probability at least `1 - δ` over `Φ`, the balanced sketch `S = W * Φ` (both for any
   ordered rank-`r` compact SVD `D_B` of `B = Φ * A` and canonically for `B.balancingMatrix * Φ`)
   achieves:
   - constant-factor singular-value bounds
     `((1 - ε) / κ₀) * σ_i(A) ≤ σ_i(S * A) ≤ (1 + ε) * κ₀ * σ_i(A)` for all `i : Fin r`;
   - perfect sketch conditioning `(S * A).rank = r` and `(S * A).rankCondNumber = 1`;
   - structured perturbation stability under `E = D_A.U * Δ * D_A.Vᵀ` (`‖Δ‖ ≤ η * σ_min^+(A)`,
     `η ∈ (0, 1)`) with Lipschitz constant `L = ((1 + ε) ^ 2 / (1 - ε)) * κ₀`.
2. **Unconditional Gaussian and CountSketch Instantiations
   (`Papers.arxiv_2511_12802.thm1_constructive_balanced_gaussian`,
   `Papers.arxiv_2511_12802.thm1_constructive_balanced_countSketch`)**:
   Instantiates constructive geometric balancing unconditionally with
   `Matrix.scaledGaussianMatrixMeasure s m` whenever `s ≥ 96 * ε⁻¹ ^ 2 * r * log (r / δ)`, and
   with the genuinely 1-sparse `Matrix.countSketchMatrixMeasure s m hs_pos` whenever
   `s ≥ 2 * r ^ 2 / (ε ^ 2 * δ)`.
3. **Joint Non-Vacuity Witnesses (`Papers.arxiv_2511_12802.thm1_constructive_balanced_witness`,
   `Papers.arxiv_2511_12802.thm1_constructive_balanced_joint_witness`)**:
   Demonstrates joint satisfiability on concrete non-degenerate matrices
   `A : Matrix (Fin 3) (Fin 2) ℝ` (`rank = 2`, `rankCondNumber = 3`) with a compact SVD `D_A`,
   nonzero perturbation `Δ` and `E = D_A.U * Δ * D_A.Vᵀ ≠ 0`, deterministic Weyl perturbation
   stability, and probability lower bounds `1 - 1 / 100 ≤ ...` for both
   `Matrix.scaledGaussianMatrixMeasure 25000 3` and
   `Matrix.countSketchMatrixMeasure 25000 3 (by decide)`.

## Main declarations

- `Papers.arxiv_2511_12802.thm1_constructive_balanced_of_ose`
- `Papers.arxiv_2511_12802.thm1_constructive_balanced_arbitrary_svd`
- `Papers.arxiv_2511_12802.thm1_constructive_balanced_arbitrary_svd_of_ose`
- `Papers.arxiv_2511_12802.thm1_constructive_balanced_gaussian`
- `Papers.arxiv_2511_12802.thm1_constructive_balanced_countSketch`
- `Papers.arxiv_2511_12802.thm1_constructive_balanced_witness`
- `Papers.arxiv_2511_12802.thm1_constructive_balanced_joint_witness`

## Source correspondence

- `preprint.tex` (`arXiv:2511.12802v1`), Section 2.1:
  - Theorem 1 (`\label{thm:constructive-balanced-final}`, lines 162–331):
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_of_ose`,
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_arbitrary_svd`,
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_arbitrary_svd_of_ose`,
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_gaussian`,
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_countSketch`,
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_witness`,
    `Papers.arxiv_2511_12802.thm1_constructive_balanced_joint_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_12802

open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

section TheoremOne

/-- **Constructive Geometric Balancing (canonical SVD)**: for `1 ≤ r`,
`A : Matrix (Fin m) (Fin n) ℝ` of rank `r` with `A.rankCondNumber ≤ κ₀` (`1 ≤ κ₀`), and any
`(r, ε, δ)`-oblivious subspace embedding `μ` on `Matrix (Fin s) (Fin m) ℝ`, with `μ`-probability
at least `1 - δ` over `Φ`, the canonical balanced sketch `S := (Φ * A).balancingMatrix * Φ`
preserves rank `r`, enforces `(S * A).rankCondNumber = 1`, controls all `r` nonzero singular values
of `S * A` within `[((1 - ε) / κ₀), (1 + ε) * κ₀]`, and is stable under structured perturbations
`E = D_A.U * Δ * D_A.Vᵀ` with `‖Δ‖ ≤ η * σ_min^+(A)` (`0 ≤ η`). -/
theorem thm1_constructive_balanced_of_ose {s m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    1 - δ ≤ μ.real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (∀ i : Fin r,
          ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
        (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
          ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
            ‖Δ‖ ≤ η * A.minPosSingularValue →
            let E := D_A.U * Δ * D_A.Vᵀ
            ∀ i : ℕ,
              |(S * (A + E)).toEuclideanLin.singularValues i -
                (S * A).toEuclideanLin.singularValues i| ≤
                (((1 + ε) ^ 2 / (1 - ε)) * κ₀) * η * A.minPosSingularValue)} := by
  have := hμ.isProbabilityMeasure
  refine (hμ.prob_balancing_spectral_and_perturbation hr hAr hκ₀ hcond).trans
    (measureReal_mono fun Φ hΦ ↦ ?_)
  rcases hΦ with ⟨h1, h2, h3, h4⟩
  refine ⟨h1, h2, h3, fun D_A hDA η hη Δ hΔ i ↦ ?_⟩
  simpa only [mul_assoc] using h4 D_A hDA η hη Δ hΔ i

/-- **Constructive Geometric Balancing (arbitrary thin SVD `D_B`)**: matches the explicit
formula `W = \tilde{U} \Lambda \tilde{U}ᵀ + (I_s - \tilde{U} \tilde{U}ᵀ)` for any nonincreasing
rank-`r` compact SVD `D_B` of `B = Φ * A` whenever `Φ` is an `ε`-norm subspace embedding for
`range(A)`. -/
theorem thm1_constructive_balanced_arbitrary_svd {s m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {Φ : Matrix (Fin s) (Fin m) ℝ} {ε : ℝ}
    (hΦ : Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) ε)
    {D_B : CompactSVD s n r} (hDB : D_B.IsCompactSVD (Φ * A)) (hDB_anti : Antitone D_B.s) :
    let S := D_B.balancingLeftMatrix * Φ
    (S * A).rank = r ∧
      (S * A).rankCondNumber = 1 ∧
      (∀ i : Fin r,
        ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
            (S * A).toEuclideanLin.singularValues i ∧
          (S * A).toEuclideanLin.singularValues i ≤
            (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
      (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
        ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
          ‖Δ‖ ≤ η * A.minPosSingularValue →
          let E := D_A.U * Δ * D_A.Vᵀ
          ∀ i : ℕ,
            |(S * (A + E)).toEuclideanLin.singularValues i -
              (S * A).toEuclideanLin.singularValues i| ≤
              (((1 + ε) ^ 2 / (1 - ε)) * κ₀) * η * A.minPosSingularValue) := by
  have h := hDB.balancing_spectral_and_perturbation hr hAr hκ₀ hcond hΦ hDB_anti
  refine ⟨h.1, h.2.1, h.2.2.1, fun D_A hDA η hη Δ hΔ i ↦ ?_⟩
  simpa only [mul_assoc] using h.2.2.2 D_A hDA η hη Δ hΔ i

/-- **Probabilistic Constructive Geometric Balancing (arbitrary thin SVD `D_B`)**: for any
`(r, ε, δ)`-oblivious subspace embedding `μ`, with `μ`-probability at least `1 - δ` over `Φ`,
every antitone rank-`r` compact SVD `D_B` of `Φ * A` gives a balanced sketch
`S = D_B.balancingLeftMatrix * Φ` satisfying the full spectral sandwich, perfect conditioning, and
structured perturbation stability. -/
theorem thm1_constructive_balanced_arbitrary_svd_of_ose {s m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} {μ : Measure (Matrix (Fin s) (Fin m) ℝ)}
    (hμ : IsObliviousSubspaceEmbedding μ r ε δ) :
    1 - δ ≤ μ.real {Φ : Matrix (Fin s) (Fin m) ℝ |
      ∀ (D_B : CompactSVD s n r), D_B.IsCompactSVD (Φ * A) → Antitone D_B.s →
        let S := D_B.balancingLeftMatrix * Φ
        (S * A).rank = r ∧
          (S * A).rankCondNumber = 1 ∧
          (∀ i : Fin r,
            ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
                (S * A).toEuclideanLin.singularValues i ∧
              (S * A).toEuclideanLin.singularValues i ≤
                (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
          (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
            ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
              ‖Δ‖ ≤ η * A.minPosSingularValue →
              let E := D_A.U * Δ * D_A.Vᵀ
              ∀ i : ℕ,
                |(S * (A + E)).toEuclideanLin.singularValues i -
                  (S * A).toEuclideanLin.singularValues i| ≤
                  (((1 + ε) ^ 2 / (1 - ε)) * κ₀) * η * A.minPosSingularValue)} := by
  have := hμ.isProbabilityMeasure
  have hrankW : Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = r := by
    rw [← Matrix.rank_eq_finrank_range_toEuclideanLin A, hAr]
  refine (hμ.prob_subspace_ge hrankW).trans (measureReal_mono fun Φ hΦ D_B hDB hDB_anti ↦ ?_)
  exact thm1_constructive_balanced_arbitrary_svd hr hAr hκ₀ hcond hΦ hDB hDB_anti

/-- **Unconditional Gaussian Instantiation of Constructive Geometric Balancing**: for `1 ≤ r`,
`0 < ε < 1 / 4`, `0 < δ < 1 / 10`, and `s ≥ 96 * ε⁻¹ ^ 2 * r * log (r / δ)`, the balanced scaled
Gaussian sketch achieves constant-factor singular-value bounds, `(S * A).rankCondNumber = 1`, and
structured perturbation stability with probability at least `1 - δ`. -/
theorem thm1_constructive_balanced_gaussian {s m n r : ℕ} (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hs : 96 * ε⁻¹ ^ 2 * (r : ℝ) * Real.log ((r : ℝ) / δ) ≤ (s : ℝ)) :
    1 - δ ≤ (scaledGaussianMatrixMeasure s m).real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (∀ i : Fin r,
          ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
        (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
          ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
            ‖Δ‖ ≤ η * A.minPosSingularValue →
            let E := D_A.U * Δ * D_A.Vᵀ
            ∀ i : ℕ,
              |(S * (A + E)).toEuclideanLin.singularValues i -
                (S * A).toEuclideanLin.singularValues i| ≤
                (((1 + ε) ^ 2 / (1 - ε)) * κ₀) * η * A.minPosSingularValue)} :=
  thm1_constructive_balanced_of_ose hr hAr hκ₀ hcond
    (isObliviousSubspaceEmbedding_scaledGaussianMatrixMeasure hr hε0
      (hε1.trans (by norm_num)) hδ0 hδ1 hs)

/-- **Unconditional CountSketch Instantiation of Constructive Geometric Balancing**: for `0 < s`,
`1 ≤ r`, `0 < ε < 1 / 4`, `0 < δ < 1 / 10`, and `2 * r ^ 2 / (ε ^ 2 * δ) ≤ s`, the balanced
1-sparse CountSketch achieves constant-factor singular-value bounds, `(S * A).rankCondNumber = 1`,
and structured perturbation stability with probability at least `1 - δ`. -/
theorem thm1_constructive_balanced_countSketch {s m n r : ℕ} (hs_pos : 0 < s) (hr : 1 ≤ r)
    {A : Matrix (Fin m) (Fin n) ℝ} (hAr : A.rank = r) {κ₀ : ℝ} (hκ₀ : 1 ≤ κ₀)
    (hcond : A.rankCondNumber ≤ κ₀) {ε δ : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 10)
    (hs : 2 * (r : ℝ) ^ 2 / (ε ^ 2 * δ) ≤ (s : ℝ)) :
    1 - δ ≤ (countSketchMatrixMeasure s m hs_pos).real {Φ : Matrix (Fin s) (Fin m) ℝ |
      let B := Φ * A
      let S := B.balancingMatrix * Φ
      (S * A).rank = r ∧
        (S * A).rankCondNumber = 1 ∧
        (∀ i : Fin r,
          ((1 - ε) / κ₀) * A.toEuclideanLin.singularValues i ≤
              (S * A).toEuclideanLin.singularValues i ∧
            (S * A).toEuclideanLin.singularValues i ≤
              (1 + ε) * κ₀ * A.toEuclideanLin.singularValues i) ∧
        (∀ (D_A : CompactSVD m n r), D_A.IsCompactSVD A →
          ∀ (η : ℝ), 0 ≤ η → ∀ (Δ : Matrix (Fin r) (Fin r) ℝ),
            ‖Δ‖ ≤ η * A.minPosSingularValue →
            let E := D_A.U * Δ * D_A.Vᵀ
            ∀ i : ℕ,
              |(S * (A + E)).toEuclideanLin.singularValues i -
                (S * A).toEuclideanLin.singularValues i| ≤
                (((1 + ε) ^ 2 / (1 - ε)) * κ₀) * η * A.minPosSingularValue)} :=
  thm1_constructive_balanced_of_ose hr hAr hκ₀ hcond
    (PaperLib.Matrix.isObliviousSubspaceEmbedding_countSketchMatrixMeasure hs_pos hε0
      (hε1.trans (by norm_num)) hδ0 (by linarith) hs)

end TheoremOne

section Witness

private lemma exists_fin_three_two_perturbation_data :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Φ : Matrix (Fin 2) (Fin 3) ℝ)
      (D_A : CompactSVD 3 2 2) (Δ : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 2 ∧
      A.rankCondNumber = 3 ∧
      Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) (1 / 8) ∧
      D_A.IsCompactSVD A ∧
      Δ ≠ 0 ∧
      D_A.U * Δ * D_A.Vᵀ ≠ 0 ∧
      ‖Δ‖ ≤ (1 / 4) * A.minPosSingularValue ∧
      let S := (Φ * A).balancingMatrix * Φ
      (S * A).rank = 2 ∧
      (S * A).rankCondNumber = 1 := by
  obtain ⟨A, Φ, hAr, hAcond, hΦ, hSrank, hScond⟩ :=
    exists_balancing_spectral_and_perturbation_fin_three_two
  have hAle : A.rank ≤ min 3 2 := by rw [hAr]; norm_num
  let D_raw := (canonicalThinSVD A).prefixCols hAle
  have hDraw := (isOrderedThinSVD_canonicalThinSVD A).isCompactSVD_prefixCols_rank hAle
  let D_A : CompactSVD 3 2 2 := D_raw.castRank hAr
  have hDA : D_A.IsCompactSVD A := hDraw.1.castRank hAr
  let Δ : Matrix (Fin 2) (Fin 2) ℝ := ((1 / 4 : ℝ) * A.minPosSingularValue) • 1
  have hAne : A ≠ 0 := by
    intro h0
    rw [h0, Matrix.rank_zero] at hAr
    norm_num at hAr
  have hmin_pos : 0 < A.minPosSingularValue := minPosSingularValue_pos_iff.mpr hAne
  have hΔ_ne : Δ ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0
    simp only [Δ, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    linarith
  have hE_ne : D_A.U * Δ * D_A.Vᵀ ≠ 0 := by
    intro hE0
    have hU : D_A.Uᵀ * D_A.U = 1 := isOrthonormalCols_iff.mp hDA.1
    have hV : D_A.Vᵀ * D_A.V = 1 := isOrthonormalCols_iff.mp hDA.2.1
    have hrec : D_A.Uᵀ * (D_A.U * Δ * D_A.Vᵀ) * D_A.V = Δ := by
      calc D_A.Uᵀ * (D_A.U * Δ * D_A.Vᵀ) * D_A.V
          = (D_A.Uᵀ * D_A.U) * Δ * (D_A.Vᵀ * D_A.V) := by simp only [Matrix.mul_assoc]
        _ = Δ := by rw [hU, hV, Matrix.one_mul, Matrix.mul_one]
    rw [hE0, Matrix.mul_zero, Matrix.zero_mul] at hrec
    exact hΔ_ne hrec.symm
  have hΔ_norm : ‖Δ‖ ≤ (1 / 4) * A.minPosSingularValue := by
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hc : 0 ≤ (1 / 4 : ℝ) * A.minPosSingularValue := by positivity
    rw [show Δ = ((1 / 4 : ℝ) * A.minPosSingularValue) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_of_le_one_right hc h1
  exact ⟨A, Φ, D_A, Δ, hAr, hAcond, hΦ, hDA, hΔ_ne, hE_ne, hΔ_norm, hSrank, hScond⟩

/-- Joint intended-domain non-vacuity witness for constructive geometric balancing: concrete
non-degenerate matrices `A : Matrix (Fin 3) (Fin 2) ℝ` (`rank = 2`, `rankCondNumber = 3`) and
`Φ : Matrix (Fin 2) (Fin 3) ℝ` with a compact SVD `D_A`, nonzero perturbation `Δ` and
`E = D_A.U * Δ * D_A.Vᵀ ≠ 0`, and the Weyl perturbation bound, alongside an unconditional Gaussian
OSE distribution at `m = 2, r = 1, s = 11000, ε = 1 / 4, δ = 1 / 100`. -/
theorem thm1_constructive_balanced_witness :
    (∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (Φ : Matrix (Fin 2) (Fin 3) ℝ)
      (D_A : CompactSVD 3 2 2) (Δ : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 2 ∧
      A.rankCondNumber = 3 ∧
      Φ.IsNormSubspaceEmbedding (LinearMap.range A.toEuclideanLin) (1 / 8) ∧
      D_A.IsCompactSVD A ∧
      Δ ≠ 0 ∧
      D_A.U * Δ * D_A.Vᵀ ≠ 0 ∧
      ‖Δ‖ ≤ (1 / 4) * A.minPosSingularValue ∧
      let S := (Φ * A).balancingMatrix * Φ
      (S * A).rank = 2 ∧
      (S * A).rankCondNumber = 1 ∧
      ∀ i : ℕ,
        |(S * (A + D_A.U * Δ * D_A.Vᵀ)).toEuclideanLin.singularValues i -
          (S * A).toEuclideanLin.singularValues i| ≤
          (((1 + (1 / 8 : ℝ)) ^ 2 / (1 - (1 / 8 : ℝ))) * 3) * (1 / 4) * A.minPosSingularValue) ∧
    IsObliviousSubspaceEmbedding (scaledGaussianMatrixMeasure 11000 2) 1 (1 / 4) (1 / 100) := by
  obtain ⟨A, Φ, D_A, Δ, hAr, hAcond, hΦ, hDA, hΔ_ne, hE_ne, hΔ_norm, hSrank, hScond⟩ :=
    exists_fin_three_two_perturbation_data
  have hbal := hΦ.balancing_spectral_and_perturbation (by omega) hAr (by norm_num : (1 : ℝ) ≤ 3)
    hAcond.le
  have hpert := hbal.2.2.2 D_A hDA (1 / 4) (by norm_num) Δ hΔ_norm
  refine ⟨⟨A, Φ, D_A, Δ, hAr, hAcond, hΦ, hDA, hΔ_ne, hE_ne, hΔ_norm, hSrank, hScond,
    fun i ↦ ?_⟩, exists_scaledGaussian_obliviousSubspaceEmbedding_witness⟩
  simpa only [mul_assoc] using hpert i

/-- Concrete joint probabilistic non-vacuity witness for Theorem 1: on
`A : Matrix (Fin 3) (Fin 2) ℝ` with `A.rank = 2`, `A.rankCondNumber = 3`, a compact SVD `D_A`,
and nonzero perturbation `Δ` with `D_A.U * Δ * D_A.Vᵀ ≠ 0` and
`‖Δ‖ ≤ (1 / 4) * A.minPosSingularValue`, BOTH `Matrix.scaledGaussianMatrixMeasure 25000 3` and
`Matrix.countSketchMatrixMeasure 25000 3 (by decide)` achieve probability at least `1 - 1 / 100`
for the full balanced-sketch spectral and perturbation stability event at `ε = 2 / 9`. -/
theorem thm1_constructive_balanced_joint_witness :
    ∃ (A : Matrix (Fin 3) (Fin 2) ℝ) (D_A : CompactSVD 3 2 2) (Δ : Matrix (Fin 2) (Fin 2) ℝ),
      A.rank = 2 ∧
      A.rankCondNumber = 3 ∧
      D_A.IsCompactSVD A ∧
      Δ ≠ 0 ∧
      D_A.U * Δ * D_A.Vᵀ ≠ 0 ∧
      ‖Δ‖ ≤ (1 / 4) * A.minPosSingularValue ∧
      (1 - (1 / 100 : ℝ) ≤
        (scaledGaussianMatrixMeasure 25000 3).real {Φ : Matrix (Fin 25000) (Fin 3) ℝ |
          let B := Φ * A
          let S := B.balancingMatrix * Φ
          (S * A).rank = 2 ∧
            (S * A).rankCondNumber = 1 ∧
            (∀ i : Fin 2,
              ((1 - (2 / 9 : ℝ)) / 3) * A.toEuclideanLin.singularValues i ≤
                  (S * A).toEuclideanLin.singularValues i ∧
                (S * A).toEuclideanLin.singularValues i ≤
                  (1 + (2 / 9 : ℝ)) * 3 * A.toEuclideanLin.singularValues i) ∧
            (∀ (D_A' : CompactSVD 3 2 2), D_A'.IsCompactSVD A →
              ∀ (η : ℝ), 0 ≤ η → ∀ (Δ' : Matrix (Fin 2) (Fin 2) ℝ),
                ‖Δ'‖ ≤ η * A.minPosSingularValue →
                let E := D_A'.U * Δ' * D_A'.Vᵀ
                ∀ i : ℕ,
                  |(S * (A + E)).toEuclideanLin.singularValues i -
                    (S * A).toEuclideanLin.singularValues i| ≤
                    (((1 + (2 / 9 : ℝ)) ^ 2 / (1 - (2 / 9 : ℝ))) * 3) *
                      η * A.minPosSingularValue)}) ∧
      (1 - (1 / 100 : ℝ) ≤
        (countSketchMatrixMeasure 25000 3 (by decide)).real
          {Φ : Matrix (Fin 25000) (Fin 3) ℝ |
            let B := Φ * A
            let S := B.balancingMatrix * Φ
            (S * A).rank = 2 ∧
              (S * A).rankCondNumber = 1 ∧
              (∀ i : Fin 2,
                ((1 - (2 / 9 : ℝ)) / 3) * A.toEuclideanLin.singularValues i ≤
                    (S * A).toEuclideanLin.singularValues i ∧
                  (S * A).toEuclideanLin.singularValues i ≤
                    (1 + (2 / 9 : ℝ)) * 3 * A.toEuclideanLin.singularValues i) ∧
              (∀ (D_A' : CompactSVD 3 2 2), D_A'.IsCompactSVD A →
                ∀ (η : ℝ), 0 ≤ η → ∀ (Δ' : Matrix (Fin 2) (Fin 2) ℝ),
                  ‖Δ'‖ ≤ η * A.minPosSingularValue →
                  let E := D_A'.U * Δ' * D_A'.Vᵀ
                  ∀ i : ℕ,
                    |(S * (A + E)).toEuclideanLin.singularValues i -
                      (S * A).toEuclideanLin.singularValues i| ≤
                      (((1 + (2 / 9 : ℝ)) ^ 2 / (1 - (2 / 9 : ℝ))) * 3) *
                        η * A.minPosSingularValue)}) := by
  obtain ⟨A, _, D_A, Δ, hAr, hAcond, _, hDA, hΔ_ne, hE_ne, hΔ_norm, _, _⟩ :=
    exists_fin_three_two_perturbation_data
  have hlog : Real.log (((2 : ℕ) : ℝ) / (1 / 100 : ℝ)) < 6 := by
    have hexp : (200 : ℝ) < Real.exp 6 := by
      have h14 : (5 / 4 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 4 : ℝ)]
      have hpow : (5 / 4 : ℝ) ^ (24 : ℕ) ≤ (Real.exp (1 / 4 : ℝ)) ^ (24 : ℕ) := by gcongr
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    have h200 : ((2 : ℕ) : ℝ) / (1 / 100 : ℝ) = 200 := by norm_num
    rw [h200]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hgauss_s :
      96 * (2 / 9 : ℝ)⁻¹ ^ 2 * ((2 : ℕ) : ℝ) * Real.log (((2 : ℕ) : ℝ) / (1 / 100 : ℝ)) ≤
        ((25000 : ℕ) : ℝ) := by
    norm_num
    linarith
  have hgauss := thm1_constructive_balanced_gaussian (s := 25000) (by omega) hAr
    (by norm_num : (1 : ℝ) ≤ 3) hAcond.le (by norm_num : (0 : ℝ) < 2 / 9)
    (by norm_num : (2 / 9 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num : (1 / 100 : ℝ) < 1 / 10) hgauss_s
  have hcs := thm1_constructive_balanced_countSketch (s := 25000) (by decide) (by omega) hAr
    (by norm_num : (1 : ℝ) ≤ 3) hAcond.le (by norm_num : (0 : ℝ) < 2 / 9)
    (by norm_num : (2 / 9 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1 / 100)
    (by norm_num : (1 / 100 : ℝ) < 1 / 10) (by norm_num)
  exact ⟨A, D_A, Δ, hAr, hAcond, hDA, hΔ_ne, hE_ne, hΔ_norm, hgauss, hcs⟩

end Witness

end Papers.arxiv_2511_12802

