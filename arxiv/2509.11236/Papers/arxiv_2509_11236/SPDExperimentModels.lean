
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Sahinoglu, Shahin Shahrampour, "Online
   Optimization on Hadamard Manifolds: Curvature Independent Regret Bounds on Horospherically
   Convex Objectives", arXiv:2509.11236, https://arxiv.org/abs/2509.11236. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11236.SPDFrechet
public import Papers.arxiv_2509_11236.SPDManifold
public import Papers.arxiv_2509_11236.SPDTyler

/-!
# SPD Manifold Experiment Models and Joint Non-Vacuity Witness

Umbrella module re-exporting Section IV of Sahinoglu–Shahrampour (`arXiv:2509.11236v1`) under
standard Lean axioms:

* `Papers.arxiv_2509_11236.SPDManifold`: `SPDMatrix`, `spdExp`, `spdLog`, geodesics, and
  isometric rays on `Matrix.PosDefMatrix`.
* `Papers.arxiv_2509_11236.SPDTyler`: Online Tyler's `M`-estimator loss, gradients,
  `1`-Lipschitzness, Busemann ray identity (`busemannRay_tylerRGrad_eq`), and ROGD update
  (`tyler_rogd_update`).
* `Papers.arxiv_2509_11236.SPDFrechet`: Online Fréchet mean loss, directional derivative
  (`hasDerivAt_frechetMeanLoss_spdExp`), `1`-strong `h-convexity`
  (`frechetMeanLoss_stronglyHConvex_eq`), and geodesic ROGD update (`frechetMean_rogd_update`).
* `spd_experiment_fin2_witness`: concrete non-vacuity check on `SPDMatrix 2` with non-commuting
  matrices, jointly instantiating the Tyler `M`-estimator and Fréchet mean theorems.
-/

public section

noncomputable section

open Matrix

namespace Papers.arxiv_2509_11236

section Witness

private lemma fin2NonDiagPosDef_posDef :
    (Matrix.of ![![(1 : ℝ), 1], ![1, 2]]).PosDef := by
  let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hB_det : IsUnit B.det := by
    rw [Matrix.det_fin_two]
    norm_num [B]
  have hB_unit : IsUnit B := (Matrix.isUnit_iff_isUnit_det B).mpr hB_det
  have h := Matrix.PosDef.one.conjTranspose_mul_mul_same
    (Matrix.mulVec_injective_of_isUnit hB_unit)
  have hmat : Bᴴ * (1 : Matrix (Fin 2) (Fin 2) ℝ) * B =
      Matrix.of ![![(1 : ℝ), 1], ![1, 2]] := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  rwa [hmat] at h

/-- Concrete non-degenerate `SPDMatrix 2` witness with non-commuting SPD matrices, jointly
instantiating the Tyler `M`-estimator and Online Fréchet mean theorems (`numerical.tex:31-62`). -/
theorem spd_experiment_fin2_witness :
    ∃ (X Y Z : SPDMatrix 2) (a : Fin 2 → ℝ),
      a ≠ 0 ∧
      (X : Matrix (Fin 2) (Fin 2) ℝ) * (Y : Matrix (Fin 2) (Fin 2) ℝ) ≠
        (Y : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ) ∧
      tylerLoss a X = Real.log (9 / 2) ∧
      Metric.busemannRay
          (fun t : ℝ ↦ spdExp X (t • (-tylerRGrad a X)) ((tylerRGrad_isSymm a X).neg.smul t))
          Y = tylerLoss a Y - tylerLoss a X ∧
      (spdExp X (-(1 : ℝ) • tylerRGrad a X) ((tylerRGrad_isSymm a X).smul (-1)) :
          Matrix (Fin 2) (Fin 2) ℝ) =
        (X.sqrt : Matrix (Fin 2) (Fin 2) ℝ) *
          NormedSpace.exp ((1 / tylerQuadForm a X) •
            ((X.invSqrt : Matrix (Fin 2) (Fin 2) ℝ) * Matrix.vecMulVec a a *
              (X.invSqrt : Matrix (Fin 2) (Fin 2) ℝ))) *
          (X.sqrt : Matrix (Fin 2) (Fin 2) ℝ) ∧
      HasDerivAt (fun t : ℝ ↦ frechetMeanLoss Y (spdExp X (t • (Y : Matrix (Fin 2) (Fin 2) ℝ))
          (Matrix.IsSymm.smul (transpose_coe_posDef Y) t)))
        (PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) (Y : Matrix (Fin 2) (Fin 2) ℝ)) 0 ∧
      (-(1 / 2 : ℝ) * PosDefMatrix.traceMetric X (frechetMeanRGrad X Y) (frechetMeanRGrad X Y) +
          (1 / 2 : ℝ) * dist (spdExp X (-(frechetMeanRGrad X Y))
            (frechetMeanRGrad_isSymm X Y).neg) Z ^ 2 =
        frechetMeanLoss Y Z - frechetMeanLoss Y X) ∧
      spdExp X (-(1 / 2 : ℝ) • frechetMeanRGrad X Y)
          ((frechetMeanRGrad_isSymm X Y).smul (-(1 / 2))) =
        PosDefMatrix.geodesic X Y (1 / 2) := by
  let X : SPDMatrix 2 := ⟨Matrix.diagonal ![2, 1], Matrix.PosDef.diagonal fun i ↦ by
    fin_cases i <;> norm_num⟩
  let Y : SPDMatrix 2 := ⟨Matrix.of ![![(1 : ℝ), 1], ![1, 2]], fin2NonDiagPosDef_posDef⟩
  let a : Fin 2 → ℝ := ![1, 2]
  have ha : a ≠ 0 := fun h ↦ by simpa [a] using congr_fun h 0
  have hnc : (X : Matrix (Fin 2) (Fin 2) ℝ) * (Y : Matrix (Fin 2) (Fin 2) ℝ) ≠
      (Y : Matrix (Fin 2) (Fin 2) ℝ) * (X : Matrix (Fin 2) (Fin 2) ℝ) := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [X, Y, Matrix.mul_apply, Fin.sum_univ_two] at h01
  have hX_inv : (X : Matrix (Fin 2) (Fin 2) ℝ)⁻¹ = Matrix.diagonal ![(1 / 2 : ℝ), 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [X]
  have hloss : tylerLoss a X = Real.log (9 / 2) := by
    rw [tylerLoss_def, tylerQuadForm_def, hX_inv]
    simp [a, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    norm_num
  exact ⟨X, Y, 1, a, ha, hnc, hloss, busemannRay_tylerRGrad_eq ha X Y,
    tyler_rogd_update a X 1, hasDerivAt_frechetMeanLoss_spdExp X Y (transpose_coe_posDef Y),
    frechetMeanLoss_stronglyHConvex_eq X Y 1, frechetMean_rogd_update X Y (1 / 2)⟩

end Witness

end Papers.arxiv_2509_11236
