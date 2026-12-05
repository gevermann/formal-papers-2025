module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcilio Ferreira dos Santos,
   "Curvature-Weighted Contact Networks: Spectral Reduction and Global Stability in a Markovian
   SIR Model", arXiv:2512.10331, https://arxiv.org/abs/2512.10331. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2512_10331.Model

import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
import PaperLib.LinearAlgebra.Matrix.Substochastic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Analysis.ODE.ScalarComparison
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Curvature-Induced Spectral Reduction, Global DFE Stability, and Geometric Thresholds

Formalization of Sections 2.2, 2.6, 2.9, and 5.2 (`lines 304–352`, `424–450`, `538–666`, and
`1035–1060`) of Marcílio Ferreira dos Santos, *Curvature-Weighted Contact Networks: Spectral
Reduction and Global Stability in a Markovian SIR Model* (`arXiv:2512.10331`,
`elsarticle-template-num.tex`).

## Main declarations

- `Papers.arxiv_2512_10331.exists_right_perronEigenvector`,
  `Papers.arxiv_2512_10331.exists_left_perronEigenvector`: entrywise strictly positive right and
  left Perron eigenvectors of irreducible real matrices.
- `Papers.arxiv_2512_10331.perronRoot_le_of_entrywise_le`,
  `Papers.arxiv_2512_10331.perronRoot_eq_iff_eq_of_isIrreducible_of_entrywise_le`: entrywise
  monotonicity and strict equality criterion for `Matrix.perronRoot`.
- `Papers.arxiv_2512_10331.curvature_spectral_reduction`,
  `Papers.arxiv_2512_10331.curvature_spectral_reduction_eq_iff`,
  `Papers.arxiv_2512_10331.reproductionNumber_le_unweighted`,
  `Papers.arxiv_2512_10331.reproductionNumber_eq_unweighted_iff`,
  `Papers.arxiv_2512_10331.curvature_spectral_reduction_const_counterexample`: curvature-induced
  spectral reduction (Theorem 1 and Theorem 7) and a counterexample showing equality requires
  `W_{ij} = 1` rather than merely constant `W_{ij} ≤ 1`.
- `Papers.arxiv_2512_10331.diseaseFreeEq_isGloballyAsymptoticallyStableOn`: global asymptotic
  stability of the disease-free equilibrium `E₀` on `Ω` when `R₀ < 1` (Theorem 2).
- `Papers.arxiv_2512_10331.meanEdgeCurvature`,
  `Papers.arxiv_2512_10331.geomSuppressionThreshold`,
  `Papers.arxiv_2512_10331.correctedGeomSuppressionThreshold`,
  `Papers.arxiv_2512_10331.geomthreshold_counterexample_star`,
  `Papers.arxiv_2512_10331.geomthreshold_jensen_counterexample`,
  `Papers.arxiv_2512_10331.reproductionNumber_lt_one_of_minCurvature_gt_spectral`,
  `Papers.arxiv_2512_10331.diseaseFreeEq_gas_of_minCurvature_gt_spectral`,
  `Papers.arxiv_2512_10331.GeometricEndemicityThresholdConjecture`: analysis, counterexamples,
  repaired minimum-curvature threshold for Theorem 4, and Conjecture 1.

## Source correspondence

- Section 2.2 (`lines 306–352`) & Section 5.2 (`lines 1035–1048`): `curvature_spectral_reduction`,
  `curvature_spectral_reduction_eq_iff`, `reproductionNumber_le_unweighted`,
  `reproductionNumber_eq_unweighted_iff`, `curvature_spectral_reduction_const_counterexample`.
- Section 2.6 (`lines 426–450`): `diseaseFreeEq_isGloballyAsymptoticallyStableOn`.
- Section 2.9 (`lines 560–658`): `meanEdgeCurvature`, `geomSuppressionThreshold`,
  `correctedGeomSuppressionThreshold`, `geomthreshold_counterexample_star`,
  `geomthreshold_jensen_counterexample`, `reproductionNumber_lt_one_of_minCurvature_gt_spectral`,
  `diseaseFreeEq_gas_of_minCurvature_gt_spectral`.
- Section 5.2 (`lines 1050–1060`): `GeometricEndemicityThresholdConjecture`.

## Formalization notes

- Theorem 1 (Section 2.2, `lines 318–319`) & Theorem 7 (Section 5.2, `lines 1044–1046`): the
  source states equality holds iff `W` is constant on edges; on `K₂` with constant `W_{ij} = 1/2`,
  `λ_max(A ⊙ W) = 1/2 < 1 = λ_max(A)` (`curvature_spectral_reduction_const_counterexample`), and
  equality holds iff `W_{ij} = 1` on all edges (`curvature_spectral_reduction_eq_iff`).
- Theorem 4 (Section 2.9, `lines 570–658`): the source uses average degree `2|E|/n` instead of
  `λ_max(A)` (`max_i d_i(κ) ≤ (2|E|/n) e^{-κ̄}` is reversed, failing on `K_{1,9}` with constant
  curvature `7/10`, `geomthreshold_counterexample_star`) and applies Jensen's inequality in the
  wrong direction to the convex function `x ↦ e^{-x}` (failing on `C₄` with alternating curvatures
  `-10, 12`, `geomthreshold_jensen_counterexample`). Requiring `κ_{ij} > κ^\star_{spec}` on every
  edge yields `R₀ < 1` and global DFE stability (`diseaseFreeEq_gas_of_minCurvature_gt_spectral`).
-/

public section

open Filter Metric Set
open scoped Matrix Topology

namespace Papers.arxiv_2512_10331

/-! ### 1. Perron Eigenvectors and Entrywise Spectral Monotonicity -/

section PerronMonotonicity

/-- Existence of an entrywise strictly positive right Perron eigenvector of an irreducible real
matrix. -/
theorem exists_right_perronEigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ M *ᵥ v = Matrix.perronRoot M • v := by
  obtain ⟨r, v, _, hr, hv, _, hMv, _, _⟩ := Matrix.exists_left_right_perron_eigenvectors hM
  have hper : Matrix.perronRoot M = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hr.le hv hMv
  exact ⟨v, hv, hper ▸ hMv⟩

/-- Existence of an entrywise strictly positive left Perron eigenvector of an irreducible real
matrix. -/
theorem exists_left_perronEigenvector {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ u ᵥ* M = Matrix.perronRoot M • u := by
  obtain ⟨r, v, u, hr, hv, hu, hMv, huM, _⟩ := Matrix.exists_left_right_perron_eigenvectors hM
  have hper : Matrix.perronRoot M = r :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM hr.le hv hMv
  exact ⟨u, hu, hper ▸ huM⟩

/-- Entrywise monotonicity of `Matrix.perronRoot` for nonnegative real matrices (`0 ≤ B ≤ A`). -/
theorem perronRoot_le_of_entrywise_le {ι : Type*} [Fintype ι]
    {B A : Matrix ι ι ℝ} (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) :
    Matrix.perronRoot B ≤ Matrix.perronRoot A := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty, Matrix.perronRoot_eq_zero_of_isEmpty]
  · have hA : ∀ i j, 0 ≤ A i j := fun i j ↦ (hB i j).trans (hBA i j)
    obtain ⟨r, hr, hspecB, v, hv, hv0, hBv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB
    have hperB : Matrix.perronRoot B = r := by
      rw [Matrix.perronRoot_def, hspecB, ENNReal.toReal_ofReal hr]
    have hle : r • v ≤ A *ᵥ v := fun i ↦ by
      rw [← congr_fun hBv i]
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBA i j) (hv j)
    have hspecA := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hA hv hv0 hle
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot A,
      ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg A)] at hspecA
    rwa [hperB]

/-- Strict entrywise monotonicity equality criterion: if `0 ≤ B ≤ A` and `A` is irreducible on a
nonempty finite index set, then `perronRoot B = perronRoot A ↔ B = A`. -/
theorem perronRoot_eq_iff_eq_of_isIrreducible_of_entrywise_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {B A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hB : ∀ i j, 0 ≤ B i j) (hBA : ∀ i j, B i j ≤ A i j) :
    Matrix.perronRoot B = Matrix.perronRoot A ↔ B = A := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by subst h; rfl⟩
  set r := Matrix.perronRoot A
  obtain ⟨v, hv, hAv⟩ := exists_right_perronEigenvector hA
  obtain ⟨rB, hrB, hspecB, y, hy, hy0, hBy⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hB
  have hperB : Matrix.perronRoot B = rB := by
    rw [Matrix.perronRoot_def, hspecB, ENNReal.toReal_ofReal hrB]
  have hrB_eq : rB = r := hperB.symm.trans heq
  have hle : r • y ≤ A *ᵥ y := fun i ↦ by
    have hi : (B *ᵥ y) i = (r • y) i := by rw [← hrB_eq]; exact congr_fun hBy i
    rw [← hi]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hBA i j) (hy j)
  have hAy : A *ᵥ y = r • y := hA.mulVec_eq_smul_of_smul_le_mulVec hv hAv hle
  have hy_pos : ∀ i, 0 < y i := hA.pos_of_mulVec_eq_smul hy hy0 hAy
  ext i j
  have hsum : ∑ k : ι, (A i k - B i k) * y k = 0 := by
    have hiA : (A *ᵥ y) i = r * y i := congr_fun hAy i
    have hiB : (B *ᵥ y) i = r * y i := by rw [← hrB_eq]; exact congr_fun hBy i
    simp only [sub_mul, Finset.sum_sub_distrib]
    change (A *ᵥ y) i - (B *ᵥ y) i = 0; linarith
  have hterm : (A i j - B i j) * y j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      mul_nonneg (sub_nonneg.mpr (hBA i k)) (hy k)).mp hsum j (Finset.mem_univ j)
  have hdiff0 : A i j - B i j = 0 := (mul_eq_zero.mp hterm).resolve_right (hy_pos j).ne'
  linarith

end PerronMonotonicity

/-! ### 2. Curvature-Induced Spectral Reduction (`\ref{thm:spectral-reduction}`) -/

section SpectralReduction

private lemma contactMatrix_le_adjMatrix {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    {W : Matrix V V ℝ} (hW1 : ∀ i j, G.Adj i j → W i j ≤ 1) (i j : V) :
    contactMatrix G W i j ≤ G.adjMatrix ℝ i j := by
  by_cases hij : G.Adj i j <;> simp [hij, hW1 i j]

/-- Curvature-induced spectral reduction (`\ref{thm:spectral-reduction}`,
`\ref{thm:spectralreduction}`): if `0 ≤ W i j ≤ 1` on all edges of `G`, then
`perronRoot (A ⊙ W) ≤ perronRoot A`. -/
theorem curvature_spectral_reduction {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Matrix V V ℝ}
    (hW0 : ∀ i j, G.Adj i j → 0 ≤ W i j) (hW1 : ∀ i j, G.Adj i j → W i j ≤ 1) :
    Matrix.perronRoot (contactMatrix G W) ≤ Matrix.perronRoot (G.adjMatrix ℝ) :=
  perronRoot_le_of_entrywise_le (contactMatrix_nonneg hW0) (contactMatrix_le_adjMatrix G hW1)

/-- Equality criterion for curvature-induced spectral reduction on a connected graph with at
least two vertices: `perronRoot (A ⊙ W) = perronRoot A ↔ ∀ i j, G.Adj i j → W i j = 1`. -/
theorem curvature_spectral_reduction_eq_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {W : Matrix V V ℝ}
    (hW0 : ∀ i j, G.Adj i j → 0 ≤ W i j) (hW1 : ∀ i j, G.Adj i j → W i j ≤ 1) :
    Matrix.perronRoot (contactMatrix G W) = Matrix.perronRoot (G.adjMatrix ℝ) ↔
      ∀ i j, G.Adj i j → W i j = 1 := by
  rw [perronRoot_eq_iff_eq_of_isIrreducible_of_entrywise_le hG.isIrreducible_adjMatrix
    (contactMatrix_nonneg hW0) (contactMatrix_le_adjMatrix G hW1)]
  refine ⟨fun heq i j hij ↦ ?_, fun hW ↦ ?_⟩
  · simpa [hij] using congr_fun (congr_fun heq i) j
  · ext i j; by_cases hij : G.Adj i j <;> simp [hij, hW i j]

/-- Reduction of the effective basic reproduction number under edge weights `0 ≤ W i j ≤ 1`. -/
theorem reproductionNumber_le_unweighted {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {W : Matrix V V ℝ}
    (hW0 : ∀ i j, G.Adj i j → 0 ≤ W i j) (hW1 : ∀ i j, G.Adj i j → W i j ≤ 1)
    {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    reproductionNumber (contactMatrix G W) β γ ≤ reproductionNumber (G.adjMatrix ℝ) β γ := by
  rw [reproductionNumber_def, reproductionNumber_def]
  exact mul_le_mul_of_nonneg_left (curvature_spectral_reduction G hW0 hW1) (div_nonneg hβ hγ)

/-- Equality criterion for the effective basic reproduction number on a connected graph with at
least two vertices when `β > 0` and `γ > 0`. -/
theorem reproductionNumber_eq_unweighted_iff {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {W : Matrix V V ℝ}
    (hW0 : ∀ i j, G.Adj i j → 0 ≤ W i j) (hW1 : ∀ i j, G.Adj i j → W i j ≤ 1)
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ) :
    reproductionNumber (contactMatrix G W) β γ = reproductionNumber (G.adjMatrix ℝ) β γ ↔
      ∀ i j, G.Adj i j → W i j = 1 := by
  rw [reproductionNumber_def, reproductionNumber_def, mul_right_inj' (div_pos hβ hγ).ne',
    curvature_spectral_reduction_eq_iff hG hW0 hW1]

/-- Source erratum counterexample (§2.2 `lines 318–319` & §5.2 `lines 1044–1046`): on `K₂`
(`Fin 2`) with constant edge weight `W i j = 1 / 2`, `W` satisfies `0 < W i j ≤ 1` and is constant
on all edges, yet `perronRoot (A ⊙ W) = 1 / 2 < 1 = perronRoot A`. -/
theorem curvature_spectral_reduction_const_counterexample :
    let G : SimpleGraph (Fin 2) := ⊤
    let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ) / 2
    G.Connected ∧ (∀ i j, G.Adj i j → 0 < W i j ∧ W i j ≤ 1) ∧
      (∀ i₁ j₁ i₂ j₂, G.Adj i₁ j₁ → G.Adj i₂ j₂ → W i₁ j₁ = W i₂ j₂) ∧
      Matrix.perronRoot (contactMatrix G W) = 1 / 2 ∧
      Matrix.perronRoot (G.adjMatrix ℝ) = 1 ∧
      Matrix.perronRoot (contactMatrix G W) < Matrix.perronRoot (G.adjMatrix ℝ) := by
  intro G W
  have hG : G.Connected := SimpleGraph.connected_top
  have hperM : Matrix.perronRoot (contactMatrix G W) = 1 / 2 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec
      (contactMatrix_isIrreducible hG fun _ _ _ ↦ by norm_num [W])
      (by norm_num) (fun _ ↦ zero_lt_one)
      (by ext i; fin_cases i <;> simp [G, W, Matrix.mulVec, dotProduct])
  have hperA : Matrix.perronRoot (G.adjMatrix ℝ) = 1 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hG.isIrreducible_adjMatrix zero_le_one
      (fun _ ↦ zero_lt_one) (by ext i; fin_cases i <;> simp [G, Matrix.mulVec, dotProduct])
  exact ⟨hG, fun _ _ _ ↦ by norm_num [W], fun _ _ _ _ _ _ ↦ rfl, hperM, hperA, by linarith⟩

end SpectralReduction

/-! ### 3. Global Stability of the Disease-Free Equilibrium (`\ref{thm:globalDFE}`) -/

section GlobalDFE

private lemma lyapunov_exp_decay {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hwM : w ᵥ* M = Matrix.perronRoot M • w)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hsol : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι ∧
      HasDerivAt sol (sirField M β γ u (sol t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, w i * (sol t).2 i) ≤
      (∑ i, w i * (sol 0).2 i) * Real.exp (-(γ * (1 - reproductionNumber M β γ)) * t) := by
  let V : ℝ → ℝ := fun τ ↦ ∑ i, w i * (sol τ).2 i
  let k : ℝ := γ * (1 - reproductionNumber M β γ)
  have hV_cont : ContinuousOn V (Icc 0 t) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul
      (((continuous_apply i).comp continuous_snd).comp_continuousOn fun τ hτ ↦
        (hsol τ hτ.1).2.continuousAt.continuousWithinAt)
  have hV_deriv : ∀ τ ∈ Ioo 0 t,
      HasDerivAt V (∑ i, w i * (sirField M β γ u (sol τ)).2 i) τ := fun τ hτ ↦
    HasDerivAt.fun_sum fun i _ ↦
      ((ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
        τ ((ContinuousLinearMap.snd ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt
          τ (hsol τ hτ.1.le).2)).const_mul (w i)
  have hV_ineq : ∀ τ ∈ Ioo 0 t,
      (∑ i, w i * (sirField M β γ u (sol τ)).2 i) ≤ (-k) * V τ := by
    intro τ hτ
    have hreg := (hsol τ hτ.1.le).1; rw [mem_sirInvariantRegion_iff] at hreg
    have hstep1 : ∑ i, w i * (sirField M β γ u (sol τ)).2 i ≤
        ∑ i, (β * (w i * (M *ᵥ (sol τ).2) i) - γ * (w i * (sol τ).2 i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      simp only [sirField_snd_apply]
      have hs1 : (sol τ).1 i ≤ 1 := by linarith [(hreg i).2.1, (hreg i).2.2]
      have hMy : 0 ≤ (M *ᵥ (sol τ).2) i :=
        Matrix.mulVec_nonneg hM.nonneg (fun j ↦ (hreg j).2.1) i
      have hprod : β * (sol τ).1 i * (M *ᵥ (sol τ).2) i ≤ β * (M *ᵥ (sol τ).2) i := by
        have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hβ) hMy; linarith
      have hmul := mul_le_mul_of_nonneg_left hprod (hw i).le
      linarith
    have hdot : ∑ i, w i * (M *ᵥ (sol τ).2) i = Matrix.perronRoot M * V τ := by
      change w ⬝ᵥ (M *ᵥ (sol τ).2) = Matrix.perronRoot M * (w ⬝ᵥ (sol τ).2)
      rw [Matrix.dotProduct_mulVec, hwM, smul_dotProduct, smul_eq_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdot] at hstep1
    have hrate : β * Matrix.perronRoot M - γ = -k := by
      dsimp [k]; rw [reproductionNumber_def]; field_simp [hγ.ne']; ring
    dsimp only [V] at hstep1 ⊢; linarith [show (β * Matrix.perronRoot M - γ) *
      ∑ i, w i * (sol τ).2 i = (-k) * ∑ i, w i * (sol τ).2 i by rw [hrate]]
  have hup := TauCeti.le_mul_exp_integral_of_deriv_le_mul ht
    hV_cont continuousOn_const intervalIntegrable_const hV_deriv hV_ineq
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hup
  rwa [show t * -k = -(γ * (1 - reproductionNumber M β γ)) * t by dsimp [k]; ring] at hup

private lemma infected_coord_exp_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ)
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (hwM : w ᵥ* M = Matrix.perronRoot M • w)
    {k₀ : ℝ} (hk₀k : k₀ ≤ γ * (1 - reproductionNumber M β γ))
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hsol : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι ∧
      HasDerivAt sol (sirField M β γ u (sol t)) t)
    {τ : ℝ} (hτ : τ ∈ Ici (0 : ℝ)) (j : ι) :
    (sol τ).2 j ≤
      ((∑ r, w r * (sol 0).2 r) / Finset.univ.inf' Finset.univ_nonempty w) *
        Real.exp (-k₀ * τ) := by
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hregτ := (hsol τ hτ).1; have hreg0 := (hsol 0 (mem_Ici.mpr le_rfl)).1
  rw [mem_sirInvariantRegion_iff] at hregτ hreg0
  have hV0_nn : 0 ≤ ∑ r, w r * (sol 0).2 r :=
    Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r).le (hreg0 r).2.1
  have hwj : wmin * (sol τ).2 j ≤ ∑ r, w r * (sol τ).2 r :=
    (mul_le_mul_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ j)) (hregτ j).2.1).trans
      (Finset.single_le_sum (f := fun r ↦ w r * (sol τ).2 r)
        (fun r _ ↦ mul_nonneg (hw r).le (hregτ r).2.1) (Finset.mem_univ j))
  have hexp_le : Real.exp (-(γ * (1 - reproductionNumber M β γ)) * τ) ≤ Real.exp (-k₀ * τ) :=
    Real.exp_le_exp.mpr (by nlinarith [mem_Ici.mp hτ])
  calc (sol τ).2 j
      ≤ (∑ r, w r * (sol τ).2 r) / wmin := (le_div_iff₀' hwmin_pos).mpr hwj
    _ ≤ ((∑ r, w r * (sol 0).2 r) *
          Real.exp (-(γ * (1 - reproductionNumber M β γ)) * τ)) / wmin :=
        div_le_div_of_nonneg_right (lyapunov_exp_decay hM hβ hγ hw hwM hsol hτ) hwmin_pos.le
    _ ≤ ((∑ r, w r * (sol 0).2 r) * Real.exp (-k₀ * τ)) / wmin :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hV0_nn) hwmin_pos.le
    _ = ((∑ r, w r * (sol 0).2 r) / wmin) * Real.exp (-k₀ * τ) := by ring

private lemma susceptible_gap_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ} (hβ : 0 ≤ β)
    {k₀ B_y : ℝ} (hk₀u : k₀ < u) (hBy_nn : 0 ≤ B_y)
    {sol : ℝ → (ι → ℝ) × (ι → ℝ)}
    (hsol : ∀ t ∈ Ici (0 : ℝ), sol t ∈ sirInvariantRegion ι ∧
      HasDerivAt sol (sirField M β γ u (sol t)) t)
    (hy_bd : ∀ τ ∈ Ici (0 : ℝ), ∀ j, (sol τ).2 j ≤ B_y * Real.exp (-k₀ * τ))
    (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    1 - (sol t).1 i ≤
      (1 - (sol 0).1 i) * Real.exp (-u * t) +
        (β * (Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∑ j, M r j) * B_y / (u - k₀)) *
          (Real.exp (-k₀ * t) - Real.exp (-u * t)) := by
  let Mrow : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∑ j, M r j
  have hMrow_nn : 0 ≤ Mrow := (Finset.sum_nonneg fun j _ ↦ hM.nonneg i j).trans
    (Finset.le_sup' (fun r ↦ ∑ j, M r j) (Finset.mem_univ i))
  let C : ℝ := β * Mrow * B_y / (u - k₀)
  let Φ : ℝ → ℝ := fun τ ↦ C * Real.exp ((u - k₀) * τ) - (1 - (sol τ).1 i) * Real.exp (u * τ)
  have hs_deriv : ∀ τ ∈ Ici (0 : ℝ),
      HasDerivAt (fun s ↦ (sol s).1 i) ((sirField M β γ u (sol τ)).1 i) τ := fun τ hτ ↦
    (ContinuousLinearMap.proj (R := ℝ) (ι := ι) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt
      τ ((ContinuousLinearMap.fst ℝ (ι → ℝ) (ι → ℝ)).hasFDerivAt.comp_hasDerivAt τ (hsol τ hτ).2)
  have hΦ_deriv : ∀ τ ∈ Ioi (0 : ℝ),
      HasDerivAt Φ (β * Mrow * B_y * Real.exp ((u - k₀) * τ) -
        β * (sol τ).1 i * (M *ᵥ (sol τ).2) i * Real.exp (u * τ)) τ := by
    intro τ hτ
    have hd1 : HasDerivAt (fun s ↦ C * Real.exp ((u - k₀) * s))
        (β * Mrow * B_y * Real.exp ((u - k₀) * τ)) τ := by
      refine ((by simpa using (hasDerivAt_id τ).const_mul (u - k₀) :
        HasDerivAt (fun s ↦ (u - k₀) * s) (u - k₀) τ).exp.const_mul C).congr_deriv ?_
      dsimp [C]; have huk : u - k₀ ≠ 0 := by linarith
      field_simp [huk]
    have hd2 : HasDerivAt (fun s ↦ (1 - (sol s).1 i) * Real.exp (u * s))
        (β * (sol τ).1 i * (M *ᵥ (sol τ).2) i * Real.exp (u * τ)) τ := by
      have hlin : HasDerivAt (fun s ↦ u * s) u τ := by simpa using (hasDerivAt_id τ).const_mul u
      refine (((hs_deriv τ hτ.le).const_sub 1).mul hlin.exp).congr_deriv ?_
      simp only [sirField_fst_apply]; ring
    exact hd1.sub hd2
  have hΦ_cont : ContinuousOn Φ (Ici 0) :=
    (continuousOn_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id)).continuousOn).sub
      ((continuousOn_const.sub fun τ hτ ↦ (hs_deriv τ hτ).continuousAt.continuousWithinAt).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn)
  have hΦ_mono : MonotoneOn Φ (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hΦ_cont
      (fun τ hτ ↦
        (hΦ_deriv τ (by simpa [interior_Ici] using hτ)).differentiableAt.differentiableWithinAt)
      (fun τ hτ ↦ ?_)
    have hτ' : τ ∈ Ioi (0 : ℝ) := by simpa [interior_Ici] using hτ
    have hτ0 : τ ∈ Ici (0 : ℝ) := hτ'.le
    rw [(hΦ_deriv τ hτ').deriv, sub_nonneg]
    have hreg := (hsol τ hτ0).1; rw [mem_sirInvariantRegion_iff] at hreg
    have hs1 : (sol τ).1 i ≤ 1 := by linarith [(hreg i).2.1, (hreg i).2.2]
    have hMy_le : (M *ᵥ (sol τ).2) i ≤ Mrow * (B_y * Real.exp (-k₀ * τ)) := by
      calc (M *ᵥ (sol τ).2) i = ∑ j, M i j * (sol τ).2 j := rfl
        _ ≤ ∑ j, M i j * (B_y * Real.exp (-k₀ * τ)) :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hy_bd τ hτ0 j) (hM.nonneg i j)
        _ = (∑ j, M i j) * (B_y * Real.exp (-k₀ * τ)) := (Finset.sum_mul _ _ _).symm
        _ ≤ Mrow * (B_y * Real.exp (-k₀ * τ)) :=
            mul_le_mul_of_nonneg_right (Finset.le_sup' (fun r ↦ ∑ j, M r j) (Finset.mem_univ i))
              (mul_nonneg hBy_nn (Real.exp_pos _).le)
    have hprod : β * (sol τ).1 i * (M *ᵥ (sol τ).2) i ≤ β * Mrow * (B_y * Real.exp (-k₀ * τ)) := by
      have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs1 hβ)
        (Matrix.mulVec_nonneg hM.nonneg (fun j ↦ (hreg j).2.1) i)
      have h2 := mul_le_mul_of_nonneg_left hMy_le hβ; linarith
    calc β * (sol τ).1 i * (M *ᵥ (sol τ).2) i * Real.exp (u * τ)
        ≤ β * Mrow * (B_y * Real.exp (-k₀ * τ)) * Real.exp (u * τ) :=
          mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
      _ = β * Mrow * B_y * (Real.exp (-k₀ * τ) * Real.exp (u * τ)) := by ring
      _ = β * Mrow * B_y * Real.exp ((u - k₀) * τ) := by rw [← Real.exp_add]; ring_nf
  have hΦ0 : Φ 0 ≤ Φ t := hΦ_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  dsimp [Φ] at hΦ0; simp only [mul_zero, Real.exp_zero, mul_one] at hΦ0
  have hmul := mul_le_mul_of_nonneg_right hΦ0 (Real.exp_pos (-u * t)).le
  have h1 : Real.exp ((u - k₀) * t) * Real.exp (-u * t) = Real.exp (-k₀ * t) := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (u * t) * Real.exp (-u * t) = 1 := by
    rw [← Real.exp_add, show u * t + -u * t = 0 by ring, Real.exp_zero]
  calc 1 - (sol t).1 i
      = ((1 - (sol t).1 i) * Real.exp (u * t)) * Real.exp (-u * t) := by rw [mul_assoc, h2, mul_one]
    _ ≤ (1 - (sol 0).1 i) * Real.exp (-u * t) +
          C * (Real.exp ((u - k₀) * t) * Real.exp (-u * t) - Real.exp (-u * t)) := by linarith
    _ = (1 - (sol 0).1 i) * Real.exp (-u * t) + C * (Real.exp (-k₀ * t) - Real.exp (-u * t)) := by
          rw [h1]

/-- Global stability of the disease-free equilibrium (`\ref{thm:globalDFE}`): when `M` is
irreducible on a nonempty finite index type, `0 ≤ β`, `0 < γ`, `0 < u`, and
`reproductionNumber M β γ < 1`, the disease-free equilibrium `E₀ = (1, 0)` is globally
asymptotically stable in `sirInvariantRegion ι`. -/
theorem diseaseFreeEq_isGloballyAsymptoticallyStableOn {ι : Type*} [Fintype ι] [Nonempty ι]
    {M : Matrix ι ι ℝ} (hM : M.IsIrreducible) {β γ u : ℝ} (hβ : 0 ≤ β) (hγ : 0 < γ) (hu : 0 < u)
    (hR0 : reproductionNumber M β γ < 1) :
    IsGloballyAsymptoticallyStableOn (sirField M β γ u) (sirInvariantRegion ι)
      (diseaseFreeEq ι) := by
  rw [isGloballyAsymptoticallyStableOn_iff]
  obtain ⟨w, hw, hwM⟩ := exists_left_perronEigenvector hM
  let wmin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  let wmax : ℝ := Finset.univ.sup' Finset.univ_nonempty w
  have hwmin_pos : 0 < wmin := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hw i
  have hwmax_pos : 0 < wmax :=
    (hw (Classical.arbitrary ι)).trans_le (Finset.le_sup' w (Finset.mem_univ _))
  let k : ℝ := γ * (1 - reproductionNumber M β γ)
  have hk : 0 < k := mul_pos hγ (by linarith)
  let k₀ : ℝ := min k (u / 2)
  have hk₀ : 0 < k₀ := lt_min hk (half_pos hu)
  have hk₀k : k₀ ≤ k := min_le_left _ _
  have hk₀u : k₀ < u := (min_le_right _ _).trans_lt (by linarith)
  let C₁ : ℝ := ((Fintype.card ι : ℝ) * wmax) / wmin
  have hC₁_pos : 0 < C₁ := div_pos (mul_pos (Nat.cast_pos.mpr Fintype.card_pos) hwmax_pos) hwmin_pos
  let Mrow : ℝ := Finset.univ.sup' Finset.univ_nonempty fun r ↦ ∑ j, M r j
  have hMrow_nn : 0 ≤ Mrow :=
    (Finset.sum_nonneg fun j _ ↦ hM.nonneg (Classical.arbitrary ι) j).trans
      (Finset.le_sup' (fun r ↦ ∑ j, M r j) (Finset.mem_univ _))
  refine ⟨diseaseFreeEq_mem_sirInvariantRegion ι, sirField_diseaseFreeEq M β γ u, ?_, ?_⟩
  · let K : ℝ := max C₁ (1 + (β * Mrow * C₁) / (u - k₀))
    have hK_pos : 0 < K := hC₁_pos.trans_le (le_max_left _ _)
    intro ε hε; refine ⟨ε / K, div_pos hε hK_pos, fun x₀ _ hdist sol hsol0 hsol t ht ↦ ?_⟩
    have hy0_norm : ‖(sol 0).2‖ < ε / K := by
      rw [hsol0, show ‖x₀.2‖ = dist x₀.2 (diseaseFreeEq ι).2 by
        rw [diseaseFreeEq_def]; exact (dist_zero_right x₀.2).symm]
      exact (le_max_right _ _).trans_lt hdist
    have hs0_norm : ‖(sol 0).1 - (diseaseFreeEq ι).1‖ < ε / K := by
      rw [hsol0, ← dist_eq_norm]; exact (le_max_left _ _).trans_lt hdist
    have hV0 : ∑ j, w j * (sol 0).2 j ≤ (Fintype.card ι : ℝ) * wmax * ‖(sol 0).2‖ := by
      have hreg0 := (hsol 0 (mem_Ici.mpr le_rfl)).1; rw [mem_sirInvariantRegion_iff] at hreg0
      calc ∑ j, w j * (sol 0).2 j
          ≤ ∑ _j : ι, wmax * ‖(sol 0).2‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul (Finset.le_sup' w (Finset.mem_univ j))
                ((Real.norm_of_nonneg (hreg0 j).2.1).symm.trans_le (norm_le_pi_norm (sol 0).2 j))
                (hreg0 j).2.1 hwmax_pos.le
        _ = (Fintype.card ι : ℝ) * wmax * ‖(sol 0).2‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    have hy_bd : ∀ τ ∈ Ici (0 : ℝ), ∀ j,
        (sol τ).2 j ≤ (C₁ * ‖(sol 0).2‖) * Real.exp (-k₀ * τ) := fun τ hτ j ↦
      (infected_coord_exp_bound hM hβ hγ hw hwM hk₀k hsol hτ j).trans
        (mul_le_mul_of_nonneg_right
          ((div_le_div_of_nonneg_right hV0 hwmin_pos.le).trans_eq (by dsimp [C₁]; ring))
          (Real.exp_pos _).le)
    have he1 : Real.exp (-u * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht])
    have he2 : Real.exp (-k₀ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [mem_Ici.mp ht])
    rw [Prod.dist_eq, max_lt_iff]
    refine ⟨(dist_pi_lt_iff (by positivity)).mpr fun i ↦ ?_,
      (dist_pi_lt_iff (by positivity)).mpr fun i ↦ ?_⟩
    · have hregt := (hsol t ht).1; have hreg0 := (hsol 0 (mem_Ici.mpr le_rfl)).1
      rw [mem_sirInvariantRegion_iff] at hregt hreg0
      have hs1 : (sol t).1 i ≤ 1 := by linarith [(hregt i).2.1, (hregt i).2.2]
      have hs0_nn : 0 ≤ 1 - (sol 0).1 i := by linarith [(hreg0 i).2.1, (hreg0 i).2.2]
      have hs0_i : 1 - (sol 0).1 i ≤ ‖(sol 0).1 - (diseaseFreeEq ι).1‖ := by
        have h1 := norm_le_pi_norm ((sol 0).1 - (diseaseFreeEq ι).1) i
        simp only [Pi.sub_apply, diseaseFreeEq_fst, Real.norm_eq_abs] at h1
        exact (by rw [abs_sub_comm]; exact le_abs_self _ :
          1 - (sol 0).1 i ≤ |(sol 0).1 i - 1|).trans h1
      have hC_nn : 0 ≤ β * Mrow * (C₁ * ‖(sol 0).2‖) / (u - k₀) :=
        div_nonneg (mul_nonneg (mul_nonneg hβ hMrow_nn)
          (mul_nonneg hC₁_pos.le (norm_nonneg _))) (by linarith)
      have hcoef_nn : 0 ≤ β * Mrow * C₁ / (u - k₀) :=
        div_nonneg (mul_nonneg (mul_nonneg hβ hMrow_nn) hC₁_pos.le) (by linarith)
      rw [show dist ((sol t).1 i) ((diseaseFreeEq ι).1 i) = 1 - (sol t).1 i by
        simp only [diseaseFreeEq_fst, Real.dist_eq, abs_sub_comm]
        exact abs_of_nonneg (sub_nonneg.mpr hs1)]
      calc 1 - (sol t).1 i
          ≤ (1 - (sol 0).1 i) * Real.exp (-u * t) +
              (β * Mrow * (C₁ * ‖(sol 0).2‖) / (u - k₀)) *
                (Real.exp (-k₀ * t) - Real.exp (-u * t)) :=
            susceptible_gap_bound hM hβ hk₀u (mul_nonneg hC₁_pos.le (norm_nonneg _)) hsol hy_bd i ht
        _ ≤ (1 - (sol 0).1 i) * 1 + (β * Mrow * (C₁ * ‖(sol 0).2‖) / (u - k₀)) * (1 - 0) :=
            add_le_add (mul_le_mul_of_nonneg_left he1 hs0_nn)
              (mul_le_mul_of_nonneg_left (sub_le_sub he2 (Real.exp_pos _).le) hC_nn)
        _ ≤ ‖(sol 0).1 - (diseaseFreeEq ι).1‖ + (β * Mrow * C₁ / (u - k₀)) * ‖(sol 0).2‖ := by
            have : β * Mrow * (C₁ * ‖(sol 0).2‖) / (u - k₀) =
                (β * Mrow * C₁ / (u - k₀)) * ‖(sol 0).2‖ := by ring
            linarith
        _ < (ε / K) + (β * Mrow * C₁ / (u - k₀)) * (ε / K) := by nlinarith [div_pos hε hK_pos]
        _ ≤ K * (ε / K) := by
            have heq : (ε / K) + (β * Mrow * C₁ / (u - k₀)) * (ε / K) =
                (1 + β * Mrow * C₁ / (u - k₀)) * (ε / K) := by ring
            rw [heq]
            exact mul_le_mul_of_nonneg_right (le_max_right _ _) (div_nonneg hε.le hK_pos.le)
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
    · have hregt := (hsol t ht).1; rw [mem_sirInvariantRegion_iff] at hregt
      rw [show dist ((sol t).2 i) ((diseaseFreeEq ι).2 i) = (sol t).2 i by
        simp [diseaseFreeEq_snd, abs_of_nonneg (hregt i).2.1]]
      calc (sol t).2 i
          ≤ (C₁ * ‖(sol 0).2‖) * Real.exp (-k₀ * t) := hy_bd t ht i
        _ ≤ (C₁ * ‖(sol 0).2‖) * 1 :=
            mul_le_mul_of_nonneg_left he2 (mul_nonneg hC₁_pos.le (norm_nonneg _))
        _ < C₁ * (ε / K) := by nlinarith
        _ ≤ K * (ε / K) := mul_le_mul_of_nonneg_right (le_max_left _ _) (div_nonneg hε.le hK_pos.le)
        _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  · intro x₀ _ sol _ hsol
    let B_y : ℝ := (∑ r, w r * (sol 0).2 r) / wmin
    have hB_y_nn : 0 ≤ B_y := by
      have hreg0 := (hsol 0 (mem_Ici.mpr le_rfl)).1; rw [mem_sirInvariantRegion_iff] at hreg0
      exact div_nonneg (Finset.sum_nonneg fun r _ ↦ mul_nonneg (hw r).le (hreg0 r).2.1) hwmin_pos.le
    have hy_bd : ∀ τ ∈ Ici (0 : ℝ), ∀ j, (sol τ).2 j ≤ B_y * Real.exp (-k₀ * τ) :=
      fun τ hτ j ↦ infected_coord_exp_bound hM hβ hγ hw hwM hk₀k hsol hτ j
    have hexp_k₀ : Tendsto (fun t : ℝ ↦ Real.exp (-k₀ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hk₀))
    have hexp_u : Tendsto (fun t : ℝ ↦ Real.exp (-u * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hu))
    rw [Prod.tendsto_iff]
    refine ⟨tendsto_pi_nhds.mpr fun i ↦ ?_, tendsto_pi_nhds.mpr fun i ↦ ?_⟩
    · simp only [diseaseFreeEq_fst]
      let C : ℝ := β * Mrow * B_y / (u - k₀)
      have hgap0 : Tendsto (fun t : ℝ ↦ 1 - (sol t).1 i) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
          (by simpa using
            (hexp_u.const_mul (1 - (sol 0).1 i)).add ((hexp_k₀.sub hexp_u).const_mul C))
          ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          have hregt := (hsol t ht).1; rw [mem_sirInvariantRegion_iff] at hregt
          linarith [(hregt i).2.1, (hregt i).2.2]
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          simpa only [neg_mul] using susceptible_gap_bound hM hβ hk₀u hB_y_nn hsol hy_bd i ht
      simpa using (tendsto_const_nhds.sub hgap0 :
        Tendsto (fun t : ℝ ↦ (1 : ℝ) - (1 - (sol t).1 i)) atTop (𝓝 (1 - 0)))
    · simp only [diseaseFreeEq_snd]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using hexp_k₀.const_mul B_y) ?_ ?_
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        have hregt := (hsol t ht).1; rw [mem_sirInvariantRegion_iff] at hregt
        exact (hregt i).2.1
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
        simpa only [neg_mul] using hy_bd t ht i

end GlobalDFE

/-! ### 4. Geometric Suppression Threshold (`\ref{thm:geomthreshold}`) & Conjecture -/

section GeometricThreshold

/-- Mean edge curvature `κ̄ = (1 / (2|E|)) ∑_{(i,j) ∈ E} κ_{ij}` over oriented edges of `G`. -/
noncomputable def meanEdgeCurvature {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → V → ℝ) : ℝ :=
  (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), κ p.1 p.2) /
    (2 * (G.edgeFinset.card : ℝ))

/-- Definitional formula for `meanEdgeCurvature`. -/
theorem meanEdgeCurvature_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → V → ℝ) :
    meanEdgeCurvature G κ =
      (∑ p ∈ Finset.univ.filter (fun p : V × V ↦ G.Adj p.1 p.2), κ p.1 p.2) /
        (2 * (G.edgeFinset.card : ℝ)) := by
  unfold meanEdgeCurvature; rfl

/-- Degree-averaged geometric suppression threshold `κ^\star = -ln((γ/β) · (n / (2|E|)))` from
Section 2.9 (`lines 575–580`). -/
noncomputable def geomSuppressionThreshold {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) : ℝ :=
  -Real.log ((γ / β) * ((Fintype.card V : ℝ) / (2 * (G.edgeFinset.card : ℝ))))

/-- Definitional formula for `geomSuppressionThreshold`. -/
theorem geomSuppressionThreshold_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) :
    geomSuppressionThreshold G β γ =
      -Real.log ((γ / β) * ((Fintype.card V : ℝ) / (2 * (G.edgeFinset.card : ℝ)))) := by
  unfold geomSuppressionThreshold; rfl

/-- Spectral geometric suppression threshold `κ^\star_{spec} = -ln(γ / (β · λ_max(A)))` replacing
the average degree `2|E|/n` in `geomSuppressionThreshold` with `λ_max(A)`. -/
noncomputable def correctedGeomSuppressionThreshold {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) : ℝ :=
  -Real.log (γ / (β * Matrix.perronRoot (G.adjMatrix ℝ)))

/-- Definitional formula for `correctedGeomSuppressionThreshold`. -/
theorem correctedGeomSuppressionThreshold_def {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ : ℝ) :
    correctedGeomSuppressionThreshold G β γ =
      -Real.log (γ / (β * Matrix.perronRoot (G.adjMatrix ℝ))) := by
  unfold correctedGeomSuppressionThreshold; rfl

private lemma starGraph_fin_ten_connected : (SimpleGraph.starGraph (0 : Fin 10)).Connected := by
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  have h0 : ∀ x : Fin 10, (SimpleGraph.starGraph (0 : Fin 10)).Reachable 0 x := fun x ↦ by
    by_cases hx : x = 0
    · subst hx; exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (SimpleGraph.starGraph_center_adj (Ne.symm hx))
  exact (h0 i).symm.trans (h0 j)

private lemma cycleGraph_four_connected : (SimpleGraph.cycleGraph 4).Connected := by
  refine SimpleGraph.Connected.mk fun i j ↦ ?_
  have h0 : ∀ x : Fin 4, (SimpleGraph.cycleGraph 4).Reachable 0 x := fun x ↦ by
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (by decide)
    · exact (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 4).Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : (SimpleGraph.cycleGraph 4).Adj 1 2))
    · exact SimpleGraph.Adj.reachable (by decide)
  exact (h0 i).symm.trans (h0 j)

/-- Source erratum counterexample (§2.9 `thm:geomthreshold`, `lines 570–658`): on the star graph
`K_{1,9}` (`SimpleGraph.starGraph (0 : Fin 10)`) with `β = 1`, `γ = 1`, and constant edge
curvature `κ_{ij} = 7/10`, we have `κ̄ = 7/10 > ln(9/5) = κ^\star` yet
`R₀ = 3 exp(-7/10) > 1`. -/
theorem geomthreshold_counterexample_star :
    let G : SimpleGraph (Fin 10) := SimpleGraph.starGraph 0
    let κ : Fin 10 → Fin 10 → ℝ := fun _ _ ↦ (7 : ℝ) / 10
    let M : Matrix (Fin 10) (Fin 10) ℝ := contactMatrix G (expWeightMatrix κ)
    G.Connected ∧ M.IsIrreducible ∧ geomSuppressionThreshold G 1 1 < meanEdgeCurvature G κ ∧
      reproductionNumber M 1 1 = 3 * Real.exp (-7 / 10) ∧ 1 < reproductionNumber M 1 1 := by
  intro G κ M
  have hG : G.Connected := starGraph_fin_ten_connected
  have hM_irr : M.IsIrreducible :=
    contactMatrix_isIrreducible hG fun i j _ ↦ expWeightMatrix_pos κ i j
  have hsum_deg : ∑ v : Fin 10, G.degree v = 18 := by
    have hdeg : ∀ v : Fin 10, G.degree v = if v = 0 then 9 else 1 := fun v ↦ by
      fin_cases v <;> decide
    simp [hdeg, Fin.sum_univ_succ]
  have hcardE : G.edgeFinset.card = 9 := by
    have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G; omega
  have hcardPairs : (Finset.univ.filter fun p : Fin 10 × Fin 10 ↦ G.Adj p.1 p.2).card = 18 := by
    rw [← SimpleGraph.two_mul_card_edgeFinset, hcardE]
  have hmean : meanEdgeCurvature G κ = 7 / 10 := by
    rw [meanEdgeCurvature_def, Finset.sum_const, hcardPairs, hcardE]; norm_num [κ]
  have hthresh : geomSuppressionThreshold G 1 1 = -Real.log (5 / 9) := by
    rw [geomSuppressionThreshold_def, hcardE]; norm_num
  have hlt_thresh : geomSuppressionThreshold G 1 1 < meanEdgeCurvature G κ := by
    rw [hmean, hthresh, ← Real.log_inv]; norm_num
    have hexp_gt : (9 : ℝ) / 5 < Real.exp (7 / 10) := by
      have hsum := Real.sum_le_exp_of_nonneg (x := (7 : ℝ) / 10) (by norm_num) 3
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
      norm_num at hsum; linarith
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp_gt
  let v : Fin 10 → ℝ := fun i ↦ if i = 0 then 3 else 1
  have hper : Matrix.perronRoot M = 3 * Real.exp (-7 / 10) :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec (u := v) hM_irr (by positivity)
      (fun i ↦ by fin_cases i <;> norm_num [v])
      (by ext i; fin_cases i <;>
            simp [M, G, κ, v, Matrix.mulVec, dotProduct, Fin.sum_univ_succ] <;> ring)
  have hR0 : reproductionNumber M 1 1 = 3 * Real.exp (-7 / 10) := by
    rw [reproductionNumber_def, hper]; ring
  have hR0_gt : 1 < reproductionNumber M 1 1 := by
    rw [hR0, show (-7 : ℝ) / 10 = -((7 : ℝ) / 10) by ring, Real.exp_neg, ← div_eq_mul_inv,
      one_lt_div (Real.exp_pos _)]
    have h1 : Real.exp ((7 : ℝ) / 10) < Real.exp 1 := Real.exp_lt_exp.mpr (by norm_num)
    linarith [Real.exp_one_lt_d9]
  exact ⟨hG, hM_irr, hlt_thresh, hR0, hR0_gt⟩

/-- Source erratum counterexample (Jensen reversal in §2.9 `thm:geomthreshold`, `lines 613–619`):
on `C₄` (`SimpleGraph.cycleGraph 4`) with `β = 1`, `γ = 1`, curvature `-10` on edges `{0,1}, {2,3}`
and `+12` on edges `{1,2}, {3,0}`, we have `κ̄ = 1 > ln 2 = κ^\star_{spec}` yet
`R₀ = exp(10) + exp(-12) > 1`. -/
theorem geomthreshold_jensen_counterexample :
    let G : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4
    let κ : Fin 4 → Fin 4 → ℝ := fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2) then -10 else 12
    let M : Matrix (Fin 4) (Fin 4) ℝ := contactMatrix G (expWeightMatrix κ)
    G.Connected ∧ M.IsIrreducible ∧ meanEdgeCurvature G κ = 1 ∧
      correctedGeomSuppressionThreshold G 1 1 < meanEdgeCurvature G κ ∧
      reproductionNumber M 1 1 = Real.exp 10 + Real.exp (-12) ∧ 1 < reproductionNumber M 1 1 := by
  intro G κ M
  have hG : G.Connected := cycleGraph_four_connected
  have hM_irr : M.IsIrreducible :=
    contactMatrix_isIrreducible hG fun i j _ ↦ expWeightMatrix_pos κ i j
  have hdeg : ∀ v : Fin 4, G.degree v = 2 := fun v ↦ by fin_cases v <;> decide
  have hsum_deg : ∑ v : Fin 4, G.degree v = 8 := by simp [hdeg]
  have hcardE : G.edgeFinset.card = 4 := by
    have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G; omega
  have h21 : (-2 : Fin 4) ≠ 1 := by decide
  have h31 : (-3 : Fin 4) = 1 := by decide
  have hmean : meanEdgeCurvature G κ = 1 := by
    rw [meanEdgeCurvature_def, hcardE, Finset.sum_filter, Fintype.sum_prod_type]
    simp [Fin.sum_univ_four, G, κ, SimpleGraph.cycleGraph_adj, h21, h31]; norm_num
  have hperA : Matrix.perronRoot (G.adjMatrix ℝ) = 2 :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hG.isIrreducible_adjMatrix zero_le_two
      (fun _ ↦ zero_lt_one) (by ext i; fin_cases i <;> simp [G, hdeg])
  have hthresh : correctedGeomSuppressionThreshold G 1 1 = -Real.log (1 / 2) := by
    rw [correctedGeomSuppressionThreshold_def, hperA]; norm_num
  have hlt_thresh : correctedGeomSuppressionThreshold G 1 1 < meanEdgeCurvature G κ := by
    rw [hmean, hthresh, ← Real.log_inv]; norm_num
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr
      (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hperM : Matrix.perronRoot M = Real.exp 10 + Real.exp (-12) :=
    Matrix.perronRoot_eq_of_isIrreducible_mulVec hM_irr (by positivity) (fun _ ↦ zero_lt_one)
      (by ext i; fin_cases i <;>
            simp [M, G, κ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
              SimpleGraph.cycleGraph_adj, h21, h31] <;> ring)
  have hR0 : reproductionNumber M 1 1 = Real.exp 10 + Real.exp (-12) := by
    rw [reproductionNumber_def, hperM]; ring
  have hR0_gt : 1 < reproductionNumber M 1 1 := by
    rw [hR0]; have h1 : (1 : ℝ) < Real.exp 10 := Real.one_lt_exp_iff.mpr (by norm_num)
    linarith [Real.exp_pos (-12 : ℝ)]
  exact ⟨hG, hM_irr, hmean, hlt_thresh, hR0, hR0_gt⟩

private lemma isIrreducible_smul_of_pos {ι : Type*} {A : Matrix ι ι ℝ}
    (hA : A.IsIrreducible) {c : ℝ} (hc : 0 < c) : (c • A).IsIrreducible := by
  rw [Matrix.isIrreducible_iff_forall_transGen fun i j ↦ by simp [mul_nonneg hc.le (hA.nonneg i j)]]
  have htrans := (Matrix.isIrreducible_iff_forall_transGen hA.nonneg).mp hA
  intro i j
  refine Relation.TransGen.mono (fun a b hab ↦ ?_) i j (htrans i j)
  rw [Matrix.supportDigraph_adj] at hab ⊢; exact mul_pos hc hab

private lemma perronRoot_smul_of_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : A.IsIrreducible) {c : ℝ} (hc : 0 < c) :
    Matrix.perronRoot (c • A) = c * Matrix.perronRoot A := by
  obtain ⟨v, hv, hAv⟩ := exists_right_perronEigenvector hA
  exact Matrix.perronRoot_eq_of_isIrreducible_mulVec (isIrreducible_smul_of_pos hA hc)
    (mul_nonneg hc.le (Matrix.perronRoot_nonneg A)) hv (by rw [Matrix.smul_mulVec, hAv, mul_smul])

/-- Repaired geometric suppression threshold (reproduction number bound): if `G` is connected on a
nonempty finite vertex set, `β > 0`, `γ > 0`, and every edge has curvature strictly exceeding
`correctedGeomSuppressionThreshold G β γ`, then `R₀ < 1`. -/
theorem reproductionNumber_lt_one_of_minCurvature_gt_spectral {V : Type*} [Fintype V] [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {κ : V → V → ℝ}
    {β γ : ℝ} (hβ : 0 < β) (hγ : 0 < γ)
    (hκ : ∀ i j, G.Adj i j → correctedGeomSuppressionThreshold G β γ < κ i j) :
    reproductionNumber (contactMatrix G (expWeightMatrix κ)) β γ < 1 := by
  rcases subsingleton_or_nontrivial V with hsub | hnontriv
  · have hM0 : contactMatrix G (expWeightMatrix κ) = 0 := by
      ext i j; have hij : ¬ G.Adj i j := fun h ↦ h.ne (Subsingleton.elim i j); simp [hij]
    rw [reproductionNumber_def, hM0, Matrix.perronRoot_def]; simp
  · have hA_irr : (G.adjMatrix ℝ).IsIrreducible := hG.isIrreducible_adjMatrix
    have hlamA : 0 < Matrix.perronRoot (G.adjMatrix ℝ) :=
      Matrix.perronRoot_pos_of_isIrreducible hA_irr
    let c : ℝ := γ / (β * Matrix.perronRoot (G.adjMatrix ℝ))
    have hc : 0 < c := div_pos hγ (mul_pos hβ hlamA)
    have hW_lt : ∀ i j, G.Adj i j → expWeightMatrix κ i j < c := by
      intro i j hij
      have h1 := hκ i j hij; rw [correctedGeomSuppressionThreshold_def] at h1
      rw [expWeightMatrix_apply, ← Real.exp_log hc]; exact Real.exp_lt_exp.mpr (by linarith)
    have hle : ∀ i j, contactMatrix G (expWeightMatrix κ) i j ≤ (c • G.adjMatrix ℝ) i j := by
      intro i j; by_cases hij : G.Adj i j
      · have hle_ij := (hW_lt i j hij).le; simpa [hij] using hle_ij
      · simp [hij]
    have hne : contactMatrix G (expWeightMatrix κ) ≠ c • G.adjMatrix ℝ := by
      obtain ⟨i₀, j₀, hij₀⟩ := exists_pair_ne V
      obtain ⟨w⟩ := hG i₀ j₀
      cases w with
      | nil => exact absurd rfl hij₀
      | @cons _ k _ hadj _ =>
        intro heq; have h := congr_fun (congr_fun heq i₀) k
        simp only [contactMatrix_apply, hadj, ↓reduceIte, one_mul, Matrix.smul_apply,
          SimpleGraph.adjMatrix_apply, smul_eq_mul, mul_one] at h
        linarith [hW_lt i₀ k hadj]
    have hper_lt : Matrix.perronRoot (contactMatrix G (expWeightMatrix κ)) <
        Matrix.perronRoot (c • G.adjMatrix ℝ) := by
      refine lt_of_le_of_ne (perronRoot_le_of_entrywise_le
        (contactMatrix_nonneg fun i j _ ↦ (expWeightMatrix_pos κ i j).le) hle) ?_
      rw [ne_eq, perronRoot_eq_iff_eq_of_isIrreducible_of_entrywise_le
        (isIrreducible_smul_of_pos hA_irr hc)
        (contactMatrix_nonneg fun i j _ ↦ (expWeightMatrix_pos κ i j).le) hle]
      exact hne
    rw [perronRoot_smul_of_nonneg hA_irr hc, show c * Matrix.perronRoot (G.adjMatrix ℝ) = γ / β by
      dsimp [c]; field_simp [hβ.ne', hlamA.ne']] at hper_lt
    rw [reproductionNumber_def]
    calc (β / γ) * Matrix.perronRoot (contactMatrix G (expWeightMatrix κ))
        < (β / γ) * (γ / β) := mul_lt_mul_of_pos_left hper_lt (div_pos hβ hγ)
      _ = 1 := by field_simp [hβ.ne', hγ.ne']

/-- Repaired geometric suppression theorem (`\ref{thm:geomthreshold}`): when `G` is connected on a
finite vertex set with at least two vertices, `β, γ, u > 0`, and every edge satisfies
`correctedGeomSuppressionThreshold G β γ < κ i j`, the disease-free equilibrium `E₀` is globally
asymptotically stable in `sirInvariantRegion V`. -/
theorem diseaseFreeEq_gas_of_minCurvature_gt_spectral {V : Type*} [Fintype V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {κ : V → V → ℝ}
    {β γ u : ℝ} (hβ : 0 < β) (hγ : 0 < γ) (hu : 0 < u)
    (hκ : ∀ i j, G.Adj i j → correctedGeomSuppressionThreshold G β γ < κ i j) :
    IsGloballyAsymptoticallyStableOn
      (sirField (contactMatrix G (expWeightMatrix κ)) β γ u)
      (sirInvariantRegion V) (diseaseFreeEq V) :=
  diseaseFreeEq_isGloballyAsymptoticallyStableOn
    (contactMatrix_isIrreducible hG fun i j _ ↦ expWeightMatrix_pos κ i j)
    hβ.le hγ hu (reproductionNumber_lt_one_of_minCurvature_gt_spectral hG hβ hγ hκ)

/-- Conjecture `\ref{conj:geothreshold_revised}` (Geometric threshold of endemicity): for a
connected network `G` and parameters `β, γ, u > 0`, there exists a threshold `κStar > 0` such that
whenever `meanEdgeCurvature G κ > κStar`, the disease-free equilibrium `E₀` is globally
asymptotically stable in `Ω` for `M = A ⊙ exp(-κ)`. -/
noncomputable def GeometricEndemicityThresholdConjecture
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ u : ℝ) : Prop :=
  ∃ κStar : ℝ, 0 < κStar ∧ ∀ κ : V → V → ℝ, κStar < meanEdgeCurvature G κ →
    IsGloballyAsymptoticallyStableOn
      (sirField (contactMatrix G (expWeightMatrix κ)) β γ u)
      (sirInvariantRegion V) (diseaseFreeEq V)

/-- Definitional formula for `GeometricEndemicityThresholdConjecture`. -/
theorem geometricEndemicityThresholdConjecture_def
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ u : ℝ) :
    GeometricEndemicityThresholdConjecture G β γ u =
      (∃ κStar : ℝ, 0 < κStar ∧ ∀ κ : V → V → ℝ, κStar < meanEdgeCurvature G κ →
        IsGloballyAsymptoticallyStableOn
          (sirField (contactMatrix G (expWeightMatrix κ)) β γ u)
          (sirInvariantRegion V) (diseaseFreeEq V)) := by
  unfold GeometricEndemicityThresholdConjecture; rfl

/-- Characterization of `GeometricEndemicityThresholdConjecture`. -/
@[simp, grind =]
theorem geometricEndemicityThresholdConjecture_iff
    {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (β γ u : ℝ) :
    GeometricEndemicityThresholdConjecture G β γ u ↔
      ∃ κStar : ℝ, 0 < κStar ∧ ∀ κ : V → V → ℝ, κStar < meanEdgeCurvature G κ →
        IsGloballyAsymptoticallyStableOn
          (sirField (contactMatrix G (expWeightMatrix κ)) β γ u)
          (sirInvariantRegion V) (diseaseFreeEq V) := by
  unfold GeometricEndemicityThresholdConjecture; rfl

end GeometricThreshold

end Papers.arxiv_2512_10331
