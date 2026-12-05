module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miha Rot, Žiga Vaupotič, Andrej
   Kolar-Požun, Gregor Kosec, "Adaptive hyperviscosity stabilisation for the RBF-FD method in
   solving advection-dominated transport equations", arXiv:2510.18772,
   https://arxiv.org/abs/2510.18772, DOI: https://doi.org/10.1016/j.jcp.2026.114828. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.Perturbation
public import Papers.arxiv_2510_18772.EvolutionSchemes

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Matrix Spectral Radius, Continuity, and Spectral Lax-Stability Theory

Formalization of the discrete spectral radius, spurious eigenvalue counts, and Lax-stability
analysis (both diagonalizable and non-diagonalizable / Jordan-Frobenius / Gelfand regimes, plus
defective Jordan and non-normal transient-growth sharpness witnesses) from Subsection 3.1
(`\label{sec:stability_gamma}`, lines 294–349) of Miha Rot, Žiga Vaupotič, Andrej Kolar-Požun,
and Gregor Kosec, *Adaptive hyperviscosity stabilisation for the RBF-FD method in solving
advection-dominated transport equations* (`arXiv:2510.18772`).

## Main declarations

- `Papers.«arxiv-2510.18772».complexSpectralRadius`,
  `Papers.«arxiv-2510.18772».matrixSpectralRadius`,
  `Papers.«arxiv-2510.18772».continuous_complexSpectralRadius`,
  `Papers.«arxiv-2510.18772».continuous_matrixSpectralRadius`,
  `Papers.«arxiv-2510.18772».matrixSpectralRadius_implicitEulerEvolution_le_one_iff`,
  `Papers.«arxiv-2510.18772».spuriousEigenvalueCount`,
  `Papers.«arxiv-2510.18772».spuriousEigenvalueCount_eq_zero_iff`.
- `Papers.«arxiv-2510.18772».IsPowerBounded`,
  `Papers.«arxiv-2510.18772».IsLaxStableFamily`,
  `Papers.«arxiv-2510.18772».discreteL2Norm_pow_mulVec_le_of_diagonalizable`,
  `Papers.«arxiv-2510.18772».isLaxStableFamily_of_diagonalizable`,
  `Papers.«arxiv-2510.18772».discreteL2Norm_pow_mulVec_le_frobenius_of_similar`,
  `Papers.«arxiv-2510.18772».isPowerBounded_of_matrixSpectralRadius_lt_one`.
- `Papers.«arxiv-2510.18772».unitJordanBlock2`,
  `Papers.«arxiv-2510.18772».not_isPowerBounded_unitJordanBlock2`,
  `Papers.«arxiv-2510.18772».transientGrowthMatrix`,
  `Papers.«arxiv-2510.18772».one_lt_opNorm_transientGrowthMatrix`.

## Source correspondence

- `adaptiveHyperviscosity.tex` (`arXiv:2510.18772`), Subsection
  `\label{sec:stability_gamma}` (lines 294–349):
  - Spectral radius, continuity, and implicit Euler stability region: `complexSpectralRadius`,
    `matrixSpectralRadius`, `continuous_matrixSpectralRadius`,
    `matrixSpectralRadius_implicitEulerEvolution_le_one_iff`, `spuriousEigenvalueCount`,
    `spuriousEigenvalueCount_eq_zero_iff`.
  - Lax-stability definition and diagonalizable condition-number bound (lines 294–307):
    `IsPowerBounded`, `IsLaxStableFamily`, `discreteL2Norm_pow_mulVec_le_of_diagonalizable`,
    `isPowerBounded_of_diagonalizable`, `isLaxStableFamily_of_diagonalizable`.
  - Non-diagonalizable Jordan / Frobenius similarity bound and Gelfand $\rho(G) < 1$ decay
    (lines 308–312): `discreteL2Norm_pow_mulVec_le_frobenius_of_similar`,
    `tendsto_opNorm_pow_zero_of_matrixSpectralRadius_lt_one`,
    `isPowerBounded_of_matrixSpectralRadius_lt_one`.
  - Unit Jordan block instability at $\rho = 1$ and non-normal transient growth (lines 307–312):
    `unitJordanBlock2`, `not_isPowerBounded_unitJordanBlock2`, `transientGrowthMatrix`,
    `one_lt_opNorm_transientGrowthMatrix`.
-/

public section

namespace Papers.arxiv_2510_18772

open Filter
open scoped Matrix Topology ENNReal NNReal Pointwise

/-! ### 1. Matrix Spectral Radius, Continuity, and Spurious Eigenvalue Count -/

section SpectralRadius
variable {ν : Type*} [Fintype ν]

omit [Fintype ν] in
private lemma map_ofReal_one' [DecidableEq ν] :
    (1 : Matrix ν ν ℝ).map Complex.ofReal = (1 : Matrix ν ν ℂ) := by
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

private lemma map_ofReal_mul' (A B : Matrix ν ν ℝ) :
    (A * B).map Complex.ofReal = A.map Complex.ofReal * B.map Complex.ofReal := by
  ext i j; simp [Matrix.mul_apply]

/-- Real-valued spectral radius $\rho(M)$ of $M \in \mathbb{C}^{\nu \times \nu}$. -/
noncomputable def complexSpectralRadius (M : Matrix ν ν ℂ) : ℝ := (spectralRadius ℂ M).toReal

theorem complexSpectralRadius_def (M : Matrix ν ν ℂ) :
    complexSpectralRadius M = (spectralRadius ℂ M).toReal := by rfl

/-- Real-valued spectral radius $\rho(G) = \rho_{\mathbb{C}}(G_{\mathbb{C}})$ of $G$. -/
noncomputable def matrixSpectralRadius (G : Matrix ν ν ℝ) : ℝ :=
  complexSpectralRadius (G.map Complex.ofReal)

theorem matrixSpectralRadius_def (G : Matrix ν ν ℝ) :
    matrixSpectralRadius G = complexSpectralRadius (G.map Complex.ofReal) := by rfl

private lemma spectralRadius_matrix_eq_ofReal_gelfandRadius [DecidableEq ν] (M : Matrix ν ν ℂ) :
    spectralRadius ℂ M =
      ENNReal.ofReal (gelfandRadius (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) M)) := by
  have hspec : spectrum ℂ (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) M) = spectrum ℂ M :=
    AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ)).toAlgEquiv M
  rw [spectralRadius_eq_of_unital, ← hspec, ← spectralRadius_eq_of_unital,
    spectrum.spectralRadius_eq_gelfandRadius]

/-- Finiteness of `spectralRadius ℂ M` for every finite-dimensional complex matrix `M`. -/
theorem spectralRadius_matrix_lt_top (M : Matrix ν ν ℂ) : spectralRadius ℂ M < ⊤ := by
  classical rw [spectralRadius_matrix_eq_ofReal_gelfandRadius]; exact ENNReal.ofReal_lt_top

private lemma complexSpectralRadius_eq_gelfandRadius [DecidableEq ν] (M : Matrix ν ν ℂ) :
    complexSpectralRadius M = gelfandRadius (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) M) := by
  rw [complexSpectralRadius_def, spectralRadius_matrix_eq_ofReal_gelfandRadius,
    ENNReal.toReal_ofReal (gelfandRadius_nonneg _)]

/-- `complexSpectralRadius M` is nonnegative. -/
theorem complexSpectralRadius_nonneg (M : Matrix ν ν ℂ) : 0 ≤ complexSpectralRadius M :=
  ENNReal.toReal_nonneg

/-- `matrixSpectralRadius G` is nonnegative. -/
theorem matrixSpectralRadius_nonneg (G : Matrix ν ν ℝ) : 0 ≤ matrixSpectralRadius G :=
  complexSpectralRadius_nonneg _

@[simp, grind =] theorem complexSpectralRadius_zero :
    complexSpectralRadius (0 : Matrix ν ν ℂ) = 0 := by simp [complexSpectralRadius_def]

@[simp, grind =] theorem matrixSpectralRadius_zero :
    matrixSpectralRadius (0 : Matrix ν ν ℝ) = 0 := by
  have h0 : (0 : Matrix ν ν ℝ).map Complex.ofReal = 0 := by ext i j; simp
  rw [matrixSpectralRadius_def, h0, complexSpectralRadius_zero]

section SpectralRadiusDecidable
variable [DecidableEq ν]

@[simp, grind =] theorem complexSpectralRadius_one [Nonempty ν] :
    complexSpectralRadius (1 : Matrix ν ν ℂ) = 1 := by simp [complexSpectralRadius_def]

@[simp, grind =] theorem matrixSpectralRadius_one [Nonempty ν] :
    matrixSpectralRadius (1 : Matrix ν ν ℝ) = 1 := by
  rw [matrixSpectralRadius_def, map_ofReal_one', complexSpectralRadius_one]

/-- Every eigenvalue $\mu \in \mathrm{spectrum}\,\mathbb{C}\,M$ satisfies $\|\mu\| \le \rho(M)$. -/
theorem norm_le_complexSpectralRadius_of_mem_spectrum {M : Matrix ν ν ℂ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ M) : ‖μ‖ ≤ complexSpectralRadius M := by
  have hle : (‖μ‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ M := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ M) ↦ (‖k‖₊ : ℝ≥0∞)) μ hμ
  simpa [complexSpectralRadius_def] using
    ENNReal.toReal_mono (spectralRadius_matrix_lt_top M).ne hle

/-- Every complex eigenvalue of $G_{\mathbb{C}}$ has modulus bounded by `matrixSpectralRadius G`. -/
theorem norm_le_matrixSpectralRadius_of_mem_spectrum {G : Matrix ν ν ℝ} {μ : ℂ}
    (hμ : μ ∈ spectrum ℂ (G.map Complex.ofReal)) : ‖μ‖ ≤ matrixSpectralRadius G :=
  norm_le_complexSpectralRadius_of_mem_spectrum hμ

/-- Attainment of `complexSpectralRadius` on `[Nonempty ν]`. -/
theorem exists_mem_spectrum_norm_eq_complexSpectralRadius [Nonempty ν] (M : Matrix ν ν ℂ) :
    ∃ μ ∈ spectrum ℂ M, ‖μ‖ = complexSpectralRadius M := by
  let T := Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) M
  obtain ⟨μ, hμT, hnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T
  have hspec : spectrum ℂ T = spectrum ℂ M :=
    AlgEquiv.spectrum_eq (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ)).toAlgEquiv M
  refine ⟨μ, hspec ▸ hμT, ?_⟩
  rw [complexSpectralRadius_def, spectralRadius_eq_of_unital, ← hspec,
    ← spectralRadius_eq_of_unital, ← hnorm]; simp

/-- Attainment of `matrixSpectralRadius` on `[Nonempty ν]`. -/
theorem exists_mem_spectrum_norm_eq_matrixSpectralRadius [Nonempty ν] (G : Matrix ν ν ℝ) :
    ∃ μ ∈ spectrum ℂ (G.map Complex.ofReal), ‖μ‖ = matrixSpectralRadius G :=
  exists_mem_spectrum_norm_eq_complexSpectralRadius (G.map Complex.ofReal)

/-- Upper-bound characterization of `matrixSpectralRadius` on `[Nonempty ν]`. -/
theorem matrixSpectralRadius_le_iff_forall_mem_spectrum [Nonempty ν] {G : Matrix ν ν ℝ} {r : ℝ} :
    matrixSpectralRadius G ≤ r ↔ ∀ μ ∈ spectrum ℂ (G.map Complex.ofReal), ‖μ‖ ≤ r := by
  refine ⟨fun hr μ hμ ↦ (norm_le_matrixSpectralRadius_of_mem_spectrum hμ).trans hr, fun h ↦ ?_⟩
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matrixSpectralRadius G
  exact hnorm ▸ h μ hμ

/-- **Implicit Euler spectral-radius stability region equivalence**: on `[Nonempty ν]` when
`IsUnit (1 - Δt • D_hat)`, `matrixSpectralRadius (implicitEulerEvolution Δt D_hat) ≤ 1` iff every
complex eigenvalue of `D_hat` lies in `implicitEulerStabilityRegion Δt`. -/
theorem matrixSpectralRadius_implicitEulerEvolution_le_one_iff [Nonempty ν] {Δt : ℝ}
    {D_hat : Matrix ν ν ℝ} (hu : IsUnit (1 - Δt • D_hat)) :
    matrixSpectralRadius (implicitEulerEvolution Δt D_hat) ≤ 1 ↔
      ∀ z ∈ spectrum ℂ (D_hat.map Complex.ofReal), z ∈ implicitEulerStabilityRegion Δt :=
  matrixSpectralRadius_le_iff_forall_mem_spectrum.trans
    (norm_le_one_on_spectrum_implicitEulerEvolution_iff hu)

/-- Number of spurious complex eigenvalues (counted with algebraic multiplicity) of a real
evolution matrix $G$ having magnitude strictly greater than $1$. -/
noncomputable def spuriousEigenvalueCount (G : Matrix ν ν ℝ) : ℕ :=
  (@Multiset.filter ℂ (fun μ : ℂ ↦ 1 < ‖μ‖) (Classical.decPred _)
    (G.map Complex.ofReal).charpoly.roots).card

theorem spuriousEigenvalueCount_def (G : Matrix ν ν ℝ) :
    spuriousEigenvalueCount G =
      (@Multiset.filter ℂ (fun μ : ℂ ↦ 1 < ‖μ‖) (Classical.decPred _)
        (G.map Complex.ofReal).charpoly.roots).card := by
  rfl

/-- On `[Nonempty ν]`, `spuriousEigenvalueCount G = 0` iff `matrixSpectralRadius G ≤ 1`. -/
theorem spuriousEigenvalueCount_eq_zero_iff [Nonempty ν] (G : Matrix ν ν ℝ) :
    spuriousEigenvalueCount G = 0 ↔ matrixSpectralRadius G ≤ 1 := by
  rw [spuriousEigenvalueCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil,
    matrixSpectralRadius_le_iff_forall_mem_spectrum]
  set M := G.map Complex.ofReal
  refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · have hroot := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mpr
      (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ)
    exact not_lt.mp (h μ hroot)
  · have hspec := Matrix.mem_spectrum_of_isRoot_charpoly
      ((Polynomial.mem_roots M.charpoly_monic.ne_zero).mp hμ)
    exact not_lt_of_ge (h μ hspec)

private lemma exists_charpoly_root_tuple (M : Matrix ν ν ℂ) :
    ∃ Λ : Fin (Fintype.card ν) → ℂ, (∀ i, ‖Λ i‖ ≤ complexSpectralRadius M) ∧
      ∀ z : ℂ, M.charpoly.eval z = ∏ i : Fin (Fintype.card ν), (z - Λ i) := by
  have hsplit : M.charpoly.Splits := IsAlgClosed.splits M.charpoly
  set L : List ℂ := M.charpoly.roots.toList
  have hlen : L.length = Fintype.card ν := by
    simp [L, Polynomial.splits_iff_card_roots.mp hsplit, Matrix.charpoly_natDegree_eq_dim]
  let Λ : Fin (Fintype.card ν) → ℂ := fun i ↦ L[i.1]'((i.isLt).trans_eq hlen.symm)
  refine ⟨Λ, fun i ↦ ?_, fun z ↦ ?_⟩
  · have hroot : M.charpoly.IsRoot (Λ i) := (Polynomial.mem_roots M.charpoly_monic.ne_zero).mp
      (Multiset.mem_toList.mp (List.getElem_mem _))
    exact norm_le_complexSpectralRadius_of_mem_spectrum
      (Matrix.mem_spectrum_of_isRoot_charpoly hroot)
  · have hlist_eq : L = List.ofFn Λ := List.ext_getElem (by simp [hlen]) (fun _ _ _ ↦ by simp [Λ])
    conv_lhs => rw [hsplit.eq_prod_roots_of_monic M.charpoly_monic,
      ← Multiset.coe_toList M.charpoly.roots, show M.charpoly.roots.toList = List.ofFn Λ from
        hlist_eq, Multiset.map_coe, Multiset.prod_coe, Polynomial.eval_list_prod, List.map_ofFn]
    simp [Function.comp_def, List.prod_ofFn]

end SpectralRadiusDecidable

private lemma upperSemicontinuous_complexSpectralRadius :
    UpperSemicontinuous (complexSpectralRadius (ν := ν)) := by
  classical
  intro M₀ b hb; rw [complexSpectralRadius_eq_gelfandRadius] at hb
  obtain ⟨k, hkb, hk_ne⟩ := (((tendsto_gelfandRadius
    (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) M₀)).eventually (gt_mem_nhds hb)).and
    (eventually_ne_atTop 0)).exists
  have hk_pos : 0 < (k : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk_ne))
  have hcont : Continuous fun M : Matrix ν ν ℂ ↦
      ‖(Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) M) ^ k‖ ^ (k : ℝ)⁻¹ :=
    (Real.continuous_rpow_const hk_pos.le).comp
      (continuous_norm.comp ((Matrix.continuous_toEuclideanCLM (ι := ν) (𝕜 := ℂ)).pow k))
  filter_upwards [hcont.tendsto M₀ (gt_mem_nhds hkb)] with M hM
  rw [complexSpectralRadius_eq_gelfandRadius]; exact (gelfandRadius_le_norm_pow _ hk_ne).trans_lt hM

private lemma lowerSemicontinuous_complexSpectralRadius :
    LowerSemicontinuous (complexSpectralRadius (ν := ν)) := by
  classical
  open scoped Matrix.Norms.L2Operator in
  rcases isEmpty_or_nonempty ν with hEmpty | hNonempty
  · exact continuous_of_discreteTopology.lowerSemicontinuous
  intro M₀ a ha
  by_cases ha0 : a < 0
  · exact Eventually.of_forall fun M ↦ ha0.trans_le (complexSpectralRadius_nonneg M)
  by_contra hnot; rw [Filter.not_eventually] at hnot
  obtain ⟨seq, hseq_lim, hseq_le⟩ := exists_seq_forall_of_frequently hnot
  choose Λ hΛ_norm hΛ_eval using fun k ↦ exists_charpoly_root_tuple (seq k)
  have hΛ_ball : ∀ k, Λ k ∈ Metric.closedBall (0 : Fin (Fintype.card ν) → ℂ) a := fun k ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg (not_lt.mp ha0)).mpr fun i ↦
      (hΛ_norm k i).trans (not_lt.mp (hseq_le k))
  obtain ⟨Λ_star, hΛ_star_ball, φ, hφ_mono, hΛ_subseq⟩ :=
    (isCompact_closedBall (0 : Fin (Fintype.card ν) → ℂ) a).tendsto_subseq hΛ_ball
  obtain ⟨μ_star, hμ_mem, hμ_norm⟩ := exists_mem_spectrum_norm_eq_complexSpectralRadius M₀
  have hcont_det : Continuous fun M : Matrix ν ν ℂ ↦ (Matrix.scalar ν μ_star - M).det := by fun_prop
  have hlhs : Tendsto (fun j ↦ (seq (φ j)).charpoly.eval μ_star) atTop (𝓝 0) := by
    rw [funext fun j ↦ Matrix.eval_charpoly (seq (φ j)) μ_star,
      ← (Matrix.mem_spectrum_iff_isRoot_charpoly.mp hμ_mem).eq_zero,
      Matrix.eval_charpoly M₀ μ_star]
    exact (hcont_det.tendsto M₀).comp (hseq_lim.comp hφ_mono.tendsto_atTop)
  have hcont_prod : Continuous fun x : Fin (Fintype.card ν) → ℂ ↦
      ∏ i : Fin (Fintype.card ν), (μ_star - x i) := by fun_prop
  have hprod_zero : (∏ i : Fin (Fintype.card ν), (μ_star - Λ_star i)) = 0 :=
    tendsto_nhds_unique (((hcont_prod.tendsto Λ_star).comp hΛ_subseq).congr
      fun j ↦ (hΛ_eval (φ j) μ_star).symm) hlhs
  obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hprod_zero
  have hnorm_le_a : ‖μ_star‖ ≤ a := by
    rw [sub_eq_zero.mp hi₀]
    exact (norm_le_pi_norm Λ_star i₀).trans (by simpa [Metric.mem_closedBall] using hΛ_star_ball)
  linarith [hμ_norm]

/-- **Continuity of the complex matrix spectral radius** on `Matrix ν ν ℂ`. -/
@[fun_prop] theorem continuous_complexSpectralRadius :
    Continuous (complexSpectralRadius (ν := ν)) :=
  continuous_iff_lower_upperSemicontinuous.mpr
    ⟨lowerSemicontinuous_complexSpectralRadius, upperSemicontinuous_complexSpectralRadius⟩

/-- **Continuity of the real matrix spectral radius** on `Matrix ν ν ℝ`. -/
@[fun_prop] theorem continuous_matrixSpectralRadius :
    Continuous (matrixSpectralRadius (ν := ν)) := by
  have hmap : Continuous fun G : Matrix ν ν ℝ ↦ G.map Complex.ofReal :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      Complex.continuous_ofReal.comp ((continuous_apply j).comp (continuous_apply i))
  exact continuous_complexSpectralRadius.comp hmap

end SpectralRadius

/-! ### 2. Lax-Stability, Diagonalizable and Jordan Bounds, and Non-Normality Witnesses -/

section LaxStability

section SingleMatrix
variable {ν : Type*} [Fintype ν] [DecidableEq ν]

private lemma map_ofReal_pow (G : Matrix ν ν ℝ) (n : ℕ) :
    (G ^ n).map Complex.ofReal = (G.map Complex.ofReal) ^ n := by
  induction n with
  | zero => exact map_ofReal_one'
  | succ k ih => rw [pow_succ, map_ofReal_mul', ih, pow_succ]

/-- Euclidean operator-norm preservation under complexification `A ↦ A.map Complex.ofReal`. -/
theorem norm_toEuclideanCLM_map_ofReal (A : Matrix ν ν ℝ) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) (A.map Complex.ofReal)‖ =
      ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A‖ := by
  set T_R := Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) A
  set T_C := Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) (A.map Complex.ofReal)
  refine le_antisymm (T_C.opNorm_le_bound (norm_nonneg T_R) fun z ↦ ?_)
    (T_R.opNorm_le_bound (norm_nonneg T_C) fun x ↦ ?_)
  · let x : EuclideanSpace ℝ ν := WithLp.toLp 2 fun i ↦ (z.ofLp i).re
    let y : EuclideanSpace ℝ ν := WithLp.toLp 2 fun i ↦ (z.ofLp i).im
    have hz_sq : ‖z‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, x, y, Real.norm_eq_abs, sq_abs,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    have hTz_sq : ‖T_C z‖ ^ 2 = ‖T_R x‖ ^ 2 + ‖T_R y‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq, T_C, T_R, Matrix.ofLp_toEuclideanCLM, x, y,
        Real.norm_eq_abs, sq_abs, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : ((A.map Complex.ofReal) *ᵥ z.ofLp) i =
          (((A *ᵥ fun j ↦ (z.ofLp j).re) i : ℝ) : ℂ) +
            (((A *ᵥ fun j ↦ (z.ofLp j).im) i : ℝ) : ℂ) * Complex.I := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.ofReal_sum,
          Complex.ofReal_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        conv_lhs => rw [← Complex.re_add_im (z.ofLp j)]
        ring
      rw [hcoord, ← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply, sq]
    have hx_le := (pow_le_pow_left₀ (norm_nonneg _) (T_R.le_opNorm x) 2).trans_eq (mul_pow _ _ 2)
    have hy_le := (pow_le_pow_left₀ (norm_nonneg _) (T_R.le_opNorm y) 2).trans_eq (mul_pow _ _ 2)
    have hsq_le : ‖T_C z‖ ^ 2 ≤ (‖T_R‖ * ‖z‖) ^ 2 := by
      rw [hTz_sq, mul_pow, hz_sq, mul_add]; exact add_le_add hx_le hy_le
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq_le
  · let z : EuclideanSpace ℂ ν := WithLp.toLp 2 (Complex.ofReal ∘ x.ofLp)
    have hz_norm : ‖z‖ = ‖x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [z, Function.comp_apply, Complex.norm_real]
    have hTz_norm : ‖T_C z‖ = ‖T_R x‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcoord : (T_C z).ofLp i = ((T_R x).ofLp i : ℂ) := by
        simp [T_C, T_R, z, Matrix.mulVec, dotProduct, Function.comp_apply]
      change ‖(T_C z).ofLp i‖ ^ 2 = ‖(T_R x).ofLp i‖ ^ 2; rw [hcoord, Complex.norm_real]
    simpa only [hTz_norm, hz_norm] using T_C.le_opNorm z

/-- Power boundedness of $G \in \mathbb{R}^{\nu \times \nu}$ in `discreteL2Norm`. -/
def IsPowerBounded (volΩ : ℝ) (G : Matrix ν ν ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ (n : ℕ) (u₀ : ν → ℝ),
    discreteL2Norm volΩ ((G ^ n) *ᵥ u₀) ≤ C * discreteL2Norm volΩ u₀

theorem isPowerBounded_def (volΩ : ℝ) (G : Matrix ν ν ℝ) :
    IsPowerBounded volΩ G = (∃ C > (0 : ℝ), ∀ (n : ℕ) (u₀ : ν → ℝ),
      discreteL2Norm volΩ ((G ^ n) *ᵥ u₀) ≤ C * discreteL2Norm volΩ u₀) := by rfl

@[simp, grind =] theorem isPowerBounded_iff {volΩ : ℝ} {G : Matrix ν ν ℝ} :
    IsPowerBounded volΩ G ↔ ∃ C > (0 : ℝ), ∀ (n : ℕ) (u₀ : ν → ℝ),
      discreteL2Norm volΩ ((G ^ n) *ᵥ u₀) ≤ C * discreteL2Norm volΩ u₀ := Iff.rfl

/-- Equivalence between `IsPowerBounded volΩ G` and uniform Euclidean operator-norm boundedness of
`G ^ n` when `[Nonempty ν]` and $\mathrm{vol}\Omega > 0$. -/
theorem isPowerBounded_iff_exists_opNorm_pow_le [Nonempty ν] {volΩ : ℝ} (hvol : 0 < volΩ)
    {G : Matrix ν ν ℝ} :
    IsPowerBounded volΩ G ↔
      ∃ C > (0 : ℝ), ∀ n : ℕ, ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ n)‖ ≤ C := by
  refine ⟨fun ⟨C, hC, hbound⟩ ↦ ⟨C, hC, fun n ↦ ?_⟩, fun ⟨C, hC, hbound⟩ ↦ ⟨C, hC, fun n u₀ ↦ ?_⟩⟩
  · rw [← discreteOpNorm_eq_opNorm hvol (G ^ n), discreteOpNorm_def]
    obtain ⟨i₀⟩ := ‹Nonempty ν›; let x₀ : ν → ℝ := Pi.single i₀ 1
    have hx₀_ne := mt (discreteL2Norm_eq_zero_iff hvol x₀).mp
      (fun h0 ↦ (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [x₀] using congr_fun h0 i₀))
    refine csSup_le ⟨_, x₀, hx₀_ne, rfl⟩ ?_; rintro _ ⟨x, hx, rfl⟩
    exact (div_le_iff₀ (lt_of_le_of_ne (discreteL2Norm_nonneg volΩ x) (Ne.symm hx))).mpr
      (hbound n x)
  · exact (discreteL2Norm_mulVec_le_opNorm_mul hvol.le (G ^ n) u₀).trans
      (mul_le_mul_of_nonneg_right (hbound n) (discreteL2Norm_nonneg volΩ u₀))

private lemma conj_pow_of_isUnit {R : Type*} [CommRing R] {U : Matrix ν ν R} (hU : IsUnit U)
    (B : Matrix ν ν R) (n : ℕ) : (U * B * U⁻¹) ^ n = U * B ^ n * U⁻¹ := by
  have hdetU := U.isUnit_iff_isUnit_det.mp hU
  induction n with
  | zero => simp [Matrix.mul_nonsing_inv U hdetU]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc (U * B ^ k * U⁻¹) * (U * B * U⁻¹) = U * B ^ k * (U⁻¹ * U) * B * U⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = U * (B ^ k * B) * U⁻¹ := by
          rw [Matrix.nonsing_inv_mul U hdetU, Matrix.mul_one, Matrix.mul_assoc U (B ^ k) B]

private lemma opNorm_pow_le_l2CondNumber_mul_of_similar {G : Matrix ν ν ℝ} {U B : Matrix ν ν ℂ}
    (hU : IsUnit U) (hsim : G.map Complex.ofReal = U * B * U⁻¹) (n : ℕ) :
    ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ n)‖ ≤
      U.l2CondNumber * ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) (B ^ n)‖ := by
  open scoped Matrix.Norms.L2Operator in
  rw [← norm_toEuclideanCLM_map_ofReal (G ^ n), map_ofReal_pow, hsim, conj_pow_of_isUnit hU B n,
    Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_toEuclideanCLM, U.l2CondNumber_def]
  exact ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans_eq (by ring)

/-- **Spectral radius of a diagonalizable real matrix**: if `[Nonempty ν]`, `IsUnit U`, and
`G.map Complex.ofReal = U * Matrix.diagonal d * U⁻¹`, then
`matrixSpectralRadius G = sup_i ‖d i‖`. -/
theorem matrixSpectralRadius_eq_sup_norm_of_diagonalizable [Nonempty ν] {G : Matrix ν ν ℝ}
    {U : Matrix ν ν ℂ} {d : ν → ℂ} (hU : IsUnit U)
    (hdiag : G.map Complex.ofReal = U * Matrix.diagonal d * U⁻¹) :
    matrixSpectralRadius G = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ‖d i‖) := by
  have hdetU := U.isUnit_iff_isUnit_det.mp hU
  have hchar : (G.map Complex.ofReal).charpoly = (Matrix.diagonal d).charpoly := by
    rw [hdiag, Matrix.mul_assoc U (Matrix.diagonal d) U⁻¹, Matrix.charpoly_mul_comm,
      Matrix.mul_assoc (Matrix.diagonal d) U⁻¹ U, Matrix.nonsing_inv_mul U hdetU, Matrix.mul_one]
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (G.map Complex.ofReal) ↔ ∃ i : ν, d i = μ := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, hchar,
      Matrix.charpoly_diagonal, Polynomial.eval_prod, Finset.prod_eq_zero_iff]
    simp [sub_eq_zero, eq_comm]
  refine le_antisymm ?_ (Finset.sup'_le Finset.univ_nonempty (fun i ↦ ‖d i‖) fun i _ ↦
    norm_le_matrixSpectralRadius_of_mem_spectrum ((hspec (d i)).mpr ⟨i, rfl⟩))
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matrixSpectralRadius G
  obtain ⟨i, rfl⟩ := (hspec μ).mp hμ
  rw [← hnorm]; exact Finset.le_sup' (fun j ↦ ‖d j‖) (Finset.mem_univ i)

/-- **Diagonalizable spectral-radius stability bound**: if `[Nonempty ν]`,
$\mathrm{vol}\Omega \ge 0$, `IsUnit U`, and $G_{\mathbb{C}} = U \mathrm{diag}(d) U^{-1}$, then
$\|G^n u_0\|_h \le \kappa_2(U) \rho(G)^n \|u_0\|_h$. -/
theorem discreteL2Norm_pow_mulVec_le_of_diagonalizable [Nonempty ν] {volΩ : ℝ} (hvol : 0 ≤ volΩ)
    {G : Matrix ν ν ℝ} {U : Matrix ν ν ℂ} {d : ν → ℂ} (hU : IsUnit U)
    (hdiag : G.map Complex.ofReal = U * Matrix.diagonal d * U⁻¹) (n : ℕ) (u₀ : ν → ℝ) :
    discreteL2Norm volΩ ((G ^ n) *ᵥ u₀) ≤
      U.l2CondNumber * (matrixSpectralRadius G) ^ n * discreteL2Norm volΩ u₀ := by
  open scoped Matrix.Norms.L2Operator in
  have hdiag_norm : ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) (Matrix.diagonal d ^ n)‖ ≤
      (matrixSpectralRadius G) ^ n := by
    rw [Matrix.diagonal_pow, Matrix.l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg (pow_nonneg (matrixSpectralRadius_nonneg G) n)).mpr fun i ↦ ?_
    rw [Pi.pow_apply, norm_pow, matrixSpectralRadius_eq_sup_norm_of_diagonalizable hU hdiag]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (Finset.le_sup' (fun j ↦ ‖d j‖) (Finset.mem_univ i)) n
  have hGn := (opNorm_pow_le_l2CondNumber_mul_of_similar hU hdiag n).trans
    (mul_le_mul_of_nonneg_left hdiag_norm U.l2CondNumber_nonneg)
  exact (discreteL2Norm_mulVec_le_opNorm_mul hvol (G ^ n) u₀).trans
    (mul_le_mul_of_nonneg_right hGn (discreteL2Norm_nonneg volΩ u₀))

/-- Single-matrix power boundedness for a diagonalizable evolution matrix with $\rho(G) \le 1$. -/
theorem isPowerBounded_of_diagonalizable [Nonempty ν] {volΩ : ℝ} (hvol : 0 ≤ volΩ)
    {G : Matrix ν ν ℝ} {U : Matrix ν ν ℂ} {d : ν → ℂ} (hU : IsUnit U)
    (hdiag : G.map Complex.ofReal = U * Matrix.diagonal d * U⁻¹)
    (hρ : matrixSpectralRadius G ≤ 1) : IsPowerBounded volΩ G := by
  refine ⟨U.l2CondNumber, zero_lt_one.trans_le (Matrix.one_le_l2CondNumber hU), fun n u₀ ↦ ?_⟩
  refine (discreteL2Norm_pow_mulVec_le_of_diagonalizable hvol hU hdiag n u₀).trans ?_
  have hpow : (matrixSpectralRadius G) ^ n ≤ 1 := pow_le_one₀ (matrixSpectralRadius_nonneg G) hρ
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow U.l2CondNumber_nonneg)
    (discreteL2Norm_nonneg volΩ u₀)).trans_eq (by ring)

section SimilarityFrobeniusBound
open scoped Matrix.Norms.Frobenius

/-- **Jordan / similarity Frobenius stability bound**: if $\mathrm{vol}\Omega \ge 0$, `IsUnit U`,
and $G_{\mathbb{C}} = U J U^{-1}$, then
$\|G^n u_0\|_h \le \kappa_2(U) \|J^n\|_2 \|u_0\|_h \le \kappa_2(U) \|J^n\|_F \|u_0\|_h$. -/
theorem discreteL2Norm_pow_mulVec_le_frobenius_of_similar {volΩ : ℝ} (hvol : 0 ≤ volΩ)
    {G : Matrix ν ν ℝ} {U J : Matrix ν ν ℂ} (hU : IsUnit U)
    (hsim : G.map Complex.ofReal = U * J * U⁻¹) (n : ℕ) (u₀ : ν → ℝ) :
    discreteL2Norm volΩ ((G ^ n) *ᵥ u₀) ≤
        U.l2CondNumber * ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) (J ^ n)‖ *
          discreteL2Norm volΩ u₀ ∧
      U.l2CondNumber * ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℂ) (J ^ n)‖ *
          discreteL2Norm volΩ u₀ ≤
        U.l2CondNumber * ‖J ^ n‖ * discreteL2Norm volΩ u₀ :=
  ⟨(discreteL2Norm_mulVec_le_opNorm_mul hvol (G ^ n) u₀).trans
      (mul_le_mul_of_nonneg_right (opNorm_pow_le_l2CondNumber_mul_of_similar hU hsim n)
        (discreteL2Norm_nonneg volΩ u₀)),
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Matrix.opNorm_toEuclideanLin_le_frobenius_norm (J ^ n))
        U.l2CondNumber_nonneg)
      (discreteL2Norm_nonneg volΩ u₀)⟩

end SimilarityFrobeniusBound

private lemma gelfandRadius_toEuclideanCLM_real_eq_matrixSpectralRadius (G : Matrix ν ν ℝ) :
    gelfandRadius (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) G) = matrixSpectralRadius G := by
  rw [matrixSpectralRadius_def, complexSpectralRadius_eq_gelfandRadius]
  refine gelfandRadius_eq_of_norm_pow_eq fun n ↦ ?_
  rw [← map_pow, ← map_pow, ← map_ofReal_pow, norm_toEuclideanCLM_map_ofReal]

/-- **Gelfand / Horn–Johnson strict spectral-radius decay**: for any square real matrix $G$ with
$\rho(G) < 1$, $\|G^n\|_2 \to 0$ as $n \to \infty$. -/
theorem tendsto_opNorm_pow_zero_of_matrixSpectralRadius_lt_one {G : Matrix ν ν ℝ}
    (hρ : matrixSpectralRadius G < 1) :
    Tendsto (fun n : ℕ ↦ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ n)‖) atTop (𝓝 0) := by
  let r : ℝ := (matrixSpectralRadius G + 1) / 2
  have hr_gt : gelfandRadius (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) G) < r := by
    rw [gelfandRadius_toEuclideanCLM_real_eq_matrixSpectralRadius]; dsimp [r]; linarith
  have hr0 : 0 ≤ r := by have := matrixSpectralRadius_nonneg G; dsimp [r]; linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt
    (Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) G) hr_gt
  have hbound (n : ℕ) : ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ n)‖ ≤ C * r ^ n := by
    rw [map_pow]; exact hC n
  have hlim : Tendsto (fun n : ℕ ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 (by dsimp [r]; linarith)).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbound hlim

/-- **Unconditional Gelfand / Horn–Johnson Lax-stability (`matrixSpectralRadius G < 1`)**: if
$\rho(G) < 1$ and $\mathrm{vol}\Omega \ge 0$, then $\|G^n\|_2 \to 0$ and `IsPowerBounded volΩ G`. -/
theorem isPowerBounded_of_matrixSpectralRadius_lt_one {volΩ : ℝ} (hvol : 0 ≤ volΩ)
    {G : Matrix ν ν ℝ} (hρ : matrixSpectralRadius G < 1) :
    Tendsto (fun n : ℕ ↦ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ n)‖) atTop (𝓝 0) ∧
      IsPowerBounded volΩ G := by
  have htend := tendsto_opNorm_pow_zero_of_matrixSpectralRadius_lt_one hρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds zero_lt_one))
  let C : ℝ := (Finset.range (N + 1)).sup' (by simp)
    (fun k ↦ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ k)‖) ⊔ 1
  refine ⟨htend, C, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun n u₀ ↦ ?_⟩
  have hop_le : ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ n)‖ ≤ C := by
    by_cases hn : n < N + 1
    · exact (Finset.le_sup' (fun k ↦ ‖Matrix.toEuclideanCLM (n := ν) (𝕜 := ℝ) (G ^ k)‖)
        (Finset.mem_range.mpr hn)).trans (le_max_left _ _)
    · exact (hN n (by omega)).le.trans (le_max_right _ _)
  exact (discreteL2Norm_mulVec_le_opNorm_mul hvol (G ^ n) u₀).trans
    (mul_le_mul_of_nonneg_right hop_le (discreteL2Norm_nonneg volΩ u₀))

end SingleMatrix

section FamilyStability
variable {ι : Type*} {ν : ι → Type*} [∀ i, Fintype (ν i)] [∀ i, DecidableEq (ν i)]

/-- Uniform Lax-stability of a family $(G_i)_{i \in \iota}$ across refinement indices $i$. -/
def IsLaxStableFamily (volΩ : ι → ℝ) (G : ∀ i, Matrix (ν i) (ν i) ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ (i : ι) (n : ℕ) (u₀ : ν i → ℝ),
    discreteL2Norm (volΩ i) ((G i ^ n) *ᵥ u₀) ≤ C * discreteL2Norm (volΩ i) u₀

theorem isLaxStableFamily_def (volΩ : ι → ℝ) (G : ∀ i, Matrix (ν i) (ν i) ℝ) :
    IsLaxStableFamily volΩ G = (∃ C > (0 : ℝ), ∀ (i : ι) (n : ℕ) (u₀ : ν i → ℝ),
      discreteL2Norm (volΩ i) ((G i ^ n) *ᵥ u₀) ≤ C * discreteL2Norm (volΩ i) u₀) := by rfl

@[simp, grind =] theorem isLaxStableFamily_iff {volΩ : ι → ℝ} {G : ∀ i, Matrix (ν i) (ν i) ℝ} :
    IsLaxStableFamily volΩ G ↔ ∃ C > (0 : ℝ), ∀ (i : ι) (n : ℕ) (u₀ : ν i → ℝ),
      discreteL2Norm (volΩ i) ((G i ^ n) *ᵥ u₀) ≤ C * discreteL2Norm (volΩ i) u₀ := Iff.rfl

/-- Every member of a Lax-stable family is individually power bounded. -/
theorem IsLaxStableFamily.isPowerBounded {volΩ : ι → ℝ} {G : ∀ i, Matrix (ν i) (ν i) ℝ}
    (h : IsLaxStableFamily volΩ G) (i : ι) : IsPowerBounded (volΩ i) (G i) :=
  let ⟨C, hC, hbound⟩ := h; ⟨C, hC, hbound i⟩

/-- **Uniform family Lax-stability criterion for diagonalizable evolution matrices**: if each $G_i$
is complex-diagonalizable via $U_i$ with $\rho(G_i) \le 1$ and $\kappa_2(U_i) \le K$ ($K > 0$), then
the family $(G_i)_{i \in \iota}$ is Lax-stable. -/
theorem isLaxStableFamily_of_diagonalizable [∀ i, Nonempty (ν i)] {volΩ : ι → ℝ}
    (hvol : ∀ i, 0 ≤ volΩ i) {G : ∀ i, Matrix (ν i) (ν i) ℝ} {U : ∀ i, Matrix (ν i) (ν i) ℂ}
    {d : ∀ i, ν i → ℂ} (hU : ∀ i, IsUnit (U i))
    (hdiag : ∀ i, (G i).map Complex.ofReal = U i * Matrix.diagonal (d i) * (U i)⁻¹)
    (hρ : ∀ i, matrixSpectralRadius (G i) ≤ 1) {K : ℝ} (hK : 0 < K)
    (hcond : ∀ i, (U i).l2CondNumber ≤ K) : IsLaxStableFamily volΩ G := by
  refine ⟨K, hK, fun i n u₀ ↦ ?_⟩
  have hpow : (matrixSpectralRadius (G i)) ^ n ≤ 1 :=
    pow_le_one₀ (matrixSpectralRadius_nonneg (G i)) (hρ i)
  refine (discreteL2Norm_pow_mulVec_le_of_diagonalizable (hvol i) (hU i) (hdiag i) n u₀).trans ?_
  have hprod : (U i).l2CondNumber * (matrixSpectralRadius (G i)) ^ n ≤ K :=
    ((mul_le_mul_of_nonneg_left hpow (U i).l2CondNumber_nonneg).trans_eq (mul_one _)).trans
      (hcond i)
  exact mul_le_mul_of_nonneg_right hprod (discreteL2Norm_nonneg (volΩ i) u₀)

end FamilyStability

/-! #### Sharpness and Non-Normality Witnesses on $\mathbb{R}^{2 \times 2}$ -/

/-- Defective $2 \times 2$ unit Jordan block $\begin{bmatrix} 1 & 1 \\ 0 & 1 \end{bmatrix}$. -/
def unitJordanBlock2 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]

theorem unitJordanBlock2_def : unitJordanBlock2 = Matrix.of ![![1, 1], ![0, 1]] := by rfl

/-- Power formula `unitJordanBlock2 ^ n = Matrix.of ![![1, n], ![0, 1]]`. -/
theorem unitJordanBlock2_pow (n : ℕ) :
    unitJordanBlock2 ^ n = Matrix.of ![![1, (n : ℝ)], ![0, 1]] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, ih, unitJordanBlock2_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

@[simp, grind =] theorem matrixSpectralRadius_unitJordanBlock2 :
    matrixSpectralRadius unitJordanBlock2 = 1 := by
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ (unitJordanBlock2.map Complex.ofReal) ↔ μ = 1 := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
      Matrix.det_fin_two]
    simp only [unitJordanBlock2_def, Matrix.sub_apply, Matrix.scalar_apply, Matrix.diagonal_apply,
      ↓reduceIte, Fin.isValue, one_ne_zero, Matrix.map_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Complex.ofReal_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.ofReal_zero, sub_zero, mul_zero]
    exact ⟨fun h ↦ sub_eq_zero.mp (mul_self_eq_zero.mp h), fun h ↦ by rw [h]; ring⟩
  obtain ⟨μ, hμ, hnorm⟩ := exists_mem_spectrum_norm_eq_matrixSpectralRadius unitJordanBlock2
  rw [← hnorm, (hspec μ).mp hμ, norm_one]

/-- Linear Euclidean operator-norm growth $n \le \|\mathrm{unitJordanBlock2}^n\|_2$. -/
theorem natCast_le_opNorm_unitJordanBlock2_pow (n : ℕ) :
    (n : ℝ) ≤ ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (unitJordanBlock2 ^ n)‖ := by
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
  have hsq : (n : ℝ) ^ 2 ≤
      ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (unitJordanBlock2 ^ n) e₁‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₁, unitJordanBlock2_pow]
  have hop := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (unitJordanBlock2 ^ n)).le_opNorm e₁
  rw [he₁_norm, mul_one] at hop
  exact ((sq_le_sq₀ (Nat.cast_nonneg n) (norm_nonneg _)).mp hsq).trans hop

/-- **Jordan instability witness**: `unitJordanBlock2` has $\rho = 1$ yet `¬ IsPowerBounded 1`. -/
theorem not_isPowerBounded_unitJordanBlock2 : ¬ IsPowerBounded 1 unitJordanBlock2 := by
  intro hpb
  obtain ⟨C, _, hC⟩ := (isPowerBounded_iff_exists_opNorm_pow_le zero_lt_one).mp hpb
  obtain ⟨n, hn⟩ := exists_nat_gt C
  exact hn.not_ge ((natCast_le_opNorm_unitJordanBlock2_pow n).trans (hC n))

/-- Non-normal $2 \times 2$ matrix $\begin{bmatrix} 1/2 & \alpha/2 \\ 0 & 1/4 \end{bmatrix}$
exhibiting single-step transient growth ($\|G\|_2 > 1$) for $\alpha > 2$ while $\rho(G) = 1/2$. -/
noncomputable def transientGrowthMatrix (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1 / 2, α / 2], ![0, 1 / 4]]

theorem transientGrowthMatrix_def (α : ℝ) :
    transientGrowthMatrix α = Matrix.of ![![1 / 2, α / 2], ![0, 1 / 4]] := by rfl

@[simp, grind =] theorem matrixSpectralRadius_transientGrowthMatrix (α : ℝ) :
    matrixSpectralRadius (transientGrowthMatrix α) = 1 / 2 := by
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ ((transientGrowthMatrix α).map Complex.ofReal) ↔
      μ = 1 / 2 ∨ μ = 1 / 4 := fun μ ↦ by
    rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def, Matrix.eval_charpoly,
      Matrix.det_fin_two]
    simp only [transientGrowthMatrix_def, Matrix.sub_apply, Matrix.scalar_apply,
      Matrix.diagonal_apply, ↓reduceIte, Fin.isValue, one_ne_zero, Matrix.map_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_zero,
      sub_zero, mul_zero, mul_eq_zero, sub_eq_zero]
  have hge : 1 / 2 ≤ matrixSpectralRadius (transientGrowthMatrix α) := by
    simpa using norm_le_matrixSpectralRadius_of_mem_spectrum ((hspec (1 / 2)).mpr (Or.inl rfl))
  obtain ⟨μ, hμ, hnorm⟩ :=
    exists_mem_spectrum_norm_eq_matrixSpectralRadius (transientGrowthMatrix α)
  refine le_antisymm ?_ hge; rw [← hnorm]
  rcases (hspec μ).mp hμ with rfl | rfl <;> norm_num

/-- **Non-normal transient growth witness**: for $\alpha > 2$, `transientGrowthMatrix α` is
non-normal with `matrixSpectralRadius < 1` yet
$1 < \|\mathrm{transientGrowthMatrix}\,\alpha\|_2$. -/
theorem one_lt_opNorm_transientGrowthMatrix {α : ℝ} (hα : 2 < α) :
    (transientGrowthMatrix α)ᵀ * transientGrowthMatrix α ≠
        transientGrowthMatrix α * (transientGrowthMatrix α)ᵀ ∧
      matrixSpectralRadius (transientGrowthMatrix α) < 1 ∧
      1 < ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (transientGrowthMatrix α)‖ := by
  refine ⟨?_, by rw [matrixSpectralRadius_transientGrowthMatrix]; norm_num, ?_⟩
  · intro hcomm; have h00 := congr_fun (congr_fun hcomm 0) 0
    simp only [transientGrowthMatrix_def, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00
    nlinarith
  · let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
    have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e₁]
    have hsq : (1 : ℝ) ^ 2 <
        ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (transientGrowthMatrix α) e₁‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [e₁, transientGrowthMatrix_def, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
      nlinarith
    have hop :=
      (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (transientGrowthMatrix α)).le_opNorm e₁
    rw [he₁_norm, mul_one] at hop
    exact ((sq_lt_sq₀ zero_le_one (norm_nonneg _)).mp hsq).trans_le hop

end LaxStability

end Papers.arxiv_2510_18772
