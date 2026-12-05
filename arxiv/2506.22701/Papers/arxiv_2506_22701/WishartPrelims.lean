module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shi Jie Yu, "Lower bounds for trace
   estimation via Block Krylov and other methods", arXiv:2506.22701,
   https://arxiv.org/abs/2506.22701. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SpectralFunction
public import PaperLib.Probability.RandomMatrix.WishartExtremeEigenvalues
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.MeasureTheory.Measure.Real
public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence

import PaperLib.Analysis.Matrix.SymmetricAdjoint
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Wishart.Congruence
import TauCeti.Probability.Distributions.Wishart.Diagonal

/-!
# Wishart Matrix Preliminaries and Inverse-Power Trace Bounds

Formalization under standard Lean axioms of the normalized Wishart distribution, inverse-power
spectral trace functional, posterior minimum-eigenvalue domination, extreme-eigenvalue tail bounds,
inverse-power trace tail bounds, and source discrepancy counterexamples for Section 4.1
(`\label{subsec:prelim_block_krylov}`) and Section 4.2 of Shi Jie Yu,
*Lower bounds for trace estimation via Block Krylov and other methods* (`arXiv:2506.22701`).

## Main declarations

- `Papers.«arxiv-2506.22701».normalizedWishartMeasure`,
  `Papers.«arxiv-2506.22701».isProbabilityMeasure_normalizedWishartMeasure`,
  `Papers.«arxiv-2506.22701».normalizedWishartMeasure_eq_map_smul`,
  `Papers.«arxiv-2506.22701».ae_posDef_normalizedWishartMeasure`.
- `Papers.«arxiv-2506.22701».invPowerTrace`,
  `Papers.«arxiv-2506.22701».invPowerTrace_eq_sum_eigenvaluesInc`,
  `Papers.«arxiv-2506.22701».invPowerTrace_one_eq_trace_inv`,
  `Papers.«arxiv-2506.22701».invPowerTrace_smul`,
  `Papers.«arxiv-2506.22701».wishartMinEigenvalue_rpow_neg_le_invPowerTrace`,
  `Papers.«arxiv-2506.22701».measurable_invPowerTrace`.
- `Papers.«arxiv-2506.22701».posteriorBlockMatrix`,
  `Papers.«arxiv-2506.22701».wishartMinEigenvalue_conj_orth`,
  `Papers.«arxiv-2506.22701».wishart_smaller_than_posterior`,
  `Papers.«arxiv-2506.22701».wishart_smaller_than_posterior_non_psd_counterexample`.
- `Papers.«arxiv-2506.22701».wishart_smallest_eig_lower_tail`,
  `Papers.«arxiv-2506.22701».wishart_smallest_eig_lower_tail_le`,
  `Papers.«arxiv-2506.22701».wishart_smallest_eig_upper_tail`,
  `Papers.«arxiv-2506.22701».wishart_largest_eig_upper_tail`,
  `Papers.«arxiv-2506.22701».wishart_smallest_eig`,
  `Papers.«arxiv-2506.22701».wishart_scaling_impossibility`.
- `Papers.«arxiv-2506.22701».measureReal_eigenvaluesInc_lt_normalizedWishartMeasure_le`,
  `Papers.«arxiv-2506.22701».measureReal_forall_eigenvaluesInc_ge_normalizedWishartMeasure`,
  `Papers.«arxiv-2506.22701».wishart_inv_power_trace_bound`,
  `Papers.«arxiv-2506.22701».wishart_inverse_trace_bound`.

## Source correspondence

- `main.tex` (`arXiv:2506.22701`, Section `\label{sec:wishart}`):
  - `\label{prop:wishart_smaller_than_posterior}` (Braverman et al. 2020, Lemma 3.5):
    `wishart_smaller_than_posterior` (with PSD hypothesis on `\widetilde{W}`) and
    `wishart_smaller_than_posterior_non_psd_counterexample`.
  - `\label{prop:wishart_smallest_eig}` (Edelman 1988, Vershynin 2018):
    `wishart_smallest_eig`, `wishart_smallest_eig_lower_tail`, `wishart_smallest_eig_upper_tail`,
    `wishart_largest_eig_upper_tail`, and `wishart_scaling_impossibility`.
  - `\label{prop:wishart_inverse_trace_shortened}`: `wishart_inverse_trace_bound`.
  - Inverse-power trace tail bound in the proof of `\label{thm:inv_power_trace_estimation}`:
    `wishart_inv_power_trace_bound`.

## Formalization notes

- Proposition `\label{prop:wishart_smaller_than_posterior}` states the inequality for an arbitrary
  symmetric matrix `\widetilde{W}`, omitting positive semidefiniteness;
  `wishart_smaller_than_posterior_non_psd_counterexample` gives a counterexample at `d = 2, n = 1`
  with invertible `Y₁`.
- Section `\label{subsec:prelim_block_krylov}` states the posterior law with constant scale and the
  largest-eigenvalue tail with `O(1 + t)` scaling; `wishart_scaling_impossibility` shows no fixed
  scale `c • I_d` satisfies `P(λ_max(W) ≥ C (1 + t)) ≤ 2 exp(-d t)` uniformly in `d`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Matrix Real Set TauCeti
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2506_22701

private abbrev Mat (k : ℕ) := Matrix (Fin k) (Fin k) ℝ
private abbrev Sym (k : ℕ) := selfAdjoint.submodule ℝ (Mat k)

/-! ### 1. Normalized Wishart Measure and Inverse-Power Spectral Trace -/

section NormalizedWishartAndInvPowerTrace

/-- Normalized `d × d` Wishart distribution `W_d(d, d⁻¹ I_d)`, i.e., the law of `d⁻¹ G Gᵀ` where
`G ∈ ℝ^{d × d}` has i.i.d. standard normal entries. -/
def normalizedWishartMeasure (d : ℕ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :=
  TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

/-- Definitional unfolding of `normalizedWishartMeasure`. -/
theorem normalizedWishartMeasure_def (d : ℕ) :
    normalizedWishartMeasure d =
      TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) := (rfl)

/-- In every positive dimension `d ≥ 1`, `normalizedWishartMeasure d` is a probability measure. -/
theorem isProbabilityMeasure_normalizedWishartMeasure {d : ℕ} (hd : 1 ≤ d) :
    IsProbabilityMeasure (normalizedWishartMeasure d) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [normalizedWishartMeasure_def]
  exact TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure
    (Matrix.PosDef.one.smul (inv_pos.mpr hd_pos)) (by linarith)

/-- For `d ≥ 1`, `normalizedWishartMeasure d` is the pushforward of the standard identity-scale
Wishart law `W_d(d, I_d)` under scalar multiplication by `d⁻¹`. -/
theorem normalizedWishartMeasure_eq_map_smul {d : ℕ} (hd : 1 ≤ d) :
    normalizedWishartMeasure d =
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun W ↦ (d : ℝ)⁻¹ • W) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [normalizedWishartMeasure_def]
  exact ProbabilityTheory.nonsingularWishartMeasure_smul_one (d : ℝ) (inv_pos.mpr hd_pos)

/-- A matrix sampled from `normalizedWishartMeasure d` is almost surely positive definite. -/
theorem ae_posDef_normalizedWishartMeasure (d : ℕ) :
    ∀ᵐ W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ∂normalizedWishartMeasure d,
      (W : Matrix (Fin d) (Fin d) ℝ).PosDef := by
  rw [normalizedWishartMeasure_def]
  exact TauCeti.Probability.ae_posDef_nonsingularWishartMeasure _ _

/-- Trace of the inverse `p`-th power `tr(W^{-p})` for a real symmetric matrix `W`, defined via the
functional calculus as `Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-p))`. -/
def invPowerTrace {d : ℕ} (p : ℝ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-p)) ⟨W.1, W.2⟩

/-- Definitional unfolding of `invPowerTrace`. -/
theorem invPowerTrace_def {d : ℕ} (p : ℝ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    invPowerTrace p W = Matrix.traceSpectralFun (fun t : ℝ ↦ t ^ (-p)) ⟨W.1, W.2⟩ := (rfl)

/-- Spectral representation of `invPowerTrace` as the sum over ascending eigenvalues. -/
theorem invPowerTrace_eq_sum_eigenvaluesInc {d : ℕ} (p : ℝ)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    invPowerTrace p W =
      ∑ j : Fin d,
        ((selfAdjoint.isHermitian_coe W).eigenvaluesInc
          (Fin.cast (Fintype.card_fin d).symm j)) ^ (-p) := by
  rw [invPowerTrace_def, Matrix.traceSpectralFun_eq_sum_eigenvalues]
  let hH := selfAdjoint.isHermitian_coe W
  let e : Fin d ≃ Fin d :=
    ((Fin.castOrderIso (Fintype.card_fin d).symm).toEquiv.trans Fin.revPerm).trans
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d))))
  symm
  refine Fintype.sum_equiv e _ _ fun j ↦ ?_
  have h1 : hH.eigenvalues (e j) =
      hH.eigenvalues₀ (Fin.cast (Fintype.card_fin d).symm j).rev := by
    change hH.eigenvalues (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
      (Fin.cast (Fintype.card_fin d).symm j).rev) = _
    exact Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hH _
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [Matrix.IsHermitian.eigenvaluesInc_def, ← h1]

/-- For a positive definite symmetric matrix `W`, `invPowerTrace 1 W` coincides with `tr(W⁻¹)`. -/
theorem invPowerTrace_one_eq_trace_inv {d : ℕ}
    {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hW : (W : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    invPowerTrace 1 W = (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace := by
  rw [invPowerTrace_def, Matrix.traceSpectralFun_eq_sum_eigenvalues]
  let hH := hW.isHermitian
  let U : Matrix (Fin d) (Fin d) ℝ := hH.eigenvectorUnitary
  have hU_mul : U * star U = 1 := by simp [U]
  have hUt_mul : star U * U = 1 := by simp [U]
  have hspec : (W : Matrix (Fin d) (Fin d) ℝ) =
      U * Matrix.diagonal hH.eigenvalues * star U := by
    simpa [U, RCLike.ofReal_real_eq_id, Function.comp_def] using hH.spectral_theorem
  let Winv : Matrix (Fin d) (Fin d) ℝ :=
    U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * star U
  have hmul : (W : Matrix (Fin d) (Fin d) ℝ) * Winv = 1 := by
    calc (W : Matrix (Fin d) (Fin d) ℝ) * Winv
        = U * Matrix.diagonal hH.eigenvalues * (star U * U) *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹) * star U := by
              simp only [hspec, Winv, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal hH.eigenvalues *
            Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) * star U := by
              simp only [hUt_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = U * star U := by
              rw [Matrix.diagonal_mul_diagonal]
              have hdiag : (fun i ↦ hH.eigenvalues i * (hH.eigenvalues i)⁻¹) = fun _ ↦ 1 := by
                ext i; exact mul_inv_cancel₀ (hW.eigenvalues_pos i).ne'
              rw [hdiag, Matrix.diagonal_one, Matrix.mul_one]
      _ = 1 := hU_mul
  have hWinv : (W : Matrix (Fin d) (Fin d) ℝ)⁻¹ = Winv :=
    Matrix.inv_eq_right_inv hmul
  rw [hWinv]
  have htr : Winv.trace = ∑ i : Fin d, (hH.eigenvalues i)⁻¹ := by
    calc Winv.trace
        = (star U * (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹))).trace := by
            simpa [Winv, Matrix.mul_assoc] using
              Matrix.trace_mul_comm (U * Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)) (star U)
      _ = (Matrix.diagonal (fun i ↦ (hH.eigenvalues i)⁻¹)).trace := by
            rw [← Matrix.mul_assoc, hUt_mul, Matrix.one_mul]
      _ = ∑ i : Fin d, (hH.eigenvalues i)⁻¹ := Matrix.trace_diagonal _
  rw [htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Real.rpow_neg_one, RCLike.ofReal_real_eq_id, id_eq]

/-- Positive-scalar homogeneity of `invPowerTrace` on positive definite matrices. -/
theorem invPowerTrace_smul {d : ℕ} (p : ℝ) {c : ℝ} (hc : 0 < c)
    {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hW : (W : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    invPowerTrace p (c • W) = c ^ (-p) * invPowerTrace p W := by
  rw [invPowerTrace_eq_sum_eigenvaluesInc, invPowerTrace_eq_sum_eigenvaluesInc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig : (selfAdjoint.isHermitian_coe (c • W)).eigenvaluesInc
        (Fin.cast (Fintype.card_fin d).symm j) =
      c * (selfAdjoint.isHermitian_coe W).eigenvaluesInc
        (Fin.cast (Fintype.card_fin d).symm j) := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
    exact Matrix.eigenvalues₀_smul_of_nonneg (selfAdjoint.isHermitian_coe W) hc.le _
  have hnn : 0 ≤ (selfAdjoint.isHermitian_coe W).eigenvaluesInc
      (Fin.cast (Fintype.card_fin d).symm j) := hW.posSemidef.eigenvaluesInc_nonneg _
  rw [heig, Real.mul_rpow hc.le hnn]

/-- On any positive definite `d × d` symmetric matrix (`d ≥ 1`), the inverse `p`-th power of the
smallest eigenvalue is bounded above by `invPowerTrace p W`. -/
theorem wishartMinEigenvalue_rpow_neg_le_invPowerTrace {d : ℕ} (hd : 1 ≤ d) (p : ℝ)
    {W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)}
    (hW : (W : Matrix (Fin d) (Fin d) ℝ).PosDef) :
    (TauCeti.Probability.wishartMinEigenvalue W) ^ (-p) ≤ invPowerTrace p W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [invPowerTrace_eq_sum_eigenvaluesInc]
  let j0 : Fin (m + 1) := ⟨0, Nat.succ_pos m⟩
  have hterm : (TauCeti.Probability.wishartMinEigenvalue W) ^ (-p) =
      ((selfAdjoint.isHermitian_coe W).eigenvaluesInc
        (Fin.cast (Fintype.card_fin (m + 1)).symm j0)) ^ (-p) := by
    congr 1
    rw [TauCeti.Probability.wishartMinEigenvalue_succ, Matrix.IsHermitian.eigenvaluesInc_def]
    congr 1
    ext
    simp [j0]
  rw [hterm]
  exact Finset.single_le_sum
    (fun j _ ↦ Real.rpow_nonneg (hW.posSemidef.eigenvaluesInc_nonneg _) (-p))
    (Finset.mem_univ j0)

/-- For every `p : ℝ`, `invPowerTrace p` is Borel measurable on the symmetric matrix space. -/
@[fun_prop]
theorem measurable_invPowerTrace {d : ℕ} (p : ℝ) : Measurable (invPowerTrace (d := d) p) := by
  have heq : invPowerTrace (d := d) p = fun W ↦
      ∑ j : Fin d,
        ((selfAdjoint.isHermitian_coe W).eigenvaluesInc
          (Fin.cast (Fintype.card_fin d).symm j)) ^ (-p) :=
    funext fun W ↦ invPowerTrace_eq_sum_eigenvaluesInc p W
  rw [heq]
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hcont : Continuous fun W : Sym d ↦
      (selfAdjoint.isHermitian_coe W).eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm j) := by
    have hfun : (fun W : Sym d ↦
        (selfAdjoint.isHermitian_coe W).eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm j)) =
        fun W : Sym d ↦
          (selfAdjoint.isHermitian_coe W).eigenvalues₀
            (Fin.cast (Fintype.card_fin d).symm j).rev :=
      funext fun W ↦ Matrix.IsHermitian.eigenvaluesInc_def _ _
    rw [hfun]
    exact (continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
      (continuous_subtype_val.subtype_mk fun W ↦ selfAdjoint.isHermitian_coe W))
  exact hcont.measurable.pow_const (-p)

end NormalizedWishartAndInvPowerTrace

/-! ### 2. Posterior Block Matrix and Smallest-Eigenvalue Domination -/

section PosteriorSmallestEigenvalue

/-- The symmetric block matrix
`[[Y₁ Y₁ᵀ, Y₁ Y₂ᵀ], [Y₂ Y₁ᵀ, Y₂ Y₂ᵀ + Wt]]`
reindexed from `Fin n ⊕ Fin (d - n)` to `Fin d`. -/
def posteriorBlockMatrix {d n : ℕ} (hn : n < d)
    (Y₁ : Matrix (Fin n) (Fin n) ℝ) (Y₂ : Matrix (Fin (d - n)) (Fin n) ℝ)
    (Wt : selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ)) :
    selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  let e : Fin n ⊕ Fin (d - n) ≃ Fin d :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))
  ⟨Matrix.reindex e e (Matrix.fromBlocks (Y₁ * Y₁ᵀ) (Y₁ * Y₂ᵀ) (Y₂ * Y₁ᵀ)
      (Y₂ * Y₂ᵀ + (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ))), by
    have hB : (Matrix.fromBlocks (Y₁ * Y₁ᵀ) (Y₁ * Y₂ᵀ) (Y₂ * Y₁ᵀ)
        (Y₂ * Y₂ᵀ + (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ))).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.fromBlocks_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.transpose_transpose]
      have hWt : (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ)ᵀ =
          (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ) := by
        have h := (selfAdjoint.isHermitian_coe Wt).eq
        rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
      rw [hWt]
    exact Matrix.isHermitian_iff_isSelfAdjoint.mp (hB.reindex e)⟩

/-- Definitional unfolding of `posteriorBlockMatrix`. -/
theorem posteriorBlockMatrix_def {d n : ℕ} (hn : n < d)
    (Y₁ : Matrix (Fin n) (Fin n) ℝ) (Y₂ : Matrix (Fin (d - n)) (Fin n) ℝ)
    (Wt : selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ)) :
    (posteriorBlockMatrix hn Y₁ Y₂ Wt : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le)))
        (Matrix.fromBlocks (Y₁ * Y₁ᵀ) (Y₁ * Y₂ᵀ) (Y₂ * Y₁ᵀ)
          (Y₂ * Y₂ᵀ + (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ))) := (rfl)

/-- Coercion lemma for `posteriorBlockMatrix`. -/
@[simp]
theorem coe_posteriorBlockMatrix {d n : ℕ} (hn : n < d)
    (Y₁ : Matrix (Fin n) (Fin n) ℝ) (Y₂ : Matrix (Fin (d - n)) (Fin n) ℝ)
    (Wt : selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ)) :
    (posteriorBlockMatrix hn Y₁ Y₂ Wt : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.reindex (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le)))
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le)))
        (Matrix.fromBlocks (Y₁ * Y₁ᵀ) (Y₁ * Y₂ᵀ) (Y₂ * Y₁ᵀ)
          (Y₂ * Y₂ᵀ + (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ))) := (rfl)

/-- Orthogonal conjugation preserves `wishartMinEigenvalue`. -/
theorem wishartMinEigenvalue_conj_orth {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V * Vᵀ = 1)
    (W : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    TauCeti.Probability.wishartMinEigenvalue (Matrix.symmetricCongruenceLinearMap V W) =
      TauCeti.Probability.wishartMinEigenvalue W := by
  cases d with
  | zero => simp
  | succ m =>
      have hV' : Vᵀ * V = 1 := mul_eq_one_comm.mp hV
      have hquad : ∀ x : Fin (m + 1) → ℝ,
          dotProduct x ((Matrix.symmetricCongruenceLinearMap V W : Mat (m + 1)) *ᵥ x) =
            dotProduct (Vᵀ *ᵥ x) ((W : Mat (m + 1)) *ᵥ (Vᵀ *ᵥ x)) := fun x ↦ by
        rw [Matrix.coe_symmetricCongruenceLinearMap_apply, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          ← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
      have hnorm : ∀ x : Fin (m + 1) → ℝ,
          dotProduct (Vᵀ *ᵥ x) (Vᵀ *ᵥ x) = dotProduct x x := fun x ↦ by
        calc dotProduct (Vᵀ *ᵥ x) (Vᵀ *ᵥ x)
            = dotProduct (x ᵥ* V) (Vᵀ *ᵥ x) := by rw [Matrix.mulVec_transpose]
          _ = dotProduct x (V *ᵥ (Vᵀ *ᵥ x)) := (dotProduct_mulVec x V (Vᵀ *ᵥ x)).symm
          _ = dotProduct x ((V * Vᵀ) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
          _ = dotProduct x x := by rw [hV, Matrix.one_mulVec]
      refine le_antisymm ?_ ?_
      · rw [TauCeti.Probability.le_wishartMinEigenvalue_iff]
        intro y
        have h1 := TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le
          (Matrix.symmetricCongruenceLinearMap V W) (V *ᵥ y)
        rw [hquad, Matrix.mulVec_mulVec, hV', Matrix.one_mulVec] at h1
        have hny : dotProduct (V *ᵥ y) (V *ᵥ y) = dotProduct y y := by
          rw [← hnorm (V *ᵥ y), Matrix.mulVec_mulVec, hV', Matrix.one_mulVec]
        rwa [hny] at h1
      · rw [TauCeti.Probability.le_wishartMinEigenvalue_iff]
        intro x
        rw [hquad, ← hnorm x]
        exact TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le W (Vᵀ *ᵥ x)

private lemma wishartMinEigenvalue_le_of_dotProduct_mulVec_le {k : ℕ} (hk : 1 ≤ k)
    (W : Sym k) {c : ℝ} {u : Fin k → ℝ} (hu : 0 < dotProduct u u)
    (h : dotProduct u ((W : Mat k) *ᵥ u) ≤ c * dotProduct u u) :
    TauCeti.Probability.wishartMinEigenvalue W ≤ c := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hle := (TauCeti.Probability.wishartMinEigenvalue_mul_dotProduct_le W u).trans h
  exact le_of_mul_le_mul_right hle hu

private lemma exists_unit_eigenvector_wishartMinEigenvalue_of_pos {k : ℕ} (hk : 1 ≤ k)
    (W : Sym k) :
    ∃ v : Fin k → ℝ, dotProduct v v = 1 ∧
      (W : Mat k) *ᵥ v = TauCeti.Probability.wishartMinEigenvalue W • v := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact TauCeti.Probability.exists_unit_eigenvector_wishartMinEigenvalue W

private lemma wishartMinEigenvalue_nonneg_of_posSemidef {k : ℕ} {W : Sym k}
    (hW : (W : Mat k).PosSemidef) :
    0 ≤ TauCeti.Probability.wishartMinEigenvalue W := by
  cases k with
  | zero => simp
  | succ m =>
      rw [TauCeti.Probability.le_wishartMinEigenvalue_iff]
      intro x
      rw [zero_mul]
      simpa [star_trivial] using hW.dotProduct_mulVec_nonneg x

private lemma posteriorBlockMatrix_quadForm {d n : ℕ} (hn : n < d)
    (Y₁ : Matrix (Fin n) (Fin n) ℝ) (Y₂ : Matrix (Fin (d - n)) (Fin n) ℝ)
    (Wt : Sym (d - n)) (x : Fin n → ℝ) (y : Fin (d - n) → ℝ) :
    let e : Fin n ⊕ Fin (d - n) ≃ Fin d :=
      finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))
    let u : Fin d → ℝ := Sum.elim x y ∘ e.symm
    dotProduct u u = dotProduct x x + dotProduct y y ∧
      dotProduct u ((posteriorBlockMatrix hn Y₁ Y₂ Wt : Mat d) *ᵥ u) =
        dotProduct (Y₁ᵀ *ᵥ x + Y₂ᵀ *ᵥ y) (Y₁ᵀ *ᵥ x + Y₂ᵀ *ᵥ y) +
          dotProduct y ((Wt : Mat (d - n)) *ᵥ y) := by
  intro e u
  have hu_norm : dotProduct u u = dotProduct x x + dotProduct y y := by
    simp only [dotProduct, u, Function.comp_apply]
    rw [Fintype.sum_equiv e.symm _ (fun z ↦ Sum.elim x y z * Sum.elim x y z) fun _ ↦ rfl,
      Fintype.sum_sum_type]
    rfl
  refine ⟨hu_norm, ?_⟩
  let B : Matrix (Fin n ⊕ Fin (d - n)) (Fin n ⊕ Fin (d - n)) ℝ :=
    Matrix.fromBlocks (Y₁ * Y₁ᵀ) (Y₁ * Y₂ᵀ) (Y₂ * Y₁ᵀ) (Y₂ * Y₂ᵀ + (Wt : Mat (d - n)))
  have hmul : (posteriorBlockMatrix hn Y₁ Y₂ Wt : Mat d) *ᵥ u = (B *ᵥ Sum.elim x y) ∘ e.symm := by
    funext i
    simp only [coe_posteriorBlockMatrix, Function.comp_apply, Matrix.mulVec, dotProduct,
      Matrix.reindex_apply, Matrix.submatrix_apply, u]
    exact Fintype.sum_equiv e.symm _ (fun z ↦ B (e.symm i) z * Sum.elim x y z) fun _ ↦ rfl
  have hquadB : dotProduct u ((posteriorBlockMatrix hn Y₁ Y₂ Wt : Mat d) *ᵥ u) =
      dotProduct (Sum.elim x y) (B *ᵥ Sum.elim x y) := by
    rw [hmul]
    simp only [dotProduct, u, Function.comp_apply]
    exact Fintype.sum_equiv e.symm _
      (fun z ↦ Sum.elim x y z * (B *ᵥ Sum.elim x y) z) fun _ ↦ rfl
  rw [hquadB]
  have hsplit : dotProduct (Sum.elim x y) (B *ᵥ Sum.elim x y) =
      dotProduct x ((Y₁ * Y₁ᵀ) *ᵥ x + (Y₁ * Y₂ᵀ) *ᵥ y) +
        dotProduct y ((Y₂ * Y₁ᵀ) *ᵥ x + (Y₂ * Y₂ᵀ + (Wt : Mat (d - n))) *ᵥ y) := by
    simp only [B, Matrix.fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [hsplit, dotProduct_add, dotProduct_add, Matrix.add_mulVec, dotProduct_add]
  have h11 : dotProduct x ((Y₁ * Y₁ᵀ) *ᵥ x) = dotProduct (Y₁ᵀ *ᵥ x) (Y₁ᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h12 : dotProduct x ((Y₁ * Y₂ᵀ) *ᵥ y) = dotProduct (Y₁ᵀ *ᵥ x) (Y₂ᵀ *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h21 : dotProduct y ((Y₂ * Y₁ᵀ) *ᵥ x) = dotProduct (Y₂ᵀ *ᵥ y) (Y₁ᵀ *ᵥ x) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have h22 : dotProduct y ((Y₂ * Y₂ᵀ) *ᵥ y) = dotProduct (Y₂ᵀ *ᵥ y) (Y₂ᵀ *ᵥ y) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_mulVec, ← Matrix.mulVec_transpose]
  rw [h11, h12, h21, h22, add_dotProduct, dotProduct_add, dotProduct_add]
  ring

/-- **Posterior smallest-eigenvalue domination** (repaired with `Wt.PosSemidef`):
for any `n < d`, `Y₁ ∈ ℝ^{n × n}`, `Y₂ ∈ ℝ^{(d - n) × n}`, and positive semidefinite symmetric
`Wt ∈ ℝ^{(d - n) × (d - n)}`, the smallest eigenvalue of the posterior block matrix is at most
`λ_min(Wt)`. -/
theorem wishart_smaller_than_posterior {d n : ℕ} (hn : n < d)
    (Y₁ : Matrix (Fin n) (Fin n) ℝ) (Y₂ : Matrix (Fin (d - n)) (Fin n) ℝ)
    (Wt : selfAdjoint.submodule ℝ (Matrix (Fin (d - n)) (Fin (d - n)) ℝ))
    (hWt : (Wt : Matrix (Fin (d - n)) (Fin (d - n)) ℝ).PosSemidef) :
    TauCeti.Probability.wishartMinEigenvalue (posteriorBlockMatrix hn Y₁ Y₂ Wt) ≤
      TauCeti.Probability.wishartMinEigenvalue Wt := by
  have hd : 1 ≤ d := by omega
  have hdn : 1 ≤ d - n := by omega
  have hlam_nn : 0 ≤ TauCeti.Probability.wishartMinEigenvalue Wt :=
    wishartMinEigenvalue_nonneg_of_posSemidef hWt
  by_cases hdet : Y₁ᵀ.det = 0
  · obtain ⟨x, hx_ne, hx0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    obtain ⟨hu_norm, hu_quad⟩ := posteriorBlockMatrix_quadForm hn Y₁ Y₂ Wt x 0
    have hxx_pos : 0 < dotProduct x x := by
      have hne : ∃ i : Fin n, x i ≠ 0 := by
        by_contra h
        push Not at h
        exact hx_ne (funext h)
      obtain ⟨i, hi⟩ := hne
      calc (0 : ℝ) < x i * x i := mul_self_pos.mpr hi
        _ ≤ ∑ j : Fin n, x j * x j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
    have hu_pos : 0 < dotProduct (Sum.elim x (0 : Fin (d - n) → ℝ) ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
        (Sum.elim x (0 : Fin (d - n) → ℝ) ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm) := by
      rw [hu_norm, dotProduct_zero, add_zero]
      exact hxx_pos
    have hu_le : dotProduct (Sum.elim x (0 : Fin (d - n) → ℝ) ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
        ((posteriorBlockMatrix hn Y₁ Y₂ Wt : Mat d) *ᵥ
          (Sum.elim x (0 : Fin (d - n) → ℝ) ∘
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)) ≤
        TauCeti.Probability.wishartMinEigenvalue Wt *
          dotProduct (Sum.elim x (0 : Fin (d - n) → ℝ) ∘
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
            (Sum.elim x (0 : Fin (d - n) → ℝ) ∘
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm) := by
      rw [hu_quad, hx0, Matrix.mulVec_zero, add_zero, dotProduct_zero, zero_dotProduct, add_zero]
      exact mul_nonneg hlam_nn hu_pos.le
    exact wishartMinEigenvalue_le_of_dotProduct_mulVec_le hd _ hu_pos hu_le
  · have hunit : IsUnit Y₁ᵀ.det := isUnit_iff_ne_zero.mpr hdet
    obtain ⟨y, hy1, hy_eig⟩ := exists_unit_eigenvector_wishartMinEigenvalue_of_pos hdn Wt
    let x : Fin n → ℝ := -(Y₁ᵀ⁻¹ *ᵥ (Y₂ᵀ *ᵥ y))
    obtain ⟨hu_norm, hu_quad⟩ := posteriorBlockMatrix_quadForm hn Y₁ Y₂ Wt x y
    have hcancel : Y₁ᵀ *ᵥ x + Y₂ᵀ *ᵥ y = 0 := by
      simp only [x, Matrix.mulVec_neg]
      rw [Matrix.mulVec_mulVec (Y₂ᵀ *ᵥ y) Y₁ᵀ Y₁ᵀ⁻¹,
        Matrix.mul_nonsing_inv Y₁ᵀ hunit, Matrix.one_mulVec, neg_add_cancel]
    have hxx_nn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)
    have hu_ge1 : 1 ≤ dotProduct (Sum.elim x y ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
        (Sum.elim x y ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm) := by
      rw [hu_norm, hy1]
      linarith
    have hu_pos : 0 < dotProduct (Sum.elim x y ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
        (Sum.elim x y ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm) := by linarith
    have hu_le : dotProduct (Sum.elim x y ∘
        (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
        ((posteriorBlockMatrix hn Y₁ Y₂ Wt : Mat d) *ᵥ
          (Sum.elim x y ∘
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)) ≤
        TauCeti.Probability.wishartMinEigenvalue Wt *
          dotProduct (Sum.elim x y ∘
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm)
            (Sum.elim x y ∘
            (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hn.le))).symm) := by
      rw [hu_quad, hcancel, dotProduct_zero, zero_add, hy_eig, dotProduct_smul, smul_eq_mul, hy1,
        mul_one]
      calc TauCeti.Probability.wishartMinEigenvalue Wt
          = TauCeti.Probability.wishartMinEigenvalue Wt * 1 := (mul_one _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hu_ge1 hlam_nn
    exact wishartMinEigenvalue_le_of_dotProduct_mulVec_le hd _ hu_pos hu_le

/-- **Non-PSD counterexample for posterior smallest-eigenvalue domination**:
without positive semidefiniteness of `Wt`, the inequality `λ_min(posteriorBlockMatrix) ≤ λ_min(Wt)`
fails at `d = 2, n = 1` even when `Y₁` is invertible (`Y₁ = !![1]`, `Y₂ = !![2]`, `Wt = !![-1]`). -/
theorem wishart_smaller_than_posterior_non_psd_counterexample :
    ∃ (Y₁ : Matrix (Fin 1) (Fin 1) ℝ) (Y₂ : Matrix (Fin (2 - 1)) (Fin 1) ℝ)
      (Wt : selfAdjoint.submodule ℝ (Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ)),
      Y₁.det ≠ 0 ∧
      TauCeti.Probability.wishartMinEigenvalue Wt <
        TauCeti.Probability.wishartMinEigenvalue
          (posteriorBlockMatrix (by omega : 1 < 2) Y₁ Y₂ Wt) := by
  let Y₁ : Matrix (Fin 1) (Fin 1) ℝ := !![1]
  let Y₂ : Matrix (Fin (2 - 1)) (Fin 1) ℝ := !![2]
  let Wt : selfAdjoint.submodule ℝ (Matrix (Fin (2 - 1)) (Fin (2 - 1)) ℝ) :=
    ⟨!![(-1 : ℝ)], by
      refine Matrix.isHermitian_iff_isSelfAdjoint.mp ?_
      ext i j
      fin_cases i; fin_cases j
      simp⟩
  refine ⟨Y₁, Y₂, Wt, ?_, ?_⟩
  · simp [Y₁]
  · have hWt_min : TauCeti.Probability.wishartMinEigenvalue Wt = -1 := by
      rw [TauCeti.Probability.wishartMinEigenvalue_finOne]
      rfl
    have hM_ge : (-1 / 2 : ℝ) ≤
        TauCeti.Probability.wishartMinEigenvalue
          (posteriorBlockMatrix (by omega : 1 < 2) Y₁ Y₂ Wt) := by
      rw [TauCeti.Probability.le_wishartMinEigenvalue_iff]
      intro u
      let e : Fin 1 ⊕ Fin (2 - 1) ≃ Fin 2 :=
        finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (by omega : 1 ≤ 2)))
      let x : Fin 1 → ℝ := fun i ↦ u (e (Sum.inl i))
      let y : Fin (2 - 1) → ℝ := fun j ↦ u (e (Sum.inr j))
      have hu_eq : u = Sum.elim x y ∘ e.symm := by
        funext i
        change u i = Sum.elim x y (e.symm i)
        rcases h : e.symm i with a | b
        · have hi : i = e (Sum.inl a) := by
            simpa using congrArg e h
          simp [x, hi]
        · have hi : i = e (Sum.inr b) := by
            simpa using congrArg e h
          simp [y, hi]
      obtain ⟨hu_norm, hu_quad⟩ :=
        posteriorBlockMatrix_quadForm (by omega : 1 < 2) Y₁ Y₂ Wt x y
      rw [← hu_eq] at hu_norm hu_quad
      have hx_mul : Y₁ᵀ *ᵥ x = fun _ ↦ x 0 := by
        funext i; fin_cases i; simp [Y₁, Matrix.mulVec, dotProduct]
      have hy_mul : Y₂ᵀ *ᵥ y = fun _ ↦ 2 * y 0 := by
        funext i; fin_cases i; simp [Y₂, Matrix.mulVec, dotProduct]
      have hW_mul : (Wt : Mat (2 - 1)) *ᵥ y = fun _ ↦ -y 0 := by
        funext i; fin_cases i; simp [Wt, Matrix.mulVec, dotProduct]
      have hdyy : dotProduct y y = y 0 * y 0 := Fin.sum_univ_one (fun i : Fin 1 ↦ y i * y i)
      have hdWy : dotProduct y (fun _ : Fin (2 - 1) ↦ -y 0) = y 0 * (-y 0) :=
        Fin.sum_univ_one (fun i : Fin 1 ↦ y i * (-y 0))
      rw [hu_quad, hu_norm, hx_mul, hy_mul, hW_mul, hdyy, hdWy]
      simp only [dotProduct, Fin.sum_univ_one, Pi.add_apply]
      nlinarith [sq_nonneg (x 0 + (4 / 3 : ℝ) * y 0), sq_nonneg (y 0)]
    linarith

end PosteriorSmallestEigenvalue

/-! ### 3. Extreme-Eigenvalue Tail Bounds and Scaling Inconsistency -/

section ExtremeEigenvalueTails

private lemma measureReal_normalizedWishartMeasure_lt {d : ℕ} (hd : 1 ≤ d)
    (f : Sym d → ℝ) (hf_meas : Measurable f)
    (hf_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ W : Sym d, f (c • W) = c * f W) (t : ℝ) :
    (normalizedWishartMeasure d).real {W | f W < t / (d : ℝ) ^ 2} =
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).real
        {W | f W < t / (d : ℝ)} := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [normalizedWishartMeasure_eq_map_smul hd, Measure.real, Measure.real,
    Measure.map_apply (continuous_const_smul (d : ℝ)⁻¹).measurable
      (measurableSet_lt hf_meas measurable_const)]
  congr 2
  ext W
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf_smul (inv_nonneg.mpr hd_pos.le)]
  rw [lt_div_iff₀ (sq_pos_of_pos hd_pos), lt_div_iff₀ hd_pos,
    show (d : ℝ)⁻¹ * f W * (d : ℝ) ^ 2 = f W * (d : ℝ) by field_simp [hd_pos.ne']]

private lemma measureReal_normalizedWishartMeasure_le {d : ℕ} (hd : 1 ≤ d)
    (f : Sym d → ℝ) (hf_meas : Measurable f)
    (hf_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ W : Sym d, f (c • W) = c * f W) (t : ℝ) :
    (normalizedWishartMeasure d).real {W | f W ≤ t / (d : ℝ) ^ 2} =
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).real
        {W | f W ≤ t / (d : ℝ)} := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [normalizedWishartMeasure_eq_map_smul hd, Measure.real, Measure.real,
    Measure.map_apply (continuous_const_smul (d : ℝ)⁻¹).measurable
      (measurableSet_le hf_meas measurable_const)]
  congr 2
  ext W
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf_smul (inv_nonneg.mpr hd_pos.le)]
  rw [le_div_iff₀ (sq_pos_of_pos hd_pos), le_div_iff₀ hd_pos,
    show (d : ℝ)⁻¹ * f W * (d : ℝ) ^ 2 = f W * (d : ℝ) by field_simp [hd_pos.ne']]

private lemma measureReal_normalizedWishartMeasure_ge {d : ℕ} (hd : 1 ≤ d)
    (f : Sym d → ℝ) (hf_meas : Measurable f)
    (hf_smul : ∀ {c : ℝ}, 0 ≤ c → ∀ W : Sym d, f (c • W) = c * f W) (a : ℝ) :
    (normalizedWishartMeasure d).real {W | a ≤ f W} =
      (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ) (1 : Mat d)).real
        {W | a * (d : ℝ) ≤ f W} := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  rw [normalizedWishartMeasure_eq_map_smul hd, Measure.real, Measure.real,
    Measure.map_apply (continuous_const_smul (d : ℝ)⁻¹).measurable
      (measurableSet_le measurable_const hf_meas)]
  congr 2
  ext W
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf_smul (inv_nonneg.mpr hd_pos.le)]
  rw [show (d : ℝ)⁻¹ * f W = f W / (d : ℝ) by ring, le_div_iff₀ hd_pos]

/-- **Smallest-eigenvalue lower tail (strict form)** for `normalizedWishartMeasure d`:
for `d ≥ 1` and `0 < x ≤ 1`, `(1 / 8) √x ≤ P(λ_min(W) < x / d²)`. -/
theorem wishart_smallest_eig_lower_tail {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (1 / 8 : ℝ) * Real.sqrt x ≤
      (normalizedWishartMeasure d).real
        {W | TauCeti.Probability.wishartMinEigenvalue W < x / (d : ℝ) ^ 2} := by
  rw [measureReal_normalizedWishartMeasure_lt hd _
    (TauCeti.Probability.measurable_wishartMinEigenvalue d)
    (fun hc W ↦ ProbabilityTheory.wishartMinEigenvalue_smul hc W) x]
  exact ProbabilityTheory.le_measureReal_wishartMinEigenvalue_lt_nonsingularWishartMeasure
    hd hx0 hx1

/-- **Smallest-eigenvalue lower tail (non-strict form)** for `normalizedWishartMeasure d`:
for `d ≥ 1` and `0 ≤ x ≤ 1`, `(1 / 8) √x ≤ P(λ_min(W) ≤ x / d²)`. -/
theorem wishart_smallest_eig_lower_tail_le {d : ℕ} (hd : 1 ≤ d) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 / 8 : ℝ) * Real.sqrt x ≤
      (normalizedWishartMeasure d).real
        {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / (d : ℝ) ^ 2} := by
  rw [measureReal_normalizedWishartMeasure_le hd _
    (TauCeti.Probability.measurable_wishartMinEigenvalue d)
    (fun hc W ↦ ProbabilityTheory.wishartMinEigenvalue_smul hc W) x]
  exact ProbabilityTheory.le_measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure
    hd hx0 hx1

/-- **Smallest-eigenvalue upper tail** for `normalizedWishartMeasure d`:
for `d ≥ 1` and `x ≥ 0`, `P(λ_min(W) ≤ x / d²) ≤ e √x`. -/
theorem wishart_smallest_eig_upper_tail {d : ℕ} (hd : 1 ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    (normalizedWishartMeasure d).real
        {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / (d : ℝ) ^ 2} ≤
      Real.exp 1 * Real.sqrt x := by
  rw [measureReal_normalizedWishartMeasure_le hd _
    (TauCeti.Probability.measurable_wishartMinEigenvalue d)
    (fun hc W ↦ ProbabilityTheory.wishartMinEigenvalue_smul hc W) x]
  exact ProbabilityTheory.measureReal_wishartMinEigenvalue_le_nonsingularWishartMeasure_le hd hx

/-- **Largest-eigenvalue upper tail** for `normalizedWishartMeasure d`:
for `d ≥ 1` and `t : ℝ`, `P(9 (1 + t) ≤ λ_max(W)) ≤ 2 exp(-d t)`. -/
theorem wishart_largest_eig_upper_tail {d : ℕ} (hd : 1 ≤ d) (t : ℝ) :
    (normalizedWishartMeasure d).real
        {W | 9 * (1 + t) ≤ ProbabilityTheory.wishartMaxEigenvalue W} ≤
      2 * Real.exp (-(d : ℝ) * t) := by
  rw [measureReal_normalizedWishartMeasure_ge hd _
    (ProbabilityTheory.measurable_wishartMaxEigenvalue d)
    (fun hc W ↦ ProbabilityTheory.wishartMaxEigenvalue_smul hc W) (9 * (1 + t)),
    show 9 * (1 + t) * (d : ℝ) = 9 * (d : ℝ) * (1 + t) by ring]
  exact ProbabilityTheory.measureReal_wishartMaxEigenvalue_ge_nonsingularWishartMeasure_le hd t

/-- **Extreme-eigenvalue tail bounds (Edelman 1988, Vershynin 2018)** for
`normalizedWishartMeasure d`: two-sided `Θ(√x)` bounds on `P(λ_min(W) ≤ x / d²)` for `x ∈ [0, 1]`
and exponential upper tail `P(λ_max(W) ≥ C (1 + t)) ≤ 2 exp(-d t)`. -/
theorem wishart_smallest_eig :
    ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
      (∀ {d : ℕ}, 1 ≤ d → ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 →
        c₁ * Real.sqrt x ≤
          (normalizedWishartMeasure d).real
            {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / (d : ℝ) ^ 2} ∧
        (normalizedWishartMeasure d).real
            {W | TauCeti.Probability.wishartMinEigenvalue W ≤ x / (d : ℝ) ^ 2} ≤
          c₂ * Real.sqrt x) ∧
      (∀ {d : ℕ}, 1 ≤ d → ∀ t : ℝ,
        (normalizedWishartMeasure d).real
          {W | C * (1 + t) ≤ ProbabilityTheory.wishartMaxEigenvalue W} ≤
          2 * Real.exp (-(d : ℝ) * t)) :=
  ⟨1 / 8, Real.exp 1, 9, by positivity, Real.exp_pos 1, by positivity,
    fun {_d} hd {_x} hx0 hx1 ↦ ⟨wishart_smallest_eig_lower_tail_le hd hx0 hx1,
      wishart_smallest_eig_upper_tail hd hx0⟩,
    fun {_d} hd t ↦ wishart_largest_eig_upper_tail hd t⟩

private lemma diag_le_wishartMaxEigenvalue {k : ℕ} (hk : 1 ≤ k) (W : Sym k) (i : Fin k) :
    (W : Mat k) i i ≤ ProbabilityTheory.wishartMaxEigenvalue W := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hq := ProbabilityTheory.dotProduct_mulVec_le_wishartMaxEigenvalue W
    (Pi.single i (1 : ℝ))
  have h1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
    simp [dotProduct, Pi.single_apply]
  have h2 : dotProduct (Pi.single i (1 : ℝ)) ((W : Mat (m + 1)) *ᵥ Pi.single i (1 : ℝ)) =
      (W : Mat (m + 1)) i i := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply]
  rw [h1, h2, mul_one] at hq
  exact hq

/-- **Source erratum counterexample (Wishart scaling inconsistency)**: for any constant scale
`c > 0` (forced by a dimension-independent posterior law `Wt ~ W_{d-n}(d-n, c I_{d-n})`) and any
constant `C : ℝ`, there exists `d ≥ 1` where the `O(1 + t)` largest-eigenvalue upper tail fails at
`t = 1`. -/
theorem wishart_scaling_impossibility {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ d : ℕ, 1 ≤ d ∧
      2 * Real.exp (-(d : ℝ)) <
        (TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
          (c • (1 : Matrix (Fin d) (Fin d) ℝ))).real
          {W | C * 2 ≤ ProbabilityTheory.wishartMaxEigenvalue W} := by
  let d : ℕ := max 16 (Nat.ceil (4 * C / c))
  have hd16 : 16 ≤ d := le_max_left _ _
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hd_ge16 : (16 : ℝ) ≤ d := by exact_mod_cast hd16
  have hd_ge_C : 4 * C / c ≤ d :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 16 (Nat.ceil (4 * C / c)))
  refine ⟨d, hd1, ?_⟩
  set μ := TauCeti.Probability.nonsingularWishartMeasure (d : ℝ)
    (c • (1 : Matrix (Fin d) (Fin d) ℝ))
  have hS : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := Matrix.PosDef.one.smul hc
  have hn : (d : ℝ) - 1 < (d : ℝ) := by linarith
  have hprob_μ : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_nonsingularWishartMeasure hS hn
  let i0 : Fin d := ⟨0, by omega⟩
  have hdiag_le : ∀ W : Sym d,
      (W : Mat d) i0 i0 ≤ ProbabilityTheory.wishartMaxEigenvalue W := fun W ↦
    diag_le_wishartMaxEigenvalue hd1 W i0
  have hsub : {W : Sym d | C * 2 ≤ (W : Mat d) i0 i0} ⊆
      {W : Sym d | C * 2 ≤ ProbabilityTheory.wishartMaxEigenvalue W} :=
    fun W hW ↦ le_trans hW (hdiag_le W)
  have hmap_diag : μ.map (fun W : Sym d ↦ (W : Mat d) i0 i0) =
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map (c * ·) := by
    have h1 := TauCeti.Probability.map_coe_apply_nonsingularWishartMeasure hS hn i0
    simpa [μ] using h1
  have hmeas_diag : Measurable (fun W : Sym d ↦ (W : Mat d) i0 i0) :=
    selfAdjoint.measurable_coe_apply i0 i0
  have hdiag_eq : μ.real {W : Sym d | C * 2 ≤ (W : Mat d) i0 i0} =
      (TauCeti.Probability.chiSquaredMeasure (d : ℝ)).real {y : ℝ | C * 2 / c ≤ y} := by
    have h1 : μ {W : Sym d | C * 2 ≤ (W : Mat d) i0 i0} =
        (μ.map (fun W : Sym d ↦ (W : Mat d) i0 i0)) (Set.Ici (C * 2)) := by
      rw [Measure.map_apply hmeas_diag measurableSet_Ici]
      rfl
    have h2 : ((TauCeti.Probability.chiSquaredMeasure (d : ℝ)).map (c * ·)) (Set.Ici (C * 2)) =
        TauCeti.Probability.chiSquaredMeasure (d : ℝ) {y : ℝ | C * 2 / c ≤ y} := by
      rw [Measure.map_apply (measurable_const_mul c) measurableSet_Ici]
      congr 1
      ext y
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq, div_le_iff₀ hc]
      constructor <;> intro h <;> linarith
    rw [Measure.real, Measure.real, h1, hmap_diag, h2]
  set ν := TauCeti.Probability.chiSquaredMeasure (d : ℝ)
  have hprob_ν : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hd_pos.le
  have h1_int : Integrable (fun y : ℝ ↦ y) ν := by
    simpa [Real.rpow_one] using
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos 1).mpr (by linarith)
  have h2_int : Integrable (fun y : ℝ ↦ y ^ 2) ν := by
    simpa [Real.rpow_two] using
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hd_pos 2).mpr (by linarith)
  have hfun_sq : (fun y : ℝ ↦ (y - (d : ℝ)) ^ 2) =
      fun y : ℝ ↦ (y ^ 2 - (2 * (d : ℝ)) * y) + (d : ℝ) ^ 2 := by
    funext y; ring
  have hsub_int : Integrable (fun y : ℝ ↦ y ^ 2 - (2 * (d : ℝ)) * y) ν :=
    h2_int.sub (h1_int.const_mul (2 * (d : ℝ)))
  have hint_sq : Integrable (fun y : ℝ ↦ (y - (d : ℝ)) ^ 2) ν := by
    rw [hfun_sq]
    exact hsub_int.add (integrable_const ((d : ℝ) ^ 2))
  have hval_sq : ∫ y : ℝ, (y - (d : ℝ)) ^ 2 ∂ν = 2 * (d : ℝ) := by
    have he1 : ∫ y : ℝ, y ∂ν = (d : ℝ) :=
      TauCeti.Probability.integral_id_chiSquaredMeasure hd_pos.le
    have he2 : ∫ y : ℝ, y ^ 2 ∂ν = (d : ℝ) * ((d : ℝ) + 2) := by
      have hr : ∫ y : ℝ, y ^ 2 ∂ν =
          2 ^ (2 : ℝ) * Real.Gamma ((d : ℝ) / 2 + 2) / Real.Gamma ((d : ℝ) / 2) := by
        simpa [Real.rpow_two] using
          TauCeti.Probability.integral_rpow_chiSquaredMeasure hd_pos (q := 2) (by linarith)
      rw [hr, show (d : ℝ) / 2 + 2 = ((d : ℝ) / 2 + 1) + 1 by ring,
        Real.Gamma_add_one (by positivity), Real.Gamma_add_one (by positivity),
        show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
      field_simp [(Real.Gamma_pos_of_pos (by positivity)).ne']
      ring
    rw [hfun_sq, integral_add hsub_int (integrable_const ((d : ℝ) ^ 2)),
      integral_sub h2_int (h1_int.const_mul (2 * (d : ℝ))), integral_const_mul,
      integral_const, probReal_univ, one_smul, he2, he1]
    ring
  have hmarkov : ((d : ℝ) / 2) ^ 2 * ν.real {y : ℝ | ((d : ℝ) / 2) ^ 2 ≤ (y - (d : ℝ)) ^ 2} ≤
      2 * (d : ℝ) := by
    rw [← hval_sq]
    exact mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun y ↦ sq_nonneg _) hint_sq _
  have htail_small : ν.real {y : ℝ | y < C * 2 / c} ≤ 1 / 2 := by
    have hsub_y : {y : ℝ | y < C * 2 / c} ⊆ {y : ℝ | ((d : ℝ) / 2) ^ 2 ≤ (y - (d : ℝ)) ^ 2} := by
      intro y hy
      simp only [Set.mem_ofPred_eq] at hy ⊢
      have hC_half : C * 2 / c ≤ (d : ℝ) / 2 := by
        have h1 : C * 2 / c = (4 * C / c) / 2 := by ring
        linarith
      have hy_lt : y < (d : ℝ) / 2 := hy.trans_le hC_half
      nlinarith
    have hle1 : ν.real {y : ℝ | y < C * 2 / c} ≤
        ν.real {y : ℝ | ((d : ℝ) / 2) ^ 2 ≤ (y - (d : ℝ)) ^ 2} := measureReal_mono hsub_y
    have hle2 : ν.real {y : ℝ | ((d : ℝ) / 2) ^ 2 ≤ (y - (d : ℝ)) ^ 2} ≤ 8 / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      nlinarith
    have h8 : 8 / (d : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hd_pos two_pos]
      linarith
    exact (hle1.trans hle2).trans h8
  have hcompl_ge : (1 / 2 : ℝ) ≤ ν.real {y : ℝ | C * 2 / c ≤ y} := by
    have hcompl : {y : ℝ | C * 2 / c ≤ y} = {y : ℝ | y < C * 2 / c}ᶜ := by
      ext y; simp [not_lt]
    have hm : MeasurableSet {y : ℝ | y < C * 2 / c} :=
      measurableSet_lt measurable_id measurable_const
    rw [hcompl, probReal_compl_eq_one_sub hm]
    linarith
  have hexp_lt : 2 * Real.exp (-(d : ℝ)) < 1 / 2 := by
    have h4 : (4 : ℝ) < Real.exp (d : ℝ) := by
      have he2 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hpow : (2 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
        pow_lt_pow_left₀ he2 (by norm_num) (by norm_num)
      have hexp2 : Real.exp 2 ≤ Real.exp (d : ℝ) := Real.exp_le_exp.mpr (by linarith)
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      linarith
    rw [Real.exp_neg]
    have hpos : 0 < Real.exp (d : ℝ) := Real.exp_pos _
    rw [show 2 * (Real.exp (d : ℝ))⁻¹ = 2 / Real.exp (d : ℝ) by ring, div_lt_div_iff₀ hpos two_pos]
    linarith
  calc 2 * Real.exp (-(d : ℝ))
      < 1 / 2 := hexp_lt
    _ ≤ ν.real {y : ℝ | C * 2 / c ≤ y} := hcompl_ge
    _ = μ.real {W : Sym d | C * 2 ≤ (W : Mat d) i0 i0} := hdiag_eq.symm
    _ ≤ μ.real {W : Sym d | C * 2 ≤ ProbabilityTheory.wishartMaxEigenvalue W} :=
        measureReal_mono hsub

end ExtremeEigenvalueTails

/-! ### 4. Intermediate-Eigenvalue Union Bound and Inverse-Power Trace Bounds -/

section InversePowerTraceBounds

private lemma measurable_eigenvaluesInc_sym {d : ℕ} (j : Fin d) :
    Measurable fun W : Sym d ↦
      (selfAdjoint.isHermitian_coe W).eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm j) := by
  have hfun : (fun W : Sym d ↦
      (selfAdjoint.isHermitian_coe W).eigenvaluesInc (Fin.cast (Fintype.card_fin d).symm j)) =
      fun W : Sym d ↦
        (selfAdjoint.isHermitian_coe W).eigenvalues₀
          (Fin.cast (Fintype.card_fin d).symm j).rev :=
    funext fun W ↦ Matrix.IsHermitian.eigenvaluesInc_def _ _
  rw [hfun]
  exact ((continuous_apply _).comp (Matrix.continuous_eigenvalues₀.comp
    (continuous_subtype_val.subtype_mk fun W ↦ selfAdjoint.isHermitian_coe W))).measurable

/-- **Per-eigenvalue lower tail for `normalizedWishartMeasure d`**:
for `d ≥ 1`, `j : Fin d`, and `α > 0`,
`P(λ_{j↑}(W) < α² (j + 1)² / d²) ≤ (e α) ^ (j + 1)`. -/
theorem measureReal_eigenvaluesInc_lt_normalizedWishartMeasure_le
    {d : ℕ} (hd : 1 ≤ d) (j : Fin d) {α : ℝ} (hα : 0 < α) :
    (normalizedWishartMeasure d).real
        {W | (selfAdjoint.isHermitian_coe W).eigenvaluesInc
            (Fin.cast (Fintype.card_fin d).symm j) <
          α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2} ≤
      (Real.exp 1 * α) ^ ((j : ℕ) + 1) := by
  rw [measureReal_normalizedWishartMeasure_lt hd _ (measurable_eigenvaluesInc_sym j)
    (fun hc W ↦ by
      rw [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvaluesInc_def]
      exact Matrix.eigenvalues₀_smul_of_nonneg (selfAdjoint.isHermitian_coe W) hc _)
    (α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2)]
  exact ProbabilityTheory.measureReal_eigenvaluesInc_lt_nonsingularWishartMeasure_le hd j hα

/-- **Simultaneous high-probability lower bound on all ascending eigenvalues** under
`normalizedWishartMeasure d`: for any `δ > 0`, taking `α = δ / (2 e (1 + δ))`, with probability at
least `1 - δ` we have `W ≻ 0` and `λ_{j↑}(W) ≥ α² (j + 1)² / d²` for all `j : Fin d`. -/
theorem measureReal_forall_eigenvaluesInc_ge_normalizedWishartMeasure
    {δ : ℝ} (hδ : 0 < δ) {d : ℕ} (hd : 1 ≤ d) :
    let α : ℝ := δ / (2 * Real.exp 1 * (1 + δ))
    1 - δ ≤ (normalizedWishartMeasure d).real
      {W | (W : Matrix (Fin d) (Fin d) ℝ).PosDef ∧
        ∀ j : Fin d,
          α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2 ≤
            (selfAdjoint.isHermitian_coe W).eigenvaluesInc
              (Fin.cast (Fintype.card_fin d).symm j)} := by
  intro α
  have hα : 0 < α := by positivity
  set μ := normalizedWishartMeasure d
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_normalizedWishartMeasure hd
  let B : Fin d → Set (Sym d) := fun j ↦
    {W | (selfAdjoint.isHermitian_coe W).eigenvaluesInc
        (Fin.cast (Fintype.card_fin d).symm j) <
      α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2}
  have hB_meas : ∀ j : Fin d, MeasurableSet (B j) := fun j ↦
    measurableSet_lt (measurable_eigenvaluesInc_sym j) measurable_const
  let U : Set (Sym d) := ⋃ j : Fin d, B j
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hB_meas
  have hU_le : μ.real U ≤ ∑ j : Fin d, μ.real (B j) := by
    have h1 : μ U ≤ ∑ j : Fin d, μ (B j) := measure_iUnion_fintype_le μ B
    have hfin : ∑ j : Fin d, μ (B j) ≠ ⊤ :=
      ENNReal.sum_ne_top.mpr fun j _ ↦ measure_ne_top μ (B j)
    calc μ.real U = (μ U).toReal := rfl
      _ ≤ (∑ j : Fin d, μ (B j)).toReal :=
          (ENNReal.toReal_le_toReal (measure_ne_top μ U) hfin).mpr h1
      _ = ∑ j : Fin d, μ.real (B j) :=
          ENNReal.toReal_sum fun j _ ↦ measure_ne_top μ (B j)
  set r : ℝ := Real.exp 1 * α
  have hr_eq : r = δ / (2 * (1 + δ)) := by
    simp only [r, α]
    field_simp [(Real.exp_pos 1).ne']
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  have hr_le_half : r ≤ 1 / 2 := by
    rw [hr_eq, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have hr_lt1 : r < 1 := by linarith
  have hsum_geom : ∑ j : Fin d, r ^ ((j : ℕ) + 1) ≤ δ := by
    have h1 : ∑ j : Fin d, r ^ ((j : ℕ) + 1) = r * ∑ k ∈ Finset.range d, r ^ k := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ r ^ (k + 1)), Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']
    rw [h1, geom_sum_eq hr_lt1.ne]
    have h1r_pos : 0 < 1 - r := by linarith
    have hfrac : (r ^ d - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [show (r ^ d - 1) / (r - 1) = (1 - r ^ d) / (1 - r) by
        field_simp [h1r_pos.ne', sub_ne_zero.mpr hr_lt1.ne]; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_pos.le d]) h1r_pos.le
    have h2 : r * (1 / (1 - r)) ≤ δ := by
      rw [mul_one_div, div_le_iff₀ h1r_pos]
      have h2r : 2 * r ≤ δ := by
        rw [hr_eq]
        have hsimpl : 2 * (δ / (2 * (1 + δ))) = δ / (1 + δ) := by
          field_simp [show (1 + δ) ≠ 0 by positivity]
        rw [hsimpl, div_le_iff₀ (by positivity)]
        nlinarith
      nlinarith
    exact (mul_le_mul_of_nonneg_left hfrac hr_pos.le).trans h2
  have hU_le_δ : μ.real U ≤ δ :=
    (hU_le.trans (Finset.sum_le_sum fun j _ ↦
      measureReal_eigenvaluesInc_lt_normalizedWishartMeasure_le hd j hα)).trans hsum_geom
  have hUc_ge : 1 - δ ≤ μ.real Uᶜ := by
    rw [probReal_compl_eq_one_sub hU_meas]
    linarith
  have hUc_le_G : μ.real Uᶜ ≤
      μ.real {W | (W : Mat d).PosDef ∧
        ∀ j : Fin d, α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2 ≤
          (selfAdjoint.isHermitian_coe W).eigenvaluesInc
            (Fin.cast (Fintype.card_fin d).symm j)} := by
    have hle_m : μ Uᶜ ≤ μ {W | (W : Mat d).PosDef ∧
        ∀ j : Fin d, α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2 ≤
          (selfAdjoint.isHermitian_coe W).eigenvaluesInc
            (Fin.cast (Fintype.card_fin d).symm j)} := by
      refine measure_mono_ae ?_
      filter_upwards [ae_posDef_normalizedWishartMeasure d] with W hW hWUc
      refine ⟨hW, fun j ↦ ?_⟩
      have hnot : W ∉ B j := fun hmem ↦ hWUc (Set.mem_iUnion.mpr ⟨j, hmem⟩)
      exact not_lt.mp hnot
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).mpr hle_m
  exact hUc_ge.trans hUc_le_G

/-- **General inverse-power trace upper tail**: for any `p > 1 / 2` and `δ > 0`, there exists
`C' > 0` depending only on `p` and `δ` such that for every `d ≥ 1`,
`P(tr(W^{-p}) ≤ C' d^{2p}) ≥ 1 - δ` under `normalizedWishartMeasure d`. -/
theorem wishart_inv_power_trace_bound {p : ℝ} (hp : 1 / 2 < p) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {d : ℕ}, 1 ≤ d →
      1 - δ ≤ (normalizedWishartMeasure d).real
        {W | invPowerTrace p W ≤ C' * (d : ℝ) ^ (2 * p)} := by
  let α : ℝ := δ / (2 * Real.exp 1 * (1 + δ))
  have hα : 0 < α := by positivity
  have hp_pos : 0 < p := by linarith
  have hs : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 * p))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by linarith)
  let S : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 * p))⁻¹
  have hS_pos : 0 < S := by
    have h1 : (1 : ℝ) ≤ S := by
      have hle := hs.le_tsum (1 : ℕ) fun n _ ↦
        inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      simpa using hle
    linarith
  let C' : ℝ := α ^ (-2 * p) * S
  have hC'_pos : 0 < C' := mul_pos (Real.rpow_pos_of_pos hα _) hS_pos
  refine ⟨C', hC'_pos, fun {d} hd ↦ ?_⟩
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure d) :=
    isProbabilityMeasure_normalizedWishartMeasure hd
  have hG := measureReal_forall_eigenvaluesInc_ge_normalizedWishartMeasure hδ hd
  refine hG.trans (measureReal_mono fun W hW ↦ ?_)
  obtain ⟨_, heigs⟩ := hW
  rw [Set.mem_ofPred_eq, invPowerTrace_eq_sum_eigenvaluesInc]
  have hterm : ∀ j : Fin d,
      ((selfAdjoint.isHermitian_coe W).eigenvaluesInc
        (Fin.cast (Fintype.card_fin d).symm j)) ^ (-p) ≤
        α ^ (-2 * p) * ((((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹) * (d : ℝ) ^ (2 * p) := fun j ↦ by
    have hj_pos : (0 : ℝ) < (j : ℕ) + 1 := by positivity
    have hlb_pos : 0 < α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2 := by positivity
    have h1 : ((selfAdjoint.isHermitian_coe W).eigenvaluesInc
          (Fin.cast (Fintype.card_fin d).symm j)) ^ (-p) ≤
        (α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos hlb_pos (heigs j) (by linarith)
    have h2 : (α ^ 2 * ((j : ℕ) + 1 : ℝ) ^ 2 / (d : ℝ) ^ 2) ^ (-p) =
        α ^ (-2 * p) * ((((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹) * (d : ℝ) ^ (2 * p) := by
      have ha : (α ^ 2) ^ (-p) = α ^ (-2 * p) := by
        rw [← Real.rpow_two, ← Real.rpow_mul hα.le]; congr 1; ring
      have hb : (((j : ℕ) + 1 : ℝ) ^ 2) ^ (-p) = (((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hj_pos.le,
          show (2 : ℝ) * -p = -(2 * p) by ring, Real.rpow_neg hj_pos.le]
      have hc : ((d : ℝ) ^ 2) ^ (-p) = ((d : ℝ) ^ (2 * p))⁻¹ := by
        rw [← Real.rpow_two, ← Real.rpow_mul hd_pos.le,
          show (2 : ℝ) * -p = -(2 * p) by ring, Real.rpow_neg hd_pos.le]
      rw [Real.div_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity), ha, hb, hc, div_inv_eq_mul]
    exact h1.trans_eq h2
  have hsum_le : ∑ j : Fin d, (((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹ ≤ S := by
    have h1 : ∑ j : Fin d, (((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹ =
        ∑ k ∈ (Finset.range d).image Nat.succ, ((k : ℝ) ^ (2 * p))⁻¹ := by
      rw [Finset.sum_image (fun a _ b _ h ↦ Nat.succ.inj h),
        Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (((k : ℝ) + 1) ^ (2 * p))⁻¹)]
      refine Finset.sum_congr rfl fun k _ ↦ by simp [Nat.cast_succ]
    rw [h1]
    exact hs.sum_le_tsum _ fun n _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  calc ∑ j : Fin d, ((selfAdjoint.isHermitian_coe W).eigenvaluesInc
          (Fin.cast (Fintype.card_fin d).symm j)) ^ (-p)
      ≤ ∑ j : Fin d, α ^ (-2 * p) * ((((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹) * (d : ℝ) ^ (2 * p) :=
        Finset.sum_le_sum fun j _ ↦ hterm j
    _ = (α ^ (-2 * p) * ∑ j : Fin d, (((j : ℕ) + 1 : ℝ) ^ (2 * p))⁻¹) * (d : ℝ) ^ (2 * p) := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ (α ^ (-2 * p) * S) * (d : ℝ) ^ (2 * p) := by
        have h1 := mul_le_mul_of_nonneg_left hsum_le (Real.rpow_nonneg hα.le (-2 * p))
        exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hd_pos.le (2 * p))
    _ = C' * (d : ℝ) ^ (2 * p) := rfl

/-- **High-probability upper bound on the inverse trace**:
for any `δ > 0`, there exists `C > 0` depending only on `δ` such that for every `d ≥ 1`,
`P(tr(W⁻¹) ≤ C d²) ≥ 1 - δ` under `normalizedWishartMeasure d`. -/
theorem wishart_inverse_trace_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ}, 1 ≤ d →
      1 - δ ≤ (normalizedWishartMeasure d).real
        {W | (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ≤ C * (d : ℝ) ^ 2} := by
  obtain ⟨C, hC_pos, hbound⟩ := wishart_inv_power_trace_bound (p := 1) (by norm_num) hδ
  refine ⟨C, hC_pos, fun {d} hd ↦ ?_⟩
  have hprob : IsProbabilityMeasure (normalizedWishartMeasure d) :=
    isProbabilityMeasure_normalizedWishartMeasure hd
  have h1 := hbound hd
  have hpow : (d : ℝ) ^ (2 * (1 : ℝ)) = (d : ℝ) ^ 2 := by
    rw [mul_one, Real.rpow_two]
  rw [hpow] at h1
  have hle_m : normalizedWishartMeasure d {W | invPowerTrace 1 W ≤ C * (d : ℝ) ^ 2} ≤
      normalizedWishartMeasure d
        {W | (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ≤ C * (d : ℝ) ^ 2} := by
    refine measure_mono_ae ?_
    filter_upwards [ae_posDef_normalizedWishartMeasure d] with W hW hmem
    rwa [← invPowerTrace_one_eq_trace_inv hW]
  have hle_r : (normalizedWishartMeasure d).real {W | invPowerTrace 1 W ≤ C * (d : ℝ) ^ 2} ≤
      (normalizedWishartMeasure d).real
        {W | (W : Matrix (Fin d) (Fin d) ℝ)⁻¹.trace ≤ C * (d : ℝ) ^ 2} :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr hle_m
  exact h1.trans hle_r

end InversePowerTraceBounds

end Papers.arxiv_2506_22701
