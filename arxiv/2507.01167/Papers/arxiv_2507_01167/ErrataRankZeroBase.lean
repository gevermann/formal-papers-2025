/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsushi Inoue, Òscar JordÃ, Guido M.
   Kuersteiner, "Uniform Validity of the Subset Anderson-Rubin Test under Heteroskedasticity and
   Nonlinearity", arXiv:2507.01167 (v1), https://arxiv.org/abs/2507.01167. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_01167.ErrataIdentities
public import Papers.arxiv_2507_01167.PerturbedScoreLimit
public import Papers.arxiv_2507_01167.UniformSize
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Covariance
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Matrix.EntrywiseOpNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Quantile

/-!
# Stationary Gaussian Sequence Carriers and Fixed-Moment Utilities (`arXiv:2507.01167v1`)

Provides the common sample space `GaussSeqSpace := ℕ → Fin 4 → ℝ`, i.i.d. stationary Gaussian
laws `gaussSeqMeasure m`, the single fixed quadratic polynomial moment map
`fixedPolyMoment : (Fin 4 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) → Fin 2 → ℝ` and exact Jacobian
`fixedPolyMomentJac`, asymptotic tightness on `ℕ → Fin 4 → ℝ`, exact centered-block Gaussianity,
explicit `O(1/n)` `L²` weak laws for sample averages and second moments, and matrix / chi-squared
tail utilities used across `ErrataRankZero`, `UniformWitness`, and `Refutations`.

## Source correspondence

* `AR_CUE_Uniform_July_01_2025_Final.tex` (`arXiv:2507.01167v1`):
  * Section 3, `assu:Asy_Tightness`–`assu:CLT` (L429–661), `thm:AsySz` (L689–697),
    `lem:gamma-conv`(iii) (L876–880).
  * Appendix B.2, `lem:LemA1`(ii) (L1594).

## Formalization notes

* Supports both the rank-zero (`m = 0`) refutations and the strongly identified (`m = 2`)
  joint non-vacuity witness using the **single fixed** polynomial moment `fixedPolyMoment`
  evaluated on i.i.d. stationary tight Gaussian double arrays `doubleArrayEval`.
-/

@[expose] public section

noncomputable section

open Filter Matrix MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace Kronecker Matrix.Norms.L2Operator MatrixOrder NNReal

namespace Papers.arxiv_2507_01167

section RankZeroMatrixAndChiSq

/-- Shared `Θ = [-1, 1] × [-1, 1]` parameter box for the rank-zero counterexample and full-rank
witness. -/
abbrev rankZeroTheta : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
  (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1)

theorem rankZeroTheta_isCompact : IsCompact rankZeroTheta :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)

theorem zero_mem_interior_rankZeroTheta :
    ((0 : Fin 1 → ℝ), (0 : Fin 1 → ℝ)) ∈ interior rankZeroTheta := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨1 / 2, by norm_num, fun p hp ↦ ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
  have hbnd : ∀ x : Fin 1 → ℝ, dist x 0 < 1 / 2 → ∀ i ∈ Set.univ, x i ∈ Set.Icc (-1 : ℝ) 1 :=
    fun x hx i _ ↦ abs_le.mp <| by
      have h1 : ‖x‖ < 1 / 2 := by simpa [dist_zero_right] using hx
      have h2 : |x i| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x i
      linarith
  exact ⟨hbnd p.1 hp.1, hbnd p.2 hp.2⟩

/-- Whenever `‖Γhat‖ ≤ ε`, every real spectral value lies at or below `ε`, so `tsvdGram Γhat ε`
vanishes identically. -/
theorem tsvdGram_eq_zero_of_norm_le {d_γ : ℕ} (Γhat : Matrix (Fin d_γ) (Fin d_γ) ℝ) {ε : ℝ}
    (hΓ : ‖Γhat‖ ≤ ε) : tsvdGram Γhat ε = 0 := by
  rw [tsvdGram_def]
  rcases eq_or_ne d_γ 0 with rfl | hd
  · ext i _; exact Fin.elim0 i
  · have _ : NeZero d_γ := ⟨hd⟩
    have hcongr : (spectrum ℝ Γhat).EqOn (fun x : ℝ ↦ if ε < x then x else 0) 0 := fun x hx ↦ by
      have hxle : x ≤ ε := le_trans (le_abs_self x)
        (by simpa [Real.norm_eq_abs] using (spectrum.norm_le_norm_of_mem hx).trans hΓ)
      simp [not_lt.mpr hxle]
    rw [cfc_congr hcongr]; simp

/-- Rank-zero (`r = 0`) counterexample to `P_{Â_n} - Â_n Γ̊_n^+ Â_n' = o_p(1)`. -/
theorem colSpaceProj_sub_tsvd_rankZero_norm_eq_one {ε : ℝ} (_hε : 0 < ε)
    (Γhat : Matrix (Fin 1) (Fin 1) ℝ) (hΓ : ‖Γhat‖ < ε) :
    let Ahat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    tsvdGram Γhat ε = 0 ∧
      Ahat * (tsvdGram Γhat ε).hermitianPseudoInverse * Ahatᵀ = 0 ∧
      colSpaceProj Ahat = Matrix.diagonal ![(1 : ℝ), 0] ∧
      ‖colSpaceProj Ahat - Ahat * (tsvdGram Γhat ε).hermitianPseudoInverse * Ahatᵀ‖ = 1 := by
  intro Ahat
  have htsvd : tsvdGram Γhat ε = 0 := tsvdGram_eq_zero_of_norm_le Γhat hΓ.le
  have hterm : Ahat * (tsvdGram Γhat ε).hermitianPseudoInverse * Ahatᵀ = 0 := by
    rw [htsvd, Matrix.hermitianPseudoInverse_zero, Matrix.mul_zero, Matrix.zero_mul]
  have hgram : Ahatᵀ * Ahat = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp [Ahat, Matrix.mul_apply, Fin.sum_univ_two]
  have hproj : colSpaceProj Ahat = Matrix.diagonal ![(1 : ℝ), 0] := by
    rw [colSpaceProj_def, hgram, Matrix.hermitianPseudoInverse_of_posDef Matrix.PosDef.one,
      inv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ahat, Matrix.mul_apply]
  have hH : (Matrix.diagonal ![(1 : ℝ), 0]).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hnorm : ‖Matrix.diagonal ![(1 : ℝ), 0]‖ = 1 := by
    rw [hH.l2_opNorm_eq_max_abs_minEigenvalue_maxEigenvalue, hH.minEigenvalue_fin_two,
      hH.maxEigenvalue_fin_two]
    have htr : (Matrix.diagonal ![(1 : ℝ), 0]).trace = 1 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    rw [htr, Matrix.det_diagonal]; norm_num
  exact ⟨htsvd, hterm, hproj, by rw [hterm, sub_zero, hproj, hnorm]⟩

/-- At `r = 0`, the projected quadratic form equals `(g0 0)^2` and follows `χ^2_1` under
`N(0, I_2)`. -/
theorem quadraticForm_colSpaceProj_rankZero_eq_chiSq :
    let Ahat : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 : ℝ)], ![0]]
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := 1
    (∀ g0 : Fin 2 → ℝ,
      ((CFC.sqrt Ω₀)⁻¹ *ᵥ g0) ⬝ᵥ (colSpaceProj Ahat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ g0)) =
        (g0 0) ^ 2) ∧
      HasLaw
        (fun z : EuclideanSpace ℝ (Fin 2) ↦
          ((CFC.sqrt Ω₀)⁻¹ *ᵥ z.ofLp) ⬝ᵥ (colSpaceProj Ahat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ z.ofLp)))
        (TauCeti.Probability.chiSquaredMeasure 1)
        (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by
  intro Ahat Ω₀
  have hsqrt : (CFC.sqrt Ω₀)⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by simp [Ω₀]
  have hproj : colSpaceProj Ahat = Matrix.diagonal ![(1 : ℝ), 0] :=
    (colSpaceProj_sub_tsvd_rankZero_norm_eq_one zero_lt_one (0 : Matrix (Fin 1) (Fin 1) ℝ)
      (by simp)).2.2.1
  have hquad : ∀ g0 : Fin 2 → ℝ,
      ((CFC.sqrt Ω₀)⁻¹ *ᵥ g0) ⬝ᵥ (colSpaceProj Ahat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ g0)) =
        (g0 0) ^ 2 := fun g0 ↦ by
    rw [hsqrt, hproj, Matrix.one_mulVec]
    simp [Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, sq]
  refine ⟨hquad, ?_⟩
  have hfun : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      ((CFC.sqrt Ω₀)⁻¹ *ᵥ z.ofLp) ⬝ᵥ (colSpaceProj Ahat *ᵥ ((CFC.sqrt Ω₀)⁻¹ *ᵥ z.ofLp))) =
      (fun x : ℝ ↦ x ^ 2) ∘ (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) :=
    funext fun z ↦ hquad z.ofLp
  rw [hfun, ← multivariateGaussian_zero_one]
  have hmp := measurePreserving_eval_multivariateGaussian
    (μ := (0 : EuclideanSpace ℝ (Fin 2))) Matrix.PosSemidef.one (i := (0 : Fin 2))
  simp only [PiLp.zero_apply, Matrix.one_apply_eq, Real.toNNReal_one] at hmp
  have hmp_sq : MeasurePreserving
      ((fun x : ℝ ↦ x ^ 2) ∘ fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0)
      (multivariateGaussian 0 1) (TauCeti.Probability.chiSquaredMeasure 1) := by
    rw [← TauCeti.Probability.gaussianReal_map_sq]
    exact (MeasurePreserving.mk (measurable_id.pow_const 2) rfl).comp hmp
  exact hmp_sq.hasLaw

/-- Strict chi-squared tail dominance: for every nominal level `α ∈ (0, 1)`, evaluating `χ^2_2`
at `c = c_{1-α, χ^2_1}` gives `exp(-c / 2) ≥ α + α(1 - α) > α`. -/
theorem chiSquaredMeasure_two_tail_gt_level {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    let c : ℝ := (TauCeti.Probability.chiSquaredMeasure 1).quantile (1 - α)
    (TauCeti.Probability.chiSquaredMeasure 2).real (Set.Ioi c) = Real.exp (-c / 2) ∧
      α + α * (1 - α) ≤ (TauCeti.Probability.chiSquaredMeasure 2).real (Set.Ioi c) ∧
      α < (TauCeti.Probability.chiSquaredMeasure 2).real (Set.Ioi c) := by
  intro c
  have hc_pos : 0 < c :=
    ProbabilityTheory.chiSquaredMeasure_quantile_pos zero_lt_one (by linarith [hα.2])
      (by linarith [hα.1])
  have hexp : (TauCeti.Probability.chiSquaredMeasure 2).real (Set.Ioi c) = Real.exp (-c / 2) := by
    rw [TauCeti.Probability.chiSquaredMeasure_two,
      TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num : (0 : ℝ) < 1 / 2) c,
      ite_eq_left_iff.mpr fun h ↦ absurd hc_pos.le h]; ring_nf
  have hsq_meas : Measurable (fun x : ℝ ↦ x ^ 2) := measurable_id.pow_const 2
  let μ₁ : Measure ℝ := gaussianReal 0 1
  let P₂ : Measure (Fin 2 → ℝ) := Measure.pi fun _ : Fin 2 ↦ μ₁
  have hchi1_le : μ₁.real {x : ℝ | x ^ 2 ≤ c} = 1 - α := by
    have hmap : (μ₁.map (fun x : ℝ ↦ x ^ 2)).real (Set.Iic c) =
        μ₁.real {x : ℝ | x ^ 2 ≤ c} := by
      rw [measureReal_def, Measure.map_apply hsq_meas measurableSet_Iic, ← measureReal_def]; rfl
    have _ : IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure 1) := by
      rw [← TauCeti.Probability.gaussianReal_map_sq]
      exact (Measure.isProbabilityMeasure_map_iff hsq_meas.aemeasurable).mpr inferInstance
    rw [← hmap, TauCeti.Probability.gaussianReal_map_sq, ← ProbabilityTheory.cdf_eq_real,
      ProbabilityTheory.cdf_chiSquaredMeasure_quantile zero_lt_one hα.1 hα.2]
  have hchi1_gt : μ₁.real {x : ℝ | c < x ^ 2} = α := by
    have hcompl : {x : ℝ | c < x ^ 2} = {x : ℝ | x ^ 2 ≤ c}ᶜ := by ext x; simp [not_le]
    rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hsq_meas measurable_const), hchi1_le]
    ring
  have hsum_meas : Measurable (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, (z i) ^ 2) :=
    Finset.measurable_sum Finset.univ fun i _ ↦ (measurable_pi_apply i).pow_const 2
  have hsum_law : HasLaw (fun z : Fin 2 → ℝ ↦ ∑ i : Fin 2, (z i) ^ 2)
      (TauCeti.Probability.chiSquaredMeasure 2) P₂ := by
    simpa using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian
      (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable)
      (fun i ↦ (MeasureTheory.measurePreserving_eval (fun _ : Fin 2 ↦ μ₁) i).hasLaw)
  have hB : P₂.real {z : Fin 2 → ℝ | c < (z 0) ^ 2 + (z 1) ^ 2} =
      (TauCeti.Probability.chiSquaredMeasure 2).real (Set.Ioi c) := by
    symm; rw [← hsum_law.map_eq, measureReal_def, Measure.map_apply hsum_meas measurableSet_Ioi]
    simp only [Fin.sum_univ_two, ← measureReal_def]; rfl
  let A : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then {x : ℝ | c < x ^ 2} else Set.univ
  let D : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then {x : ℝ | x ^ 2 ≤ c} else {x : ℝ | c < x ^ 2}
  have hD_meas : MeasurableSet D := MeasurableSet.univ_pi fun i ↦ by
    split_ifs <;> [exact measurableSet_le hsq_meas measurable_const;
      exact measurableSet_lt measurable_const hsq_meas]
  have hdisj : Disjoint A D := Set.disjoint_left.mpr fun z hzA hzD ↦ by
    have h1 : c < (z 0) ^ 2 := by simpa [A] using hzA 0 trivial
    have h2 : (z 0) ^ 2 ≤ c := by simpa [D] using hzD 0 trivial
    linarith
  have hsub : A ∪ D ⊆ {z : Fin 2 → ℝ | c < (z 0) ^ 2 + (z 1) ^ 2} := fun z hz ↦ by
    rcases hz with hzA | hzD
    · have h1 : c < (z 0) ^ 2 := by simpa [A] using hzA 0 trivial
      change c < (z 0) ^ 2 + (z 1) ^ 2; nlinarith [sq_nonneg (z 1)]
    · have h2 : c < (z 1) ^ 2 := by simpa [D] using hzD 1 trivial
      change c < (z 0) ^ 2 + (z 1) ^ 2; nlinarith [sq_nonneg (z 0)]
  have hPA : P₂.real A = α := by
    dsimp only [A, P₂]; rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
    simp [← measureReal_def, hchi1_gt]
  have hPD : P₂.real D = (1 - α) * α := by
    dsimp only [D, P₂]; rw [measureReal_def, Measure.pi_pi, Fin.prod_univ_two]
    simp [ENNReal.toReal_mul, ← measureReal_def, hchi1_le, hchi1_gt]
  have hle : α + α * (1 - α) ≤ (TauCeti.Probability.chiSquaredMeasure 2).real (Set.Ioi c) := by
    rw [← hB]
    have hunion := measureReal_mono hsub (measure_ne_top P₂ _)
    rw [measureReal_union hdisj hD_meas, hPA, hPD] at hunion; linarith
  exact ⟨hexp, hle, by nlinarith [hα.1, hα.2]⟩

theorem rect_opNorm_le_of_entry_le_rz {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {A : Matrix ι κ ℝ} {b : ℝ} (hb : 0 ≤ b) (hA : ∀ i j, ‖A i j‖ ≤ b) :
    ‖A‖ ≤ Real.sqrt (Fintype.card ι) * b * Real.sqrt (Fintype.card κ) := by
  rw [Matrix.l2_opNorm_def]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦
    Matrix.norm_toEuclideanLin_le_of_entry_le hA x

theorem rpow_neg_half_sq_rz {n : ℕ} (hn : 0 < n) :
    ((n : ℝ) ^ (-(1 / 2 : ℝ))) * ((n : ℝ) ^ (-(1 / 2 : ℝ))) = (n : ℝ)⁻¹ := by
  have hpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_add hpos]; norm_num; exact Real.rpow_neg_one (n : ℝ)

theorem sum_truncatedKernel_diag_rz {n : ℕ} (F : ℕ → ℕ → ℝ) :
    ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
      truncatedKernel (((t : ℝ) - (s : ℝ)) / 1) * F t s = ∑ t ∈ Finset.Icc 1 n, F t t := by
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.sum_eq_single t]
  · simp [truncatedKernel_apply]
  · intro s _ hne
    have hgap : 1 ≤ |(t : ℝ) - (s : ℝ)| := by
      rcases lt_trichotomy t s with hlt | rfl | hgt
      · have hle : (t : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_nonpos (by linarith)]; linarith
      · exact absurd rfl hne
      · have hle : (s : ℝ) + 1 ≤ (t : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_nonneg (by linarith)]; linarith
    rw [div_one, truncatedKernel_apply, max_eq_right (by linarith), zero_mul]
  · exact fun hnot ↦ absurd ht hnot

/-- For any positive-definite `2 × 2` real matrix `Ω`, `0 < Ω 0 0` and `(w 0)^2 / Ω 0 0 ≤
w ⬝ᵥ (Ω⁻¹ *ᵥ w)`. -/
theorem quadForm_fin_two_ge_first_sq_div {Ω : Matrix (Fin 2) (Fin 2) ℝ} (hΩ : Ω.PosDef)
    (w : Fin 2 → ℝ) : 0 < Ω 0 0 ∧ (w 0) ^ 2 / Ω 0 0 ≤ w ⬝ᵥ (Ω⁻¹ *ᵥ w) := by
  have hsym : Ω 1 0 = Ω 0 1 := by
    simpa using (hΩ.isHermitian.apply 1 0).symm
  have h00_pos : 0 < Ω 0 0 := by
    have hp := hΩ.dotProduct_mulVec_pos (x := ![1, 0]) (fun h ↦ by simpa using congrFun h 0)
    simpa [dotProduct, Matrix.mulVec, Fin.sum_univ_two] using hp
  have hdet_pos : 0 < Ω.det := hΩ.det_pos
  have hinv_eq : Ω⁻¹ = (Ω.det)⁻¹ • Matrix.of ![![Ω 1 1, -Ω 0 1], ![-Ω 1 0, Ω 0 0]] := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv']
    congr 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  have hdiff : w ⬝ᵥ (Ω⁻¹ *ᵥ w) - (w 0) ^ 2 / Ω 0 0 =
      (Ω 0 1 * w 0 - Ω 0 0 * w 1) ^ 2 / (Ω 0 0 * Ω.det) := by
    rw [hinv_eq, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, hsym]
    have hdet_eq : Ω.det = Ω 0 0 * Ω 1 1 - (Ω 0 1) ^ 2 := by
      rw [Matrix.det_fin_two, hsym]; ring
    rw [hdet_eq] at hdet_pos ⊢
    field_simp [h00_pos.ne', hdet_pos.ne']; ring
  have hnn : 0 ≤ (Ω 0 1 * w 0 - Ω 0 0 * w 1) ^ 2 / (Ω 0 0 * Ω.det) := by positivity
  exact ⟨h00_pos, by linarith⟩

/-- If `Ω` is positive definite and `‖Ω‖ ≤ B` (`0 < B`), then `B⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Ω⁻¹ *ᵥ w)`.
-/
theorem quadForm_inv_ge_of_opNorm_le {d : ℕ} {Ω : Matrix (Fin d) (Fin d) ℝ} (hΩ : Ω.PosDef)
    {B : ℝ} (hB : 0 < B) (hnorm : ‖Ω‖ ≤ B) (w : Fin d → ℝ) :
    B⁻¹ * (w ⬝ᵥ w) ≤ w ⬝ᵥ (Ω⁻¹ *ᵥ w) := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt Ω
  have hS_pd : S.PosDef := posDef_cfc_sqrt hΩ
  let u : Fin d → ℝ := S⁻¹ *ᵥ w
  let uLp : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm u
  have hSu : S *ᵥ u = w := by
    dsimp [u]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hS_pd.det_pos.ne'.isUnit,
      Matrix.one_mulVec]
  have hquad_u : u ⬝ᵥ u = w ⬝ᵥ (Ω⁻¹ *ᵥ w) := by
    have hsym : (S⁻¹)ᵀ = S⁻¹ := by
      have hh : (S⁻¹).IsHermitian := hS_pd.inv.isHermitian
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hh
    calc u ⬝ᵥ u = (S⁻¹ *ᵥ w) ⬝ᵥ (S⁻¹ *ᵥ w) := rfl
      _ = ((S⁻¹ *ᵥ w) ᵥ* S⁻¹) ⬝ᵥ w := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
      _ = ((S⁻¹)ᵀ *ᵥ (S⁻¹ *ᵥ w)) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
      _ = w ⬝ᵥ ((S⁻¹)ᵀ *ᵥ (S⁻¹ *ᵥ w)) := dotProduct_comm _ _
      _ = w ⬝ᵥ (Ω⁻¹ *ᵥ w) := by
          rw [hsym, Matrix.mulVec_mulVec, inv_cfc_sqrt_mul_self_real hΩ]
  have hww : w ⬝ᵥ w = u ⬝ᵥ (Ω *ᵥ u) := by
    have hSS : S * S = Ω := CFC.sqrt_mul_sqrt_self Ω hΩ.posSemidef.nonneg
    have hST : Sᵀ = S := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hS_pd.isHermitian
    calc w ⬝ᵥ w = (S *ᵥ u) ⬝ᵥ (S *ᵥ u) := by rw [hSu]
      _ = ((S *ᵥ u) ᵥ* S) ⬝ᵥ u := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, dotProduct_comm]
      _ = (Sᵀ *ᵥ (S *ᵥ u)) ⬝ᵥ u := by rw [← Matrix.mulVec_transpose]
      _ = u ⬝ᵥ (Sᵀ *ᵥ (S *ᵥ u)) := dotProduct_comm _ _
      _ = u ⬝ᵥ (Ω *ᵥ u) := by rw [hST, Matrix.mulVec_mulVec, hSS]
  have hnorm_bound : u ⬝ᵥ (Ω *ᵥ u) ≤ B * (u ⬝ᵥ u) := by
    let vLp : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (Ω *ᵥ u)
    have hinner : u ⬝ᵥ (Ω *ᵥ u) = ⟪uLp, vLp⟫_ℝ := by
      rw [PiLp.inner_apply]; simp [uLp, vLp, dotProduct, mul_comm]
    have hcs := abs_real_inner_le_norm uLp vLp
    have hv_norm : ‖vLp‖ ≤ ‖Ω‖ * ‖uLp‖ := Ω.l2_opNorm_mulVec uLp
    have hsq : ‖uLp‖ * ‖uLp‖ = u ⬝ᵥ u := by
      calc ‖uLp‖ * ‖uLp‖ = ‖uLp‖ ^ 2 := (pow_two _).symm
        _ = ∑ i, ‖uLp i‖ ^ 2 := EuclideanSpace.norm_sq_eq uLp
        _ = u ⬝ᵥ u := by simp [uLp, dotProduct, Real.norm_eq_abs, sq]
    calc u ⬝ᵥ (Ω *ᵥ u) ≤ |⟪uLp, vLp⟫_ℝ| := hinner ▸ le_abs_self _
      _ ≤ ‖uLp‖ * ‖vLp‖ := hcs
      _ ≤ ‖uLp‖ * (‖Ω‖ * ‖uLp‖) := mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
      _ ≤ ‖uLp‖ * (B * ‖uLp‖) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
            (norm_nonneg _)
      _ = B * (‖uLp‖ * ‖uLp‖) := by ring
      _ = B * (u ⬝ᵥ u) := by rw [hsq]
  calc B⁻¹ * (w ⬝ᵥ w) = B⁻¹ * (u ⬝ᵥ (Ω *ᵥ u)) := by rw [hww]
    _ ≤ B⁻¹ * (B * (u ⬝ᵥ u)) := mul_le_mul_of_nonneg_left hnorm_bound (by positivity)
    _ = u ⬝ᵥ u := by field_simp [hB.ne']
    _ = w ⬝ᵥ (Ω⁻¹ *ᵥ w) := hquad_u

/-- Standard normal interval probability bound `(gaussianReal 0 1).real (Set.Icc a b) ≤ b - a`
for `a ≤ b`, from `gaussianPDFReal 0 1 x ≤ 1`. -/
theorem gaussianReal_zero_one_real_Icc_le {a b : ℝ} (hab : a ≤ b) :
    (gaussianReal 0 1).real (Set.Icc a b) ≤ b - a := by
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero (Set.Icc a b)]
  have hpdf_le : ∀ x : ℝ, gaussianPDFReal 0 1 x ≤ 1 := fun x ↦ by
    rw [gaussianPDFReal_def]
    have hpi : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) := by
      rw [Real.one_le_sqrt]; push_cast; linarith [Real.two_le_pi]
    have hinv : (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
    have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num))
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) hexp).trans hinv
  have hint_le : ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x ≤ ∫ _ in Set.Icc a b, (1 : ℝ) :=
    setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
      (fun x _ ↦ hpdf_le x)
  have hone : ∫ _ in Set.Icc a b, (1 : ℝ) = b - a := by
    simp [Real.volume_real_Icc_of_le hab]
  rw [hone] at hint_le
  exact ENNReal.toReal_le_of_le_ofReal (sub_nonneg.mpr hab) (ENNReal.ofReal_le_ofReal hint_le)

end RankZeroMatrixAndChiSq

section FixedPolyGaussianCarrier

/-- Canonical infinite-sequence sample space `ℝ^(ℕ × 4)` supporting i.i.d. stationary Gaussian
double arrays in `ℕ → Fin 4 → ℝ`. -/
abbrev GaussSeqSpace : Type :=
  ℕ → Fin 4 → ℝ

/-- Mean vector `(0, 0, m, 0)` on `Fin 4`. -/
def gaussMean (m : ℝ) : Fin 4 → ℝ :=
  fun i ↦ if i = 2 then m else 0

theorem gaussMean_def (m : ℝ) : gaussMean m = fun i ↦ if i = 2 then m else 0 := rfl

theorem gaussMean_apply (m : ℝ) (i : Fin 4) : gaussMean m i = if i = 2 then m else 0 := rfl

@[simp]
theorem gaussMean_zero (m : ℝ) : gaussMean m 0 = 0 := by simp [gaussMean]

@[simp]
theorem gaussMean_one (m : ℝ) : gaussMean m 1 = 0 := by simp [gaussMean]

@[simp]
theorem gaussMean_two (m : ℝ) : gaussMean m 2 = m := by simp [gaussMean]

@[simp]
theorem gaussMean_three (m : ℝ) : gaussMean m 3 = 0 := by simp [gaussMean]

/-- Per-period `N(gaussMean m, I_4)` product law on `Fin 4 → ℝ`. -/
def gaussStepMeasure (m : ℝ) : Measure (Fin 4 → ℝ) :=
  Measure.pi fun i : Fin 4 ↦ gaussianReal (gaussMean m i) 1

theorem gaussStepMeasure_def (m : ℝ) :
    gaussStepMeasure m = Measure.pi fun i : Fin 4 ↦ gaussianReal (gaussMean m i) 1 := rfl

instance (m : ℝ) : IsProbabilityMeasure (gaussStepMeasure m) := by
  dsimp [gaussStepMeasure]; infer_instance

/-- Stationary i.i.d. sequence law `⨂_{t ∈ ℕ} N(gaussMean m, I_4)` on `GaussSeqSpace`. -/
def gaussSeqMeasure (m : ℝ) : Measure GaussSeqSpace :=
  Measure.infinitePi fun _ : ℕ ↦ gaussStepMeasure m

instance (m : ℝ) : IsProbabilityMeasure (gaussSeqMeasure m) := by
  dsimp [gaussSeqMeasure]; infer_instance

/-- Stationary coordinate evaluation `χ_{n,t}(ω) = ω t` on `GaussSeqSpace`. -/
def doubleArrayEval (_n t : ℕ) (ω : GaussSeqSpace) : Fin 4 → ℝ :=
  ω t

theorem doubleArrayEval_def :
    doubleArrayEval = fun (_n t : ℕ) (ω : GaussSeqSpace) ↦ ω t := rfl

theorem doubleArrayEval_apply (n t : ℕ) (ω : GaussSeqSpace) :
    doubleArrayEval n t ω = ω t := rfl

/-- Single fixed quadratic polynomial moment function `g₀(x; β, γ) =
(x₀ - β₀ + γ₀ x₂ + γ₀², x₁ + γ₀ x₃)'` shared across both the `r = 0` (`m = 0`) and `r = 1`
(`m = 2`) regimes. -/
def fixedPolyMoment (x : Fin 4 → ℝ) (β : Fin 1 → ℝ) (γ : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 0 - β 0 + γ 0 * x 2 + (γ 0) ^ 2, x 1 + γ 0 * x 3]

theorem fixedPolyMoment_def (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMoment x β γ = ![x 0 - β 0 + γ 0 * x 2 + (γ 0) ^ 2, x 1 + γ 0 * x 3] := rfl

@[simp]
theorem fixedPolyMoment_zero (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMoment x β γ 0 = x 0 - β 0 + γ 0 * x 2 + (γ 0) ^ 2 := rfl

@[simp]
theorem fixedPolyMoment_one (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMoment x β γ 1 = x 1 + γ 0 * x 3 := rfl

/-- Exact Jacobian `∂g₀/∂γ' = (x₂ + 2γ₀, x₃)'` of `fixedPolyMoment` with respect to `γ`. -/
def fixedPolyMomentJac (x : Fin 4 → ℝ) (_β : Fin 1 → ℝ) (γ : Fin 1 → ℝ) :
    Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![x 2 + 2 * γ 0], ![x 3]]

theorem fixedPolyMomentJac_def (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMomentJac x β γ = Matrix.of ![![x 2 + 2 * γ 0], ![x 3]] := rfl

@[simp]
theorem fixedPolyMomentJac_zero (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMomentJac x β γ 0 0 = x 2 + 2 * γ 0 := rfl

@[simp]
theorem fixedPolyMomentJac_one (x : Fin 4 → ℝ) (β γ : Fin 1 → ℝ) :
    fixedPolyMomentJac x β γ 1 0 = x 3 := rfl

/-- Mean Jacobian `E_{gaussSeqMeasure m}[fixedPolyMomentJac (ω t) 0 0] = (m, 0)'`. -/
def meanJacMatrix (m : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of ![![m], ![0]]

theorem meanJacMatrix_def (m : ℝ) : meanJacMatrix m = Matrix.of ![![m], ![0]] := rfl

theorem meanJacMatrix_apply_zero (m : ℝ) : meanJacMatrix m 0 0 = m := rfl

theorem meanJacMatrix_apply_one (m : ℝ) : meanJacMatrix m 1 0 = 0 := rfl

/-- Coordinate centering map `x ↦ x - gaussMean m` on `Fin 4 → ℝ`. -/
def centerGaussStep (m : ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ x i - gaussMean m i

/-- Sequence centering map `ω ↦ (fun t ↦ centerGaussStep m (ω t))` on `GaussSeqSpace`. -/
def centerGaussSeq (m : ℝ) (ω : GaussSeqSpace) : GaussSeqSpace :=
  fun t ↦ centerGaussStep m (ω t)

/-- Any sequence of measures taking values in `{gaussSeqMeasure 0, gaussSeqMeasure 2}` satisfies
Assumption 1 (`assu:Asy_Tightness`) in `ℝ^∞ := ℕ → Fin 4 → ℝ` under `fun _ ω t ↦ ω t`. -/
theorem gaussSeqMeasure_tight (P : ℕ → Measure GaussSeqSpace)
    (hP : ∀ n, P n ∈ ({gaussSeqMeasure 0, gaussSeqMeasure 2} : Set (Measure GaussSeqSpace))) :
    IsAsympTightSequence P (fun _ ω t ↦ ω t) := by
  refine ⟨fun _ ↦ measurable_id, ?_⟩
  have htight : IsTightMeasureSet ({gaussSeqMeasure 0, gaussSeqMeasure 2} :
      Set (Measure GaussSeqSpace)) :=
    (MeasureTheory.isTightMeasureSet_singleton (μ := gaussSeqMeasure 0)).union
      (MeasureTheory.isTightMeasureSet_singleton (μ := gaussSeqMeasure 2))
  exact htight.subset fun ν ⟨n, hn⟩ ↦ by simpa [Measure.map_id, ← hn] using hP n

theorem measurePreserving_centerGaussStep (m : ℝ) :
    MeasurePreserving (centerGaussStep m) (gaussStepMeasure m) (gaussStepMeasure 0) := by
  refine ⟨measurable_pi_iff.mpr fun i ↦ (measurable_pi_apply i).sub measurable_const, ?_⟩
  have hf : ∀ i : Fin 4, AEMeasurable (fun u : ℝ ↦ u - gaussMean m i)
      (gaussianReal (gaussMean m i) 1) := fun i ↦ (measurable_id.sub_const _).aemeasurable
  change (Measure.pi fun i : Fin 4 ↦ gaussianReal (gaussMean m i) 1).map
      (fun x i ↦ (fun u : ℝ ↦ u - gaussMean m i) (x i)) =
    Measure.pi fun i : Fin 4 ↦ gaussianReal (gaussMean 0 i) 1
  rw [Measure.pi_map_pi hf]
  congr 1; funext i
  rw [ProbabilityTheory.gaussianReal_map_sub_const]
  simp [gaussMean]

theorem measurePreserving_centerGaussSeq (m : ℝ) :
    MeasurePreserving (centerGaussSeq m) (gaussSeqMeasure m) (gaussSeqMeasure 0) := by
  refine ⟨measurable_pi_iff.mpr fun t ↦
    (measurePreserving_centerGaussStep m).measurable.comp (measurable_pi_apply t), ?_⟩
  change (Measure.infinitePi fun _ : ℕ ↦ gaussStepMeasure m).map
      (fun ω t ↦ centerGaussStep m (ω t)) =
    Measure.infinitePi fun _ : ℕ ↦ gaussStepMeasure 0
  rw [Measure.infinitePi_map_pi (fun _ : ℕ ↦ gaussStepMeasure m)
    (fun _ ↦ (measurePreserving_centerGaussStep m).measurable)]
  simp_rw [(measurePreserving_centerGaussStep m).map_eq]

/-- Functions depending on disjoint finite coordinate blocks `I` and `J` are independent under
`Measure.infinitePi`. -/
theorem indepFun_infinitePi_disjoint {ι : Type*} {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}
    (μ : (i : ι) → Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {I J : Finset ι} (hIJ : Disjoint I J) {E F : Type*} [MeasurableSpace E] [MeasurableSpace F]
    {f : (Π i : I, X i) → E} {g : (Π i : J, X i) → F} (hf : Measurable f) (hg : Measurable g) :
    (fun ω ↦ f (I.restrict ω)) ⟂ᵢ[Measure.infinitePi μ] (fun ω ↦ g (J.restrict ω)) := by
  classical
  let K := I ∪ J
  let S : Finset K := I.subtype (· ∈ K)
  let T : Finset K := J.subtype (· ∈ K)
  have hST : Disjoint S T := Finset.disjoint_left.mpr fun k hkS hkT ↦
    Finset.disjoint_left.mp hIJ (Finset.mem_subtype.mp hkS) (Finset.mem_subtype.mp hkT)
  have hI_sub : I ⊆ K := Finset.subset_union_left
  have hJ_sub : J ⊆ K := Finset.subset_union_right
  let restrictI : (Π k : K, X k) → (Π i : I, X i) := fun y i ↦ y ⟨i.1, hI_sub i.2⟩
  let restrictJ : (Π k : K, X k) → (Π j : J, X j) := fun y j ↦ y ⟨j.1, hJ_sub j.2⟩
  let fS : (Π s : S, X s.1.1) → E := fun y ↦ f fun i ↦ y ⟨⟨i.1, hI_sub i.2⟩, by simp [S]⟩
  let gT : (Π t : T, X t.1.1) → F := fun y ↦ g fun j ↦ y ⟨⟨j.1, hJ_sub j.2⟩, by simp [T]⟩
  have hfS : Measurable fS :=
    hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  have hgT : Measurable gT :=
    hg.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  have hind_K : (fun y : (Π k : K, X k) ↦ f (restrictI y)) ⟂ᵢ[Measure.pi fun k : K ↦ μ k.1]
      (fun y : (Π k : K, X k) ↦ g (restrictJ y)) := by
    have hpi := iIndepFun_pi (μ := fun k : K ↦ μ k.1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)
    exact (hpi.indepFun_finset S T hST (fun k ↦ measurable_pi_apply k)).comp hfS hgT
  have hfK : Measurable (fun y : (Π k : K, X k) ↦ f (restrictI y)) :=
    hf.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply _)
  have hgK : Measurable (fun y : (Π k : K, X k) ↦ g (restrictJ y)) :=
    hg.comp (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
  change ((fun y ↦ f (restrictI y)) ∘ K.restrict) ⟂ᵢ[Measure.infinitePi μ]
    ((fun y ↦ g (restrictJ y)) ∘ K.restrict)
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map
    (hfK.comp (Finset.measurable_restrict K)).aemeasurable
    (hgK.comp (Finset.measurable_restrict K)).aemeasurable]
  have hcomp_prod : (fun ω ↦ (((fun y ↦ f (restrictI y)) ∘ K.restrict) ω,
      ((fun y ↦ g (restrictJ y)) ∘ K.restrict) ω)) =
      (fun y : (Π k : K, X k) ↦ (f (restrictI y), g (restrictJ y))) ∘ K.restrict := rfl
  rw [hcomp_prod,
    ← Measure.map_map (hfK.prodMk hgK) (Finset.measurable_restrict K),
    ← Measure.map_map hfK (Finset.measurable_restrict K),
    ← Measure.map_map hgK (Finset.measurable_restrict K),
    Measure.infinitePi_map_restrict]
  exact (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hfK.aemeasurable
    hgK.aemeasurable).mp hind_K

theorem memLp_coord_gaussStep0 (i : Fin 4) (p : ℝ≥0) :
    MemLp (fun x : Fin 4 → ℝ ↦ x i) p (gaussStepMeasure 0) := by
  have hmp : MeasurePreserving (Function.eval i) (gaussStepMeasure 0) (gaussianReal 0 1) := by
    simpa [gaussStepMeasure, gaussMean] using
      MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) i
  exact (ProbabilityTheory.memLp_id_gaussianReal p).comp_measurePreserving hmp

private lemma memLp_finset_sum_Icc {α : Type*} [MeasurableSpace α] (μ : Measure α) {p : ℝ≥0∞}
    (s : Finset ℕ) (f : ℕ → α → ℝ) (hf : ∀ t ∈ s, MemLp (f t) p μ) :
    MemLp (fun ω ↦ ∑ t ∈ s, f t ω) p μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert t s hts ih =>
    have hfun : (fun ω ↦ ∑ u ∈ insert t s, f u ω) = f t + fun ω ↦ ∑ u ∈ s, f u ω := by
      ext ω; simp [Finset.sum_insert hts]
    rw [hfun]
    exact (hf t (Finset.mem_insert_self t s)).add
      (ih fun u hu ↦ hf u (Finset.mem_insert_of_mem hu))

theorem integral_coord_gaussStep0 (i : Fin 4) :
    ∫ x : Fin 4 → ℝ, x i ∂gaussStepMeasure 0 = 0 := by
  have hmp : MeasurePreserving (Function.eval i) (gaussStepMeasure 0) (gaussianReal 0 1) := by
    simpa [gaussStepMeasure, gaussMean] using
      MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) i
  change ∫ x : Fin 4 → ℝ, id (Function.eval i x) ∂gaussStepMeasure 0 = 0
  rw [← integral_map hmp.measurable.aemeasurable measurable_id.aestronglyMeasurable, hmp.map_eq]
  exact ProbabilityTheory.integral_id_gaussianReal

theorem integral_mul_coord_gaussStep0 (i j : Fin 4) :
    ∫ x : Fin 4 → ℝ, x i * x j ∂gaussStepMeasure 0 = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    have hmp : MeasurePreserving (Function.eval i) (gaussStepMeasure 0) (gaussianReal 0 1) := by
      simpa [gaussStepMeasure, gaussMean] using
        MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) i
    have hvar := ProbabilityTheory.variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral (by fun_prop), ProbabilityTheory.integral_id_gaussianReal] at hvar
    have hfun : (fun x : Fin 4 → ℝ ↦ x i * x i) =
        fun x ↦ (fun u : ℝ ↦ (u - 0) ^ 2) (Function.eval i x) := by
      ext x; simp [sq]
    rw [hfun, ← integral_map (f := fun u : ℝ ↦ (u - 0) ^ 2) hmp.measurable.aemeasurable
      ((measurable_id.sub_const 0).pow_const 2).aestronglyMeasurable, hmp.map_eq]
    simpa using hvar
  · simp only [hij, ↓reduceIte]
    have hind : (fun x : Fin 4 → ℝ ↦ x i) ⟂ᵢ[gaussStepMeasure 0] (fun x ↦ x j) := by
      simpa [gaussStepMeasure, gaussMean] using
        (ProbabilityTheory.iIndepFun_pi (μ := fun _ : Fin 4 ↦ gaussianReal 0 1)
          (fun _ ↦ measurable_id.aemeasurable)).indepFun hij
    rw [show (fun x : Fin 4 → ℝ ↦ x i * x j) =
        (fun x ↦ x i) * (fun x ↦ x j) from rfl,
      hind.integral_mul_eq_mul_integral (measurable_pi_apply i).aestronglyMeasurable
        (measurable_pi_apply j).aestronglyMeasurable,
      integral_coord_gaussStep0 i, zero_mul]

theorem integral_eval_gaussSeq (m : ℝ) (t : ℕ) (i : Fin 4) :
    ∫ ω : GaussSeqSpace, ω t i ∂gaussSeqMeasure m = gaussMean m i := by
  have hmp : MeasurePreserving (Function.eval t ∘ centerGaussSeq m)
      (gaussSeqMeasure m) (gaussStepMeasure 0) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussStepMeasure 0) t).comp
      (measurePreserving_centerGaussSeq m)
  have h1 : ∫ ω : GaussSeqSpace, (ω t i - gaussMean m i) ∂gaussSeqMeasure m = 0 := by
    change ∫ ω : GaussSeqSpace, (fun x : Fin 4 → ℝ ↦ x i)
      ((Function.eval t ∘ centerGaussSeq m) ω) ∂gaussSeqMeasure m = 0
    rw [← integral_map hmp.measurable.aemeasurable (measurable_pi_apply i).aestronglyMeasurable,
      hmp.map_eq]
    exact integral_coord_gaussStep0 i
  have hint : Integrable (fun ω : GaussSeqSpace ↦ ω t i - gaussMean m i) (gaussSeqMeasure m) := by
    have hmem : MemLp (fun ω : GaussSeqSpace ↦ ω t i - gaussMean m i) 2 (gaussSeqMeasure m) := by
      have h2 := (memLp_coord_gaussStep0 i 2).comp_measurePreserving hmp
      dsimp only [Function.comp_def, Function.eval, centerGaussSeq, centerGaussStep] at h2
      simpa using h2
    exact hmem.integrable one_le_two
  have hadd : (fun ω : GaussSeqSpace ↦ ω t i) =
      (fun ω ↦ (ω t i - gaussMean m i) + gaussMean m i) := funext fun _ ↦ by ring
  rw [hadd, MeasureTheory.integral_add hint (integrable_const _), h1, zero_add,
    MeasureTheory.integral_const, probReal_univ, one_smul]

theorem memLp_centered_eval_gaussSeq (m : ℝ) (t : ℕ) (i : Fin 4) (p : ℝ≥0) :
    MemLp (fun ω : GaussSeqSpace ↦ ω t i - gaussMean m i) p (gaussSeqMeasure m) := by
  have hmp : MeasurePreserving (Function.eval t ∘ centerGaussSeq m)
      (gaussSeqMeasure m) (gaussStepMeasure 0) :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussStepMeasure 0) t).comp
      (measurePreserving_centerGaussSeq m)
  exact (memLp_coord_gaussStep0 i p).comp_measurePreserving hmp

theorem integral_mul_centered_eval_gaussSeq (m : ℝ) (t s : ℕ) (i j : Fin 4) :
    ∫ ω : GaussSeqSpace, (ω t i - gaussMean m i) * (ω s j - gaussMean m j) ∂gaussSeqMeasure m =
      if t = s ∧ i = j then 1 else 0 := by
  have hm_prod : Measurable (fun z : GaussSeqSpace ↦ z t i * z s j) := by fun_prop
  change ∫ ω : GaussSeqSpace, (fun z : GaussSeqSpace ↦ z t i * z s j) (centerGaussSeq m ω)
    ∂gaussSeqMeasure m = if t = s ∧ i = j then 1 else 0
  rw [← integral_map (f := fun z : GaussSeqSpace ↦ z t i * z s j)
    (measurePreserving_centerGaussSeq m).measurable.aemeasurable
    hm_prod.aestronglyMeasurable, (measurePreserving_centerGaussSeq m).map_eq]
  by_cases hts : t = s
  · subst hts
    have hmp : MeasurePreserving (Function.eval t) (gaussSeqMeasure 0) (gaussStepMeasure 0) :=
      measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussStepMeasure 0) t
    change ∫ z : GaussSeqSpace, (fun x : Fin 4 → ℝ ↦ x i * x j) (Function.eval t z)
      ∂gaussSeqMeasure 0 = if t = t ∧ i = j then 1 else 0
    rw [← integral_map (f := fun x : Fin 4 → ℝ ↦ x i * x j) hmp.measurable.aemeasurable
      ((measurable_pi_apply i).mul (measurable_pi_apply j)).aestronglyMeasurable, hmp.map_eq]
    simpa using integral_mul_coord_gaussStep0 i j
  · have hind : (fun z : GaussSeqSpace ↦ z t i) ⟂ᵢ[gaussSeqMeasure 0] (fun z ↦ z s j) :=
      indepFun_infinitePi_disjoint (fun _ : ℕ ↦ gaussStepMeasure 0)
        (Finset.disjoint_singleton.mpr hts)
        (f := fun y : (Π _ : ({t} : Finset ℕ), Fin 4 → ℝ) ↦ y ⟨t, by simp⟩ i)
        (g := fun y : (Π _ : ({s} : Finset ℕ), Fin 4 → ℝ) ↦ y ⟨s, by simp⟩ j)
        ((measurable_pi_apply i).comp (measurable_pi_apply _))
        ((measurable_pi_apply j).comp (measurable_pi_apply _))
    have hint_z : ∀ k l, ∫ z : GaussSeqSpace, z k l ∂gaussSeqMeasure 0 = 0 := fun k l ↦ by
      simpa [gaussMean] using integral_eval_gaussSeq 0 k l
    have hm1 : Measurable (fun z : GaussSeqSpace ↦ z t i) := by fun_prop
    have hm2 : Measurable (fun z : GaussSeqSpace ↦ z s j) := by fun_prop
    rw [show (fun z : GaussSeqSpace ↦ z t i * z s j) =
        (fun z ↦ z t i) * (fun z ↦ z s j) from rfl,
      hind.integral_mul_eq_mul_integral hm1.aestronglyMeasurable hm2.aestronglyMeasurable,
      hint_z t i, zero_mul]
    simp [hts]

/-- Coordinate transposition `ω t i ↦ (fun i t ↦ ω t i)` pushes `gaussSeqMeasure 0` onto the
`Fin 4`-fold product of scalar i.i.d. `N(0, 1)` sequence measures. -/
theorem measurePreserving_swap_stdSeq :
    MeasurePreserving (fun (ω : GaussSeqSpace) (i : Fin 4) (t : ℕ) ↦ ω t i)
      (gaussSeqMeasure 0)
      (Measure.pi fun _ : Fin 4 ↦ Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let ν₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let e₁ := MeasurableEquiv.curry ℕ (Fin 4) ℝ
  let e₂ := MeasurableEquiv.piCongrLeft (fun _ : ℕ × Fin 4 ↦ ℝ) (Equiv.prodComm (Fin 4) ℕ)
  let e₃ := MeasurableEquiv.curry (Fin 4) ℕ ℝ
  let P₀ := Measure.infinitePi (fun _ : ℕ × Fin 4 ↦ gaussianReal 0 1)
  let P₁ := Measure.infinitePi (fun _ : Fin 4 × ℕ ↦ gaussianReal 0 1)
  have h1 : P₀.map e₁ = gaussSeqMeasure 0 := by
    have := Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 4) ↦ gaussianReal 0 1)
    simpa [P₀, e₁, gaussSeqMeasure, gaussStepMeasure, gaussMean, Measure.infinitePi_eq_pi]
      using this
  have h2 : P₁.map e₂ = P₀ := by
    simpa [P₁, P₀, e₂] using
      Measure.infinitePi_map_piCongrLeft (fun _ : ℕ × Fin 4 ↦ gaussianReal 0 1)
        (Equiv.prodComm (Fin 4) ℕ)
  have h3 : P₁.map e₃ = Measure.pi fun _ : Fin 4 ↦ ν₁ := by
    have := Measure.infinitePi_map_curry (fun (_ : Fin 4) (_ : ℕ) ↦ gaussianReal 0 1)
    simpa [P₁, e₃, ν₁, Measure.infinitePi_eq_pi] using this
  have hswap : (fun (ω : GaussSeqSpace) (i : Fin 4) (t : ℕ) ↦ ω t i) =
      (⇑e₃ ∘ ⇑e₂.symm) ∘ ⇑e₁.symm := by
    ext ω i t; rfl
  have hc1 : ((⇑e₃ ∘ ⇑e₂.symm) ∘ ⇑e₁.symm) ∘ ⇑e₁ = ⇑e₃ ∘ ⇑e₂.symm := by ext p; simp
  have hc2 : (⇑e₃ ∘ ⇑e₂.symm) ∘ ⇑e₂ = ⇑e₃ := by ext p; simp
  refine ⟨measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun t ↦
    (measurable_pi_apply i).comp (measurable_pi_apply t), ?_⟩
  rw [hswap, ← h1,
    Measure.map_map ((e₃.measurable.comp e₂.symm.measurable).comp e₁.symm.measurable) e₁.measurable,
    hc1, ← h2, Measure.map_map (e₃.measurable.comp e₂.symm.measurable) e₂.measurable, hc2, h3]

/-- Exact Gaussian sum law under scalar i.i.d. `N(0, 1)` product measure `ν₁`. -/
private lemma hasLaw_sum_scalar_infinitePi (k : ℕ) :
    HasLaw (fun y : ℕ → ℝ ↦ ∑ t ∈ Finset.Icc 1 k, y t)
      (gaussianReal 0 (k : ℝ≥0)) (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1) := by
  let ν₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  induction k with
  | zero =>
    refine ⟨measurable_const.aemeasurable, ?_⟩
    simp [Finset.Icc_eq_empty_of_lt, ProbabilityTheory.gaussianReal_zero_var]
  | succ k ih =>
    have hsplit : (fun y : ℕ → ℝ ↦ ∑ t ∈ Finset.Icc 1 (k + 1), y t) =
        (fun y ↦ ∑ t ∈ Finset.Icc 1 k, y t) + (fun y ↦ y (k + 1)) := by
      ext y; simp [Finset.sum_Icc_succ_top (Nat.succ_pos k)]
    have hind : (fun y : ℕ → ℝ ↦ ∑ t ∈ Finset.Icc 1 k, y t) ⟂ᵢ[ν₁] (fun y ↦ y (k + 1)) := by
      have hdisj : Disjoint (Finset.Icc 1 k) {k + 1} :=
        Finset.disjoint_singleton_right.mpr (by simp)
      have hind0 := indepFun_infinitePi_disjoint (fun _ : ℕ ↦ gaussianReal 0 1) hdisj
        (f := fun z : (Π _ : Finset.Icc 1 k, ℝ) ↦ ∑ t : Finset.Icc 1 k, z t)
        (g := fun z : (Π _ : ({k + 1} : Finset ℕ), ℝ) ↦ z ⟨k + 1, by simp⟩)
        (Finset.measurable_sum _ fun t _ ↦ measurable_pi_apply t)
        (measurable_pi_apply _)
      have heq1 : (fun y : ℕ → ℝ ↦ ∑ t : Finset.Icc 1 k, (Finset.Icc 1 k).restrict y t) =
          fun y ↦ ∑ t ∈ Finset.Icc 1 k, y t := by
        ext y; exact Finset.sum_attach (Finset.Icc 1 k) (fun t ↦ y t)
      have heq2 : (fun y : ℕ → ℝ ↦ ({k + 1} : Finset ℕ).restrict y ⟨k + 1, by simp⟩) =
          fun y ↦ y (k + 1) := rfl
      rw [heq1, heq2] at hind0
      exact hind0
    have hY : HasLaw (fun y : ℕ → ℝ ↦ y (k + 1)) (gaussianReal 0 1) ν₁ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) (k + 1)).hasLaw
    have hmeas : Measurable (fun y : ℕ → ℝ ↦ ∑ t ∈ Finset.Icc 1 (k + 1), y t) :=
      Finset.measurable_sum (Finset.Icc 1 (k + 1)) fun t _ ↦ measurable_pi_apply t
    refine ⟨hmeas.aemeasurable, ?_⟩
    rw [hsplit, ProbabilityTheory.gaussianReal_add_gaussianReal_of_indepFun hind ih hY]
    simp [add_zero, Nat.cast_succ]

/-- For every `n ≥ 1`, `n^{-1/2} ∑_{t=1}^n ω t` has exact law `gaussStepMeasure 0` under
`gaussSeqMeasure 0`. -/
theorem hasLaw_scaledSum_stdSeq {n : ℕ} (hn : 1 ≤ n) :
    HasLaw (fun ω : GaussSeqSpace ↦ fun i : Fin 4 ↦
        (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ω t i)
      (gaussStepMeasure 0) (gaussSeqMeasure 0) := by
  let ν₁ : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1
  let scale : (ℕ → ℝ) → ℝ := fun y ↦ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, y t
  have hscale_meas : Measurable scale :=
    measurable_const.mul (Finset.measurable_sum (Finset.Icc 1 n) fun t _ ↦ measurable_pi_apply t)
  have hscale_law : (Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1).map scale =
      gaussianReal 0 1 := by
    have hS := ProbabilityTheory.gaussianReal_const_mul (hasLaw_sum_scalar_infinitePi n)
      ((n : ℝ) ^ (-(1 / 2 : ℝ)))
    have hv : NNReal.mk (((n : ℝ) ^ (-(1 / 2 : ℝ))) ^ 2) (sq_nonneg _) * (n : ℝ≥0) = 1 := by
      ext; push_cast
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      rw [sq, rpow_neg_half_sq_rz hn, inv_mul_cancel₀ hn_pos.ne']
    rw [mul_zero, hv] at hS
    exact hS.map_eq
  have hcomp : (fun ω : GaussSeqSpace ↦ fun i : Fin 4 ↦
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ω t i) =
      (fun (z : Fin 4 → ℕ → ℝ) (i : Fin 4) ↦ scale (z i)) ∘
        (fun ω i t ↦ ω t i) := rfl
  have hcomp_meas : Measurable (fun (z : Fin 4 → ℕ → ℝ) (i : Fin 4) ↦ scale (z i)) :=
    measurable_pi_iff.mpr fun i ↦ hscale_meas.comp (measurable_pi_apply i)
  have hmeas : Measurable (fun (ω : GaussSeqSpace) (i : Fin 4) ↦
      (n : ℝ) ^ (-(1 / 2 : ℝ)) * ∑ t ∈ Finset.Icc 1 n, ω t i) :=
    measurable_pi_iff.mpr fun i ↦ measurable_const.mul
      (Finset.measurable_sum (Finset.Icc 1 n) fun t _ ↦
        (measurable_pi_apply i).comp (measurable_pi_apply t))
  refine ⟨hmeas.aemeasurable, ?_⟩
  rw [hcomp, ← Measure.map_map hcomp_meas measurePreserving_swap_stdSeq.measurable,
    measurePreserving_swap_stdSeq.map_eq,
    Measure.pi_map_pi (f := fun _ ↦ scale) (fun _ ↦ hscale_meas.aemeasurable)]
  simp [hscale_law, gaussStepMeasure, gaussMean]

/-- Canonical isomorphism mapping `Fin 4 → ℝ` to `EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))`. -/
def gaussToStacked (x : Fin 4 → ℝ) : EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2)) :=
  WithLp.toLp 2 fun idx ↦
    match idx with
    | Sum.inl 0 => x 0
    | Sum.inl 1 => x 1
    | Sum.inr (0, 0) => x 2
    | Sum.inr (0, 1) => x 3

theorem hasLaw_gaussToStacked :
    HasLaw gaussToStacked (stdGaussian (EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))))
      (gaussStepMeasure 0) := by
  let e : (Fin 2 ⊕ (Fin 1 × Fin 2)) ≃ Fin 4 :=
    { toFun := fun idx ↦ match idx with
        | Sum.inl 0 => 0
        | Sum.inl 1 => 1
        | Sum.inr (0, 0) => 2
        | Sum.inr (0, 1) => 3
      invFun := fun i ↦ match i with
        | 0 => Sum.inl 0
        | 1 => Sum.inl 1
        | 2 => Sum.inr (0, 0)
        | 3 => Sum.inr (0, 1)
      left_inv := fun idx ↦ by
        rcases idx with i | ⟨j, i⟩ <;> [fin_cases i; (rw [Subsingleton.elim j 0]; fin_cases i)] <;>
          rfl
      right_inv := fun i ↦ by fin_cases i <;> rfl }
  have hcoe : ⇑(MeasurableEquiv.piCongrLeft (fun _ : Fin 2 ⊕ (Fin 1 × Fin 2) ↦ ℝ) e.symm) =
      fun (x : Fin 4 → ℝ) idx ↦ x (e idx) := by
    ext x idx
    change (Equiv.piCongrLeft (fun _ : Fin 2 ⊕ (Fin 1 × Fin 2) ↦ ℝ) e.symm x) idx = x (e idx)
    rw [Equiv.piCongrLeft_apply]; simp
  have hmap_e : (gaussStepMeasure 0).map (fun x idx ↦ x (e idx)) =
      Measure.pi fun _ : Fin 2 ⊕ (Fin 1 × Fin 2) ↦ gaussianReal 0 1 := by
    rw [← hcoe]
    simpa [gaussStepMeasure, gaussMean] using
      Measure.pi_map_piCongrLeft e.symm (fun _ : Fin 2 ⊕ (Fin 1 × Fin 2) ↦ gaussianReal 0 1)
  have hcomp : gaussToStacked =
      (WithLp.toLp 2) ∘ (fun (x : Fin 4 → ℝ) idx ↦ x (e idx)) := by
    ext x idx
    rcases idx with i | ⟨j, i⟩ <;> [fin_cases i; (rw [Subsingleton.elim j 0]; fin_cases i)] <;> rfl
  have hmeas_lp : Measurable (WithLp.toLp 2 :
      ((Fin 2 ⊕ (Fin 1 × Fin 2)) → ℝ) → EuclideanSpace ℝ (Fin 2 ⊕ (Fin 1 × Fin 2))) :=
    (PiLp.continuous_toLp 2 _).measurable
  have hmeas_e : Measurable (fun (x : Fin 4 → ℝ) idx ↦ x (e idx)) :=
    measurable_pi_iff.mpr fun idx ↦ measurable_pi_apply (e idx)
  rw [hcomp]
  refine ⟨(hmeas_lp.comp hmeas_e).aemeasurable, ?_⟩
  rw [← Measure.map_map hmeas_lp hmeas_e, hmap_e, ProbabilityTheory.map_pi_eq_stdGaussian]

/-- Sample average `zBar m n ω i = n⁻¹ ∑_{t=1}^n (ω t i - gaussMean m i)`. -/
def zBar (m : ℝ) (n : ℕ) (ω : GaussSeqSpace) (i : Fin 4) : ℝ :=
  (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (ω t i - gaussMean m i)

theorem zBar_def (m : ℝ) (n : ℕ) (ω : GaussSeqSpace) :
    zBar m n ω = fun i ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (ω t i - gaussMean m i) := rfl

theorem zBar_apply (m : ℝ) (n : ℕ) (ω : GaussSeqSpace) (i : Fin 4) :
    zBar m n ω i = (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (ω t i - gaussMean m i) := rfl

/-- Sample second-moment matrix `M₂ = n⁻¹ ∑_{t=1}^n z_t z_t'` of centered coordinates. -/
def sampleSecondMom (m : ℝ) (n : ℕ) (ω : GaussSeqSpace) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (ω t i - gaussMean m i) * (ω t j - gaussMean m j)

theorem sampleSecondMom_def (m : ℝ) (n : ℕ) (ω : GaussSeqSpace) :
    sampleSecondMom m n ω = Matrix.of fun i j ↦
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (ω t i - gaussMean m i) * (ω t j - gaussMean m j) :=
  rfl

theorem sampleSecondMom_apply (m : ℝ) (n : ℕ) (ω : GaussSeqSpace) (i j : Fin 4) :
    sampleSecondMom m n ω i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, (ω t i - gaussMean m i) * (ω t j - gaussMean m j) :=
  rfl

private def gaussFourthMoment : ℝ :=
  ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1

/-- Explicit `O(1/n)` Chebyshev bound for `zBar m n ω`, uniform in `m : ℝ`. -/
theorem zBar_chebyshev_bound (m : ℝ) {n : ℕ} (hn : 1 ≤ n) {ε : ℝ} (hε : 0 < ε) :
    (gaussSeqMeasure m).real {ω | ε ≤ ‖zBar m n ω‖} ≤ 4 / ((n : ℝ) * ε ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : {ω : GaussSeqSpace | ε ≤ ‖zBar m n ω‖} ⊆
      {ω : GaussSeqSpace | ε ^ 2 ≤ ∑ i : Fin 4, (zBar m n ω i) ^ 2} := fun ω hω ↦ by
    obtain ⟨i, hi⟩ : ∃ i : Fin 4, ε ≤ |zBar m n ω i| := by
      by_contra! hlt
      have hnorm : ‖zBar m n ω‖ < ε := (pi_norm_lt_iff hε).mpr fun i ↦ by
        simpa [Real.norm_eq_abs] using hlt i
      exact not_lt.mpr hω hnorm
    have hsq : ε ^ 2 ≤ (zBar m n ω i) ^ 2 := by
      rw [← sq_abs (zBar m n ω i)]; exact pow_le_pow_left₀ hε.le hi 2
    exact hsq.trans (Finset.single_le_sum (fun j _ ↦ sq_nonneg (zBar m n ω j)) (Finset.mem_univ i))
  have hmem2 : ∀ t (i : Fin 4), MemLp (fun ω : GaussSeqSpace ↦ ω t i - gaussMean m i)
      2 (gaussSeqMeasure m) := fun t i ↦ by
    simpa using memLp_centered_eval_gaussSeq m t i 2
  have hint_sq : ∀ i : Fin 4, Integrable (fun ω : GaussSeqSpace ↦ (zBar m n ω i) ^ 2)
      (gaussSeqMeasure m) := fun i ↦ by
    have hmem : MemLp (fun ω : GaussSeqSpace ↦ zBar m n ω i) 2 (gaussSeqMeasure m) :=
      (memLp_finset_sum_Icc (gaussSeqMeasure m) (Finset.Icc 1 n)
        (fun t ω ↦ ω t i - gaussMean m i) fun t _ ↦ hmem2 t i).const_mul _
    exact hmem.integrable_sq
  have hval_i : ∀ i : Fin 4, ∫ ω : GaussSeqSpace, (zBar m n ω i) ^ 2 ∂gaussSeqMeasure m =
      (n : ℝ)⁻¹ := fun i ↦ by
    have hfun : (fun ω : GaussSeqSpace ↦ (zBar m n ω i) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          (ω t i - gaussMean m i) * (ω s i - gaussMean m i) := by
      ext ω; simp only [zBar, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hint_ts : ∀ t s : ℕ, Integrable (fun ω : GaussSeqSpace ↦
        (ω t i - gaussMean m i) * (ω s i - gaussMean m i)) (gaussSeqMeasure m) := fun t s ↦
      (hmem2 t i).integrable_mul (hmem2 s i)
    rw [hfun, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun t _ ↦
        MeasureTheory.integrable_finsetSum _ fun s _ ↦ hint_ts t s]
    have hsum_s : ∀ t ∈ Finset.Icc 1 n,
        (∑ s ∈ Finset.Icc 1 n, ∫ ω : GaussSeqSpace,
          (ω t i - gaussMean m i) * (ω s i - gaussMean m i) ∂gaussSeqMeasure m) = 1 := fun t ht ↦ by
      simp_rw [integral_mul_centered_eval_gaussSeq, and_true]
      rw [Finset.sum_ite_eq (Finset.Icc 1 n) t (fun _ ↦ (1 : ℝ))]; simp [ht]
    rw [Finset.sum_congr rfl fun t _ ↦
        MeasureTheory.integral_finsetSum _ fun s _ ↦ hint_ts t s,
      Finset.sum_congr rfl hsum_s, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right,
      nsmul_eq_mul, mul_one]
    field_simp [hn_pos.ne']
  have hval : (∫ ω : GaussSeqSpace, ∑ i : Fin 4, (zBar m n ω i) ^ 2 ∂gaussSeqMeasure m) =
      4 * (n : ℝ)⁻¹ := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦ hint_sq i]
    simp [hval_i]
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω : GaussSeqSpace ↦ Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (MeasureTheory.integrable_finsetSum Finset.univ fun i _ ↦ hint_sq i) (ε ^ 2)
  rw [hval] at hmarkov
  have htail := (le_div_iff₀' (sq_pos_of_pos hε)).mpr hmarkov
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans_eq ?_)
  ring

/-- Explicit `O(1/n)` Chebyshev bound for `sampleSecondMom m n ω - 1`, uniform in `m : ℝ`. -/
theorem sampleSecondMom_chebyshev_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (m : ℝ) {n : ℕ}, 1 ≤ n → ∀ {ε : ℝ}, 0 < ε →
      (gaussSeqMeasure m).real {ω | ε ≤ ‖sampleSecondMom m n ω - 1‖} ≤ C / ((n : ℝ) * ε ^ 2) := by
  refine ⟨800 * (gaussFourthMoment + 1), ?_, fun m {n} hn {ε} hε ↦ ?_⟩
  · have hg4_nn : 0 ≤ gaussFourthMoment :=
      MeasureTheory.integral_nonneg fun x ↦ (by decide : Even 4).pow_nonneg x
    linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let W : ℕ → Fin 4 → Fin 4 → GaussSeqSpace → ℝ := fun t i j ω ↦
    (ω t i - gaussMean m i) * (ω t j - gaussMean m j) - if i = j then 1 else 0
  have hM_eq : ∀ ω i j, (sampleSecondMom m n ω - 1) i j =
      (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, W t i j ω := fun ω i j ↦ by
    simp only [sampleSecondMom, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply, W,
      Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  have hsub : {ω : GaussSeqSpace | ε ≤ ‖sampleSecondMom m n ω - 1‖} ⊆
      {ω : GaussSeqSpace | (ε / 5) ^ 2 ≤
        ∑ i : Fin 4, ∑ j : Fin 4, ((sampleSecondMom m n ω - 1) i j) ^ 2} := fun ω hω ↦ by
    by_contra hlt
    rw [Set.mem_ofPred_eq, not_le] at hlt
    rw [Set.mem_ofPred_eq] at hω
    have hentry : ∀ i j : Fin 4, ‖(sampleSecondMom m n ω - 1) i j‖ ≤ ε / 5 := fun i j ↦ by
      have hij : ((sampleSecondMom m n ω - 1) i j) ^ 2 ≤ (ε / 5) ^ 2 :=
        (Finset.single_le_sum (fun j' _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
          ((Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ i)).trans hlt.le)
      rw [Real.norm_eq_abs, ← abs_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 5))]
      exact sq_le_sq.mp hij
    have hrect := rect_opNorm_le_of_entry_le_rz (A := sampleSecondMom m n ω - 1)
      (by positivity) hentry
    have hsqrt4 : Real.sqrt (Fintype.card (Fin 4)) = 2 := by
      simp [show (4 : ℝ) = 2 ^ 2 by norm_num]
    rw [hsqrt4] at hrect
    linarith
  have hmem2 : ∀ t (i : Fin 4), MemLp (fun ω : GaussSeqSpace ↦ ω t i - gaussMean m i)
      2 (gaussSeqMeasure m) := fun t i ↦ by
    simpa using memLp_centered_eval_gaussSeq m t i 2
  have hmem4 : ∀ t (i : Fin 4), MemLp (fun ω : GaussSeqSpace ↦ ω t i - gaussMean m i)
      4 (gaussSeqMeasure m) := fun t i ↦ by
    simpa using memLp_centered_eval_gaussSeq m t i 4
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 :=
    ⟨by rw [show (4 : ℝ≥0∞) = ((4 : ℝ≥0) : ℝ≥0∞) by norm_num,
          show (2 : ℝ≥0∞) = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num,
          ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_inv (by norm_num), ← ENNReal.coe_add]
        congr 1; norm_num⟩
  have hW_mem2 : ∀ t i j, MemLp (W t i j) 2 (gaussSeqMeasure m) := fun t i j ↦
    ((hmem4 t i).mul (hmem4 t j)).sub (memLp_const _)
  have hW_int0 : ∀ t i j, ∫ ω : GaussSeqSpace, W t i j ω ∂gaussSeqMeasure m = 0 := fun t i j ↦ by
    have hint1 : Integrable (fun ω : GaussSeqSpace ↦
        (ω t i - gaussMean m i) * (ω t j - gaussMean m j)) (gaussSeqMeasure m) :=
      (hmem2 t i).integrable_mul (hmem2 t j)
    dsimp [W]
    rw [MeasureTheory.integral_sub hint1 (integrable_const _),
      integral_mul_centered_eval_gaussSeq, MeasureTheory.integral_const, probReal_univ, one_smul]
    simp
  have hW_sq_le : ∀ t i j, ∫ ω : GaussSeqSpace, (W t i j ω) ^ 2 ∂gaussSeqMeasure m ≤
      gaussFourthMoment + gaussFourthMoment + 2 := fun t i j ↦ by
    have hpow4 : ∀ k : Fin 4, ∫ ω : GaussSeqSpace, (ω t k - gaussMean m k) ^ 4 ∂gaussSeqMeasure m =
        gaussFourthMoment := fun k ↦ by
      have hmp : MeasurePreserving (Function.eval k ∘ Function.eval t ∘ centerGaussSeq m)
          (gaussSeqMeasure m) (gaussianReal 0 1) := by
        have hstep : MeasurePreserving (Function.eval k) (gaussStepMeasure 0)
            (gaussianReal 0 1) := by
          simpa [gaussStepMeasure, gaussMean] using
            MeasureTheory.measurePreserving_eval (fun _ : Fin 4 ↦ gaussianReal 0 1) k
        exact hstep.comp ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussStepMeasure 0)
          t).comp (measurePreserving_centerGaussSeq m))
      change ∫ ω : GaussSeqSpace, (fun u : ℝ ↦ u ^ 4)
        ((Function.eval k ∘ Function.eval t ∘ centerGaussSeq m) ω) ∂gaussSeqMeasure m =
        gaussFourthMoment
      rw [← integral_map (f := fun u : ℝ ↦ u ^ 4) hmp.measurable.aemeasurable
        (measurable_id.pow_const 4).aestronglyMeasurable, hmp.map_eq]
      rfl
    have hint4 : ∀ k : Fin 4, Integrable (fun ω : GaussSeqSpace ↦ (ω t k - gaussMean m k) ^ 4)
        (gaussSeqMeasure m) := fun k ↦
      ((hmem4 t k).integrable_norm_pow (by norm_num)).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          simp only [Real.norm_eq_abs]
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs])
    have hint_w2 : Integrable (fun ω : GaussSeqSpace ↦ (W t i j ω) ^ 2) (gaussSeqMeasure m) :=
      (hW_mem2 t i j).integrable_sq
    have hpt : ∀ ω : GaussSeqSpace, (W t i j ω) ^ 2 ≤
        (ω t i - gaussMean m i) ^ 4 + (ω t j - gaussMean m j) ^ 4 + 2 := fun ω ↦ by
      dsimp [W]
      set a := ω t i - gaussMean m i
      set b := ω t j - gaussMean m j
      have h2 : (a * b - if i = j then (1 : ℝ) else 0) ^ 2 ≤ 2 * (a * b) ^ 2 + 2 := by
        split_ifs <;> nlinarith [sq_nonneg (a * b + 1), sq_nonneg (a * b - 1)]
      have h4 : 2 * (a * b) ^ 2 ≤ a ^ 4 + b ^ 4 := by
        nlinarith [sq_nonneg (a ^ 2 - b ^ 2)]
      linarith
    calc ∫ ω : GaussSeqSpace, (W t i j ω) ^ 2 ∂gaussSeqMeasure m
        ≤ ∫ ω : GaussSeqSpace,
            ((ω t i - gaussMean m i) ^ 4 + (ω t j - gaussMean m j) ^ 4 + 2) ∂gaussSeqMeasure m :=
          MeasureTheory.integral_mono hint_w2 (((hint4 i).add (hint4 j)).add
            (integrable_const _)) hpt
      _ = gaussFourthMoment + gaussFourthMoment + 2 := by
          rw [MeasureTheory.integral_add
              (f := fun ω : GaussSeqSpace ↦
                (ω t i - gaussMean m i) ^ 4 + (ω t j - gaussMean m j) ^ 4)
              (g := fun _ ↦ (2 : ℝ)) ((hint4 i).add (hint4 j)) (integrable_const _),
            MeasureTheory.integral_add
              (f := fun ω : GaussSeqSpace ↦ (ω t i - gaussMean m i) ^ 4)
              (g := fun ω : GaussSeqSpace ↦ (ω t j - gaussMean m j) ^ 4) (hint4 i) (hint4 j),
            hpow4 i, hpow4 j, MeasureTheory.integral_const, probReal_univ, one_smul]
  have hint_M2 : ∀ i j : Fin 4, Integrable
      (fun ω : GaussSeqSpace ↦ ((sampleSecondMom m n ω - 1) i j) ^ 2) (gaussSeqMeasure m) :=
    fun i j ↦ by
      have hfun : (fun ω : GaussSeqSpace ↦ (sampleSecondMom m n ω - 1) i j) =
          fun ω ↦ (n : ℝ)⁻¹ * ∑ t ∈ Finset.Icc 1 n, W t i j ω := funext fun ω ↦ hM_eq ω i j
      have hmem : MemLp (fun ω : GaussSeqSpace ↦ (sampleSecondMom m n ω - 1) i j) 2
          (gaussSeqMeasure m) := by
        rw [hfun]
        exact (memLp_finset_sum_Icc (gaussSeqMeasure m) (Finset.Icc 1 n) (fun t ↦ W t i j)
          fun t _ ↦ hW_mem2 t i j).const_mul _
      exact hmem.integrable_sq
  have hval_ij : ∀ i j : Fin 4, ∫ ω : GaussSeqSpace, ((sampleSecondMom m n ω - 1) i j) ^ 2
      ∂gaussSeqMeasure m ≤ (n : ℝ)⁻¹ * (gaussFourthMoment + gaussFourthMoment + 2) := fun i j ↦ by
    have hfun : (fun ω : GaussSeqSpace ↦ ((sampleSecondMom m n ω - 1) i j) ^ 2) =
        fun ω ↦ (n : ℝ)⁻¹ ^ 2 * ∑ t ∈ Finset.Icc 1 n, ∑ s ∈ Finset.Icc 1 n,
          W t i j ω * W s i j ω := by
      ext ω; rw [hM_eq ω i j]; simp only [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
    have hint_ts : ∀ t s : ℕ, Integrable (fun ω : GaussSeqSpace ↦ W t i j ω * W s i j ω)
        (gaussSeqMeasure m) := fun t s ↦
      (hW_mem2 t i j).integrable_mul (hW_mem2 s i j)
    have hind_ts : ∀ t s : ℕ, t ≠ s →
        ∫ ω : GaussSeqSpace, W t i j ω * W s i j ω ∂gaussSeqMeasure m = 0 := fun t s hne ↦ by
      have hmeas_w : Measurable (fun x : Fin 4 → ℝ ↦ x i * x j - if i = j then (1 : ℝ) else 0) :=
        ((measurable_pi_apply i).mul (measurable_pi_apply j)).sub measurable_const
      have hind0 : (fun z : GaussSeqSpace ↦ z t i * z t j - if i = j then 1 else 0)
          ⟂ᵢ[gaussSeqMeasure 0] (fun z ↦ z s i * z s j - if i = j then 1 else 0) :=
        indepFun_infinitePi_disjoint (fun _ : ℕ ↦ gaussStepMeasure 0)
          (Finset.disjoint_singleton.mpr hne)
          (f := fun y : (Π _ : ({t} : Finset ℕ), Fin 4 → ℝ) ↦
            y ⟨t, by simp⟩ i * y ⟨t, by simp⟩ j - if i = j then 1 else 0)
          (g := fun y : (Π _ : ({s} : Finset ℕ), Fin 4 → ℝ) ↦
            y ⟨s, by simp⟩ i * y ⟨s, by simp⟩ j - if i = j then 1 else 0)
          (hmeas_w.comp (measurable_pi_apply _)) (hmeas_w.comp (measurable_pi_apply _))
      have hm_z : ∀ k, Measurable (fun z : GaussSeqSpace ↦
          z k i * z k j - if i = j then (1 : ℝ) else 0) := fun k ↦
        hmeas_w.comp (measurable_pi_apply k)
      change ∫ ω : GaussSeqSpace, (fun z : GaussSeqSpace ↦
        (z t i * z t j - if i = j then 1 else 0) * (z s i * z s j - if i = j then 1 else 0))
          (centerGaussSeq m ω) ∂gaussSeqMeasure m = 0
      rw [← integral_map
        (f := fun z : GaussSeqSpace ↦
          (z t i * z t j - if i = j then 1 else 0) * (z s i * z s j - if i = j then 1 else 0))
        (measurePreserving_centerGaussSeq m).measurable.aemeasurable
        ((hm_z t).mul (hm_z s)).aestronglyMeasurable, (measurePreserving_centerGaussSeq m).map_eq]
      rw [show (fun z : GaussSeqSpace ↦ (z t i * z t j - if i = j then 1 else 0) *
          (z s i * z s j - if i = j then 1 else 0)) =
          (fun z ↦ z t i * z t j - if i = j then 1 else 0) *
            (fun z ↦ z s i * z s j - if i = j then 1 else 0) from rfl,
        hind0.integral_mul_eq_mul_integral (hm_z t).aestronglyMeasurable
          (hm_z s).aestronglyMeasurable]
      have h0 : ∫ z : GaussSeqSpace, z t i * z t j - if i = j then (1 : ℝ) else 0
          ∂gaussSeqMeasure 0 = 0 := by
        have hm0 : ∀ k, MemLp (fun z : GaussSeqSpace ↦ z t k) 2 (gaussSeqMeasure 0) :=
          fun k ↦ by simpa [gaussMean] using memLp_centered_eval_gaussSeq 0 t k 2
        have hint0 : ∫ z : GaussSeqSpace, z t i * z t j ∂gaussSeqMeasure 0 =
            if i = j then 1 else 0 := by
          simpa [gaussMean] using integral_mul_centered_eval_gaussSeq 0 t t i j
        rw [MeasureTheory.integral_sub (f := fun z : GaussSeqSpace ↦ z t i * z t j)
            (g := fun _ ↦ if i = j then (1 : ℝ) else 0)
            ((hm0 i).integrable_mul (hm0 j)) (integrable_const _),
          hint0, MeasureTheory.integral_const, probReal_univ, one_smul, sub_self]
      rw [h0, zero_mul]
    rw [hfun, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun t _ ↦
        MeasureTheory.integrable_finsetSum _ fun s _ ↦ hint_ts t s]
    have hsum_s : ∀ t ∈ Finset.Icc 1 n,
        ∑ s ∈ Finset.Icc 1 n, ∫ ω : GaussSeqSpace, W t i j ω * W s i j ω ∂gaussSeqMeasure m =
          ∫ ω : GaussSeqSpace, (W t i j ω) ^ 2 ∂gaussSeqMeasure m := fun t ht ↦ by
      rw [Finset.sum_eq_single t]
      · simp [sq]
      · intro s _ hne; exact hind_ts t s hne.symm
      · exact fun h ↦ absurd ht h
    rw [Finset.sum_congr rfl fun t _ ↦
        MeasureTheory.integral_finsetSum _ fun s _ ↦ hint_ts t s,
      Finset.sum_congr rfl hsum_s]
    have hsum_le : ∑ t ∈ Finset.Icc 1 n,
        ∫ ω : GaussSeqSpace, (W t i j ω) ^ 2 ∂gaussSeqMeasure m ≤
        (n : ℝ) * (gaussFourthMoment + gaussFourthMoment + 2) := by
      calc ∑ t ∈ Finset.Icc 1 n, ∫ ω : GaussSeqSpace, (W t i j ω) ^ 2 ∂gaussSeqMeasure m
          ≤ ∑ _t ∈ Finset.Icc 1 n, (gaussFourthMoment + gaussFourthMoment + 2) :=
            Finset.sum_le_sum fun t _ ↦ hW_sq_le t i j
        _ = (n : ℝ) * (gaussFourthMoment + gaussFourthMoment + 2) := by
            simp [Nat.card_Icc]; ring
    calc (n : ℝ)⁻¹ ^ 2 * ∑ t ∈ Finset.Icc 1 n,
          ∫ ω : GaussSeqSpace, (W t i j ω) ^ 2 ∂gaussSeqMeasure m
        ≤ (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (gaussFourthMoment + gaussFourthMoment + 2)) :=
          mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = (n : ℝ)⁻¹ * (gaussFourthMoment + gaussFourthMoment + 2) := by
          field_simp [hn_pos.ne']
  have hsum_int : Integrable (fun ω : GaussSeqSpace ↦
      ∑ i : Fin 4, ∑ j : Fin 4, ((sampleSecondMom m n ω - 1) i j) ^ 2) (gaussSeqMeasure m) :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_M2 i j
  have hsum_val : ∫ ω : GaussSeqSpace,
      ∑ i : Fin 4, ∑ j : Fin 4, ((sampleSecondMom m n ω - 1) i j) ^ 2 ∂gaussSeqMeasure m ≤
      16 * (n : ℝ)⁻¹ * (gaussFourthMoment + gaussFourthMoment + 2) := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ ↦
      MeasureTheory.integrable_finsetSum _ fun j _ ↦ hint_M2 i j]
    simp_rw [MeasureTheory.integral_finsetSum _ fun j _ ↦ hint_M2 _ j]
    calc ∑ i : Fin 4, ∑ j : Fin 4,
          ∫ ω : GaussSeqSpace, ((sampleSecondMom m n ω - 1) i j) ^ 2 ∂gaussSeqMeasure m
        ≤ ∑ _i : Fin 4, ∑ _j : Fin 4,
            (n : ℝ)⁻¹ * (gaussFourthMoment + gaussFourthMoment + 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hval_ij i j
      _ = 16 * (n : ℝ)⁻¹ * (gaussFourthMoment + gaussFourthMoment + 2) := by
          simp; ring
  have hmarkov := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω : GaussSeqSpace ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    hsum_int ((ε / 5) ^ 2)
  have htail : (gaussSeqMeasure m).real {ω : GaussSeqSpace | (ε / 5) ^ 2 ≤
      ∑ i : Fin 4, ∑ j : Fin 4, ((sampleSecondMom m n ω - 1) i j) ^ 2} ≤
      (16 * (n : ℝ)⁻¹ * (gaussFourthMoment + gaussFourthMoment + 2)) / (ε / 5) ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos (div_pos hε (by norm_num : (0 : ℝ) < 5)))).mpr
      (hmarkov.trans hsum_val)
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans_eq ?_)
  field_simp [hn_pos.ne', hε.ne']; ring

end FixedPolyGaussianCarrier

end Papers.arxiv_2507_01167
