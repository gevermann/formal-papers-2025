module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xun Tang, Yuehaw Khoo, Lexing Ying, "On a
   spherically lifted spin model at finite temperature", arXiv:2506.02220v1,
   https://arxiv.org/abs/2506.02220v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_02220.UpperTriangularLebesgue

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Papers.arxiv_2506_02220.GramDistribution
import Papers.arxiv_2506_02220.UpperTriangularShell

/-!
# Distribution of the Upper-Triangular Gram-Schmidt Factor `R`

This module formalizes Theorem 5 (`\label{thm: main for R}`) for the $n$-vector spherical spin model
in the over-parameterized regime $n \ge k + 1$, giving the exact integral representation and
pushforward measure of `gramSchmidtR` onto `strictUpperSupport k` under the repaired marginalized
density `strictUpperDensity`, together with a counterexample refuting the literal
index-swapped exponent in `\label{eqn: sphere density}`.

## Main declarations

- **Distribution of `gramSchmidtR` (Theorem 5)**: `integral_boltzmannWeight_gramSchmidtR`,
  `partitionFunction_eq_integral_strictUpperDensity`, `integral_boltzmannMeasure_gramSchmidtR`,
  `boltzmannMeasure_map_gramSchmidtR`,
  `ae_gramSchmidtR_mem_upperTriangularPosDiagSet_boltzmannMeasure`.
- **Counterexample (`eqn: sphere density`)**: `paperUpperExponent`,
  `paperUpperDensity`, `not_paperUpperDensity_proportional_strictUpperDensity`.

## Source correspondence

- `main.tex` (`\label{thm: main for R}`, lines 582-592, 622-649):
  `integral_boltzmannWeight_gramSchmidtR`, `partitionFunction_eq_integral_strictUpperDensity`,
  `integral_boltzmannMeasure_gramSchmidtR`, `boltzmannMeasure_map_gramSchmidtR`,
  `ae_gramSchmidtR_mem_upperTriangularPosDiagSet_boltzmannMeasure`.
- `main.tex` (`\label{eqn: sphere density}`, lines 596-605):
  `paperUpperExponent`, `paperUpperDensity`,
  `not_paperUpperDensity_proportional_strictUpperDensity`.

## Formalization notes

- **`\label{eqn: sphere density}` (`main.tex:599-603`)**:
  The paper writes the exponent inside $p_U(\{R_{ij}\}_{i<j})$ as
  $\beta n \sum_{j=1}^k \sum_{i,i'=1}^j R_{ij} R_{i'j} A_{ii'}$ (implemented in
  `paperUpperExponent` / `paperUpperDensity`), which transposes $R$ relative to
  $\mathrm{tr}(A R^\top R) = \sum_{j=1}^k \sum_{i,i'=j}^k R_{ji} R_{ji'} A_{ii'}$ (whereas
  `\label{eqn: distribution of R}` already gives $\sum_{i,j} \langle r_i, r_j \rangle A_{ij}$
  with columns $r_i$, i.e. $\mathrm{tr}(A R^\top R)$). This literal exponent is false even up to
  an overall normalizing constant: for $n = 3$, $k = 2$, $\beta = 1$, and
  $A = \mathrm{diag}(1, 0)$, the true density `strictUpperDensity` is constant on
  `openStrictUpperSupport 2`, whereas `paperUpperDensity` takes distinct values at $u = 0$ and
  $u = 1/2$ (`not_paperUpperDensity_proportional_strictUpperDensity`). The repaired marginalized
  density using $\mathrm{tr}(A R^\top R)$ is formalized as `strictUpperDensity` in
  `Papers.«arxiv-2506.02220».UpperTriangularLebesgue` and justified by
  `integral_boltzmannWeight_gramSchmidtR`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Matrix

namespace Papers.arxiv_2506_02220

/-! ### Theorem 5: Distribution of `gramSchmidtR` under the Spherical Spin Model -/

/-- Unnormalized integral identity for `gramSchmidtR` (Theorem 5): for `k + 1 ≤ n` and
continuous `f : Matrix (Fin k) (Fin k) ℝ → ℝ`,
`(MvPolynomial.sphereSurfaceArea n) ^ k * ∫ X, boltzmannWeight n k β A X * f (gramSchmidtR X)
∂uniformSpinProdMeasure n k = ∫ u in strictUpperSupport k, strictUpperDensity n k β A u *
f (upperTriangularOfStrictUpper k u)`. -/
theorem integral_boltzmannWeight_gramSchmidtR
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    (MvPolynomial.sphereSurfaceArea n) ^ k *
        ∫ X, boltzmannWeight n k β A X * f (gramSchmidtR X) ∂uniformSpinProdMeasure n k =
      ∫ u in strictUpperSupport k,
        strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u) := by
  have hn : NeZero n := ⟨by omega⟩
  let δseq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 1)
  have hδ_pos : ∀ m : ℕ, 0 < δseq m := fun m ↦ by dsimp [δseq]; positivity
  have hfixed : ∀ m : ℕ,
      (MvPolynomial.sphereSurfaceArea n) ^ k *
          ∫ X, boltzmannWeight n k β A X *
            (detCutoff (δseq m) ((Xᵀ * X).det) * f (gramSchmidtR X))
            ∂uniformSpinProdMeasure n k =
        ∫ u in strictUpperSupport k,
          detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
            upperTriangularOfStrictUpper k u).det) *
            strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u) :=
    fun m ↦ integral_boltzmannWeight_detCutoff_gramSchmidtR hk β A (hδ_pos m) hf
  have hlhs_tendsto :
      Tendsto
        (fun m : ℕ ↦
          (MvPolynomial.sphereSurfaceArea n) ^ k *
            ∫ X, boltzmannWeight n k β A X *
              (detCutoff (δseq m) ((Xᵀ * X).det) * f (gramSchmidtR X))
              ∂uniformSpinProdMeasure n k)
        atTop
        (nhds ((MvPolynomial.sphereSurfaceArea n) ^ k *
          ∫ X, boltzmannWeight n k β A X * f (gramSchmidtR X) ∂uniformSpinProdMeasure n k)) := by
    refine tendsto_const_nhds.mul ?_
    let xbox₁ : Set (Matrix (Fin n) (Fin k) ℝ) :=
      univ.pi fun _ : Fin n ↦ univ.pi fun _ : Fin k ↦ Icc (-1 : ℝ) 1
    let rbox₁ : Set (Matrix (Fin k) (Fin k) ℝ) :=
      univ.pi fun _ : Fin k ↦ univ.pi fun _ : Fin k ↦ Icc (-1 : ℝ) 1
    have hxbox₁_comp : IsCompact xbox₁ :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hrbox₁_comp : IsCompact rbox₁ :=
      isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
    obtain ⟨MB, hMB⟩ :=
      hxbox₁_comp.exists_bound_of_continuousOn (continuous_boltzmannWeight n k β A).continuousOn
    obtain ⟨Mf, hMf⟩ := hrbox₁_comp.exists_bound_of_continuousOn hf.continuousOn
    let M_lhs : ℝ := max MB 0 * max Mf 0
    have hmeas_m : ∀ m : ℕ, AEStronglyMeasurable
        (fun X : Matrix (Fin n) (Fin k) ℝ ↦ boltzmannWeight n k β A X *
          (detCutoff (δseq m) ((Xᵀ * X).det) * f (gramSchmidtR X)))
        (uniformSpinProdMeasure n k) := fun m ↦
      ((continuous_boltzmannWeight n k β A).mul
        (continuous_detCutoff_mul_comp_gramSchmidtR (hδ_pos m) hf)).aestronglyMeasurable
    have hae_diag : ∀ᵐ X ∂uniformSpinProdMeasure n k, ∀ i : Fin k, (Xᵀ * X) i i = 1 := by
      have h := ae_transpose_mul_self_diag_boltzmannMeasure (n := n) (k := k) 0
        (0 : Matrix (Fin k) (Fin k) ℝ)
      rwa [boltzmannMeasure_zero] at h
    have hbound_m : ∀ m : ℕ, ∀ᵐ X ∂uniformSpinProdMeasure n k,
        ‖boltzmannWeight n k β A X *
          (detCutoff (δseq m) ((Xᵀ * X).det) * f (gramSchmidtR X))‖ ≤ M_lhs := by
      intro m
      filter_upwards [hae_diag] with X hX_diag
      have hX_box : X ∈ xbox₁ := by
        intro a _ i _
        have hsq_le : (X a i) ^ 2 ≤ (Xᵀ * X) i i := by
          simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
          exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (X b i)) (Finset.mem_univ a)
        have hsq1 : (X a i) ^ 2 ≤ 1 := by linarith [hX_diag i]
        exact mem_Icc.mpr (abs_le.mp (by nlinarith [abs_nonneg (X a i), sq_abs (X a i)]))
      have hR_box : gramSchmidtR X ∈ rbox₁ := by
        intro a _ j _
        by_cases hpd : (Xᵀ * X).PosDef
        · have hRR : (gramSchmidtR X)ᵀ * gramSchmidtR X = Xᵀ * X := by
            rw [gramSchmidtR_def]
            exact transpose_rightCholesky_mul_rightCholesky hpd
          have hsq_le : (gramSchmidtR X a j) ^ 2 ≤ ((gramSchmidtR X)ᵀ * gramSchmidtR X) j j := by
            simp only [Matrix.mul_apply, Matrix.transpose_apply, ← sq]
            exact Finset.single_le_sum (fun b _ ↦ sq_nonneg (gramSchmidtR X b j))
              (Finset.mem_univ a)
          have hsq1 : (gramSchmidtR X a j) ^ 2 ≤ 1 := by
            rw [hRR] at hsq_le
            linarith [hX_diag j]
          exact mem_Icc.mpr (abs_le.mp (by
            nlinarith [abs_nonneg (gramSchmidtR X a j), sq_abs (gramSchmidtR X a j)]))
        · have hR1 : gramSchmidtR X = 1 := by
            rw [gramSchmidtR_def, rightCholesky_def, dite_eq_right hpd]
          rw [hR1]
          by_cases haj : a = j
          · subst haj; norm_num
          · simp [Matrix.one_apply_ne haj]
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (detCutoff_nonneg (δseq m) _)]
      have h1 : |boltzmannWeight n k β A X| ≤ max MB 0 :=
        le_trans (hMB X hX_box) (le_max_left _ _)
      have h2 : detCutoff (δseq m) ((Xᵀ * X).det) ≤ 1 := detCutoff_le_one _ _
      have h3 : |f (gramSchmidtR X)| ≤ max Mf 0 := le_trans (hMf _ hR_box) (le_max_left _ _)
      calc
        |boltzmannWeight n k β A X| *
            (detCutoff (δseq m) ((Xᵀ * X).det) * |f (gramSchmidtR X)|)
          ≤ max MB 0 * (1 * max Mf 0) :=
            mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
              (mul_nonneg (detCutoff_nonneg _ _) (abs_nonneg _)) (le_max_right _ _)
        _ = M_lhs := by dsimp [M_lhs]; ring
    have hae_lim : ∀ᵐ X ∂uniformSpinProdMeasure n k,
        Tendsto
          (fun m : ℕ ↦ boltzmannWeight n k β A X *
            (detCutoff (δseq m) ((Xᵀ * X).det) * f (gramSchmidtR X)))
          atTop
          (nhds (boltzmannWeight n k β A X * f (gramSchmidtR X))) := by
      filter_upwards [ae_transpose_mul_self_posDef_uniformSpinProdMeasure hk] with X hX_pd
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hX_pd.det_pos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hm_le : δseq m ≤ (Xᵀ * X).det := by
        dsimp [δseq]
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
        exact h1.trans hm₀.le
      rw [detCutoff_eq_one_of_le (hδ_pos m) hm_le, one_mul]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ M_lhs)
      hmeas_m (integrable_const M_lhs) hbound_m hae_lim
  have hrhs_tendsto :
      Tendsto
        (fun m : ℕ ↦
          ∫ u in strictUpperSupport k,
            detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
              upperTriangularOfStrictUpper k u).det) *
              strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u))
        atTop
        (nhds (∫ u in strictUpperSupport k,
          strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u))) := by
    have hcont_rhs : Continuous (fun u : strictUpperTriangle k → ℝ ↦
        strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u)) :=
      (continuous_strictUpperDensity n k β A).mul
        (hf.comp (continuous_upperTriangularOfStrictUpper k))
    obtain ⟨MR, hMR⟩ := (isCompact_strictUpperSupport k).exists_bound_of_continuousOn
      hcont_rhs.continuousOn
    have hmeas_m : ∀ m : ℕ, AEStronglyMeasurable
        (fun u : strictUpperTriangle k → ℝ ↦
          detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
            upperTriangularOfStrictUpper k u).det) *
            strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u))
        (volume.restrict (strictUpperSupport k)) := by
      intro m
      have hR := continuous_upperTriangularOfStrictUpper k
      have hcut : Continuous (fun u : strictUpperTriangle k → ℝ ↦
          detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
            upperTriangularOfStrictUpper k u).det)) :=
        (continuous_detCutoff (δseq m)).comp (hR.matrix_transpose.matrix_mul hR).matrix_det
      exact ((hcut.mul (continuous_strictUpperDensity n k β A)).mul
        (hf.comp hR)).aestronglyMeasurable
    have hfin_supp : IsFiniteMeasure (volume.restrict (strictUpperSupport k)) :=
      ⟨by simpa using (isCompact_strictUpperSupport k).measure_lt_top⟩
    have hbound_m : ∀ m : ℕ, ∀ᵐ u ∂(volume.restrict (strictUpperSupport k)),
        ‖detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
          upperTriangularOfStrictUpper k u).det) *
          strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u)‖ ≤ max MR 0 := by
      intro m
      filter_upwards [ae_restrict_mem (measurableSet_strictUpperSupport k)] with u hu
      rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_nonneg (detCutoff_nonneg (δseq m) _)]
      exact (mul_le_mul (detCutoff_le_one _ _) (le_trans (hMR u hu) (le_max_left _ _))
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have hae_open : ∀ᵐ u ∂(volume.restrict (strictUpperSupport k)),
        u ∈ openStrictUpperSupport k := by
      rw [ae_restrict_iff' (measurableSet_strictUpperSupport k)]
      have hae_bd : ∀ᵐ u ∂volume, u ∉ strictUpperSupport k \ openStrictUpperSupport k :=
        ae_iff.mpr (by
          simp only [not_not, Set.ofPred_mem_eq]
          exact volume_strictUpperSupport_diff_open_eq_zero k)
      filter_upwards [hae_bd] with u hu hsupp
      by_contra hnot
      exact hu ⟨hsupp, hnot⟩
    have hae_lim : ∀ᵐ u ∂(volume.restrict (strictUpperSupport k)),
        Tendsto
          (fun m : ℕ ↦
            detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
              upperTriangularOfStrictUpper k u).det) *
              strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u))
          atTop
          (nhds (strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u))) := by
      filter_upwards [hae_open] with u hu_open
      have hdet_pos : 0 < ((upperTriangularOfStrictUpper k u)ᵀ *
          upperTriangularOfStrictUpper k u).det := by
        have hR_det : 0 < (upperTriangularOfStrictUpper k u).det :=
          det_pos_of_mem_upperTriangularPosDiagSet
            (upperTriangularOfStrictUpper_mem_upperTriangularPosDiagSet hu_open)
        rw [Matrix.det_mul, Matrix.det_transpose]
        exact mul_pos hR_det hR_det
      obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hdet_pos
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop m₀] with m hm
      have hm_le : δseq m ≤ ((upperTriangularOfStrictUpper k u)ᵀ *
          upperTriangularOfStrictUpper k u).det := by
        dsimp [δseq]
        have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ 1 / ((m₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
        exact h1.trans hm₀.le
      rw [detCutoff_eq_one_of_le (hδ_pos m) hm_le, one_mul]
    exact tendsto_integral_of_dominated_convergence (fun _ ↦ max MR 0)
      hmeas_m (integrable_const (max MR 0)) hbound_m hae_lim
  have heq_seq :
      (fun m : ℕ ↦
        (MvPolynomial.sphereSurfaceArea n) ^ k *
          ∫ X, boltzmannWeight n k β A X *
            (detCutoff (δseq m) ((Xᵀ * X).det) * f (gramSchmidtR X))
            ∂uniformSpinProdMeasure n k) =
      fun m : ℕ ↦
        ∫ u in strictUpperSupport k,
          detCutoff (δseq m) (((upperTriangularOfStrictUpper k u)ᵀ *
            upperTriangularOfStrictUpper k u).det) *
            strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u) := by
    funext m
    exact hfixed m
  rw [heq_seq] at hlhs_tendsto
  exact tendsto_nhds_unique hlhs_tendsto hrhs_tendsto

/-- Partition function representation on `strictUpperSupport k` (Theorem 5): for `k + 1 ≤ n`,
`partitionFunction n k β A = ∫ u in strictUpperSupport k, strictUpperDensity n k β A u`. -/
theorem partitionFunction_eq_integral_strictUpperDensity
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    partitionFunction n k β A =
      ∫ u in strictUpperSupport k, strictUpperDensity n k β A u := by
  have h1 := integral_boltzmannWeight_gramSchmidtR hk β A (f := fun _ ↦ (1 : ℝ)) continuous_const
  simpa [partitionFunction_def] using h1

/-- Normalized integral identity for `gramSchmidtR` (Theorem 5): for `k + 1 ≤ n` and continuous
`f`, `∫ X, f (gramSchmidtR X) ∂boltzmannMeasure n k β A` equals
`(partitionFunction n k β A)⁻¹ * ∫ u in strictUpperSupport k,
strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u)`. -/
theorem integral_boltzmannMeasure_gramSchmidtR
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    {f : Matrix (Fin k) (Fin k) ℝ → ℝ} (hf : Continuous f) :
    ∫ X, f (gramSchmidtR X) ∂boltzmannMeasure n k β A =
      (partitionFunction n k β A)⁻¹ *
        ∫ u in strictUpperSupport k,
          strictUpperDensity n k β A u * f (upperTriangularOfStrictUpper k u) := by
  have hn : NeZero n := ⟨by omega⟩
  have hpos : 0 < ∫ X, boltzmannWeight n k β A X ∂uniformSpinProdMeasure n k := by
    have hZ := partitionFunction_pos n k β A
    rw [partitionFunction_def] at hZ
    exact pos_of_mul_pos_right hZ
      (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).le
  have hmeas_density : Measurable fun X ↦
      (ENNReal.ofReal (boltzmannWeight n k β A X) : ℝ≥0∞).toNNReal :=
    (ENNReal.measurable_ofReal.comp (measurable_boltzmannWeight n k β A)).ennreal_toNNReal
  rw [boltzmannMeasure_def, integral_smul_measure,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal hpos.le, smul_eq_mul]
  have hwd : ∫ X, f (gramSchmidtR X) ∂(uniformSpinProdMeasure n k).withDensity
      (fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X)) =
      ∫ X, boltzmannWeight n k β A X * f (gramSchmidtR X) ∂uniformSpinProdMeasure n k := by
    have heq : (uniformSpinProdMeasure n k).withDensity
        (fun X ↦ ENNReal.ofReal (boltzmannWeight n k β A X)) =
        (uniformSpinProdMeasure n k).withDensity
          (fun X ↦ ((ENNReal.ofReal (boltzmannWeight n k β A X)).toNNReal : ℝ≥0∞)) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
    rw [heq, integral_withDensity_eq_integral_smul hmeas_density]
    refine integral_congr_ae (Filter.Eventually.of_forall fun X ↦ ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul]
    change (ENNReal.ofReal (boltzmannWeight n k β A X)).toReal * f (gramSchmidtR X) = _
    rw [ENNReal.toReal_ofReal (boltzmannWeight_pos n k β A X).le]
  rw [hwd, ← integral_boltzmannWeight_gramSchmidtR hk β A hf, partitionFunction_def, mul_inv,
    mul_comm ((MvPolynomial.sphereSurfaceArea n) ^ k)⁻¹, mul_assoc,
    inv_mul_cancel_left₀ (pow_pos (MvPolynomial.sphereSurfaceArea_pos (NeZero.pos n)) k).ne']

/-- Measure-level law of `gramSchmidtR` under `boltzmannMeasure n k β A` (Theorem 5). -/
theorem boltzmannMeasure_map_gramSchmidtR
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    (boltzmannMeasure n k β A).map gramSchmidtR =
      ((ENNReal.ofReal (partitionFunction n k β A))⁻¹ •
        (volume.restrict (strictUpperSupport k)).withDensity
          (fun u ↦ ENNReal.ofReal (strictUpperDensity n k β A u))).map
        (upperTriangularOfStrictUpper k) := by
  have hn : NeZero n := ⟨by omega⟩
  have hkn : k ≤ n := by omega
  have hR_meas : Measurable (@gramSchmidtR n k) := measurable_gramSchmidtR
  have hU_cont : Continuous (upperTriangularOfStrictUpper k) :=
    continuous_upperTriangularOfStrictUpper k
  have hU_meas : Measurable (upperTriangularOfStrictUpper k) := hU_cont.measurable
  have hsupp_meas : MeasurableSet (strictUpperSupport k) := measurableSet_strictUpperSupport k
  have hsupp_comp : IsCompact (strictUpperSupport k) := isCompact_strictUpperSupport k
  have hdens_cont : Continuous (strictUpperDensity n k β A) :=
    continuous_strictUpperDensity n k β A
  have hdens_int : IntegrableOn (strictUpperDensity n k β A) (strictUpperSupport k) :=
    hdens_cont.continuousOn.integrableOn_compact hsupp_comp
  have hZ_pos : 0 < partitionFunction n k β A := partitionFunction_pos n k β A
  let eM := (Matrix.ofMeasurableEquiv (Fin k) (Fin k) ℝ).symm
  have heM_cont : Continuous eM :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply j).comp (continuous_apply i)
  let μ₁ := (boltzmannMeasure n k β A).map (@gramSchmidtR n k)
  let ν₂ := (volume.restrict (strictUpperSupport k)).withDensity
    (fun u ↦ ENNReal.ofReal (strictUpperDensity n k β A u))
  let μ₂ := ((ENNReal.ofReal (partitionFunction n k β A))⁻¹ • ν₂).map
    (upperTriangularOfStrictUpper k)
  have hfin_ν₂ : IsFiniteMeasure ν₂ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    exact hdens_int.lintegral_lt_top
  have hfin_smul : IsFiniteMeasure ((ENNReal.ofReal (partitionFunction n k β A))⁻¹ • ν₂) :=
    Measure.smul_finite ν₂ (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hZ_pos).ne')
  have hfin_μ₁ : IsFiniteMeasure μ₁ := Measure.isFiniteMeasure_map _ _
  have hfin_μ₂ : IsFiniteMeasure μ₂ := Measure.isFiniteMeasure_map _ _
  have hfin_map₁ : IsFiniteMeasure (μ₁.map eM) := Measure.isFiniteMeasure_map _ _
  have hfin_map₂ : IsFiniteMeasure (μ₂.map eM) := Measure.isFiniteMeasure_map _ _
  have heq_map : μ₁.map eM = μ₂.map eM := by
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    have hfM : Continuous (fun R : Matrix (Fin k) (Fin k) ℝ ↦ f (eM R)) :=
      f.continuous.comp heM_cont
    have hf_meas₁ : AEStronglyMeasurable (fun x : Fin k → Fin k → ℝ ↦ f x) (μ₁.map eM) :=
      f.continuous.aestronglyMeasurable
    have hf_meas₂ : AEStronglyMeasurable (fun x : Fin k → Fin k → ℝ ↦ f x) (μ₂.map eM) :=
      f.continuous.aestronglyMeasurable
    rw [integral_map eM.measurable.aemeasurable hf_meas₁,
      integral_map eM.measurable.aemeasurable hf_meas₂,
      integral_map hR_meas.aemeasurable hfM.aestronglyMeasurable,
      integral_map hU_meas.aemeasurable hfM.aestronglyMeasurable,
      integral_boltzmannMeasure_gramSchmidtR hk β A hfM,
      integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofReal hZ_pos.le, smul_eq_mul]
    congr 1
    have hmeas_nnreal : Measurable fun u ↦
        (ENNReal.ofReal (strictUpperDensity n k β A u)).toNNReal :=
      (ENNReal.measurable_ofReal.comp hdens_cont.measurable).ennreal_toNNReal
    have heq : ν₂ = (volume.restrict (strictUpperSupport k)).withDensity
        (fun u ↦ ((ENNReal.ofReal (strictUpperDensity n k β A u)).toNNReal : ℝ≥0∞)) :=
      withDensity_congr_ae (Filter.Eventually.of_forall fun _ ↦
        (ENNReal.coe_toNNReal ENNReal.ofReal_ne_top).symm)
    rw [heq, integral_withDensity_eq_integral_smul hmeas_nnreal]
    refine setIntegral_congr_fun hsupp_meas fun u _ ↦ ?_
    rw [NNReal.smul_def, smul_eq_mul]
    change strictUpperDensity n k β A u * f (eM _) =
      (ENNReal.ofReal (strictUpperDensity n k β A u)).toReal * f (eM _)
    rw [ENNReal.toReal_ofReal (strictUpperDensity_nonneg hkn β A u)]
  calc
    μ₁ = (μ₁.map eM).map eM.symm := by
          rw [Measure.map_map eM.symm.measurable eM.measurable, eM.symm_comp_self, Measure.map_id]
    _ = (μ₂.map eM).map eM.symm := by rw [heq_map]
    _ = μ₂ := by
          rw [Measure.map_map eM.symm.measurable eM.measurable, eM.symm_comp_self, Measure.map_id]

/-- Almost surely under `boltzmannMeasure n k β A` (for `k + 1 ≤ n`), `gramSchmidtR X` lies in
`upperTriangularPosDiagSet k`. -/
theorem ae_gramSchmidtR_mem_upperTriangularPosDiagSet_boltzmannMeasure
    {n k : ℕ} (hk : k + 1 ≤ n) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ) :
    ∀ᵐ X ∂boltzmannMeasure n k β A, gramSchmidtR X ∈ upperTriangularPosDiagSet k := by
  filter_upwards [ae_transpose_mul_self_posDef_boltzmannMeasure hk β A] with X hX
  exact gramSchmidtR_mem_upperTriangularPosDiagSet hX

/-! ### Case 1 Erratum Counterexample for `\label{eqn: sphere density}` -/

/-- The literal index-swapped exponent `∑_{j=1}^k ∑_{i,i'=1}^j R_{ij} R_{i'j} A_{ii'}` appearing
in `\label{eqn: sphere density}` (`main.tex:600`), which transposes
`R` relative to the true trace `tr(A * (Rᵀ * R))`. -/
def paperUpperExponent {k : ℕ} (A R : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  ∑ j : Fin k, ∑ i : {i : Fin k // i ≤ j}, ∑ i' : {i' : Fin k // i' ≤ j},
    R i.1 j * R i'.1 j * A i.1 i'.1

/-- Definitional unfolding lemma for `paperUpperExponent`. -/
theorem paperUpperExponent_def {k : ℕ} (A R : Matrix (Fin k) (Fin k) ℝ) :
    paperUpperExponent A R =
      ∑ j : Fin k, ∑ i : {i : Fin k // i ≤ j}, ∑ i' : {i' : Fin k // i' ≤ j},
        R i.1 j * R i'.1 j * A i.1 i'.1 := by
  rw [paperUpperExponent]

/-- The literal unnormalized density `p_U` written in `\label{eqn: sphere density}`
(`main.tex:599-603`). -/
def paperUpperDensity (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (u : strictUpperTriangle k → ℝ) : ℝ :=
  let R := upperTriangularOfStrictUpper k u
  Real.exp (β * (n : ℝ) * paperUpperExponent A R) *
    ∏ j : Fin k, (R j j) ^ (n - j.1 - 2)

/-- Definitional unfolding lemma for `paperUpperDensity`. -/
theorem paperUpperDensity_def (n k : ℕ) (β : ℝ) (A : Matrix (Fin k) (Fin k) ℝ)
    (u : strictUpperTriangle k → ℝ) :
    paperUpperDensity n k β A u =
      Real.exp (β * (n : ℝ) * paperUpperExponent A (upperTriangularOfStrictUpper k u)) *
        ∏ j : Fin k, (upperTriangularOfStrictUpper k u j j) ^ (n - j.1 - 2) := by
  rw [paperUpperDensity]

/-- **Case 1 Erratum Counterexample**: the literal density `paperUpperDensity` from
`\label{eqn: sphere density}` (`main.tex:599-603`) is not proportional to the true marginalized
density `strictUpperDensity` on `openStrictUpperSupport 2` when `n = 3`, `k = 2`, `β = 1`, and
`A = diag(1, 0)`. -/
theorem not_paperUpperDensity_proportional_strictUpperDensity :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)
    ¬ ∃ c : ℝ, ∀ u ∈ openStrictUpperSupport 2,
      paperUpperDensity 3 2 1 A u = c * strictUpperDensity 3 2 1 A u := by
  intro A ⟨c, hc⟩
  let u₀ : strictUpperTriangle 2 → ℝ := 0
  let u₁ : strictUpperTriangle 2 → ℝ := fun _ ↦ 1 / 2
  have hu₀ : u₀ ∈ openStrictUpperSupport 2 := by
    rw [mem_openStrictUpperSupport_iff]
    intro j
    fin_cases j <;> simp [u₀]
  have hu₁ : u₁ ∈ openStrictUpperSupport 2 := by
    rw [mem_openStrictUpperSupport_iff]
    intro j
    fin_cases j
    · simp [u₁]
    · have hcard : (Finset.univ : Finset {i : Fin 2 // i < (1 : Fin 2)}) =
          {⟨0, by decide⟩} := by
        ext ⟨i, hi⟩
        fin_cases i
        · simp
        · exact absurd hi (by decide)
      simp only [hcard, Finset.sum_singleton, u₁]
      norm_num
  have hsum0 : ∀ u : strictUpperTriangle 2 → ℝ,
      ∑ m : {m : Fin 2 // m < (0 : Fin 2)}, (u ⟨(m.1, 0), m.2⟩) ^ 2 = 0 :=
    fun _ ↦ Finset.sum_eq_zero fun ⟨m, hm⟩ _ ↦ absurd hm (Fin.not_lt_zero m)
  have h00_eq : ∀ u : strictUpperTriangle 2 → ℝ,
      upperTriangularOfStrictUpper 2 u 0 0 = 1 := fun u ↦ by
    rw [upperTriangularOfStrictUpper_apply_diag, hsum0 u]
    norm_num
  have hdiag_prod : ∀ u ∈ openStrictUpperSupport 2,
      (∏ j : Fin 2, (upperTriangularOfStrictUpper 2 u j j) ^ (3 - j.1 - 2)) = 1 := by
    intro u _
    rw [Fin.prod_univ_two, h00_eq u]
    norm_num
  have htrace_const : ∀ u ∈ openStrictUpperSupport 2,
      (A * ((upperTriangularOfStrictUpper 2 u)ᵀ * upperTriangularOfStrictUpper 2 u)).trace =
        1 := by
    intro u _
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, A, Matrix.diagonal_apply,
      Fin.sum_univ_two, Matrix.transpose_apply, Fin.isValue]
    simp only [Fin.reduceEq, ite_true, ite_false, one_mul, zero_mul, add_zero]
    rw [h00_eq u, upperTriangularOfStrictUpper_apply_of_gt 2 u (by decide)]
    norm_num
  have htrue_eq : strictUpperDensity 3 2 1 A u₀ = strictUpperDensity 3 2 1 A u₁ := by
    rw [strictUpperDensity_def, strictUpperDensity_def,
      htrace_const u₀ hu₀, htrace_const u₁ hu₁, hdiag_prod u₀ hu₀, hdiag_prod u₁ hu₁]
  have hpaper_eq : paperUpperDensity 3 2 1 A u₀ = paperUpperDensity 3 2 1 A u₁ := by
    rw [hc u₀ hu₀, hc u₁ hu₁, htrue_eq]
  have hle0 : (Finset.univ : Finset {i : Fin 2 // i ≤ (0 : Fin 2)}) = {⟨0, le_rfl⟩} := by
    ext ⟨i, hi⟩
    fin_cases i
    · simp
    · exact absurd hi (by decide)
  have hle1 : (Finset.univ : Finset {i : Fin 2 // i ≤ (1 : Fin 2)}) =
      {⟨0, by decide⟩, ⟨1, le_rfl⟩} := by
    ext ⟨i, hi⟩
    fin_cases i <;> simp
  have hpair_ne : (⟨0, by decide⟩ : {i : Fin 2 // i ≤ (1 : Fin 2)}) ≠ ⟨1, le_rfl⟩ := by decide
  have hexp_eval : ∀ u : strictUpperTriangle 2 → ℝ,
      paperUpperExponent A (upperTriangularOfStrictUpper 2 u) =
        1 + (u ⟨(0, 1), by decide⟩) ^ 2 := by
    intro u
    rw [paperUpperExponent_def, Fin.sum_univ_two, hle0, hle1]
    simp only [Finset.sum_singleton, Finset.sum_pair hpair_ne, A, Matrix.diagonal_apply,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false, mul_one, mul_zero, add_zero]
    rw [h00_eq u, upperTriangularOfStrictUpper_apply_of_lt 2 u (by decide)]
    ring
  rw [paperUpperDensity_def, paperUpperDensity_def, hexp_eval u₀, hexp_eval u₁,
    hdiag_prod u₀ hu₀, hdiag_prod u₁ hu₁] at hpaper_eq
  dsimp [u₀, u₁] at hpaper_eq
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    mul_one, one_mul] at hpaper_eq
  have hlin := Real.exp_injective hpaper_eq
  norm_num at hlin

end Papers.arxiv_2506_02220

end
