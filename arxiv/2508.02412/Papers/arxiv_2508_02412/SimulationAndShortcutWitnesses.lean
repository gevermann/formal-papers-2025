module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Una Radojicic, Klaus Nordhausen, Joni
   Virta, "Unsupervised linear discrimination using skewness", arXiv:2508.02412,
   https://arxiv.org/abs/2508.02412, DOI: https://doi.org/10.1016/j.jmva.2025.105524. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_02412.ErrataAndWitnesses

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Whitening Shortcut Non-Vacuity, TOBI/3-JADE Concrete Witnesses, and Simulation Diagnostics

This module accompanies `ErrataAndWitnesses`, providing:

1. **Whitening shortcut non-vacuity witness**:
   `whitening_shortcut_nonvacuity` instantiating `whitening_shortcut_asymptotic_var` and
   `whitening_shortcut_asymptotic_var_vec` on `unitThirdMomentEstimator` and `iidMixtureMeasure`.
2. **Concrete product-measure witnesses for Erratum #2 and Erratum #3**:
`not_tobiSampleEstimator_ae_affineEquivariant_p2_n3`,
   `tobiSampleEstimator_ae_affineEquivariant_p2_n4`, and
   `sampleJadeEstimator_affineEquivariant_nonvacuity`.
3. **Section 7 simulation diagnostics**: `maximalSimilarityIndex` (`[0, 1]`
   bounds, scale/sign invariance, `o_P(1)` consistency transfer) and finite-sample reflection
   symmetry plus uncentered $\mathcal{N}(0, C)$ limit for orthogonal projections
   (`orth_proj_normalized_ae_symm_and_clt`).

## Source correspondence

Formalizes Section 7 (`\label{sec:simu}`, `main.tex` lines 607–645) and concrete witnesses for
Section 3, Section 5, and Section 6 of `arXiv:2508.02412v1`.

## Formalization Notes

See `README.md#formalization-notes` for full details on Errata #1–#4.
-/

public section

namespace Papers.arxiv_2508_02412

open Finset Filter Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped BigOperators ENNReal Matrix.Norms.Frobenius MatrixOrder NNReal RealInnerProductSpace

/-! ### 1. Whitening Shortcut Non-Vacuity Witness -/

section ShortcutNonVacuity

private lemma toEuclideanLin_ofLp_sw {p q : ℕ} (A : Matrix (Fin p) (Fin q) ℝ)
    (v : EuclideanSpace ℝ (Fin q)) : (A.toEuclideanLin v).ofLp = A *ᵥ v.ofLp := by
  simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) A v

private lemma inner_eq_dotProduct_sw {p : ℕ} (u v : EuclideanSpace ℝ (Fin p)) :
    ⟪u, v⟫ = u.ofLp ⬝ᵥ v.ofLp := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_orthogonal_sw {p : ℕ} {O : Matrix (Fin p) (Fin p) ℝ}
    (hO : O ∈ Matrix.orthogonalGroup (Fin p) ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖O.toEuclideanLin v‖ = ‖v‖ := by
  have hOtO : Oᵀ * O = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO
  have hsq : ‖O.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_eq_dotProduct_sw,
      inner_eq_dotProduct_sw, toEuclideanLin_ofLp_sw, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hOtO, Matrix.one_mulVec]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private noncomputable def thirdNumPoly0 (n : ℕ) : MvPolynomial (Fin n × Fin 2) ℝ :=
  ∑ i : Fin n,
    (∑ r : Fin 2, ∑ s : Fin 2,
      xcPoly 2 n i r * ((covNumPoly 2 n).adjugate r s * xcPoly 2 n i s)) *
    xcPoly 2 n i 0

private lemma thirdNumPoly0_ne_zero {n : ℕ} (hn : 4 ≤ n) : thirdNumPoly0 n ≠ 0 := by
  let x0 : Fin n → Fin 2 → ℝ := fun i ↦
    if i.1 = 0 then ![3, 0]
    else if i.1 = 1 then ![-1, 0]
    else if i.1 = 2 then ![-1, 1]
    else if i.1 = 3 then ![-1, -1]
    else ![0, 0]
  let xe : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ WithLp.toLp 2 (x0 i)
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let i2 : Fin n := ⟨2, by omega⟩
  let i3 : Fin n := ⟨3, by omega⟩
  let S4 : Finset (Fin n) := {i0, i1, i2, i3}
  have hij : i0 ≠ i1 ∧ i0 ≠ i2 ∧ i0 ≠ i3 ∧ i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [i0, i1, i2, i3, Fin.ext_iff]
  have hx_out {i : Fin n} (hi : i ∉ S4) : x0 i = ![0, 0] := by
    have hne : i.1 ≠ 0 ∧ i.1 ≠ 1 ∧ i.1 ≠ 2 ∧ i.1 ≠ 3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> intro h <;> apply hi
      · simp [S4, Fin.ext_iff, i0, h]
      · simp [S4, Fin.ext_iff, i1, h]
      · simp [S4, Fin.ext_iff, i2, h]
      · simp [S4, Fin.ext_iff, i3, h]
    simp [x0, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2]
  have hsum4 (g : Fin n → ℝ) (hg : ∀ i, i ∉ S4 → g i = 0) :
      ∑ i : Fin n, g i = g i0 + g i1 + g i2 + g i3 := by
    rw [← Finset.sum_subset (Finset.subset_univ S4) (fun i _ hi ↦ hg i hi)]
    simp [S4, hij.1, hij.2.1, hij.2.2.1, hij.2.2.2.1, hij.2.2.2.2.1, hij.2.2.2.2.2, add_assoc]
  have hmean0 : (sampleMeanVec xe).ofLp = 0 := by
    ext r
    have hs : ∑ i : Fin n, x0 i r = 0 := by
      rw [hsum4 (fun i ↦ x0 i r) (fun i hi ↦ by rw [hx_out hi]; fin_cases r <;> rfl)]
      fin_cases r <;> simp [x0, i0, i1, i2, i3]; norm_num
    simp [sampleMeanVec_apply, xe, hs]
  let φ := MvPolynomial.eval (Function.uncurry x0)
  have hxc_ev (i : Fin n) (r : Fin 2) : φ (xcPoly 2 n i r) = (n : ℝ) * x0 i r := by
    have hev := eval_xcPoly hn_pos xe i r
    simpa only [φ, xe, hmean0, Pi.zero_apply, sub_zero] using hev
  have hmean0_eq : sampleMeanVec xe = 0 := WithLp.ofLp_injective 2 hmean0
  have hcov_ev :
      (covNumPoly 2 n).map φ = (n : ℝ) ^ 2 • Matrix.diagonal ![(12 : ℝ), 2] := by
    have hev := eval_covNumPoly hn_pos xe
    change (covNumPoly 2 n).map φ = (n : ℝ) ^ 3 • sampleCovMatrix xe at hev
    rw [hev]
    ext r s
    simp only [sampleCovMatrix_def, hmean0_eq, sub_zero, Matrix.smul_apply, Matrix.sum_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hsum4 _ (fun i hi ↦ by
      change x0 i r * x0 i s = 0; rw [hx_out hi]; fin_cases r <;> simp)]
    fin_cases r <;> fin_cases s <;> simp [xe, x0, i0, i1, i2, i3, Matrix.diagonal] <;>
      field_simp [hn_ne] <;> ring
  have hadj_ev :
      ((covNumPoly 2 n).adjugate).map φ = (n : ℝ) ^ 2 • Matrix.diagonal ![(2 : ℝ), 12] := by
    have hm := φ.map_adjugate (covNumPoly 2 n)
    change ((covNumPoly 2 n).adjugate).map φ = ((covNumPoly 2 n).map φ).adjugate at hm
    rw [hm, hcov_ev]
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.adjugate_fin_two, Matrix.diagonal]
  have hev_pos : φ (thirdNumPoly0 n) = 24 * (n : ℝ) ^ 5 := by
    dsimp only [thirdNumPoly0]
    simp only [map_sum, map_mul, hxc_ev]
    have hadj_entry (r s : Fin 2) :
        φ ((covNumPoly 2 n).adjugate r s) =
          ((n : ℝ) ^ 2 • Matrix.diagonal ![(2 : ℝ), 12]) r s := by
      rw [← hadj_ev]; rfl
    simp_rw [hadj_entry]
    rw [hsum4 _ (fun i hi ↦ by rw [hx_out hi]; simp)]
    simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal, x0, i0, i1, i2,
      i3]
    norm_num; ring
  intro hzero
  have h0 : φ (thirdNumPoly0 n) = 0 := by rw [hzero, map_zero]
  rw [hev_pos] at h0
  exact mul_ne_zero (by norm_num) (pow_ne_zero 5 hn_ne) h0

private lemma sampleThirdMomentVec_whitenSample_ne_zero_ae {n : ℕ} (hn : 4 ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hsum : α₁ + α₂ = 1)
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin 2)) {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosDef)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ μ₁ μ₂ S z) :
    ∀ᵐ ω ∂P, sampleThirdMomentVec (whitenSample (fun i : Fin n ↦ z i.1 ω)) ≠ 0 := by
  have hn_pos : 0 < n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hCov := sampleCovMatrix_posDef_ae (p := 2) (n := n) hα₁ hα₂ hsum μ₁ μ₂ hS
    (Or.inr (by omega)) hz
  have hPoly := ae_eval_ne_zero_iid hS hz (thirdNumPoly0_ne_zero hn)
  filter_upwards [hCov, hPoly] with ω hC hP_ne hzero
  set x : Fin n → EuclideanSpace ℝ (Fin 2) := fun i ↦ z i.1 ω
  set C := sampleCovMatrix x
  set A := posDefInvSqrt C
  have hraw0 : rawSampleThirdMat x (A ^ 2) = 0 := by
    rw [sampleThirdMomentVec_whitenSample_eq_raw x] at hzero
    have hmul : A *ᵥ (rawSampleThirdMat x (A ^ 2)).ofLp = 0 := congrArg WithLp.ofLp hzero
    apply WithLp.ofLp_injective 2
    calc (rawSampleThirdMat x (A ^ 2)).ofLp
        = (covSqrt C * A) *ᵥ (rawSampleThirdMat x (A ^ 2)).ofLp := by
            dsimp only [A]; rw [hC.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
      _ = covSqrt C *ᵥ (A *ᵥ (rawSampleThirdMat x (A ^ 2)).ofLp) :=
            (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hA2 : A ^ 2 = C⁻¹ := by rw [sq]; exact hC.posDefInvSqrt_mul_self
  rw [hA2, Matrix.inv_def, rawSampleThirdMat_def] at hraw0
  have hdet_ne : C.det ≠ 0 := hC.det_pos.ne'
  have hcoord0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) hraw0
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    WithLp.ofLp_zero, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul] at hcoord0
  have hsum_adj0 : ∑ i : Fin n,
      ((x i - sampleMeanVec x).ofLp ⬝ᵥ (C.adjugate *ᵥ (x i - sampleMeanVec x).ofLp)) *
        (x i - sampleMeanVec x).ofLp 0 = 0 := by
    rcases mul_eq_zero.mp hcoord0 with hn0 | hsum0
    · exact absurd (inv_eq_zero.mp hn0) hn_ne
    · have hpull : (∑ i : Fin n, Ring.inverse C.det *
          ((x i - sampleMeanVec x).ofLp ⬝ᵥ (C.adjugate *ᵥ (x i - sampleMeanVec x).ofLp)) *
            (x i - sampleMeanVec x).ofLp 0) =
          C.det⁻¹ * ∑ i : Fin n,
            ((x i - sampleMeanVec x).ofLp ⬝ᵥ (C.adjugate *ᵥ (x i - sampleMeanVec x).ofLp)) *
              (x i - sampleMeanVec x).ofLp 0 := by
        rw [Ring.inverse_eq_inv, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hpull] at hsum0
      exact (mul_eq_zero.mp hsum0).resolve_left (inv_ne_zero hdet_ne)
  let φ := MvPolynomial.eval (Function.uncurry fun (i : Fin n) (r : Fin 2) ↦ (x i).ofLp r)
  have hxc_ev (i : Fin n) (r : Fin 2) :
      φ (xcPoly 2 n i r) = (n : ℝ) * ((x i).ofLp r - (sampleMeanVec x).ofLp r) :=
    eval_xcPoly hn_pos x i r
  have hadj_ev : ((covNumPoly 2 n).adjugate).map φ = (n : ℝ) ^ 3 • C.adjugate := by
    have hm := φ.map_adjugate (covNumPoly 2 n)
    change ((covNumPoly 2 n).adjugate).map φ = ((covNumPoly 2 n).map φ).adjugate at hm
    rw [hm, eval_covNumPoly hn_pos x, show sampleCovMatrix x = C from rfl]
    ext r s; fin_cases r <;> fin_cases s <;> simp [Matrix.adjugate_fin_two]
  have hev_eq : φ (thirdNumPoly0 n) =
      (n : ℝ) ^ 6 * ∑ i : Fin n,
        ((x i - sampleMeanVec x).ofLp ⬝ᵥ (C.adjugate *ᵥ (x i - sampleMeanVec x).ofLp)) *
          (x i - sampleMeanVec x).ofLp 0 := by
    dsimp only [thirdNumPoly0]
    simp only [map_sum, map_mul, hxc_ev]
    have hadj_entry (r s : Fin 2) : φ ((covNumPoly 2 n).adjugate r s) =
        (n : ℝ) ^ 3 * C.adjugate r s := by
      change (((covNumPoly 2 n).adjugate).map φ) r s = _
      rw [hadj_ev, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hadj_entry]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [dotProduct, Matrix.mulVec, PiLp.sub_apply, Fin.sum_univ_two]
    ring
  exact hP_ne (by rw [hev_eq, hsum_adj0, mul_zero])

/-- **Joint hypothesis non-vacuity witness for `whitening_shortcut_asymptotic_var` and
`whitening_shortcut_asymptotic_var_vec`**: instantiates all hypotheses of
`\label{theo:shortcut}` on `p = 2` using `unitThirdMomentEstimator` and `iidMixtureMeasure`. -/
theorem whitening_shortcut_nonvacuity :
    let μ₁ : EuclideanSpace ℝ (Fin 2) := 0
    let μ₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let S : Matrix (Fin 2) (Fin 2) ℝ := 1
    let h := μ₂ - μ₁
    let β := mixtureBeta (3 / 4) (1 / 4)
    let τ := mahalanobisTau h S
    let m := (posDefInvSqrt S).toEuclideanLin h
    let θ := discriminantDir h S
    let μ_z := gaussianLocationMixture (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
    let P := iidMixtureMeasure (3 / 4) (1 / 4) (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1
    let X : ℕ → (ℕ → EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℝ (Fin 2) :=
      fun k ω ↦ (covSqrt S).toEuclideanLin (ω k) + ((3 / 4 : ℝ) • μ₁ + (1 / 4 : ℝ) • μ₂)
    have : IsProbabilityMeasure P :=
      isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
    ∃ C : ℝ, 0 < C ∧
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n •
          (‖whiteningEstimator unitThirdMomentEstimator (fun i : Fin n ↦ X i.1 ω)‖⁻¹ •
              whiteningEstimator unitThirdMomentEstimator (fun i : Fin n ↦ X i.1 ω) -
            ‖θ‖⁻¹ • θ))
        atTop id (fun _ : ℕ ↦ P)
        (multivariateGaussian 0
          ((C * (τ / ‖θ‖ ^ 2)) • (orthComplProjMatrix θ * S⁻¹ * orthComplProjMatrix θ))) ∧
      ∀ t : EuclideanSpace ℝ (Fin 2), ‖t‖ = 1 → ⟪m, t⟫ = 0 →
        TendstoInDistribution
          (fun (n : ℕ) ω ↦
            -(1 + Real.sqrt (1 + β * τ))⁻¹ *
              ((fun ij : Fin 2 × Fin 2 ↦ (‖m‖⁻¹ • m).ofLp ij.1 * t.ofLp ij.2) ⬝ᵥ
                (Real.sqrt n •
                  (sampleCovMatrix (fun i : Fin n ↦ ω i.1) - popCovMatrix μ_z)).vec) +
            Real.sqrt (1 + β * τ) *
              ⟪t, Real.sqrt n •
                (unitThirdMomentEstimator (whitenSample (fun i : Fin n ↦ ω i.1)) - ‖m‖⁻¹ • m)⟫)
          atTop id (fun _ : ℕ ↦ P) (gaussianReal 0 (Real.toNNReal C)) := by
  intro μ₁ μ₂ S h β τ m θ μ_z P X hP
  have hz : IsIIDGaussianLocationMixture P (3 / 4) (1 / 4)
      (-(1 / 4 : ℝ) • m) ((3 / 4 : ℝ) • m) 1 (fun k ω ↦ ω k) :=
    isIIDGaussianLocationMixture_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
  have hμ : μ₁ ≠ μ₂ := fun hEq ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hEq; simp [μ₁, μ₂] at this
  have hinv1 : posDefInvSqrt S = 1 := posDefInvSqrt_one
  have hm : m ≠ 0 := by
    have hm_eq : m = h := by
      dsimp only [m]; rw [hinv1]; ext i; rw [toEuclideanLin_ofLp_sw, Matrix.one_mulVec]
    exact hm_eq ▸ sub_ne_zero.mpr hμ.symm
  have hu_norm : ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
      ‖unitThirdMomentEstimator (whitenSample (fun i : Fin n ↦ ω i.1))‖ = 1 := by
    refine (eventually_ge_atTop 4).mono fun n hn ↦ ?_
    filter_upwards [sampleThirdMomentVec_whitenSample_ne_zero_ae hn (by norm_num) (by norm_num)
      (by norm_num) _ _ Matrix.PosDef.one hz] with ω hne
    change ‖‖sampleThirdMomentVec (whitenSample (fun i : Fin n ↦ ω i.1))‖⁻¹ •
      sampleThirdMomentVec (whitenSample (fun i : Fin n ↦ ω i.1))‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
  obtain ⟨hrhat, Λ_z, hΛ_psd, hlim_z⟩ :=
    unitThirdMomentEstimator_std_clt (α₁ := 3 / 4) (α₂ := 1 / 4) (by norm_num) (by norm_num)
      (by norm_num) hm hz
  obtain ⟨C, hC_pos, hX_lim, hT_lim⟩ :=
    whitening_shortcut_asymptotic_var_vec (p := 2) (α₁ := 3 / 4) (α₂ := 1 / 4)
      (uhat := fun n ↦ @unitThirdMomentEstimator 2 n) (by norm_num) (by norm_num) (by norm_num) hμ
      Matrix.PosDef.one (fun _ ↦ measurable_unitThirdMomentEstimator) hz hu_norm
      (fun _ ↦ unitThirdMomentEstimator_isSampleOrthEquivariant) hΛ_psd hlim_z hrhat
  exact ⟨C, hC_pos, hX_lim, hT_lim⟩

end ShortcutNonVacuity

/-! ### 2. Concrete Product-Measure Witnesses for Erratum #2 (TOBI) & Erratum #3 (3-JADE) -/

section TobiAndJadeWitnesses

/-- **Erratum #2 concrete disproof (`p = 2, n = 3`)**: on `iidMixtureMeasure` with
`α₁ = 3/4, α₂ = 1/4, μ₁ = 0, μ₂ = (1, 0)ᵀ, S = I₂`, there exists an invertible `2 × 2` matrix `A`
for which sample TOBI fails almost-sure affine equivariance at sample size `n = 3`. -/
theorem not_tobiSampleEstimator_ae_affineEquivariant_p2_n3 :
    let P := iidMixtureMeasure (3 / 4) (1 / 4)
      (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 1
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsUnit A ∧
      ¬ ∀ᵐ ω ∂P, ∃ s ∈ ({-1, 1} : Set ℝ),
        tobiSampleEstimator (fun i : Fin (2 + 1) ↦ Aᵀ.toEuclideanLin (ω i.1)) =
          s • A⁻¹.toEuclideanLin (tobiSampleEstimator (fun i : Fin (2 + 1) ↦ ω i.1)) := by
  intro P
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
  have hz : IsIIDGaussianLocationMixture P (3 / 4) (1 / 4)
      (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 1 (fun k ω ↦ ω k) :=
    isIIDGaussianLocationMixture_iidMixtureMeasure (α₁ := 3 / 4) (α₂ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num)
      (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 1
  obtain ⟨A, hA, hnot⟩ :=
    tobiSampleEstimator_not_ae_affineEquivariant_of_succ (p := 2) (α₁ := 3 / 4) (α₂ := 1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (0 : EuclideanSpace ℝ (Fin 2))
      (WithLp.toLp 2 ![1, 0]) Matrix.PosDef.one (by omega) hz
  exact ⟨A, hA, hnot⟩

/-- **Erratum #2 joint non-vacuity witness (`p = 2, n = 4`)**: on `iidMixtureMeasure` with
`p = 2, n = 4 ≥ p + 2`, `tobiSampleEstimator` satisfies almost-sure affine equivariance for every
invertible `A` and shift `b`. -/
theorem tobiSampleEstimator_ae_affineEquivariant_p2_n4
    {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : IsUnit A) (b : EuclideanSpace ℝ (Fin 2)) :
    let P := iidMixtureMeasure (3 / 4) (1 / 4)
      (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 1
    ∀ᵐ ω ∂P, ∃ s ∈ ({-1, 1} : Set ℝ),
      tobiSampleEstimator (fun i : Fin 4 ↦ Aᵀ.toEuclideanLin (ω i.1) + b) =
        s • A⁻¹.toEuclideanLin (tobiSampleEstimator (fun i : Fin 4 ↦ ω i.1)) := by
  dsimp only
  let P := iidMixtureMeasure (3 / 4) (1 / 4)
    (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 1
  have : IsProbabilityMeasure P :=
    isProbabilityMeasure_iidMixtureMeasure (by norm_num) (by norm_num) (by norm_num) _ _ 1
  have hz := isIIDGaussianLocationMixture_iidMixtureMeasure (α₁ := 3 / 4) (α₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num)
    (0 : EuclideanSpace ℝ (Fin 2)) (WithLp.toLp 2 ![1, 0]) 1
  exact tobiSampleEstimator_affineEquivariant_ae (p := 2) (n := 4) (α₁ := 3 / 4) (α₂ := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) _ _ Matrix.PosDef.one
    (Or.inr (Or.inr ⟨by omega, by omega⟩)) hz hA b

/-- **Erratum #3 concrete joint non-vacuity witness (`p = 2, n = 3`)**: exhibits an explicit
3-point sample in `ℝ²` with positive-definite sample covariance, a nonzero 3-JADE estimator `θ₀`
belonging to `IsSampleJadeEstimator x`, and set-valued affine equivariance under every invertible
`A` and shift `b`. -/
theorem sampleJadeEstimator_affineEquivariant_nonvacuity :
    ∃ (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) (θ₀ : EuclideanSpace ℝ (Fin 2)),
      (sampleCovMatrix x).PosDef ∧ θ₀ ≠ 0 ∧ IsSampleJadeEstimator x θ₀ ∧
        ∀ (A : Matrix (Fin 2) (Fin 2) ℝ), IsUnit A → ∀ (b : EuclideanSpace ℝ (Fin 2)),
          IsSampleJadeEstimator (fun i ↦ Aᵀ.toEuclideanLin (x i) + b)
            (A⁻¹.toEuclideanLin θ₀) := by
  let x : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-1, 1], WithLp.toLp 2 ![0, -1]]
  have hmean0 : sampleMeanVec x = 0 := by
    apply WithLp.ofLp_injective 2
    ext r
    fin_cases r <;> simp [sampleMeanVec_apply, Fin.sum_univ_three, x]
  have hC : (sampleCovMatrix x).PosDef := by
    have hsymm : (sampleCovMatrix x).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_sampleCovMatrix x)
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun v hv ↦ ?_
    have hcov_eq : sampleCovMatrix x = Matrix.of ![![(2 / 3 : ℝ), -1 / 3], ![-1 / 3, 2 / 3]] := by
      ext r s
      simp only [sampleCovMatrix_def, hmean0, sub_zero, Matrix.smul_apply, Fin.sum_univ_three,
        smul_eq_mul, x]
      fin_cases r <;> fin_cases s <;> simp <;> norm_num
    have hq : star v ⬝ᵥ ((sampleCovMatrix x) *ᵥ v) =
        (2 / 3 : ℝ) * ((v 0 - v 1 / 2) ^ 2 + (3 / 4 : ℝ) * v 1 ^ 2) := by
      rw [hcov_eq]
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rw [hq]
    by_contra! hle
    have hv1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0 - v 1 / 2), sq_nonneg (v 1)]
    have hv0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0)]
    exact hv (funext fun r ↦ by fin_cases r <;> assumption)
  let u₀ : EuclideanSpace ℝ (Fin 2) := measurableUnitSphereMaximizer
    (fun _ : Unit ↦ jadeObjective (sampleThirdMomentSliceMatrix (whitenSample x))) ()
  have hu_max : IsJadeUnitMaximizer (sampleThirdMomentSliceMatrix (whitenSample x)) u₀ := by
    have h0 := isUnitSphereMaximizer_measurableUnitSphereMaximizer
      (fun _ : Unit ↦ continuous_jadeObjective
        (sampleThirdMomentSliceMatrix (whitenSample x))) ()
    obtain ⟨hu_norm, hu_le⟩ := (isUnitSphereMaximizer_iff _ _).mp h0
    exact (isJadeUnitMaximizer_iff _ _).mpr ⟨hu_norm, hu_le⟩
  let θ₀ : EuclideanSpace ℝ (Fin 2) := (posDefInvSqrt (sampleCovMatrix x)).toEuclideanLin u₀
  have hθ₀_ne : θ₀ ≠ 0 := by
    intro h0
    have hmul : posDefInvSqrt (sampleCovMatrix x) *ᵥ u₀.ofLp = 0 := congrArg WithLp.ofLp h0
    have hu0 : u₀.ofLp = 0 := by
      calc u₀.ofLp = (covSqrt (sampleCovMatrix x) * posDefInvSqrt (sampleCovMatrix x)) *ᵥ u₀.ofLp :=
            by rw [hC.covSqrt_mul_posDefInvSqrt, Matrix.one_mulVec]
        _ = covSqrt (sampleCovMatrix x) *ᵥ (posDefInvSqrt (sampleCovMatrix x) *ᵥ u₀.ofLp) :=
            (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hmul, Matrix.mulVec_zero]
    have hu_norm := ((isJadeUnitMaximizer_iff _ _).mp hu_max).1
    have hu0' : u₀ = 0 := WithLp.ofLp_injective 2 hu0
    rw [hu0', norm_zero] at hu_norm
    norm_num at hu_norm
  have hJ₀ : IsSampleJadeEstimator x θ₀ := (isSampleJadeEstimator_def x θ₀).mpr ⟨u₀, hu_max, rfl⟩
  refine ⟨x, θ₀, hC, hθ₀_ne, hJ₀, fun A hA b ↦ ?_⟩
  exact (isSampleJadeEstimator_affineEquivariant x hC hA b (A⁻¹.toEuclideanLin θ₀)).mpr
    ⟨θ₀, hJ₀, rfl⟩

end TobiAndJadeWitnesses

/-! ### 3. Section 7 Simulation Diagnostics: MSI & Orthogonal Projections -/

section SimulationDiagnostics

/-- **Maximal similarity index (`\label{sec:simu}`, `main.tex` line 630)**: absolute inner product
$|\langle \|\boldsymbol{\theta}\|^{-1}\boldsymbol{\theta},\,
\|\hat{\boldsymbol{\theta}}\|^{-1}\hat{\boldsymbol{\theta}}\rangle| \in [0, 1]$ between the
normalized true and estimated discriminant directions. -/
@[expose] noncomputable def maximalSimilarityIndex {p : ℕ}
    (θ θhat : EuclideanSpace ℝ (Fin p)) : ℝ :=
  |⟪‖θ‖⁻¹ • θ, ‖θhat‖⁻¹ • θhat⟫|

/-- Definitional unfolding of `maximalSimilarityIndex`. -/
theorem maximalSimilarityIndex_def {p : ℕ} (θ θhat : EuclideanSpace ℝ (Fin p)) :
    maximalSimilarityIndex θ θhat = |⟪‖θ‖⁻¹ • θ, ‖θhat‖⁻¹ • θhat⟫| := rfl

/-- `maximalSimilarityIndex` always takes values in `[0, 1]` (`main.tex` line 630). -/
theorem maximalSimilarityIndex_mem_Icc {p : ℕ} (θ θhat : EuclideanSpace ℝ (Fin p)) :
    maximalSimilarityIndex θ θhat ∈ Set.Icc (0 : ℝ) 1 := by
  have hnorm_le (v : EuclideanSpace ℝ (Fin p)) : ‖‖v‖⁻¹ • v‖ ≤ 1 := by
    by_cases hv : v = 0
    · simp [hv]
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  refine ⟨abs_nonneg _, ?_⟩
  rw [maximalSimilarityIndex_def]
  calc |⟪‖θ‖⁻¹ • θ, ‖θhat‖⁻¹ • θhat⟫|
      ≤ ‖‖θ‖⁻¹ • θ‖ * ‖‖θhat‖⁻¹ • θhat‖ := abs_real_inner_le_norm _ _
    _ ≤ 1 * 1 := mul_le_mul (hnorm_le θ) (hnorm_le θhat) (norm_nonneg _) zero_le_one
    _ = 1 := mul_one 1

/-- Nonzero scalar and sign invariance of `maximalSimilarityIndex` (`main.tex` line 630), together
with `maximalSimilarityIndex θ θ = 1` for `θ ≠ 0`. -/
theorem maximalSimilarityIndex_smul_right {p : ℕ} (θ θhat : EuclideanSpace ℝ (Fin p))
    {c : ℝ} (hc : c ≠ 0) :
    maximalSimilarityIndex θ (c • θhat) = maximalSimilarityIndex θ θhat ∧
      (θ ≠ 0 → maximalSimilarityIndex θ θ = 1) := by
  constructor
  · rw [maximalSimilarityIndex_def, maximalSimilarityIndex_def, norm_smul, Real.norm_eq_abs,
      mul_inv, smul_smul, inner_smul_right, inner_smul_right, abs_mul, abs_mul, abs_mul, abs_inv,
      abs_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg θhat))]
    have hc_cancel : |c|⁻¹ * (‖θhat‖⁻¹ * |c|) = ‖θhat‖⁻¹ := by
      rw [← mul_assoc, mul_comm |c|⁻¹, mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), mul_one]
    rw [mul_assoc |c|⁻¹, hc_cancel, abs_mul, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg θhat))]
  · intro hθ
    rw [maximalSimilarityIndex_def, real_inner_self_eq_norm_sq, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg θ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ)]
    norm_num

/-- Consistency transfer to `maximalSimilarityIndex`: if `‖θhat_n‖⁻¹ • θhat_n - ‖θ‖⁻¹ • θ = o_P(1)`
with `θ ≠ 0`, then `maximalSimilarityIndex θ θhat_n - 1 = o_P(1)`. -/
theorem maximalSimilarityIndex_sub_one_isLittleOInProb {p : ℕ}
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsFiniteMeasure (P n)]
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ≠ 0)
    {θhat : (n : ℕ) → Ω n → EuclideanSpace ℝ (Fin p)}
    (ho : IsLittleOInProb P (fun n ω ↦ ‖θhat n ω‖⁻¹ • θhat n ω - ‖θ‖⁻¹ • θ)) :
    IsLittleOInProb P (fun n ω ↦ maximalSimilarityIndex θ (θhat n ω) - 1) := by
  have hu : ‖‖θ‖⁻¹ • θ‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg θ)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hθ)]
  refine (isLittleOInProb_norm_iff.mpr ho).of_norm_le zero_le_one
    (Eventually.of_forall fun n ω ↦ ?_)
  rw [one_mul, Real.norm_eq_abs, Real.norm_of_nonneg (norm_nonneg _)]
  have h1 : ⟪‖θ‖⁻¹ • θ, ‖θhat n ω‖⁻¹ • θhat n ω⟫ - 1 =
      ⟪‖θ‖⁻¹ • θ, ‖θhat n ω‖⁻¹ • θhat n ω - ‖θ‖⁻¹ • θ⟫ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hu, one_pow]
  have hcs : |⟪‖θ‖⁻¹ • θ, ‖θhat n ω‖⁻¹ • θhat n ω⟫ - 1| ≤
      ‖‖θhat n ω‖⁻¹ • θhat n ω - ‖θ‖⁻¹ • θ‖ := by
    rw [h1]
    simpa only [hu, one_mul] using
      abs_real_inner_le_norm (‖θ‖⁻¹ • θ) (‖θhat n ω‖⁻¹ • θhat n ω - ‖θ‖⁻¹ • θ)
  have hm := maximalSimilarityIndex_mem_Icc θ (θhat n ω)
  rw [maximalSimilarityIndex_def] at hm ⊢
  cases abs_cases ⟪‖θ‖⁻¹ • θ, ‖θhat n ω‖⁻¹ • θhat n ω⟫ <;> cases abs_cases
    (⟪‖θ‖⁻¹ • θ, ‖θhat n ω‖⁻¹ • θhat n ω⟫ - 1) <;> cases abs_cases
      (|⟪‖θ‖⁻¹ • θ, ‖θhat n ω‖⁻¹ • θhat n ω⟫| - 1) <;> linarith

/-- **Finite-sample reflection symmetry, exact unbiasedness, and uncentered $\mathcal{N}(0, C)$
limit of orthogonal projections (`\label{sec:simu}`, `main.tex` lines 624–627)**: under the
standardized centered mixture ($\boldsymbol{\Sigma} = \mathbf{I}_p$, $\mathrm{E}[\mathbf{z}] =
\mathbf{0}$), for any measurable sample affine equivariant estimator $\hat{\boldsymbol{\theta}}$
and any unit vector $\mathbf{t} \perp \mathbf{m}$, the projection
$Y_n := \mathbf{t}^\top \hat{\boldsymbol{\theta}}(\mathbf{z}_i) /
\|\hat{\boldsymbol{\theta}}(\mathbf{z}_i)\|$ satisfies $Y_n \stackrel{d}{=} -Y_n$ and
$\mathrm{E}[Y_n] = 0$ for every $n \in \mathbb{N}$, and when $\hat{\boldsymbol{\theta}}$ admits a
$\sqrt{n}$-Gaussian limit ($H > 0$), $\sqrt{n} Y_n \rightsquigarrow \mathcal{N}(0, C)$ for $C > 0$.
-/
theorem orth_proj_normalized_ae_symm_and_clt {p : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {α₁ α₂ : ℝ} (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (hsum : α₁ + α₂ = 1) {m : EuclideanSpace ℝ (Fin p)} (hm : m ≠ 0)
    {θhat : (n : ℕ) → (Fin n → EuclideanSpace ℝ (Fin p)) → EuclideanSpace ℝ (Fin p)}
    (hθhat_meas : ∀ n, Measurable (θhat n))
    (hae : ∀ n, IsSampleAffineEquivariant (θhat n))
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hz : IsIIDGaussianLocationMixture P α₁ α₂ (-α₂ • m) (α₁ • m) 1 z)
    {t : EuclideanSpace ℝ (Fin p)} (ht : ‖t‖ = 1) (hmt : ⟪m, t⟫ = 0) :
    (∀ n : ℕ,
      P.map (fun ω ↦ -⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ •
          θhat n (fun i : Fin n ↦ z i.1 ω)⟫) =
        P.map (fun ω ↦ ⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ •
          θhat n (fun i : Fin n ↦ z i.1 ω)⟫) ∧
      Integrable
        (fun ω ↦ ⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ •
          θhat n (fun i : Fin n ↦ z i.1 ω)⟫) P ∧
      ∫ ω, ⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω)⟫ ∂P = 0) ∧
    (∀ {H : ℝ}, 0 < H → ∀ {Λ_z : Matrix (Fin p) (Fin p) ℝ}, Λ_z.PosSemidef →
      TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n • (θhat n (fun i : Fin n ↦ z i.1 ω) - H • m))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) →
      ∃ C : ℝ, 0 < C ∧
        TendstoInDistribution
          (fun (n : ℕ) ω ↦ Real.sqrt n *
            ⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω)⟫)
          atTop id (fun _ : ℕ ↦ P) (gaussianReal 0 (Real.toNNReal C))) := by
  obtain ⟨_, hz_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz
  constructor
  · intro n
    let O : Matrix (Fin p) (Fin p) ℝ :=
      (1 : Matrix (Fin p) (Fin p) ℝ) - (2 : ℝ) • Matrix.vecMulVec t.ofLp t.ofLp
    have htt : t.ofLp ⬝ᵥ t.ofLp = 1 := by
      rw [← inner_eq_dotProduct_sw, real_inner_self_eq_norm_sq, ht, one_pow]
    have hO_symm : Oᵀ = O := by
      dsimp only [O]; rw [transpose_sub, transpose_one, transpose_smul, transpose_vecMulVec]
    have hO_orth : O ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff', hO_symm]
      dsimp only [O]
      have hvv : Matrix.vecMulVec t.ofLp t.ofLp * Matrix.vecMulVec t.ofLp t.ofLp =
          Matrix.vecMulVec t.ofLp t.ofLp := by
        ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
        calc ∑ k : Fin p, t.ofLp i * t.ofLp k * (t.ofLp k * t.ofLp j)
            = (t.ofLp i * t.ofLp j) * (t.ofLp ⬝ᵥ t.ofLp) := by
                rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ = t.ofLp i * t.ofLp j := by rw [htt, mul_one]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hvv]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hOm : O *ᵥ m.ofLp = m.ofLp := by
      have htm : t.ofLp ⬝ᵥ m.ofLp = 0 := by rw [← inner_eq_dotProduct_sw, real_inner_comm, hmt]
      dsimp only [O]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        htm, op_smul_eq_smul, zero_smul, smul_zero, sub_zero]
    have hOt : O.toEuclideanLin t = -t := by
      ext i; rw [toEuclideanLin_ofLp_sw]
      dsimp only [O]
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
        htt, op_smul_eq_smul, one_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    have hz' := hz.map_orthogonal_stabilizer hO_orth hOm
    obtain ⟨_, hz'_law⟩ := (isIIDGaussianLocationMixture_iff _ _ _ _ _ _ _).mp hz'
    have hO_unit : IsUnit O := (Matrix.isUnit_iff_isUnit_det O).mpr
      (IsUnit.of_mul_eq_one (Oᵀ.det) (by
        rw [← Matrix.det_mul, (Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mp hO_orth,
          Matrix.det_one]))
    have hOt_unit : IsUnit Oᵀ := hO_symm ▸ hO_unit
    have hOt_inv : (Oᵀ)⁻¹ = O :=
      inv_eq_right_inv ((Matrix.mem_orthogonalGroup_iff' (Fin p) ℝ).mp hO_orth)
    let g : (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ :=
      fun y ↦ ⟪t, ‖θhat n y‖⁻¹ • θhat n y⟫
    have hg_meas : Measurable g :=
      (continuous_const.inner continuous_id).measurable.comp
        (((continuous_norm.measurable.comp (hθhat_meas n)).inv).smul (hθhat_meas n))
    have hg_rot (y : Fin n → EuclideanSpace ℝ (Fin p)) :
        g (fun i ↦ O.toEuclideanLin (y i)) = -g y := by
      have hae_O : θhat n (fun i ↦ O.toEuclideanLin (y i)) = O.toEuclideanLin (θhat n y) := by
        have h0 := hae n y Oᵀ hOt_unit 0
        simpa only [transpose_transpose, add_zero, hOt_inv] using h0
      dsimp only [g]
      rw [hae_O, norm_orthogonal_sw hO_orth, ← map_smul, real_inner_comm,
        inner_toEuclideanLin_left, hO_symm, hOt, inner_neg_right, real_inner_comm]
    have hs_meas : AEMeasurable (fun ω (i : Fin n) ↦ z i.1 ω) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz_law i.1).aemeasurable
    have hsO_meas : AEMeasurable (fun ω (i : Fin n) ↦ O.toEuclideanLin (z i.1 ω)) P :=
      aemeasurable_pi_iff.mpr fun i ↦ (hz'_law i.1).aemeasurable
    have hmap_symm : P.map (fun ω ↦ -g (fun i : Fin n ↦ z i.1 ω)) =
        P.map (fun ω ↦ g (fun i : Fin n ↦ z i.1 ω)) := by
      have hlhs : (fun ω ↦ -g (fun i : Fin n ↦ z i.1 ω)) =
          g ∘ (fun ω (i : Fin n) ↦ O.toEuclideanLin (z i.1 ω)) :=
        funext fun ω ↦ (hg_rot _).symm
      rw [hlhs, ← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hsO_meas,
        hz'.map_fin_eq hα₁ hα₂ hsum hz n,
        AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hs_meas]
      rfl
    have hint : Integrable (fun ω ↦ g (fun i : Fin n ↦ z i.1 ω)) P := by
      refine Integrable.of_bound (hg_meas.comp_aemeasurable hs_meas).aestronglyMeasurable 1
        (.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; dsimp only [g]
      have hn1 :
          ‖‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω)‖ ≤ 1 := by
        by_cases h0 : θhat n (fun i : Fin n ↦ z i.1 ω) = 0
        · simp [h0]
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]
      calc |⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω)⟫|
          ≤ ‖t‖ * ‖‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ 1 := by rw [ht, one_mul]; exact hn1
    refine ⟨hmap_symm, hint, ?_⟩
    have heq_int : ∫ ω, -g (fun i : Fin n ↦ z i.1 ω) ∂P =
        ∫ ω, g (fun i : Fin n ↦ z i.1 ω) ∂P := by
      have h1 := integral_map (hg_meas.neg.comp_aemeasurable hs_meas)
        measurable_id.aestronglyMeasurable
      have h2 := integral_map (hg_meas.comp_aemeasurable hs_meas)
        measurable_id.aestronglyMeasurable
      change ∫ (y : ℝ), id y ∂(P.map (fun ω ↦ -g (fun i : Fin n ↦ z i.1 ω))) = _ at h1
      rw [hmap_symm] at h1
      exact h1.symm.trans h2
    rw [integral_neg] at heq_int
    linarith
  · intro H hH Λ_z hΛ_z hlim_z
    have hμ : (0 : EuclideanSpace ℝ (Fin p)) ≠ m := hm.symm
    have hinv1 : posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ) = 1 := posDefInvSqrt_one
    have hm1 : (posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (m - 0) = m := by
      rw [sub_zero, hinv1]; ext i; rw [toEuclideanLin_ofLp_sw, Matrix.one_mulVec]
    have hz1 : IsIIDGaussianLocationMixture P α₁ α₂
        (-α₂ • ((posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (m - 0)))
        (α₁ • ((posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (m - 0))) 1 z := by
      rwa [hm1]
    have hlim1 : TendstoInDistribution
        (fun (n : ℕ) ω ↦ Real.sqrt n • (θhat n (fun i : Fin n ↦ z i.1 ω) -
          H • ((posDefInvSqrt (1 : Matrix (Fin p) (Fin p) ℝ)).toEuclideanLin (m - 0))))
        atTop id (fun _ : ℕ ↦ P) (multivariateGaussian 0 Λ_z) := by
      rwa [hm1]
    obtain ⟨C, hC_pos, hC_t, _⟩ := limiting_cov_form_of_affineEquivariant hα₁ hα₂ hsum hμ
      Matrix.PosDef.one hθhat_meas hae hz1 hH hΛ_z hlim1
    refine ⟨C, hC_pos, ?_⟩
    have ht_lim := hC_t t ht (by rwa [hm1])
    rw [hm1] at ht_lim
    have hseq : (fun (n : ℕ) ω ↦ ⟪t, Real.sqrt n •
          (‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω) -
            ‖m‖⁻¹ • m)⟫) =
        fun (n : ℕ) ω ↦ Real.sqrt n *
          ⟪t, ‖θhat n (fun i : Fin n ↦ z i.1 ω)‖⁻¹ • θhat n (fun i : Fin n ↦ z i.1 ω)⟫ := by
      ext n ω
      rw [inner_smul_right, inner_sub_right, inner_smul_right, inner_smul_right,
        real_inner_comm m t, hmt, mul_zero, sub_zero, ← inner_smul_right]
    rwa [hseq] at ht_lim

end SimulationDiagnostics

end Papers.arxiv_2508_02412
