module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwon Kim, Dongseok Lee, "Latent-Space
   Mean-Field Theory for Deep BitNet-like Training: Constrained Gradient Flows with Smooth
   Quantization and STE Limits", arXiv:2509.00133, https://arxiv.org/abs/2509.00133. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00133.DistributionalLimits
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Basic
public import TauCeti.MeasureTheory.OptimalTransport.ContinuityEquation.Endpoint
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space

import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Empirical Measures, Constrained Continuity Equations, and STE Singular Velocity Bounds

This module formalizes empirical weight measures, discrete-time Wasserstein equicontinuity,
coupled continuity equations, and density-weighted singular velocity bounds for Section 4.3
(`thm:stability_ste`) and Appendix A.1–A.4 (`eq:emp-measure`, `eq:cont-eq`, `thm:mf`) of
Dongwon Kim and Dongseok Lee, *Latent-Space Mean-Field Theory for Deep BitNet-like Training:
Constrained Gradient Flows with Smooth Quantization and STE Limits* (`arXiv:2509.00133v1`).

## Main declarations

* `rowEmpiricalMeasure`, `rowEmpiricalMeasureInterp`, `integral_rowEmpiricalMeasure`,
  `integral_rowMean_rowEmpiricalMeasure`: row-wise empirical probability measure
  `μ̂_n = n⁻¹ ∑_{i=1}^n δ_{w_i}`, piecewise-constant time interpolation `μ̂_n(t)`, and exact
  correspondence between the expected `rowMean` and the matrix-level `layerMean` (`eq:emp-measure`).
* `wassersteinEDist_rowEmpiricalMeasure_le_of_norm_le`,
  `wassersteinEDist_rowEmpiricalMeasureInterp_le`: coupling-based `p`-Wasserstein displacement
  estimate and discrete-time equicontinuity bound for empirical weight measures (`thm:mf`).
* `IsCoupledContinuityEquation`, `intervalIntegral_integral_test_eq_sub`: coupled system of
  distributional continuity equations built on `TauCeti.IsContinuityEquation` and its weak
  test-function formulation (`thm:mf` and `thm:stability_ste`). Genuine Dobrushin `W_1` stability
  and uniqueness under Assumption `ass:velocity-reg` are proved in `ContinuityUniqueness`, and
  compactness extraction and mean-field convergence are proved in `WassersteinCompactness`,
  `ParticleLimitIdentification`, and `MeanFieldConvergence`.
* `uniform_singular_velocity_bound`: uniform `ε`-independent velocity bound (`thm:stability_ste`
  Step 1, lines 739–744) under a uniform density bound on the pushforward measures
  `(rowZeroMeanCoord m j)_# μ^{(ℓ)}_ε`.

## Source correspondence

* Section 4.3 (`thm:stability_ste`, lines 655–936): `uniform_singular_velocity_bound`,
  `intervalIntegral_integral_test_eq_sub`.
* Appendix A.1–A.4 (`eq:emp-measure`, `eq:cont-eq`, `thm:mf`, lines 985–1172):
  `rowEmpiricalMeasure`, `rowEmpiricalMeasureInterp`, `integral_rowMean_rowEmpiricalMeasure`,
  `wassersteinEDist_rowEmpiricalMeasure_le_of_norm_le`,
  `wassersteinEDist_rowEmpiricalMeasureInterp_le`, `IsCoupledContinuityEquation`.

## Formalization Notes

* **Dependency on Lemma 4.3 in Theorem 4.1 (`thm:stability_ste`, `main.tex` lines 729–744,
  817–891) (`arXiv:2509.00133v1`)**: Step 1 of Theorem 4.1 applies Lemma 4.3 to obtain an
  `ε`-uniform bound on `∫ φ(w) β^{(ℓ)}_ε(w) sgn_ε'(P^{(ℓ)}(w)_{ij}) dμ^{(ℓ)}_ε(w, t)` without a
  density bound on `(P^{(ℓ)}(·)_{ij})_# μ^{(ℓ)}_ε(·, t)`. Under a uniform Lebesgue density bound
  `C_ρ` on the pushforward measure along `rowZeroMeanCoord m j`, the uniform bound `2 C_ρ C_φ C_β`
  holds (`uniform_singular_velocity_bound`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_00133

/-! ### Row-wise empirical measures and discrete-time equicontinuity (Appendix A.1, A.4) -/

/-- Row-wise empirical measure `μ̂_n = n⁻¹ ∑_{i=1}^n δ_{w_i}` on `EuclideanSpace ℝ (Fin m)`
(`eq:emp-measure`, line 998). -/
def rowEmpiricalMeasure {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (rowVec W i)

theorem rowEmpiricalMeasure_def {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    rowEmpiricalMeasure W = (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (rowVec W i) := rfl

/-- For nonempty row count `[NeZero n]`, `rowEmpiricalMeasure W` is a probability measure. -/
instance instIsProbabilityMeasureRowEmpiricalMeasure {n m : ℕ} [NeZero n]
    (W : Matrix (Fin n) (Fin m) ℝ) :
    IsProbabilityMeasure (rowEmpiricalMeasure W) where
  measure_univ := by
    have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
    simp [rowEmpiricalMeasure, ENNReal.inv_mul_cancel hn0 hntop]

/-- Integration against `rowEmpiricalMeasure W` equals the empirical average over rows. -/
theorem integral_rowEmpiricalMeasure {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ)
    (φ : EuclideanSpace ℝ (Fin m) → ℝ) :
    ∫ w, φ w ∂rowEmpiricalMeasure W = (n : ℝ)⁻¹ * ∑ i : Fin n, φ (rowVec W i) := by
  have hsum_int : ∀ s : Finset (Fin n),
      Integrable φ (∑ i ∈ s, Measure.dirac (rowVec W i)) ∧
      ∫ x, φ x ∂∑ i ∈ s, Measure.dirac (rowVec W i) = ∑ i ∈ s, φ (rowVec W i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        exact ⟨(integrable_dirac (by simp)).add_measure ih.1, by
          rw [integral_add_measure (integrable_dirac (by simp)) ih.1, integral_dirac, ih.2]⟩
  rw [rowEmpiricalMeasure_def, integral_smul_measure, (hsum_int Finset.univ).2]
  simp [ENNReal.toReal_inv]

/-- Expected `rowMean` under `rowEmpiricalMeasure W` equals the matrix-level `layerMean n m W`. -/
theorem integral_rowMean_rowEmpiricalMeasure {n m : ℕ} (W : Matrix (Fin n) (Fin m) ℝ) :
    ∫ w, rowMean m w ∂rowEmpiricalMeasure W = layerMean n m W := by
  rw [integral_rowEmpiricalMeasure, layerMean_eq_avg_rowMean]

/-- Piecewise-constant time interpolation `μ̂_n(t) = μ̂_n(⌊t / η⌋)` (`main.tex` line 1004). -/
def rowEmpiricalMeasureInterp {n m : ℕ} (W : ℕ → Matrix (Fin n) (Fin m) ℝ) (η t : ℝ) :
    Measure (EuclideanSpace ℝ (Fin m)) :=
  rowEmpiricalMeasure (W ⌊t / η⌋₊)

theorem rowEmpiricalMeasureInterp_def {n m : ℕ} (W : ℕ → Matrix (Fin n) (Fin m) ℝ) (η t : ℝ) :
    rowEmpiricalMeasureInterp W η t = rowEmpiricalMeasure (W ⌊t / η⌋₊) := rfl

/-- Coupling-based `p`-Wasserstein bound (`p ≠ 0`) between row empirical measures: if
`‖rowVec W i - rowVec W' i‖ ≤ C` for all `i : Fin n`, then
`W_p(μ̂(W), μ̂(W')) ≤ ENNReal.ofReal C`. -/
theorem wassersteinEDist_rowEmpiricalMeasure_le_of_norm_le {n m : ℕ} [NeZero n]
    {W W' : Matrix (Fin n) (Fin m) ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i : Fin n, ‖rowVec W i - rowVec W' i‖ ≤ C)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) :
    TauCeti.wassersteinEDist p (rowEmpiricalMeasure W) (rowEmpiricalMeasure W') ≤
      ENNReal.ofReal C := by
  let π : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)) :=
    (n : ℝ≥0∞)⁻¹ • ∑ i : Fin n, Measure.dirac (rowVec W i, rowVec W' i)
  have hsum : (∑ i : Fin n, Measure.dirac (rowVec W i, rowVec W' i)) =
      Measure.sum fun i : Fin n ↦ Measure.dirac (rowVec W i, rowVec W' i) :=
    (Measure.sum_fintype _).symm
  have hπ : TauCeti.IsCoupling π (rowEmpiricalMeasure W) (rowEmpiricalMeasure W') :=
    ⟨by
      dsimp [π]
      rw [Measure.fst, Measure.map_smul, hsum, Measure.map_sum measurable_fst.aemeasurable,
        Measure.sum_fintype, rowEmpiricalMeasure_def]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Measure.map_dirac' measurable_fst]
      · exact measurable_fst.aemeasurable,
    by
      dsimp [π]
      rw [Measure.snd, Measure.map_smul, hsum, Measure.map_sum measurable_snd.aemeasurable,
        Measure.sum_fintype, rowEmpiricalMeasure_def]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Measure.map_dirac' measurable_snd]
      · exact measurable_snd.aemeasurable⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hae : ∀ᵐ z ∂π, ‖edist z.1 z.2‖ₑ ≤ ‖ENNReal.ofReal C‖ₑ := by
    rw [ae_iff]
    dsimp [π]
    rw [smul_apply, hsum, Measure.sum_apply _ (by measurability), smul_eq_mul, mul_eq_zero,
      tsum_eq_zero_iff]
    right
    intro i
    have hle : edist (rowVec W i) (rowVec W' i) ≤ ENNReal.ofReal C := by
      simpa [edist_dist, dist_eq_norm] using ENNReal.ofReal_le_ofReal (hrow i)
    simp [hle]
  refine (TauCeti.wassersteinEDist_le hπ p).trans ?_
  refine (eLpNorm_mono_eNorm_ae (continuous_edist.comp_aestronglyMeasurable₂
    continuous_fst.aestronglyMeasurable continuous_snd.aestronglyMeasurable)
    (g := fun _ ↦ ENNReal.ofReal C) hae).trans ?_
  rw [eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero π)]
  simp

/-- Discrete-time equicontinuity estimate for interpolated empirical measures (`thm:mf`, lines
1107–1115): if each gradient-descent step moves every row by at most `η * M_grad`, then
`W_p(μ̂(t), μ̂(s)) ≤ ENNReal.ofReal (|⌊t / η⌋₊ - ⌊s / η⌋₊| * (η * M_grad))`. -/
theorem wassersteinEDist_rowEmpiricalMeasureInterp_le {n m : ℕ} [NeZero n]
    {W : ℕ → Matrix (Fin n) (Fin m) ℝ} {η Mgrad : ℝ} (hη : 0 ≤ η) (hM : 0 ≤ Mgrad)
    (hstep : ∀ k i, ‖rowVec (W (k + 1)) i - rowVec (W k) i‖ ≤ η * Mgrad)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (t s : ℝ) :
    TauCeti.wassersteinEDist p (rowEmpiricalMeasureInterp W η t)
      (rowEmpiricalMeasureInterp W η s) ≤
      ENNReal.ofReal (|((⌊t / η⌋₊ : ℝ) - (⌊s / η⌋₊ : ℝ))| * (η * Mgrad)) := by
  have hle : ∀ a b : ℕ, a ≤ b → ∀ i : Fin n,
      ‖rowVec (W b) i - rowVec (W a) i‖ ≤ ((b - a : ℕ) : ℝ) * (η * Mgrad) := by
    intro a b hab
    induction hab with
    | refl => intro i; simp
    | @step k hk ih =>
        intro i
        have hsub : rowVec (W (k + 1)) i - rowVec (W a) i =
            (rowVec (W (k + 1)) i - rowVec (W k) i) + (rowVec (W k) i - rowVec (W a) i) := by
          abel
        rw [hsub]
        have htri := (norm_add_le _ _).trans (add_le_add (hstep k i) (ih i))
        have hcast : (((k + 1 - a : ℕ) : ℝ)) = ((k - a : ℕ) : ℝ) + 1 := by
          rw [Nat.sub_add_comm hk, Nat.cast_add, Nat.cast_one]
        rw [hcast]
        linarith
  have hdist : ∀ i : Fin n,
      ‖rowVec (W ⌊t / η⌋₊) i - rowVec (W ⌊s / η⌋₊) i‖ ≤
        |((⌊t / η⌋₊ : ℝ) - (⌊s / η⌋₊ : ℝ))| * (η * Mgrad) := by
    intro i
    rcases le_total ⌊t / η⌋₊ ⌊s / η⌋₊ with h | h
    · have hcast : (⌊t / η⌋₊ : ℝ) ≤ (⌊s / η⌋₊ : ℝ) := Nat.cast_le.mpr h
      rw [norm_sub_rev, abs_of_nonpos (sub_nonpos.mpr hcast), neg_sub, ← Nat.cast_sub h]
      exact hle ⌊t / η⌋₊ ⌊s / η⌋₊ h i
    · have hcast : (⌊s / η⌋₊ : ℝ) ≤ (⌊t / η⌋₊ : ℝ) := Nat.cast_le.mpr h
      rw [abs_of_nonneg (sub_nonneg.mpr hcast), ← Nat.cast_sub h]
      exact hle ⌊s / η⌋₊ ⌊t / η⌋₊ h i
  exact wassersteinEDist_rowEmpiricalMeasure_le_of_norm_le
    (mul_nonneg (abs_nonneg _) (mul_nonneg hη hM)) hdist hp0

/-! ### Coupled continuity equations, weak formulation, and Grönwall uniqueness -/

/-- Coupled system of continuity equations `∂_t μ^{(ℓ)} + ∇ · (μ^{(ℓ)} v^{(ℓ)}) = 0` for
`ℓ = 1, …, L` on `(a, b)` (`eq:cont-eq`, line 1058), built directly on
`TauCeti.IsContinuityEquation`. -/
def IsCoupledContinuityEquation {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (μ : ∀ ℓ : Fin L, ℝ → Measure (EuclideanSpace ℝ (Fin (dims ℓ.castSucc))))
    (v : ∀ ℓ : Fin L, ℝ → EuclideanSpace ℝ (Fin (dims ℓ.castSucc)) →
      EuclideanSpace ℝ (Fin (dims ℓ.castSucc)))
    (a b : ℝ) : Prop :=
  ∀ ℓ : Fin L, TauCeti.IsContinuityEquation (μ ℓ) (v ℓ) a b

theorem isCoupledContinuityEquation_def {L : ℕ} {dims : Fin (L + 1) → ℕ}
    (μ : ∀ ℓ : Fin L, ℝ → Measure (EuclideanSpace ℝ (Fin (dims ℓ.castSucc))))
    (v : ∀ ℓ : Fin L, ℝ → EuclideanSpace ℝ (Fin (dims ℓ.castSucc)) →
      EuclideanSpace ℝ (Fin (dims ℓ.castSucc)))
    (a b : ℝ) :
    IsCoupledContinuityEquation μ v a b ↔
      ∀ ℓ : Fin L, TauCeti.IsContinuityEquation (μ ℓ) (v ℓ) a b := Iff.rfl

/-- Integral weak formulation (`thm:mf` line 1091 and `thm:stability_ste` line 922): along a
narrowly continuous curve of finite measures solving `IsCoupledContinuityEquation μ v a b`, for
every `C^1` spatial test function `φ` with bounded value and derivative and all `s, t ∈ [a, b]`,
`∫ w, φ w ∂(μ ℓ t) - ∫ w, φ w ∂(μ ℓ s) = ∫ r in s..t, ∫ w, fderiv ℝ φ w (v ℓ r w) ∂(μ ℓ r)`. -/
theorem intervalIntegral_integral_test_eq_sub {L : ℕ} {dims : Fin (L + 1) → ℕ}
    {μ : ∀ ℓ : Fin L, ℝ → FiniteMeasure (EuclideanSpace ℝ (Fin (dims ℓ.castSucc)))}
    {v : ∀ ℓ : Fin L, ℝ → EuclideanSpace ℝ (Fin (dims ℓ.castSucc)) →
      EuclideanSpace ℝ (Fin (dims ℓ.castSucc))}
    {a b : ℝ}
    (hcont : IsCoupledContinuityEquation (fun ℓ t ↦ (μ ℓ t : Measure _)) v a b)
    (hcurve : ∀ ℓ, ContinuousOn (μ ℓ) (Icc a b))
    (ℓ : Fin L) {φ : EuclideanSpace ℝ (Fin (dims ℓ.castSucc)) → ℝ}
    (hφ : ContDiff ℝ 1 φ) {M M' : ℝ} (hφM : ∀ w, ‖φ w‖ ≤ M) (hDφ : ∀ w, ‖fderiv ℝ φ w‖ ≤ M')
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    ∫ w, φ w ∂(μ ℓ t : Measure _) - ∫ w, φ w ∂(μ ℓ s : Measure _) =
      ∫ r in s..t, ∫ w, fderiv ℝ φ w (v ℓ r w) ∂(μ ℓ r : Measure _) := by
  let u : ℝ × EuclideanSpace ℝ (Fin (dims ℓ.castSucc)) → ℝ := fun q ↦ φ q.2
  have hu : ContDiff ℝ 1 u := hφ.comp contDiff_snd
  have huM : ∀ q, ‖u q‖ ≤ M := fun q ↦ hφM q.2
  have hsnd_norm : ‖ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin (dims ℓ.castSucc)))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ by
      simp [Prod.norm_def]
  have hDu : ∀ q, ‖fderiv ℝ u q‖ ≤ M' := fun q ↦ by
    have hfd : fderiv ℝ u q = (fderiv ℝ φ q.2).comp (ContinuousLinearMap.snd ℝ ℝ _) :=
      ((hφ.differentiable one_ne_zero q.2).hasFDerivAt.comp q hasFDerivAt_snd).fderiv
    rw [hfd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_left hsnd_norm (norm_nonneg _)).trans (by simpa using hDφ q.2))
  have hmain := (hcont ℓ).intervalIntegral_integral_fderiv_eq_sub (hcurve ℓ) hu huM hDu hs ht
  have hfd_apply : ∀ (r : ℝ) (w : EuclideanSpace ℝ (Fin (dims ℓ.castSucc))),
      fderiv ℝ u (r, w) (1, v ℓ r w) = fderiv ℝ φ w (v ℓ r w) := fun r w ↦ by
    have hfd : fderiv ℝ u (r, w) = (fderiv ℝ φ w).comp (ContinuousLinearMap.snd ℝ ℝ _) :=
      ((hφ.differentiable one_ne_zero w).hasFDerivAt.comp (r, w) hasFDerivAt_snd).fderiv
    simp [hfd]
  simp_rw [hfd_apply] at hmain
  exact hmain.symm

/-! ### Uniform singular velocity bound in the STE limit (Theorem 4.1 Step 1) -/

/-- Repaired Step 1 estimate for Theorem 4.1 (`thm:stability_ste`, lines 739–744): for any
`ε ∈ (0, 1]`, measure `μ` supported in `{w | vecMaxNorm w ≤ M_★}` whose pushforward
along `rowZeroMeanCoord m j` has Lebesgue density `ρ` bounded by `C_ρ`, and bounded measurable
coefficient `φ` with `|φ w| ≤ C_φ`, the singular integral
`|∫ w, φ w * β_ε(w) * sgn_ε'(rowZeroMeanCoord m j w) dμ(w)|` is uniformly bounded by
`2 * C_ρ * C_φ * √((2 * M_★)² + 1)` independently of `ε ∈ (0, 1]`. -/
theorem uniform_singular_velocity_bound {m : ℕ} [NeZero m] (j : Fin m)
    (μ : Measure (EuclideanSpace ℝ (Fin m)))
    {Mstar : ℝ} (hMstar : 0 ≤ Mstar)
    (hsupp : ∀ᵐ w ∂μ, vecMaxNorm w ≤ Mstar)
    {ρ : ℝ → ℝ} (hρm : Measurable ρ) {Cρ : ℝ} (hCρ : ∀ z, |ρ z| ≤ Cρ)
    (hdens : μ.map (rowZeroMeanCoord m j) = volume.withDensity fun z ↦ ENNReal.ofReal (ρ z))
    {φ : EuclideanSpace ℝ (Fin m) → ℝ} (hφm : AEStronglyMeasurable φ μ) {Cφ : ℝ}
    (hCφ : ∀ w, |φ w| ≤ Cφ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    |∫ w, (φ w * smoothL1Scale ε (matrixOfRows fun _ : Fin 1 ↦ w)) *
        smoothSignDeriv ε (rowZeroMeanCoord m j w) ∂μ| ≤
      2 * Cρ * (Cφ * √((2 * Mstar) ^ 2 + 1)) := by
  have hCφ0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0)
  let ψ : EuclideanSpace ℝ (Fin m) → ℝ :=
    {w | vecMaxNorm w ≤ Mstar}.indicator fun w ↦
      φ w * smoothL1Scale ε (matrixOfRows fun _ : Fin 1 ↦ w)
  have hβ_cont : Continuous fun w : EuclideanSpace ℝ (Fin m) ↦
      smoothL1Scale ε (matrixOfRows fun _ : Fin 1 ↦ w) := by
    have hcoord_cont : ∀ q : Fin m, Continuous fun w : EuclideanSpace ℝ (Fin m) ↦
        zeroMeanProj 1 m (matrixOfRows fun _ : Fin 1 ↦ w) 0 q := fun q ↦ by
      have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦
          zeroMeanProj 1 m (matrixOfRows fun _ : Fin 1 ↦ w) 0 q) =
          rowZeroMeanCoord m q := by
        ext w; simp [zeroMeanProj_apply, layerMean_apply, rowZeroMeanCoord_apply, rowMean_apply]
      rw [heq]; exact (rowZeroMeanCoord m q).continuous
    have hterm : ∀ q : Fin m, Continuous fun w : EuclideanSpace ℝ (Fin m) ↦
        smoothAbs ε (zeroMeanProj 1 m (matrixOfRows fun _ : Fin 1 ↦ w) 0 q) := fun q ↦
      (contDiff_smoothAbs hε0.ne').continuous.comp (hcoord_cont q)
    have heq : (fun w : EuclideanSpace ℝ (Fin m) ↦
        smoothL1Scale ε (matrixOfRows fun _ : Fin 1 ↦ w)) =
        fun w ↦ ((1 : ℝ) * (m : ℝ))⁻¹ *
          ∑ q : Fin m, smoothAbs ε (zeroMeanProj 1 m (matrixOfRows fun _ : Fin 1 ↦ w) 0 q) := by
      ext w; simp [smoothL1Scale_def]
    rw [heq]
    fun_prop
  have hψ_meas : AEStronglyMeasurable ψ μ := by
    refine AEStronglyMeasurable.indicator (hφm.mul hβ_cont.aestronglyMeasurable) ?_
    exact isClosed_le (lipschitzWith_vecMaxNorm m).continuous continuous_const |>.measurableSet
  have hψ_bd : ∀ w, |ψ w| ≤ Cφ * √((2 * Mstar) ^ 2 + 1) := fun w ↦ by
    dsimp [ψ, Set.indicator]
    split_ifs with hw
    · have hmat : maxEntryNorm (matrixOfRows fun _ : Fin 1 ↦ w) ≤ Mstar := by
        rw [maxEntryNorm_le_iff hMstar]; intro _ q
        exact (abs_apply_le_vecMaxNorm w q).trans hw
      have hβ1 : smoothL1Scale ε (matrixOfRows fun _ : Fin 1 ↦ w) ≤ √((2 * Mstar) ^ 2 + 1) :=
        (smoothL1Scale_le_of_maxEntryNorm_le ε hmat).trans
          (Real.sqrt_le_sqrt (by nlinarith))
      rw [abs_mul, abs_of_nonneg (smoothL1Scale_nonneg ε _)]
      exact mul_le_mul (hCφ w) hβ1 (smoothL1Scale_nonneg ε _) hCφ0
    · simp only [abs_zero]
      positivity
  have hae_eq :
      (fun w ↦ (φ w * smoothL1Scale ε (matrixOfRows fun _ : Fin 1 ↦ w)) *
        smoothSignDeriv ε (rowZeroMeanCoord m j w)) =ᵐ[μ]
      fun w ↦ ψ w * smoothSignDeriv ε (rowZeroMeanCoord m j w) := by
    filter_upwards [hsupp] with w hw
    simp [ψ, hw]
  rw [integral_congr_ae hae_eq]
  exact abs_integral_rowZeroMeanCoord_smoothSignDeriv_le j μ hρm hCρ hdens hψ_meas hψ_bd hε0

end Papers.arxiv_2509_00133
