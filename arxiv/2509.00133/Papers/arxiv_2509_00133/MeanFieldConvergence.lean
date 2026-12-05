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

public import Papers.arxiv_2509_00133.ParticleLimitIdentification

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.DiracProba
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.WeakConvergence

/-!
# Mean-Field Convergence and Non-Vacuity Witnesses

This module proves the full mean-field limit theorem (Theorem A.1, `thm:mf`, `main.tex:1084-1172`)
of Dongwon Kim and Dongseok Lee, *Latent-Space Mean-Field Theory for Deep BitNet-like Training:
Constrained Gradient Flows with Smooth Quantization and STE Limits* (`arXiv:2509.00133v1`), together
with its layer-mean conservation corollary and unconditional non-degenerate witnesses for both
Theorem A.1 and the STE subsequence extraction theorem (`exists_ste_subsequence_limit`). All
results use standard Lean axioms.
-/

public section

noncomputable section

open MeasureTheory Filter Set Function Metric
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_00133

/-! ### Private equicontinuity, initial-limit, and subsequence-extraction helpers -/

private lemma exists_abs_le_of_tendsto_zero {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0)) :
    ∃ D ≥ 0, ∀ N, |δ N| ≤ D := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hδ 1 one_pos
  refine ⟨1 + ∑ k ∈ Finset.range N₀, |δ k|,
    add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), fun N ↦ ?_⟩
  by_cases hN : N₀ ≤ N
  · have hlt : |δ N| < 1 := by simpa [Real.dist_eq] using hN₀ N hN
    linarith [Finset.sum_nonneg (s := Finset.range N₀) (f := fun k ↦ |δ k|)
      fun _ _ ↦ abs_nonneg _]
  · have hle : |δ N| ≤ ∑ k ∈ Finset.range N₀, |δ k| :=
      Finset.single_le_sum (f := fun k ↦ |δ k|) (fun _ _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (lt_of_not_ge hN))
    linarith

private lemma abs_natFloor_div_sub_mul_le {η s t : ℝ} (hη : 0 < η) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |((⌊t / η⌋₊ : ℝ) - (⌊s / η⌋₊ : ℝ))| * η ≤ |t - s| + η := by
  have hfl : ∀ {u : ℝ}, 0 ≤ u → (⌊u / η⌋₊ : ℝ) * η ≤ u ∧ u < (⌊u / η⌋₊ : ℝ) * η + η :=
    fun {u} hu ↦ ⟨by
      have h := mul_le_mul_of_nonneg_right (Nat.floor_le (div_nonneg hu hη.le)) hη.le
      rwa [div_mul_cancel₀ u hη.ne'] at h, by
      have h := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (u / η)) hη
      rwa [div_mul_cancel₀ u hη.ne', add_mul, one_mul] at h⟩
  obtain ⟨ht1, ht2⟩ := hfl ht; obtain ⟨hs1, hs2⟩ := hfl hs
  rw [show |((⌊t / η⌋₊ : ℝ) - (⌊s / η⌋₊ : ℝ))| * η =
      |(⌊t / η⌋₊ : ℝ) * η - (⌊s / η⌋₊ : ℝ) * η| by rw [← sub_mul, abs_mul, abs_of_pos hη]]
  exact abs_le.mpr ⟨by linarith [neg_le_abs (t - s)], by linarith [le_abs_self (t - s)]⟩

private lemma tendsto_wassersteinEDist_one_zero_of_unif {m : ℕ} {Mstar T : ℝ}
    {μs : ℕ → ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    {μ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin m))}
    (hμs : ∀ k, ∀ t ∈ Icc 0 T, μs k t ∈ compactBoxMeasures m Mstar)
    (hμ : ∀ t ∈ Icc 0 T, μ t ∈ compactBoxMeasures m Mstar)
    (hunif : ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure).toReal < ε)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    Tendsto (fun k ↦ TauCeti.wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure)
      atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  by_cases htop : ε = ∞
  · exact Eventually.of_forall fun _ ↦ by simp [htop]
  · obtain ⟨N₀, hN₀⟩ := hunif ε.toReal (ENNReal.toReal_pos hε.ne' htop)
    refine Filter.eventually_atTop.mpr ⟨N₀, fun k hk ↦ ?_⟩
    have hfin : TauCeti.wassersteinEDist 1 (μs k t).toMeasure (μ t).toMeasure ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top
        (wassersteinEDist_le_of_mem_compactBoxMeasures (hμs k t ht) (hμ t ht) one_ne_zero)
    rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_toReal htop]
    exact ENNReal.ofReal_le_ofReal (hN₀ k hk t ht).le

private lemma extract_particle_limit_subseq {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ} (hT : 0 ≤ T)
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V)
    {n : ℕ → Fin L → ℕ} [∀ N ℓ, NeZero (n N ℓ)]
    {η δ : ℕ → ℝ} (hη_pos : ∀ N, 0 < η N) (hη_zero : Tendsto η atTop (𝓝 0))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    {W : ∀ N (ℓ : Fin L), ℕ → Matrix (Fin (n N ℓ)) (Fin (m ℓ)) ℝ}
    (hW_box : ∀ N ℓ k i, vecMaxNorm (rowVec (W N ℓ k) i) ≤ Mstar)
    (hW_step : ∀ N ℓ k i, ‖rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
      η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤ η N * δ N)
    {μ₀ : ∀ ℓ : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ₀ : ∀ ℓ, Tendsto (fun N ↦ rowEmpiricalProba (W N ℓ 0)) atTop (𝓝 (μ₀ ℓ)))
    {ψ : ℕ → ℕ} (hψ : StrictMono ψ) :
    ∃ (θ : ℕ → ℕ) (μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))),
      StrictMono θ ∧ (∀ ℓ, μ ℓ 0 = μ₀ ℓ) ∧ (∀ ℓ t, μ ℓ t = μ ℓ (clampTime T t)) ∧
      (∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T)) ∧
      (∀ ℓ, TauCeti.IsContinuityEquation
        (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
        (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j t) w) 0 T) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
        (TauCeti.wassersteinEDist 1
          (rowEmpiricalMeasureInterp (W (ψ (θ k)) ℓ) (η (ψ (θ k))) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) := by
  obtain ⟨Mv, hMv, hV_bd⟩ := norm_velocity_le_of_velocityFieldRegularity hV
  obtain ⟨D, hD, hδ_bd⟩ := exists_abs_le_of_tendsto_zero hδ_zero
  let Mgrad : ℝ := Mv + D
  have hMgrad : 0 ≤ Mgrad := add_nonneg hMv hD
  have hstep : ∀ N ℓ k i, ‖rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i‖ ≤ η N * Mgrad := by
    intro N ℓ k i
    have hV_le : ‖V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤ Mv :=
      hV_bd ℓ _ _ (fun q ↦ by
        simpa only [mem_compactBoxMeasures_iff, boxSet_def] using
          rowEmpiricalProba_mem_compactBoxMeasures (hW_box N q k)) (hW_box N ℓ k i)
    have hdecomp : rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i =
        (rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
          η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)) +
        η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i) := by abel
    rw [hdecomp]
    have hV_smul : ‖η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤
        η N * Mv := by
      rw [norm_smul, Real.norm_of_nonneg (hη_pos N).le]
      exact mul_le_mul_of_nonneg_left hV_le (hη_pos N).le
    have h1 := (norm_add_le _ _).trans (add_le_add (hW_step N ℓ k i) hV_smul)
    have h2 : η N * δ N ≤ η N * D :=
      mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hδ_bd N)) (hη_pos N).le
    dsimp [Mgrad]; linarith
  let μs : ℕ → ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))) :=
    fun k ℓ t ↦ rowEmpiricalProbaInterp (W (ψ k) ℓ) (η (ψ k)) t
  have hsupp : ∀ k ℓ, ∀ t ∈ Icc 0 T, μs k ℓ t ∈ compactBoxMeasures (m ℓ) Mstar :=
    fun k ℓ t _ ↦ by
      dsimp only [μs]; rw [rowEmpiricalProbaInterp_def]
      exact rowEmpiricalProba_mem_compactBoxMeasures (hW_box (ψ k) ℓ ⌊t / η (ψ k)⌋₊)
  have hη' : Tendsto (fun k ↦ Mgrad * η (ψ k)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (hη_zero.comp hψ.tendsto_atTop)
  have hlip : ∀ k ℓ, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1 (μs k ℓ t).toMeasure (μs k ℓ s).toMeasure).toReal ≤
        Mgrad * |t - s| + Mgrad * η (ψ k) := fun k ℓ s hs t ht ↦ by
    have hw := wassersteinEDist_rowEmpiricalMeasureInterp_le (hη_pos (ψ k)).le hMgrad
      (hstep (ψ k) ℓ) one_ne_zero t s
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hw
    rw [ENNReal.toReal_ofReal (mul_nonneg (abs_nonneg _) (mul_nonneg (hη_pos (ψ k)).le hMgrad))]
      at htr
    have hfl := abs_natFloor_div_sub_mul_le (hη_pos (ψ k)) hs.1 ht.1
    calc (TauCeti.wassersteinEDist 1 (μs k ℓ t).toMeasure (μs k ℓ s).toMeasure).toReal
        ≤ |((⌊t / η (ψ k)⌋₊ : ℝ) - (⌊s / η (ψ k)⌋₊ : ℝ))| * η (ψ k) * Mgrad := by
          simpa only [μs, coe_rowEmpiricalProbaInterp, mul_assoc] using htr
      _ ≤ (|t - s| + η (ψ k)) * Mgrad := mul_le_mul_of_nonneg_right hfl hMgrad
      _ = Mgrad * |t - s| + Mgrad * η (ψ k) := by ring
  obtain ⟨θ, μ_raw, hθ, hμr_supp, hμr_cont, _, hμr_unif, _, _⟩ :=
    exists_subseq_tendsto_uniformly_compactBoxMeasures hT hMgrad μs hsupp hη' hlip
  let μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))) :=
    fun ℓ t ↦ μ_raw ℓ (clampTime T t)
  have hμ_clamp : ∀ ℓ t, μ ℓ t = μ ℓ (clampTime T t) := fun ℓ t ↦ by
    dsimp only [μ]; rw [clampTime_eq_self (clampTime_mem_Icc hT t)]
  have hμ_eq_Icc : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t = μ_raw ℓ t := fun ℓ t ht ↦ by
    dsimp only [μ]; rw [clampTime_eq_self ht]
  have hμ_supp : ∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar := fun ℓ t ht ↦ by
    rw [hμ_eq_Icc ℓ t ht]; exact hμr_supp ℓ t ht
  have hμ_cont : ∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T) := fun ℓ ↦
    (hμr_cont ℓ).congr fun t ht ↦ hμ_eq_Icc ℓ t ht
  have hμ_unif : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1
        (rowEmpiricalMeasureInterp (W (ψ (θ k)) ℓ) (η (ψ (θ k))) t)
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε := fun ℓ ε hε ↦ by
    obtain ⟨N₀, hN₀⟩ := hμr_unif ℓ ε hε
    exact ⟨N₀, fun k hk t ht ↦ by
      rw [hμ_eq_Icc ℓ t ht]
      simpa only [μs, coe_rowEmpiricalProbaInterp] using hN₀ k hk t ht⟩
  have hμ_init : ∀ ℓ, μ ℓ 0 = μ₀ ℓ := fun ℓ ↦ by
    have hW1_0 := tendsto_wassersteinEDist_one_zero_of_unif (μs := fun k ↦ μs (θ k) ℓ)
      (fun k t ht ↦ hsupp (θ k) ℓ t ht) (hμ_supp ℓ)
      (fun ε hε ↦ by
        obtain ⟨N₀, hN₀⟩ := hμ_unif ℓ ε hε
        exact ⟨N₀, fun k hk t ht ↦ by
          simpa only [μs, coe_rowEmpiricalProbaInterp] using hN₀ k hk t ht⟩)
      (left_mem_Icc.mpr hT)
    have ht1 : Tendsto (fun k ↦ rowEmpiricalProba (W (ψ (θ k)) ℓ 0)) atTop (𝓝 (μ ℓ 0)) := by
      have h := tendsto_probabilityMeasure_of_tendsto_wassersteinEDist le_rfl hW1_0
      simpa only [μs, rowEmpiricalProbaInterp_def, zero_div, Nat.floor_zero] using h
    exact tendsto_nhds_unique ht1 ((hμ₀ ℓ).comp (hψ.comp hθ).tendsto_atTop)
  have hμ_ce := isContinuityEquation_of_particle_limit_of_clamp hV hT
    (fun k ↦ hη_pos (ψ (θ k))) (hη_zero.comp (hψ.comp hθ).tendsto_atTop)
    (hδ_zero.comp (hψ.comp hθ).tendsto_atTop)
    (fun k ↦ hW_box (ψ (θ k))) (fun k ↦ hW_step (ψ (θ k)))
    hμ_clamp hμ_cont hμ_supp hμ_unif
  exact ⟨θ, μ, hθ, hμ_init, hμ_clamp, hμ_supp, hμ_cont, hμ_ce, hμ_unif⟩

/-! ### Main Mean-Field Convergence Theorem (Theorem A.1) -/

/-- Full mean-field convergence theorem (Theorem A.1, `thm:mf`, `main.tex:1084-1172`): under
Assumption A.1 (`VelocityFieldRegularity`), uniform box confinement, discrete gradient-descent
updates with vanishing step size `η N → 0` and approximation error `δ N → 0`, and narrowly
convergent initial empirical measures `μ̂_N(0) → μ₀`, there exists a unique continuous curve
`μ` of compactly supported probability measures solving the coupled continuity equation with
initial data `μ₀` and weak differential equation on `(0, T)`, and the full sequence of
piecewise-constant empirical measure trajectories converges uniformly on `[0, T]` to `μ` in `W₁`,
`W₂`, and the Lévy–Prokhorov distance. -/
theorem thm_meanField_convergence {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ} (hT : 0 ≤ T)
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V)
    {n : ℕ → Fin L → ℕ} [∀ N ℓ, NeZero (n N ℓ)]
    {η δ : ℕ → ℝ} (hη_pos : ∀ N, 0 < η N) (hη_zero : Tendsto η atTop (𝓝 0))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    {W : ∀ N (ℓ : Fin L), ℕ → Matrix (Fin (n N ℓ)) (Fin (m ℓ)) ℝ}
    (hW_box : ∀ N ℓ k i, vecMaxNorm (rowVec (W N ℓ k) i) ≤ Mstar)
    (hW_step : ∀ N ℓ k i, ‖rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
      η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤ η N * δ N)
    {μ₀ : ∀ ℓ : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ₀ : ∀ ℓ, Tendsto (fun N ↦ rowEmpiricalProba (W N ℓ 0)) atTop (𝓝 (μ₀ ℓ))) :
    ∃ μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ ℓ, μ ℓ 0 = μ₀ ℓ) ∧
      (∀ ℓ t, μ ℓ t = μ ℓ (clampTime T t)) ∧
      (∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T)) ∧
      (∀ ℓ, TauCeti.IsContinuityEquation
        (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
        (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j t) w) 0 T) ∧
      (∀ ℓ (φ : EuclideanSpace ℝ (Fin (m ℓ)) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∀ t ∈ Ioo 0 T, HasDerivAt
          (fun s ↦ ∫ w, φ w ∂(μ ℓ s : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
          (∫ w, fderiv ℝ φ w (V ℓ (fun j ↦ μ j t) w)
            ∂(μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))) t) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        (TauCeti.wassersteinEDist 2 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        levyProkhorovDist (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) < ε) ∧
      (∀ ν : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))),
        (∀ ℓ, ContinuousOn (ν ℓ) (Icc 0 T)) →
        (∀ ℓ, ∀ t ∈ Icc 0 T, ν ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) →
        (∀ ℓ, TauCeti.IsContinuityEquation
          (fun t ↦ (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
          (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ ν j t) w) 0 T) →
        (∀ ℓ, ν ℓ 0 = μ₀ ℓ) → ∀ ℓ, ∀ t ∈ Icc 0 T, ν ℓ t = μ ℓ t) := by
  obtain ⟨_, μ, _, hμ_init, hμ_clamp, hμ_supp, hμ_cont, hμ_ce, _⟩ :=
    extract_particle_limit_subseq hT hV hη_pos hη_zero hδ_zero hW_box hW_step hμ₀ strictMono_id
  have huniq : ∀ ν : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ ℓ, ContinuousOn (ν ℓ) (Icc 0 T)) →
      (∀ ℓ, ∀ t ∈ Icc 0 T, ν ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) →
      (∀ ℓ, TauCeti.IsContinuityEquation
        (fun t ↦ (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
        (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ ν j t) w) 0 T) →
      (∀ ℓ, ν ℓ 0 = μ₀ ℓ) → ∀ ℓ, ∀ t ∈ Icc 0 T, ν ℓ t = μ ℓ t :=
    fun ν hν_cont hν_supp hν_ce hν_init ↦
      coupled_continuity_unique (velocityFieldRegularity_clampedVelocity hV) hT hν_cont
        (fun ℓ t ht ↦ by
          simpa only [mem_compactBoxMeasures_iff, boxSet_def] using hν_supp ℓ t ht)
        hν_ce hμ_cont
        (fun ℓ t ht ↦ by
          simpa only [mem_compactBoxMeasures_iff, boxSet_def] using hμ_supp ℓ t ht)
        hμ_ce (fun ℓ ↦ (hν_init ℓ).trans (hμ_init ℓ).symm)
  have hweak : ∀ ℓ (φ : EuclideanSpace ℝ (Fin (m ℓ)) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∀ t ∈ Ioo 0 T, HasDerivAt
        (fun s ↦ ∫ w, φ w ∂(μ ℓ s : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
        (∫ w, fderiv ℝ φ w (V ℓ (fun j ↦ μ j t) w)
          ∂(μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))) t := fun ℓ φ hφ hφc t ht ↦
    hasDerivAt_integral_of_isContinuityEquation_velocity hV hT hμ_cont hμ_supp
      (fun q ↦ by simpa only [← hμ_clamp] using hμ_ce q) ℓ hφ hφc ht
  have hunif_W1 : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε := by
    intro ℓ
    by_contra hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    obtain ⟨ψ, hψ, hψ_bad⟩ :=
      Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hfreq)
    obtain ⟨θ, ν, _, hν_init, _, hν_supp, hν_cont, hν_ce, hν_unif⟩ :=
      extract_particle_limit_subseq hT hV hη_pos hη_zero hδ_zero hW_box hW_step hμ₀ hψ
    have hν_eq : ∀ q, ∀ t ∈ Icc 0 T, ν q t = μ q t := huniq ν hν_cont hν_supp hν_ce hν_init
    obtain ⟨N₀, hN₀⟩ := hν_unif ℓ ε hε
    obtain ⟨t, ht, hbad⟩ := hψ_bad (θ N₀)
    have hlt := hN₀ N₀ le_rfl t ht
    rw [hν_eq ℓ t ht] at hlt
    linarith
  have hbox_emp : ∀ ℓ N, ∀ t ∈ Icc 0 T,
      rowEmpiricalProbaInterp (W N ℓ) (η N) t ∈ compactBoxMeasures (m ℓ) Mstar :=
    fun ℓ N t _ ↦ by
      rw [rowEmpiricalProbaInterp_def]
      exact rowEmpiricalProba_mem_compactBoxMeasures (hW_box N ℓ ⌊t / η N⌋₊)
  have hunif_W1' : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 1 (rowEmpiricalProbaInterp (W N ℓ) (η N) t).toMeasure
        (μ ℓ t).toMeasure).toReal < ε := fun ℓ ε hε ↦ by
    simpa only [coe_rowEmpiricalProbaInterp] using hunif_W1 ℓ ε hε
  have hunif_W2 : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      (TauCeti.wassersteinEDist 2 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε := fun ℓ ↦ by
    simpa only [coe_rowEmpiricalProbaInterp] using
      tendsto_uniformly_wassersteinEDist_of_tendsto_uniformly_one
        (μs := fun N t ↦ rowEmpiricalProbaInterp (W N ℓ) (η N) t) (μ := μ ℓ)
        (hbox_emp ℓ) (hμ_supp ℓ) (hunif_W1' ℓ) (by norm_num) (by simp)
  have hunif_LP : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
      levyProkhorovDist (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
        (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) < ε := fun ℓ ↦ by
    simpa only [coe_rowEmpiricalProbaInterp] using
      tendsto_uniformly_levyProkhorovDist_of_tendsto_uniformly_one
        (μs := fun N t ↦ rowEmpiricalProbaInterp (W N ℓ) (η N) t) (μ := μ ℓ)
        (hunif_W1' ℓ) fun N t ht ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (wassersteinEDist_le_of_mem_compactBoxMeasures (hbox_emp ℓ N t ht) (hμ_supp ℓ t ht)
            one_ne_zero)
  exact ⟨μ, hμ_init, hμ_clamp, hμ_supp, hμ_cont, hμ_ce, hweak, hunif_W1, hunif_W2, hunif_LP, huniq⟩

/-- Corollary of `thm_meanField_convergence` with conserved discrete layer means: if every discrete
weight iterate satisfies `layerMean (n N ℓ) (m ℓ) (W N ℓ k) = c ℓ`, then the unique mean-field
limit `μ` satisfies `∫ w, rowMean (m ℓ) w ∂μ ℓ t = c ℓ` for all `t ∈ [0, T]`. -/
theorem thm_meanField_convergence_of_layerMean_const {L : ℕ} {m : Fin L → ℕ} {Mstar Lv T : ℝ}
    (hT : 0 ≤ T)
    {V : ∀ ℓ : Fin L, (∀ j : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m j)))) →
      EuclideanSpace ℝ (Fin (m ℓ)) → EuclideanSpace ℝ (Fin (m ℓ))}
    (hV : VelocityFieldRegularity Mstar Lv V)
    {n : ℕ → Fin L → ℕ} [∀ N ℓ, NeZero (n N ℓ)]
    {η δ : ℕ → ℝ} (hη_pos : ∀ N, 0 < η N) (hη_zero : Tendsto η atTop (𝓝 0))
    (hδ_zero : Tendsto δ atTop (𝓝 0))
    {W : ∀ N (ℓ : Fin L), ℕ → Matrix (Fin (n N ℓ)) (Fin (m ℓ)) ℝ}
    (hW_box : ∀ N ℓ k i, vecMaxNorm (rowVec (W N ℓ k) i) ≤ Mstar)
    (hW_step : ∀ N ℓ k i, ‖rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
      η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤ η N * δ N)
    {μ₀ : ∀ ℓ : Fin L, ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ)))}
    (hμ₀ : ∀ ℓ, Tendsto (fun N ↦ rowEmpiricalProba (W N ℓ 0)) atTop (𝓝 (μ₀ ℓ)))
    {c : Fin L → ℝ} (hmean : ∀ N ℓ k, layerMean (n N ℓ) (m ℓ) (W N ℓ k) = c ℓ) :
    ∃ μ : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))),
      (∀ ℓ, μ ℓ 0 = μ₀ ℓ) ∧
      (∀ ℓ t, μ ℓ t = μ ℓ (clampTime T t)) ∧
      (∀ ℓ, ∀ t ∈ Icc 0 T, μ ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc 0 T)) ∧
      (∀ ℓ, TauCeti.IsContinuityEquation
        (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
        (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ μ j t) w) 0 T) ∧
      (∀ ℓ (φ : EuclideanSpace ℝ (Fin (m ℓ)) → ℝ), ContDiff ℝ 1 φ → HasCompactSupport φ →
        ∀ t ∈ Ioo 0 T, HasDerivAt
          (fun s ↦ ∫ w, φ w ∂(μ ℓ s : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
          (∫ w, fderiv ℝ φ w (V ℓ (fun j ↦ μ j t) w)
            ∂(μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))) t) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        (TauCeti.wassersteinEDist 2 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ))))).toReal < ε) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc 0 T,
        levyProkhorovDist (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) < ε) ∧
      (∀ ν : ∀ ℓ : Fin L, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (m ℓ))),
        (∀ ℓ, ContinuousOn (ν ℓ) (Icc 0 T)) →
        (∀ ℓ, ∀ t ∈ Icc 0 T, ν ℓ t ∈ compactBoxMeasures (m ℓ) Mstar) →
        (∀ ℓ, TauCeti.IsContinuityEquation
          (fun t ↦ (ν ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))))
          (fun t w ↦ clampedVelocity Mstar V ℓ (fun j ↦ ν j t) w) 0 T) →
        (∀ ℓ, ν ℓ 0 = μ₀ ℓ) → ∀ ℓ, ∀ t ∈ Icc 0 T, ν ℓ t = μ ℓ t) ∧
      (∀ ℓ, ∀ t ∈ Icc 0 T,
        ∫ w, rowMean (m ℓ) w ∂(μ ℓ t : Measure (EuclideanSpace ℝ (Fin (m ℓ)))) = c ℓ) := by
  obtain ⟨μ, hinit, hclamp, hsupp, hcont, hce, hweak, hW1, hW2, hLP, huniq⟩ :=
    thm_meanField_convergence hT hV hη_pos hη_zero hδ_zero hW_box hW_step hμ₀
  refine ⟨μ, hinit, hclamp, hsupp, hcont, hce, hweak, hW1, hW2, hLP, huniq, fun ℓ t ht ↦ ?_⟩
  have hbox_emp : ∀ N, ∀ s ∈ Icc 0 T,
      rowEmpiricalProbaInterp (W N ℓ) (η N) s ∈ compactBoxMeasures (m ℓ) Mstar :=
    fun N s _ ↦ by
      rw [rowEmpiricalProbaInterp_def]
      exact rowEmpiricalProba_mem_compactBoxMeasures (hW_box N ℓ ⌊s / η N⌋₊)
  have htend : Tendsto (fun N ↦ rowEmpiricalProbaInterp (W N ℓ) (η N) t) atTop (𝓝 (μ ℓ t)) :=
    tendsto_probabilityMeasure_of_tendsto_wassersteinEDist le_rfl
      (tendsto_wassersteinEDist_one_zero_of_unif hbox_emp (hsupp ℓ)
        (fun ε hε ↦ by simpa only [coe_rowEmpiricalProbaInterp] using hW1 ℓ ε hε) ht)
  refine integral_rowMean_eq_const_of_tendsto (fun N ↦ hbox_emp N t ht) (hsupp ℓ t ht) htend
    fun N ↦ ?_
  rw [coe_rowEmpiricalProbaInterp, rowEmpiricalMeasureInterp_def,
    integral_rowMean_rowEmpiricalMeasure, hmean N ℓ ⌊t / η N⌋₊]

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

private def witnessDir : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

private lemma witnessDir_apply_zero : witnessDir 0 = 1 := rfl
private lemma witnessDir_apply_one : witnessDir 1 = -1 := rfl

private lemma witnessDir_ne_zero : witnessDir ≠ 0 := fun h ↦ by
  have h0 := congr_arg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
  norm_num [witnessDir_apply_zero] at h0

private lemma rowMean_witnessDir : rowMean 2 witnessDir = 0 := by
  rw [rowMean_apply, Fin.sum_univ_two, witnessDir_apply_zero, witnessDir_apply_one]; norm_num

private lemma vecMaxNorm_smul_witnessDir {a : ℝ} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) :
    vecMaxNorm (a • witnessDir) ≤ 2 := by
  rw [vecMaxNorm_le_iff (by norm_num)]
  intro j; fin_cases j
  · simp [witnessDir_apply_zero, abs_of_nonneg ha0, ha2]
  · simp [witnessDir_apply_one, abs_of_nonneg ha0, ha2]

private lemma fin1_const_two_eq : (fun _ : Fin 1 ↦ (2 : ℕ)) = ![2] :=
  funext fun ℓ ↦ by obtain rfl := Fin.eq_zero ℓ; rfl

private lemma rowEmpiricalMeasure_const_rows {n m : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin m)) :
    rowEmpiricalMeasure (matrixOfRows fun _ : Fin n ↦ v) = Measure.dirac v := by
  have hn0 : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hntop : (n : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top n
  rw [rowEmpiricalMeasure_def]
  simp only [rowVec_matrixOfRows, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel hn0 hntop, one_smul]

private lemma norm_integral_clampBox_sub_le {m : ℕ} {Mstar : ℝ} (hM : 0 ≤ Mstar)
    (μ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin m)))
    (hμ : μ.toMeasure {w | vecMaxNorm w ≤ Mstar}ᶜ = 0)
    (hν : ν.toMeasure {w | vecMaxNorm w ≤ Mstar}ᶜ = 0) :
    ‖∫ u, clampBox m Mstar u ∂μ.toMeasure - ∫ u, clampBox m Mstar u ∂ν.toMeasure‖ ≤
      (TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure).toReal := by
  obtain ⟨π, hπ, hπ_opt⟩ := TauCeti.exists_isCoupling_eLpNorm_eq_wassersteinEDist
    (p := 1) one_ne_zero ENNReal.one_ne_top μ.toMeasure ν.toMeasure
    ⟨μ.toMeasure.prod ν.toMeasure, ⟨Measure.fst_prod, Measure.snd_prod⟩⟩
  have hπ_prob : IsProbabilityMeasure π := hπ.isProbabilityMeasure
  have hcb_cont : Continuous (clampBox m Mstar) := (lipschitzWith_one_clampBox m Mstar).continuous
  have hcb_bd : ∀ u : EuclideanSpace ℝ (Fin m), ‖clampBox m Mstar u‖ ≤ √(m : ℝ) * Mstar := fun u ↦
    (norm_le_sqrt_mul_vecMaxNorm _).trans
      (mul_le_mul_of_nonneg_left (vecMaxNorm_clampBox_le hM u) (Real.sqrt_nonneg _))
  have hint_fst : Integrable (fun z : EuclideanSpace ℝ (Fin m) × _ ↦ clampBox m Mstar z.1) π :=
    Integrable.of_bound (hcb_cont.comp continuous_fst).aestronglyMeasurable (√(m : ℝ) * Mstar)
      (Eventually.of_forall fun z ↦ hcb_bd z.1)
  have hint_snd : Integrable (fun z : EuclideanSpace ℝ (Fin m) × _ ↦ clampBox m Mstar z.2) π :=
    Integrable.of_bound (hcb_cont.comp continuous_snd).aestronglyMeasurable (√(m : ℝ) * Mstar)
      (Eventually.of_forall fun z ↦ hcb_bd z.2)
  have h1 : ∀ᵐ z ∂π, vecMaxNorm z.1 ≤ Mstar :=
    ae_of_ae_map measurable_fst.aemeasurable (hπ.fst_eq.symm ▸ ae_iff.mpr hμ)
  have h2 : ∀ᵐ z ∂π, vecMaxNorm z.2 ≤ Mstar :=
    ae_of_ae_map measurable_snd.aemeasurable (hπ.snd_eq.symm ▸ ae_iff.mpr hν)
  have hint_norm : Integrable (fun z : EuclideanSpace ℝ (Fin m) × _ ↦ ‖z.1 - z.2‖) π :=
    Integrable.of_bound (continuous_fst.sub continuous_snd).norm.aestronglyMeasurable
      (2 * √(m : ℝ) * Mstar) <| (h1.and h2).mono fun z ⟨hz1, hz2⟩ ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        linarith [norm_sub_le z.1 z.2,
          (norm_le_sqrt_mul_vecMaxNorm z.1).trans
            (mul_le_mul_of_nonneg_left hz1 (Real.sqrt_nonneg _)),
          (norm_le_sqrt_mul_vecMaxNorm z.2).trans
            (mul_le_mul_of_nonneg_left hz2 (Real.sqrt_nonneg _))]
  have hW1_eq : (TauCeti.wassersteinEDist 1 μ.toMeasure ν.toMeasure).toReal =
      ∫ z, ‖z.1 - z.2‖ ∂π := by
    rw [← hπ_opt, eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable,
      show ∫⁻ z, ‖edist z.1 z.2‖ₑ ∂π = ∫⁻ z, ENNReal.ofReal ‖z.1 - z.2‖ ∂π from
        lintegral_congr fun z ↦ by simp [edist_dist, dist_eq_norm],
      ← ofReal_integral_eq_lintegral_ofReal hint_norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
  rw [hW1_eq, ← hπ.fst_eq, ← hπ.snd_eq, Measure.fst, Measure.snd,
    integral_map measurable_fst.aemeasurable hcb_cont.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hcb_cont.aestronglyMeasurable,
    ← integral_sub hint_fst hint_snd]
  refine (norm_integral_le_integral_norm _).trans (integral_mono (hint_fst.sub hint_snd).norm
    hint_norm fun z ↦ ?_)
  simpa [dist_eq_norm] using (lipschitzWith_one_clampBox m Mstar).dist_le_mul z.1 z.2

private def witnessRec (η : ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => (1 - η / 4) * witnessRec η k + η / 2

private lemma witnessRec_bounds {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (k : ℕ) :
    0 ≤ witnessRec η k ∧ witnessRec η k ≤ 2 := by
  induction k with
  | zero => simp [witnessRec]
  | succ k ih => simp only [witnessRec]; exact ⟨by nlinarith, by nlinarith⟩

private lemma witnessRec_le_succ {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (k : ℕ) :
    witnessRec η k ≤ witnessRec η (k + 1) := by
  have hb := (witnessRec_bounds hη0 hη1 k).2
  simp only [witnessRec]
  nlinarith

private lemma min_one_le_witnessRec {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 2) (k : ℕ) :
    min 1 ((k : ℝ) * (η / 4)) ≤ witnessRec η k := by
  induction k with
  | zero => simp [witnessRec]
  | succ k ih =>
    by_cases hk : 1 ≤ witnessRec η k
    · exact (min_le_left 1 _).trans (hk.trans (witnessRec_le_succ hη0 hη1 k))
    · push Not at hk
      have ih' : (k : ℝ) * (η / 4) ≤ witnessRec η k := by
        rcases le_or_gt 1 ((k : ℝ) * (η / 4)) with h | h
        · exfalso; rw [min_eq_left h] at ih; linarith
        · rwa [min_eq_right h.le] at ih
      refine (min_le_right 1 _).trans ?_
      simp only [witnessRec, Nat.cast_add, Nat.cast_one]
      nlinarith

/-- Unconditional non-degenerate witness for `thm_meanField_convergence` and
`thm_meanField_convergence_of_layerMean_const` on a 1-layer, 2-dimensional system (`m = ![2]`,
`Mstar = 2`, `Lv = 1`, `T = 1 / 2`) exposing `(V, n, η, δ, W, μ₀, μ)` with a genuinely nonzero,
measure-dependent velocity field, growing particle count `n N 0 = N + 1`, vanishing step size
`η N = (N + 2)⁻¹`, conserved zero layer mean, uniform `W₁` convergence, and non-stationary limit
`μ 0 (1 / 2) ≠ μ 0 0`. -/
theorem meanField_convergence_witness :
    let n : ℕ → Fin 1 → ℕ := fun N _ ↦ N + 1
    ∃ (V : ∀ ℓ : Fin 1, (∀ j : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] j)))) →
        EuclideanSpace ℝ (Fin (![2] ℓ)) → EuclideanSpace ℝ (Fin (![2] ℓ)))
      (η : ℕ → ℝ) (δ : ℕ → ℝ)
      (W : ∀ N (ℓ : Fin 1), ℕ → Matrix (Fin (n N ℓ)) (Fin (![2] ℓ)) ℝ)
      (μ₀ : ∀ ℓ : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] ℓ))))
      (μ : ∀ ℓ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] ℓ)))),
      VelocityFieldRegularity (2 : ℝ) (1 : ℝ) V ∧
      V 0 μ₀ 0 ≠ 0 ∧
      (∃ (ν₁ ν₂ : ∀ j : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] j))))
        (w : EuclideanSpace ℝ (Fin (![2] 0))),
        (∀ j, ν₁ j ∈ compactBoxMeasures (![2] j) 2) ∧
        (∀ j, ν₂ j ∈ compactBoxMeasures (![2] j) 2) ∧
        vecMaxNorm w ≤ 2 ∧ V 0 ν₁ w ≠ V 0 ν₂ w) ∧
      (∀ N, 0 < η N) ∧
      Tendsto η atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ N ℓ k i, vecMaxNorm (rowVec (W N ℓ k) i) ≤ 2) ∧
      (∀ N ℓ k i, ‖rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
        η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤
          η N * δ N) ∧
      (∀ ℓ, Tendsto (fun N ↦ rowEmpiricalProba (W N ℓ 0)) atTop (𝓝 (μ₀ ℓ))) ∧
      (∀ N ℓ k, layerMean (n N ℓ) (![2] ℓ) (W N ℓ k) = 0) ∧
      (∀ ℓ, μ ℓ 0 = μ₀ ℓ) ∧
      (∀ ℓ, ∀ t ∈ Icc (0 : ℝ) (1 / 2), μ ℓ t ∈ compactBoxMeasures (![2] ℓ) 2) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc (0 : ℝ) (1 / 2))) ∧
      (∀ ℓ, TauCeti.IsContinuityEquation
        (fun t ↦ (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (![2] ℓ)))))
        (fun t w ↦ clampedVelocity 2 V ℓ (fun j ↦ μ j t) w) 0 (1 / 2)) ∧
      (∀ ℓ, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        ∫ w, rowMean (![2] ℓ) w ∂(μ ℓ t : Measure (EuclideanSpace ℝ (Fin (![2] ℓ)))) = 0) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ N ≥ N₀, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
        (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W N ℓ) (η N) t)
          (μ ℓ t : Measure (EuclideanSpace ℝ (Fin (![2] ℓ))))).toReal < ε) ∧
      μ 0 (1 / 2) ≠ μ 0 0 := by
  intro n
  rw [← fin1_const_two_eq]
  let V : ∀ ℓ : Fin 1, (∀ _ : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) →
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ν w ↦
    (1 / 2 : ℝ) • witnessDir - (1 / 2 : ℝ) • w +
      (1 / 4 : ℝ) • ∫ u, clampBox 2 2 u ∂(ν 0).toMeasure
  have hV : VelocityFieldRegularity (2 : ℝ) (1 : ℝ) V :=
    { Mstar_nonneg := by norm_num
      Lv_nonneg := by norm_num
      lipschitz_measure := fun _ ν₁ ν₂ w hν₁ hν₂ _ ↦ by
        have hsub : V 0 ν₁ w - V 0 ν₂ w = (1 / 4 : ℝ) •
            (∫ u, clampBox 2 2 u ∂(ν₁ 0).toMeasure - ∫ u, clampBox 2 2 u ∂(ν₂ 0).toMeasure) := by
          dsimp only [V]; rw [smul_sub]; abel
        change ‖V 0 ν₁ w - V 0 ν₂ w‖ ≤ _
        rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
          one_mul, Fin.sum_univ_one]
        have hbd := norm_integral_clampBox_sub_le (by norm_num : (0 : ℝ) ≤ 2) (ν₁ 0) (ν₂ 0)
          (hν₁ 0) (hν₂ 0)
        linarith [ENNReal.toReal_nonneg
          (a := TauCeti.wassersteinEDist 1 (ν₁ 0).toMeasure (ν₂ 0).toMeasure)]
      lipschitz_space := fun _ ν w w' _ _ _ ↦ by
        have hsub : V 0 ν w - V 0 ν w' = -((1 / 2 : ℝ) • (w - w')) := by
          dsimp only [V]; rw [smul_sub]; abel
        change ‖V 0 ν w - V 0 ν w'‖ ≤ _
        rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), one_mul]
        linarith [norm_nonneg (w - w')] }
  let μ₀ : ∀ _ : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
    fun _ ↦ ⟨Measure.dirac 0, Measure.dirac.isProbabilityMeasure⟩
  have hcb0 : clampBox 2 2 (0 : EuclideanSpace ℝ (Fin 2)) = 0 :=
    clampBox_eq_self (by simp [vecMaxNorm_def])
  have hV_nz : V 0 μ₀ 0 ≠ 0 := by
    have heq : V 0 μ₀ 0 = (1 / 2 : ℝ) • witnessDir := by
      simp only [V, μ₀, ProbabilityMeasure.coe_mk, integral_dirac, hcb0, smul_zero, sub_zero,
        add_zero]
    rw [heq]; exact smul_ne_zero (by norm_num) witnessDir_ne_zero
  have hV_meas_dep : ∃ (ν₁ ν₂ : ∀ _ : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
      (w : EuclideanSpace ℝ (Fin 2)),
      (∀ j, ν₁ j ∈ compactBoxMeasures 2 2) ∧ (∀ j, ν₂ j ∈ compactBoxMeasures 2 2) ∧
      vecMaxNorm w ≤ 2 ∧ V 0 ν₁ w ≠ V 0 ν₂ w := by
    let ν₂ : ∀ _ : Fin 1, ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      fun _ ↦ ⟨Measure.dirac witnessDir, Measure.dirac.isProbabilityMeasure⟩
    have hdir_box : vecMaxNorm witnessDir ≤ 2 := by
      simpa using vecMaxNorm_smul_witnessDir zero_le_one (by norm_num)
    refine ⟨μ₀, ν₂, 0, fun _ ↦ ?_, fun _ ↦ ?_, by simp [vecMaxNorm_def], fun heq ↦ ?_⟩
    · rw [mem_compactBoxMeasures_iff]
      change Measure.dirac (0 : EuclideanSpace ℝ (Fin 2)) (boxSet 2 2)ᶜ = 0
      rw [Measure.dirac_apply' _ (measurableSet_boxSet 2 2).compl]
      exact Set.indicator_of_notMem (not_not.mpr (mem_boxSet_iff.mpr (by simp [vecMaxNorm_def]))) _
    · rw [mem_compactBoxMeasures_iff]
      change Measure.dirac witnessDir (boxSet 2 2)ᶜ = 0
      rw [Measure.dirac_apply' _ (measurableSet_boxSet 2 2).compl]
      exact Set.indicator_of_notMem (not_not.mpr (mem_boxSet_iff.mpr hdir_box)) _
    · have h1 : V 0 μ₀ 0 = (1 / 2 : ℝ) • witnessDir := by
        simp only [V, μ₀, ProbabilityMeasure.coe_mk, integral_dirac, hcb0, smul_zero, sub_zero,
          add_zero]
      have h2 : V 0 ν₂ 0 = (1 / 2 : ℝ) • witnessDir + (1 / 4 : ℝ) • witnessDir := by
        simp only [V, ν₂, ProbabilityMeasure.coe_mk, integral_dirac,
          clampBox_eq_self hdir_box, smul_zero, sub_zero]
      rw [h1, h2] at heq
      have h3 : (1 / 4 : ℝ) • witnessDir = 0 := by
        have hsub : ((1 / 2 : ℝ) • witnessDir + (1 / 4 : ℝ) • witnessDir) -
            (1 / 2 : ℝ) • witnessDir = (1 / 4 : ℝ) • witnessDir := by abel
        rw [← hsub, ← heq, sub_self]
      exact smul_ne_zero (by norm_num) witnessDir_ne_zero h3
  have : ∀ N ℓ, NeZero (n N ℓ) := fun N _ ↦ ⟨Nat.succ_ne_zero N⟩
  let η : ℕ → ℝ := fun N ↦ 1 / ((N : ℝ) + 2)
  let δ : ℕ → ℝ := fun _ ↦ 0
  have hη_pos : ∀ N, 0 < η N := fun N ↦ by dsimp [η]; positivity
  have hη_le : ∀ N, η N ≤ 1 / 2 := fun N ↦
    one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have hη_zero : Tendsto η atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hδ_zero : Tendsto δ atTop (𝓝 0) := tendsto_const_nhds
  let W : ∀ N (ℓ : Fin 1), ℕ → Matrix (Fin (n N ℓ)) (Fin 2) ℝ := fun N _ k ↦
    matrixOfRows fun _ : Fin (n N 0) ↦ witnessRec (η N) k • witnessDir
  have hW_box : ∀ N ℓ k i, vecMaxNorm (rowVec (W N ℓ k) i) ≤ 2 := fun N _ k i ↦ by
    have hb := witnessRec_bounds (hη_pos N) (hη_le N) k
    simpa [W] using vecMaxNorm_smul_witnessDir hb.1 hb.2
  have hW_step : ∀ N ℓ k i, ‖rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
      η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i)‖ ≤ η N * δ N := by
    intro N ℓ k i
    have hb := witnessRec_bounds (hη_pos N) (hη_le N) k
    have hemp : (rowEmpiricalProba (W N 0 k)).toMeasure =
        Measure.dirac (witnessRec (η N) k • witnessDir) := by
      rw [coe_rowEmpiricalProba]; exact rowEmpiricalMeasure_const_rows _
    have hcb : clampBox 2 2 (witnessRec (η N) k • witnessDir) =
        witnessRec (η N) k • witnessDir :=
      clampBox_eq_self (vecMaxNorm_smul_witnessDir hb.1 hb.2)
    have hV_val : V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i) =
        (1 / 2 - witnessRec (η N) k / 4) • witnessDir := by
      dsimp only [V]; rw [rowVec_matrixOfRows, hemp, integral_dirac, hcb, smul_smul, smul_smul,
        ← sub_smul, ← add_smul]; congr 1; ring
    have hzero : rowVec (W N ℓ (k + 1)) i - rowVec (W N ℓ k) i -
        η N • V ℓ (fun q ↦ rowEmpiricalProba (W N q k)) (rowVec (W N ℓ k) i) = 0 := by
      rw [hV_val]; dsimp only [W]
      rw [rowVec_matrixOfRows, rowVec_matrixOfRows, witnessRec, smul_smul, ← sub_smul, ← sub_smul,
        show (1 - η N / 4) * witnessRec (η N) k + η N / 2 - witnessRec (η N) k -
          η N * (1 / 2 - witnessRec (η N) k / 4) = 0 by ring, zero_smul]
    rw [hzero, norm_zero]; dsimp only [δ]; rw [mul_zero]
  have hμ₀_tend : ∀ ℓ, Tendsto (fun N ↦ rowEmpiricalProba (W N ℓ 0)) atTop (𝓝 (μ₀ ℓ)) := fun ℓ ↦ by
    have hconst : ∀ N, rowEmpiricalProba (W N ℓ 0) = μ₀ ℓ := fun N ↦
      ProbabilityMeasure.toMeasure_injective <| by
        rw [coe_rowEmpiricalProba]
        simpa [W, witnessRec, μ₀] using
          rowEmpiricalMeasure_const_rows (n := n N ℓ) (0 : EuclideanSpace ℝ (Fin 2))
    simp_rw [hconst]; exact tendsto_const_nhds
  have hmean : ∀ N ℓ k, layerMean (n N ℓ) 2 (W N ℓ k) = 0 := fun N ℓ k ↦ by
    rw [layerMean_eq_avg_rowMean]
    simp only [W, rowVec_matrixOfRows, map_smul, rowMean_witnessDir, smul_zero,
      Finset.sum_const_zero, mul_zero]
  obtain ⟨μ, hinit, _, hsupp, hcont, hce, _, hW1, _, _, _, hrowmean⟩ :=
    thm_meanField_convergence_of_layerMean_const (by norm_num : (0 : ℝ) ≤ 1 / 2) hV hη_pos
      hη_zero hδ_zero hW_box hW_step hμ₀_tend hmean
  have hnonstat : μ 0 (1 / 2) ≠ μ 0 0 := by
    intro heq
    obtain ⟨N₀, hN₀⟩ := hW1 0 (1 / 16) (by norm_num)
    let N : ℕ := max N₀ 2
    have hW1_lt := hN₀ N (le_max_left N₀ 2) (1 / 2) (by norm_num)
    have hηN_le : η N ≤ 1 / 4 := by
      have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast le_max_right N₀ 2
      dsimp [η]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    let k : ℕ := ⌊(1 / 2 : ℝ) / η N⌋₊
    have hk_mul : (1 / 4 : ℝ) < (k : ℝ) * η N := by
      have h1 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one ((1 / 2 : ℝ) / η N)) (hη_pos N)
      rw [div_mul_cancel₀ _ (hη_pos N).ne', add_mul, one_mul] at h1
      change 1 / 2 < (k : ℝ) * η N + η N at h1
      linarith
    have hrec_ge : (1 / 16 : ℝ) ≤ witnessRec (η N) k :=
      (le_min (by norm_num) (by linarith)).trans (min_one_le_witnessRec (hη_pos N) (hη_le N) k)
    let μ₁ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
      rowEmpiricalProbaInterp (W N 0) (η N) (1 / 2)
    have hμ₁_coe : μ₁.toMeasure = Measure.dirac (witnessRec (η N) k • witnessDir) := by
      rw [show μ₁.toMeasure = (rowEmpiricalProbaInterp (W N 0) (η N) (1 / 2) : Measure _) from rfl,
        coe_rowEmpiricalProbaInterp, rowEmpiricalMeasureInterp_def]
      exact rowEmpiricalMeasure_const_rows _
    have hμ₁_supp : μ₁.toMeasure {w | vecMaxNorm w ≤ 2}ᶜ = 0 := by
      simpa only [mem_compactBoxMeasures_iff, boxSet_def, μ₁, rowEmpiricalProbaInterp_def] using
        rowEmpiricalProba_mem_compactBoxMeasures (hW_box N 0 k)
    have hμ₂_eq : (μ 0 (1 / 2)).toMeasure = Measure.dirac 0 := by
      rw [heq, hinit 0]; rfl
    have hμ₂_supp : (μ 0 (1 / 2)).toMeasure {w | vecMaxNorm w ≤ 2}ᶜ = 0 := by
      simpa only [mem_compactBoxMeasures_iff, boxSet_def] using hsupp 0 (1 / 2) (by norm_num)
    have hdist_le := norm_integral_clampBox_sub_le (by norm_num : (0 : ℝ) ≤ 2) μ₁ (μ 0 (1 / 2))
      hμ₁_supp hμ₂_supp
    have hcb_rec : clampBox 2 2 (witnessRec (η N) k • witnessDir) =
        witnessRec (η N) k • witnessDir :=
      clampBox_eq_self (vecMaxNorm_smul_witnessDir (witnessRec_bounds (hη_pos N) (hη_le N) k).1
        (witnessRec_bounds (hη_pos N) (hη_le N) k).2)
    rw [hμ₁_coe, hμ₂_eq, integral_dirac, integral_dirac, hcb_rec, hcb0, sub_zero] at hdist_le
    have hcoord : witnessRec (η N) k ≤ ‖witnessRec (η N) k • witnessDir‖ := by
      have h0 := PiLp.norm_apply_le (witnessRec (η N) k • witnessDir) 0
      simpa [Real.norm_eq_abs, witnessDir_apply_zero,
        abs_of_nonneg (witnessRec_bounds (hη_pos N) (hη_le N) k).1] using h0
    have hW1_eq : (TauCeti.wassersteinEDist 1 (Measure.dirac (witnessRec (η N) k • witnessDir))
        (Measure.dirac 0)).toReal =
        (TauCeti.wassersteinEDist 1 (rowEmpiricalMeasureInterp (W N 0) (η N) (1 / 2))
          (μ 0 (1 / 2) : Measure (EuclideanSpace ℝ (Fin 2)))).toReal := by
      rw [← hμ₁_coe, ← hμ₂_eq,
        show μ₁.toMeasure = (rowEmpiricalProbaInterp (W N 0) (η N) (1 / 2) : Measure _) from rfl,
        coe_rowEmpiricalProbaInterp]
    linarith
  exact ⟨V, η, δ, W, μ₀, μ, hV, hV_nz, hV_meas_dep, hη_pos, hη_zero, hδ_zero, hW_box, hW_step,
    hμ₀_tend, hmean, hinit, hsupp, hcont, hce, hrowmean, hW1, hnonstat⟩

/-- Unconditional non-degenerate witness for `exists_ste_subsequence_limit` on a 1-layer,
2-dimensional system (`m = ![2]`, `Mstar = 2`, `T = 1`, `Cunif = 1`) driven by the constant
nonzero zero-mean drift `v₀ = (1/2, -1/2)` along translated Dirac probability measures,
exposing `(v₀, μs, v, φ, μ)`, continuity equation coupling for `μ 0`, uniform `W₂` convergence,
and non-stationarity `μ 0 0 ≠ μ 0 1`. -/
theorem ste_subsequence_limit_witness :
    ∃ (v₀ : EuclideanSpace ℝ (Fin 2))
      (μs : ℕ → ∀ ℓ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] ℓ))))
      (v : ℕ → ∀ ℓ : Fin 1, ℝ → EuclideanSpace ℝ (Fin (![2] ℓ)) →
        EuclideanSpace ℝ (Fin (![2] ℓ)))
      (φ : ℕ → ℕ)
      (μ : ∀ ℓ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] ℓ)))),
      v₀ ≠ 0 ∧
      (∀ k ℓ, TauCeti.IsContinuityEquation (fun t ↦ (μs k ℓ t).toMeasure) (v k ℓ) 0 1) ∧
      (∀ k ℓ, ContinuousOn (μs k ℓ) (Icc (0 : ℝ) 1)) ∧
      (∀ k ℓ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
        ∀ᵐ w ∂(μs k ℓ t).toMeasure, ‖v k ℓ t w‖ ≤ 1) ∧
      (∀ k ℓ, ∀ t ∈ Icc (0 : ℝ) 1, μs k ℓ t ∈ compactBoxMeasures (![2] ℓ) 2) ∧
      (∀ k ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ w, rowMean (![2] ℓ) w ∂(μs k ℓ t).toMeasure = 0) ∧
      StrictMono φ ∧
      (∀ ℓ, ∀ t ∈ Icc (0 : ℝ) 1, μ ℓ t ∈ compactBoxMeasures (![2] ℓ) 2) ∧
      (∀ ℓ, ContinuousOn (μ ℓ) (Icc (0 : ℝ) 1)) ∧
      (∀ ℓ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        TauCeti.wassersteinEDist 2 (μ ℓ t).toMeasure (μ ℓ s).toMeasure ≤
          ENNReal.ofReal (1 * |t - s|)) ∧
      (∀ ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
        ∫ w, rowMean (![2] ℓ) w ∂(μ ℓ t).toMeasure = 0) ∧
      (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc (0 : ℝ) 1,
        (TauCeti.wassersteinEDist 2 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) ∧
      TauCeti.IsContinuityEquation (fun t ↦ (μ 0 t).toMeasure) (fun _ _ ↦ v₀) 0 1 ∧
      μ 0 0 ≠ μ 0 1 := by
  suffices h :
      ∃ (v₀ : EuclideanSpace ℝ (Fin (![2] 0)))
        (μs : ℕ → ∀ ℓ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] ℓ))))
        (v : ℕ → ∀ ℓ : Fin 1, ℝ → EuclideanSpace ℝ (Fin (![2] ℓ)) →
          EuclideanSpace ℝ (Fin (![2] ℓ)))
        (φ : ℕ → ℕ)
        (μ : ∀ ℓ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin (![2] ℓ)))),
        v₀ ≠ 0 ∧
        (∀ k ℓ, TauCeti.IsContinuityEquation (fun t ↦ (μs k ℓ t).toMeasure) (v k ℓ) 0 1) ∧
        (∀ k ℓ, ContinuousOn (μs k ℓ) (Icc (0 : ℝ) 1)) ∧
        (∀ k ℓ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
          ∀ᵐ w ∂(μs k ℓ t).toMeasure, ‖v k ℓ t w‖ ≤ 1) ∧
        (∀ k ℓ, ∀ t ∈ Icc (0 : ℝ) 1, μs k ℓ t ∈ compactBoxMeasures (![2] ℓ) 2) ∧
        (∀ k ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
          ∫ w, rowMean (![2] ℓ) w ∂(μs k ℓ t).toMeasure = 0) ∧
        StrictMono φ ∧
        (∀ ℓ, ∀ t ∈ Icc (0 : ℝ) 1, μ ℓ t ∈ compactBoxMeasures (![2] ℓ) 2) ∧
        (∀ ℓ, ContinuousOn (μ ℓ) (Icc (0 : ℝ) 1)) ∧
        (∀ ℓ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
          TauCeti.wassersteinEDist 2 (μ ℓ t).toMeasure (μ ℓ s).toMeasure ≤
            ENNReal.ofReal (1 * |t - s|)) ∧
        (∀ ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
          ∫ w, rowMean (![2] ℓ) w ∂(μ ℓ t).toMeasure = 0) ∧
        (∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc (0 : ℝ) 1,
          (TauCeti.wassersteinEDist 2 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε) ∧
        TauCeti.IsContinuityEquation (fun t ↦ (μ 0 t).toMeasure) (fun _ _ ↦ v₀) 0 1 ∧
        μ 0 0 ≠ μ 0 1 from h
  rw [← fin1_const_two_eq]
  let v₀ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • witnessDir
  have hv₀_ne : v₀ ≠ 0 := smul_ne_zero (by norm_num) witnessDir_ne_zero
  have hv₀_norm : ‖v₀‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [v₀, witnessDir_apply_zero, witnessDir_apply_one]; norm_num
  have hmap_eq : ∀ t : ℝ,
      (Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).map (· + t • v₀) = Measure.dirac (t • v₀) :=
    fun t ↦ by rw [Measure.map_dirac' (by fun_prop), zero_add]
  let μc : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun t ↦
    ⟨(Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))).map (· + t • v₀),
      by rw [hmap_eq t]; exact Measure.dirac.isProbabilityMeasure⟩
  have hμc_coe : ∀ t, (μc t).toMeasure = Measure.dirac (t • v₀) := fun t ↦ by
    simpa only [μc, ProbabilityMeasure.coe_mk] using hmap_eq t
  let μs : ℕ → ∀ _ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun _ _ ↦ μc
  let v : ℕ → ∀ _ : Fin 1, ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ _ _ _ ↦ v₀
  let φ : ℕ → ℕ := id
  let μ : ∀ _ : Fin 1, ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ μc
  have hcont : ∀ k ℓ, TauCeti.IsContinuityEquation (fun t ↦ (μs k ℓ t).toMeasure) (v k ℓ) 0 1 :=
    fun _ _ ↦ TauCeti.isContinuityEquation_map_add_smul (Measure.dirac 0) v₀ 0 1
  have hcurve : ∀ k ℓ, ContinuousOn (μs k ℓ) (Icc 0 1) := fun _ _ ↦ by
    refine Continuous.continuousOn <|
      ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr fun f ↦ ?_
    have heq : (fun t : ℝ ↦ ∫ w, f w ∂(μc t).toMeasure) = fun t : ℝ ↦ f (t • v₀) :=
      funext fun t ↦ by rw [hμc_coe, integral_dirac]
    rw [heq]; exact f.continuous.comp (continuous_id.smul continuous_const)
  have hv : ∀ k ℓ, ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) 1),
      ∀ᵐ w ∂(μs k ℓ t).toMeasure, ‖v k ℓ t w‖ ≤ 1 :=
    fun _ _ ↦ Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ hv₀_norm
  have hsupp : ∀ k ℓ, ∀ t ∈ Icc (0 : ℝ) 1, μs k ℓ t ∈ compactBoxMeasures 2 2 := fun _ _ t ht ↦ by
    rw [mem_compactBoxMeasures_iff]
    change (μc t).toMeasure (boxSet 2 2)ᶜ = 0
    rw [hμc_coe, Measure.dirac_apply' _ (measurableSet_boxSet 2 2).compl]
    refine Set.indicator_of_notMem (not_not.mpr (mem_boxSet_iff.mpr ?_)) _
    rw [show t • v₀ = (t / 2) • witnessDir by dsimp [v₀]; rw [smul_smul]; congr 1; ring]
    exact vecMaxNorm_smul_witnessDir (by linarith [ht.1]) (by linarith [ht.2])
  have hmean : ∀ k ℓ, ∀ t ∈ Icc (0 : ℝ) 1, ∫ w, rowMean 2 w ∂(μs k ℓ t).toMeasure = 0 :=
    fun _ _ t _ ↦ by
      change ∫ w, rowMean 2 w ∂(μc t).toMeasure = 0
      rw [hμc_coe, integral_dirac, map_smul, map_smul, rowMean_witnessDir, smul_zero, smul_zero]
  have hμ_lip : ∀ ℓ, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      TauCeti.wassersteinEDist 2 (μ ℓ t).toMeasure (μ ℓ s).toMeasure ≤
        ENNReal.ofReal (1 * |t - s|) := fun ℓ s hs t ht ↦ by
    have h := wassersteinEDist_le_of_isContinuityEquation zero_le_one (hcont 0 ℓ) (hcurve 0 ℓ)
      (hv 0 ℓ) (by norm_num : (1 : ℝ≥0∞) ≤ 2) (by simp) ht hs
    rwa [abs_sub_comm] at h
  have hunif_W2 : ∀ ℓ, ∀ ε > 0, ∃ N₀, ∀ k ≥ N₀, ∀ t ∈ Icc (0 : ℝ) 1,
      (TauCeti.wassersteinEDist 2 (μs (φ k) ℓ t).toMeasure (μ ℓ t).toMeasure).toReal < ε :=
    fun ℓ ε hε ↦ ⟨0, fun _ _ t _ ↦ by
      change (TauCeti.wassersteinEDist 2 (μc t).toMeasure (μc t).toMeasure).toReal < ε
      have h0 : TauCeti.wassersteinEDist 2 (μc t).toMeasure (μc t).toMeasure = 0 := by simp
      rw [h0, ENNReal.toReal_zero]; exact hε⟩
  have hnonstat : μ 0 0 ≠ μ 0 1 := fun heq ↦ by
    have hm : (μc 0).toMeasure ({0} : Set (EuclideanSpace ℝ (Fin 2))) =
        (μc 1).toMeasure ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      change (μ 0 0).toMeasure _ = (μ 0 1).toMeasure _
      rw [heq]
    rw [hμc_coe, hμc_coe, zero_smul, one_smul,
      Measure.dirac_apply' _ (measurableSet_singleton _),
      Measure.dirac_apply' _ (measurableSet_singleton _)] at hm
    simp [hv₀_ne.symm] at hm
  exact ⟨v₀, μs, v, φ, μ, hv₀_ne, hcont, hcurve, hv, hsupp, hmean, strictMono_id,
    fun ℓ ↦ hsupp 0 ℓ, fun ℓ ↦ hcurve 0 ℓ, hμ_lip, fun ℓ ↦ hmean 0 ℓ, hunif_W2, hcont 0 0, hnonstat⟩

end Papers.arxiv_2509_00133
