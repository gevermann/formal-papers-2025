module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krisanu Sarkar, "Learning Beyond Euclid:
   Curvature-Adaptive Generalization for Neural Networks on Manifolds", arXiv:2507.02999 (v1),
   https://arxiv.org/abs/2507.02999. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02999.CoveringNumbers

import PaperLib.Probability.EmpiricalProcess.LipschitzCovering
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Intrinsic Rademacher Complexity: Dudley & $d \ge 3$ Bounds (`arXiv:2507.02999v1`, Theorem 3)

Formalizes the universal Dudley entropy-integral bound and the intrinsic dimension $d \ge 3$
curvature-adaptive Rademacher complexity rate of Theorem 3 (`\label{thm:rademacher}`) from
Krisanu Sarkar, *Learning Beyond Euclid: Curvature-Adaptive Generalization for Neural Networks on
Manifolds* (`arXiv:2507.02999v1`, Section 3.3 and Appendix Proof of Theorem 3):

1. **Universal Dudley entropy integral bound**: on any compact metric space `M`, every subset
   `ℱ ⊆ Metric.lipschitzBoundedBySet M L B` is automatically pointwise separable and satisfies
   `populationRademacherComplexity (Fin n) μ ℱ ≤ dudleyObjective ℱ B n α` for all `α > 0`, hence
   also the infimal bound over `Ioi 0`.
2. **Dimension $d \ge 3$ curvature-adaptive rate**: splitting the Dudley entropy integral at
   $r_0 = \min(B, 4 L r_{\mathrm{inj}})$ and applying `integral_sqrt_mul_inv_pow_mul_log_le` to
   the curvature-explicit covering bound from `CoveringNumbers.lean` gives both a concrete
   finite-sample bound at $\alpha = n^{-1/d}$ and the asymptotic rate
   `=O[atTop] (rademacherRateTerm d κ_max L ·)`.

The dimension $d = 2$ partition-of-unity torus reduction and the unified $d \ge 2$ Theorem 3
follow in `Papers/arxiv-2507.02999/RademacherDimTwo.lean`.

## Main declarations (in `Papers.«arxiv-2507.02999»`)

- `hasCountablePointwiseDense_of_subset_lipschitzSet`
- `populationRademacherComplexity_le_dudleyObjective`
- `populationRademacherComplexity_le_sInf_dudleyObjective`
- `populationRademacherComplexity_le_of_dim_ge_three`
- `populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_ge_three`

## Source correspondence

- `main.tex` (`arXiv:2507.02999v1`): lines 124–135
  (`\label{thm:rademacher}`) and lines 481–568 (Appendix Proof of Theorem 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2507_02999

open Asymptotics Bundle CovariantDerivative Filter Function Manifold MeasureTheory Metric Module
  ProbabilityTheory Set TauCeti TauCeti.Manifold
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold NNReal RealInnerProductSpace
  TauCeti Topology

/-! ### 1. Automatic Pointwise Separability and Universal Dudley Entropy Integral Bound -/

section CompactMetricDudley

private lemma nonempty_of_isProbabilityMeasure {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ] : Nonempty M := by
  by_contra hne
  have h0 : μ (univ : Set M) = 0 := by
    rw [univ_eq_empty_iff.mpr (not_nonempty_iff.mp hne), measure_empty]
  have h1 : μ (univ : Set M) = 1 := measure_univ
  exact zero_ne_one (h0.symm.trans h1)

private lemma supCoveringNumber_lipschitz_lt_top {M : Type*} [MetricSpace M] [CompactSpace M]
    {L B ε : ℝ} (hL : 0 ≤ L) (hB : 0 < B) (hε : 0 < ε)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    supCoveringNumber univ ε ℱ < ⊤ := by
  by_cases hεB : ε ≤ 4 * B
  · let L₁ : ℝ := max L 1
    have hL₁ : 0 < L₁ := zero_lt_one.trans_le (le_max_right L 1)
    have hℱ₁ : ℱ ⊆ Metric.lipschitzBoundedBySet M L₁ B :=
      hℱ.trans (Metric.lipschitzBoundedBySet_mono (le_max_left L 1) le_rfl)
    have hcov := supCoveringNumber_lipschitz_le_pow_manifold_coveringNumber hL₁ hB hε hεB hℱ₁
    exact ENat.toENNReal_lt_top.mp (hcov.trans_lt ENNReal.ofReal_lt_top)
  · push Not at hεB
    have hle1 : supCoveringNumber univ ε ℱ ≤ 1 :=
      (supCoveringNumber_mono_set univ ε hℱ).trans
        (supCoveringNumber_lipschitzBoundedBySet_le_one_of_le hL hB.le (by linarith))
    exact hle1.trans_lt ENat.one_lt_top

/-- Any subclass `ℱ ⊆ Metric.lipschitzSet M L` on a compact metric space `M` inherits second
countability from `C(M, ℝ)` and therefore admits a countable pointwise-dense subset. -/
theorem hasCountablePointwiseDense_of_subset_lipschitzSet
    {M : Type*} [MetricSpace M] [CompactSpace M] {L : ℝ} {ℱ : Set (M → ℝ)}
    (hℱ : ℱ ⊆ Metric.lipschitzSet M L) :
    HasCountablePointwiseDense ℱ := by
  have : LocallyCompactSpace M := inferInstance
  have : SecondCountableTopology M := inferInstance
  have : SecondCountableTopology C(M, ℝ) := ContinuousMap.instSecondCountableTopology
  let S : Set C(M, ℝ) := {g : C(M, ℝ) | (g : M → ℝ) ∈ ℱ}
  have himg : (fun (g : C(M, ℝ)) (x : M) ↦ g x) '' S = ℱ := by
    ext f
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro ⟨g, hg, rfl⟩; exact hg
    · exact ⟨⟨f, Metric.continuous_of_mem_lipschitzSet (hℱ hf)⟩, hf, rfl⟩
  rw [← himg]
  exact hasCountablePointwiseDense_image_of_continuous S (fun (g : C(M, ℝ)) (x : M) ↦ g x)
    fun x ↦ continuous_eval_const x

/-- Universal Dudley entropy integral upper bound on `populationRademacherComplexity` for every
`α > 0`, `L ≥ 0`, `B > 0`, `n ≥ 1`, and bounded $L$-Lipschitz subclass
`ℱ ⊆ Metric.lipschitzBoundedBySet M L B` on a compact metric space `M`. Handles both `α < B`
and `B ≤ α` without totalized-integral pitfalls. -/
theorem populationRademacherComplexity_le_dudleyObjective
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B)
    {α : ℝ} (hα : 0 < α) :
    populationRademacherComplexity (Fin n) μ ℱ ≤ dudleyObjective ℱ B n α := by
  have _ : Nonempty M := nonempty_of_isProbabilityMeasure μ
  rcases eq_empty_or_nonempty ℱ with rfl | hne
  · rw [populationRademacherComplexity_empty, dudleyObjective_def]
    simp only [supCoveringNumber_empty, ENat.toNat_zero, Nat.cast_zero, Real.log_zero,
      Real.sqrt_zero, intervalIntegral.integral_zero, mul_zero, add_zero]
    positivity
  · have hsep : HasCountablePointwiseDense ℱ :=
      hasCountablePointwiseDense_of_subset_lipschitzSet (hℱ.trans fun _ hf ↦ hf.2)
    have hmeas : ∀ f ∈ ℱ, Measurable f := fun f hf ↦
      (Metric.continuous_of_mem_lipschitzSet (hℱ hf).2).measurable
    have hbdd : ∀ f ∈ ℱ, ∀ z : M, |f z| ≤ B := fun f hf z ↦ (hℱ hf).1 z
    let g : ℝ → ℝ := fun ε ↦ √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))
    have hg_anti : ∀ {a b : ℝ}, 0 < a → a ≤ b → g b ≤ g a := fun {a b} ha hab ↦ by
      have ha_fin : supCoveringNumber univ a ℱ < ⊤ :=
        supCoveringNumber_lipschitz_lt_top hL hB ha hℱ
      have hanti : supCoveringNumber univ b ℱ ≤ supCoveringNumber univ a ℱ :=
        supCoveringNumber_anti univ hab ℱ
      have hb_fin : supCoveringNumber univ b ℱ < ⊤ := hanti.trans_lt ha_fin
      have hb_pos : 0 < supCoveringNumber univ b ℱ := supCoveringNumber_pos_iff.mpr hne
      rw [← ENat.natCast_toNat ha_fin.ne, ← ENat.natCast_toNat hb_fin.ne] at hanti
      have hnat_le : (supCoveringNumber univ b ℱ).toNat ≤ (supCoveringNumber univ a ℱ).toNat := by
        exact_mod_cast hanti
      have hb_nat_pos : (0 : ℝ) < (supCoveringNumber univ b ℱ).toNat := by
        have h1 : (1 : ℕ∞) ≤ supCoveringNumber univ b ℱ := Order.one_le_iff_pos.mpr hb_pos
        rw [← ENat.natCast_toNat hb_fin.ne] at h1
        have h1' : 1 ≤ (supCoveringNumber univ b ℱ).toNat := by exact_mod_cast h1
        positivity
      exact Real.sqrt_le_sqrt (Real.log_le_log hb_nat_pos (Nat.cast_le.mpr hnat_le))
    rcases le_or_gt B α with hBα | hαB
    · have hg_zero : ∀ ε ∈ Icc B α, g ε = 0 := fun ε hε ↦ by
        have hle1 : supCoveringNumber univ ε ℱ ≤ 1 :=
          (supCoveringNumber_mono_set univ ε hℱ).trans
            (supCoveringNumber_lipschitzBoundedBySet_le_one_of_le hL hB.le hε.1)
        have hge1 : (1 : ℕ∞) ≤ supCoveringNumber univ ε ℱ :=
          Order.one_le_iff_pos.mpr (supCoveringNumber_pos_iff.mpr hne)
        have heq1 : supCoveringNumber univ ε ℱ = 1 := le_antisymm hle1 hge1
        simp [g, heq1]
      have hint_zero : ∫ ε in α..B, g ε = 0 := by
        rw [intervalIntegral.integral_symm B α, intervalIntegral.integral_of_le hBα]
        rw [setIntegral_eq_zero_of_forall_eq_zero fun ε (hε : ε ∈ Ioc B α) ↦
            hg_zero ε ⟨hε.1.le, hε.2⟩,
          neg_zero]
      rw [dudleyObjective_def]
      change 4 * α + (12 / √(n : ℝ)) * ∫ ε in α..B, g ε ≥ _
      rw [hint_zero, mul_zero, add_zero]
      obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
      rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd hlim,
        populationRademacherComplexity_def]
      refine (integral_mono
        (integrable_empiricalRademacherComplexity_of_bdd μ hcnt
          (fun f hf ↦ hmeas f (hsub hf)) hB.le fun f hf ↦ hbdd f (hsub hf))
        (integrable_const (4 * α)) fun x ↦ ?_).trans_eq (by simp [probReal_univ])
      rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
      have h1 := (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity
        ⟨B, fun f hf i ↦ hbdd f hf (x i)⟩).trans
        (absEmpiricalRademacherComplexity_le_of_bdd hB.le fun f hf i ↦ hbdd f hf (x i))
      linarith
    · let N : ℝ → ℝ := fun ε ↦ ((supCoveringNumber univ ε ℱ).toNat : ℝ)
      have hN_anti : ∀ ⦃a b : ℝ⦄, α ≤ a → a ≤ b → b < B → N b ≤ N a := by
        intro a b ha hab _
        have ha_fin : supCoveringNumber univ a ℱ < ⊤ :=
          supCoveringNumber_lipschitz_lt_top hL hB (hα.trans_le ha) hℱ
        have hanti : supCoveringNumber univ b ℱ ≤ supCoveringNumber univ a ℱ :=
          supCoveringNumber_anti univ hab ℱ
        have hb_fin : supCoveringNumber univ b ℱ < ⊤ := hanti.trans_lt ha_fin
        rw [← ENat.natCast_toNat ha_fin.ne, ← ENat.natCast_toNat hb_fin.ne] at hanti
        dsimp only [N]
        exact_mod_cast hanti
      have hN_ge : ∀ ε ∈ Ico α B, 1 ≤ N ε := fun ε hε ↦ by
        have hfin : supCoveringNumber univ ε ℱ < ⊤ :=
          supCoveringNumber_lipschitz_lt_top hL hB (hα.trans_le hε.1) hℱ
        have h1 : (1 : ℕ∞) ≤ supCoveringNumber univ ε ℱ :=
          Order.one_le_iff_pos.mpr (supCoveringNumber_pos_iff.mpr hne)
        rw [← ENat.natCast_toNat hfin.ne] at h1
        dsimp only [N]
        exact_mod_cast h1
      have hN_cov : ∀ ε ∈ Ico α B, supCoveringNumber univ ε ℱ ≤ ENNReal.ofReal (N ε) :=
        fun ε hε ↦ by
          have hfin : supCoveringNumber univ ε ℱ < ⊤ :=
            supCoveringNumber_lipschitz_lt_top hL hB (hα.trans_le hε.1) hℱ
          rw [← ENat.natCast_toNat hfin.ne, ENat.toENNReal_coe, ENNReal.ofReal_natCast]
      have hint : IntervalIntegrable g volume α B := by
        have hantiOn : AntitoneOn g (uIcc α B) := by
          rw [uIcc_of_le hαB.le]
          intro a ha _ _ hab
          exact hg_anti (hα.trans_le ha.1) hab
        exact hantiOn.intervalIntegrable
      rw [dudleyObjective_def]
      exact populationRademacherComplexity_le_dudley_truncated_of_pos μ hn (Ω := univ)
        (by simp) hne hsep hmeas hB.le hbdd (fun f hf y _ ↦ hbdd f hf y)
        hα hαB.le hN_anti hN_ge hN_cov hint

/-- Infimal Dudley entropy integral upper bound from Theorem 3 (`main.tex:128, 497`):
$\mathrm{Rad}_n(\mathcal{F}) \le \inf_{\alpha > 0} \{4\alpha + \frac{12}{\sqrt{n}} \int_\alpha^B
\sqrt{\log N_\infty(\varepsilon, \mathcal{F})}\,\mathrm{d}\varepsilon\}$. -/
theorem populationRademacherComplexity_le_sInf_dudleyObjective
    {M : Type*} [MetricSpace M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 0 < n) {L B : ℝ} (hL : 0 ≤ L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    populationRademacherComplexity (Fin n) μ ℱ ≤
      sInf (dudleyObjective ℱ B n '' Ioi 0) := by
  refine le_csInf ⟨dudleyObjective ℱ B n 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨α, hα, rfl⟩
  exact populationRademacherComplexity_le_dudleyObjective μ hn hL hB hℱ hα

end CompactMetricDudley

/-! ### 2. Dimension $d \ge 3$ Curvature-Adaptive Rademacher Bound (`main.tex:132, 501–561`) -/

section DimGeThreeRademacher

private lemma one_le_log_four : 1 ≤ Real.log (4 : ℝ) := by
  have hexp : Real.exp 1 < 4 := Real.exp_one_lt_three.trans (by norm_num)
  exact (Real.log_lt_log (Real.exp_pos 1) hexp).le.trans' (by rw [Real.log_exp])

/-- Explicit finite-sample Dudley rate bound on compact smooth boundaryless Riemannian manifolds of
intrinsic dimension $d \ge 3$, valid for all $n \ge 1$ with
$n^{-1/d} \le \min(B, 4 L r_{\mathrm{inj}})$ where $0 < r_{\mathrm{inj}} \le \mathrm{inj}(M)$. -/
theorem populationRademacherComplexity_le_of_dim_ge_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B)
    {r_inj : ℝ} (hr_pos : 0 < r_inj) (hr_inj : ENNReal.ofReal r_inj ≤ injectivityRadius I M) :
    let d := Module.finrank ℝ E
    let r₀ := min B (4 * L * r_inj)
    let C₀ := (TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) *
      (2 : ℝ) ^ d * Real.exp (((d : ℝ) / 4) * curvaturePenalty κ_max L * B) *
      (Real.log (B / r₀) + 1)
    let M_tail := √(Real.log ((supCoveringNumber univ r₀ ℱ).toNat : ℝ))
    0 < r₀ ∧ 0 < C₀ ∧ 0 ≤ M_tail ∧
      ∀ {n : ℕ}, 0 < n → (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ r₀ →
        populationRademacherComplexity (Fin n) μ ℱ ≤
          4 / (n : ℝ) ^ (1 / (d : ℝ)) +
          12 * √(C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))) *
            (2 / ((d : ℝ) - 2)) / (n : ℝ) ^ (1 / (d : ℝ)) +
          12 * M_tail * B / √(n : ℝ) := by
  intro d r₀ C₀ M_tail
  have hdim1 : 1 ≤ d := by omega
  have hr₀_pos : 0 < r₀ := lt_min hB (by positivity)
  have hr₀_le_B : r₀ ≤ B := min_le_left _ _
  have hr₀_le_inj : r₀ ≤ 4 * L * r_inj := min_le_right _ _
  have hvol_pos : 0 < TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d :=
    div_pos (TauCeti.riemannianTotalVolume_pos (I := I) (M := M))
      (euclideanUnitBallVolume_pos hdim1)
  have hlog_Br₀_nn : 0 ≤ Real.log (B / r₀) := Real.log_nonneg ((one_le_div hr₀_pos).mpr hr₀_le_B)
  have hC₀_pos : 0 < C₀ := by
    dsimp only [C₀]
    positivity
  have hM_nn : 0 ≤ M_tail := Real.sqrt_nonneg _
  refine ⟨hr₀_pos, hC₀_pos, hM_nn, fun {n} hn hα_le_r₀ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  let α : ℝ := (n : ℝ) ^ (-(1 / (d : ℝ)))
  have hα_pos : 0 < α := Real.rpow_pos_of_pos hn_pos _
  have hα_le_B : α ≤ B := hα_le_r₀.trans hr₀_le_B
  let g : ℝ → ℝ := fun ε ↦ √(Real.log ((supCoveringNumber univ ε ℱ).toNat : ℝ))
  have hdud := populationRademacherComplexity_le_dudleyObjective μ hn hL.le hB hℱ hα_pos
  rw [dudleyObjective_def] at hdud
  have hg_int_αB : IntervalIntegrable g volume α B := by
    have hanti : AntitoneOn g (uIcc α B) := by
      rw [uIcc_of_le hα_le_B]
      intro a ha b _ hab
      rcases eq_empty_or_nonempty ℱ with rfl | hne
      · simp [g]
      · have ha_pos : 0 < a := hα_pos.trans_le ha.1
        have ha_fin : supCoveringNumber univ a ℱ < ⊤ :=
          supCoveringNumber_lipschitz_lt_top hL.le hB ha_pos hℱ
        have hsup : supCoveringNumber univ b ℱ ≤ supCoveringNumber univ a ℱ :=
          supCoveringNumber_anti univ hab ℱ
        have hb_fin : supCoveringNumber univ b ℱ < ⊤ := hsup.trans_lt ha_fin
        have hb_pos : 0 < supCoveringNumber univ b ℱ := supCoveringNumber_pos_iff.mpr hne
        rw [← ENat.natCast_toNat ha_fin.ne, ← ENat.natCast_toNat hb_fin.ne] at hsup
        have hnat_le : (supCoveringNumber univ b ℱ).toNat ≤ (supCoveringNumber univ a ℱ).toNat := by
          exact_mod_cast hsup
        have hb_nat_pos : (0 : ℝ) < (supCoveringNumber univ b ℱ).toNat := by
          have h1 : (1 : ℕ∞) ≤ supCoveringNumber univ b ℱ := Order.one_le_iff_pos.mpr hb_pos
          rw [← ENat.natCast_toNat hb_fin.ne] at h1
          have h1' : 1 ≤ (supCoveringNumber univ b ℱ).toNat := by exact_mod_cast h1
          positivity
        exact Real.sqrt_le_sqrt (Real.log_le_log hb_nat_pos (Nat.cast_le.mpr hnat_le))
    exact hanti.intervalIntegrable
  have hg_int_αr₀ : IntervalIntegrable g volume α r₀ :=
    hg_int_αB.mono_set (uIcc_subset_uIcc_left (by
      rw [uIcc_of_le hα_le_B]; exact ⟨hα_le_r₀, hr₀_le_B⟩))
  have hg_int_r₀B : IntervalIntegrable g volume r₀ B :=
    hg_int_αB.mono_set (uIcc_subset_uIcc_right (by
      rw [uIcc_of_le hα_le_B]; exact ⟨hα_le_r₀, hr₀_le_B⟩))
  have hsplit : ∫ ε in α..B, g ε = (∫ ε in α..r₀, g ε) + ∫ ε in r₀..B, g ε :=
    (intervalIntegral.integral_add_adjacent_intervals hg_int_αr₀ hg_int_r₀B).symm
  have htail_int : ∫ ε in r₀..B, g ε ≤ M_tail * B := by
    have hpt : ∀ ε ∈ Icc r₀ B, g ε ≤ M_tail := fun ε hε ↦ by
      rcases eq_empty_or_nonempty ℱ with rfl | hne
      · simp [g, M_tail]
      · have hr₀_fin : supCoveringNumber univ r₀ ℱ < ⊤ :=
          supCoveringNumber_lipschitz_lt_top hL.le hB hr₀_pos hℱ
        have hsup : supCoveringNumber univ ε ℱ ≤ supCoveringNumber univ r₀ ℱ :=
          supCoveringNumber_anti univ hε.1 ℱ
        have hε_fin : supCoveringNumber univ ε ℱ < ⊤ := hsup.trans_lt hr₀_fin
        have hε_pos : 0 < supCoveringNumber univ ε ℱ := supCoveringNumber_pos_iff.mpr hne
        rw [← ENat.natCast_toNat hr₀_fin.ne, ← ENat.natCast_toNat hε_fin.ne] at hsup
        have hnat_le :
            (supCoveringNumber univ ε ℱ).toNat ≤ (supCoveringNumber univ r₀ ℱ).toNat := by
          exact_mod_cast hsup
        have hε_nat_pos : (0 : ℝ) < (supCoveringNumber univ ε ℱ).toNat := by
          have h1 : (1 : ℕ∞) ≤ supCoveringNumber univ ε ℱ := Order.one_le_iff_pos.mpr hε_pos
          rw [← ENat.natCast_toNat hε_fin.ne] at h1
          have h1' : 1 ≤ (supCoveringNumber univ ε ℱ).toNat := by exact_mod_cast h1
          positivity
        exact Real.sqrt_le_sqrt (Real.log_le_log hε_nat_pos (Nat.cast_le.mpr hnat_le))
    calc ∫ ε in r₀..B, g ε
        ≤ ∫ _ε in r₀..B, M_tail :=
          intervalIntegral.integral_mono_on hr₀_le_B hg_int_r₀B intervalIntegrable_const hpt
      _ = M_tail * (B - r₀) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ M_tail * B := mul_le_mul_of_nonneg_left (by linarith) hM_nn
  let h_major : ℝ → ℝ := fun ε ↦ √(C₀ * (2 * L / ε) ^ d * Real.log (4 * r₀ / ε))
  have hh_int : IntervalIntegrable h_major volume α r₀ :=
    intervalIntegrable_sqrt_mul_inv_pow_mul_log hα_pos hα_le_r₀
  have hpt_main : ∀ ε ∈ Icc α r₀, g ε ≤ h_major ε := fun ε hε ↦ by
    have hε_pos : 0 < ε := hα_pos.trans_le hε.1
    have hεB : ε ≤ 4 * B := hε.2.trans (hr₀_le_B.trans (by linarith))
    have hinj_ε : ENNReal.ofReal (ε / (4 * L)) ≤ injectivityRadius I M := by
      refine (ENNReal.ofReal_le_ofReal ?_).trans hr_inj
      rw [div_le_iff₀ (by positivity)]
      exact hε.2.trans (hr₀_le_inj.trans_eq (by ring))
    have hcov_log := log_supCoveringNumber_lipschitz_curvaturePenalty_le hdim1 hcurv hL hB hε_pos
      hεB hinj_ε hℱ
    have hexp_le : Real.exp (((d : ℝ) / 4) * curvaturePenalty κ_max L * ε) ≤
        Real.exp (((d : ℝ) / 4) * curvaturePenalty κ_max L * B) := by
      refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hε.2.trans hr₀_le_B) ?_)
      exact mul_nonneg (by positivity) (curvaturePenalty_nonneg hL.le)
    have hpow_eq : (4 * L / ε) ^ d = (2 : ℝ) ^ d * (2 * L / ε) ^ d := by
      rw [← mul_pow, show 2 * (2 * L / ε) = 4 * L / ε by ring]
    have hlog_split : Real.log (4 * B / ε) = Real.log (B / r₀) + Real.log (4 * r₀ / ε) := by
      rw [show 4 * B / ε = (B / r₀) * (4 * r₀ / ε) by field_simp [hr₀_pos.ne', hε_pos.ne'],
        Real.log_mul (div_pos hB hr₀_pos).ne' (div_pos (by positivity) hε_pos).ne']
    have hlog4r₀ : 1 ≤ Real.log (4 * r₀ / ε) := by
      have h4 : (4 : ℝ) ≤ 4 * r₀ / ε := (le_div_iff₀ hε_pos).mpr (by linarith [hε.2])
      exact one_le_log_four.trans (Real.log_le_log (by norm_num) h4)
    have hlog_le : Real.log (4 * B / ε) ≤ (Real.log (B / r₀) + 1) * Real.log (4 * r₀ / ε) := by
      rw [hlog_split, add_mul, one_mul]
      exact add_le_add (le_mul_of_one_le_right hlog_Br₀_nn hlog4r₀) le_rfl
    refine Real.sqrt_le_sqrt (hcov_log.trans ?_)
    calc ((TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) *
            (4 * L / ε) ^ d * Real.exp (((d : ℝ) / 4) * curvaturePenalty κ_max L * ε)) *
            Real.log (4 * B / ε)
        ≤ ((TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) *
            ((2 : ℝ) ^ d * (2 * L / ε) ^ d) *
            Real.exp (((d : ℝ) / 4) * curvaturePenalty κ_max L * B)) *
            ((Real.log (B / r₀) + 1) * Real.log (4 * r₀ / ε)) := by
          refine mul_le_mul ?_ hlog_le (Real.log_nonneg ((one_le_div hε_pos).mpr hεB))
            (by positivity)
          rw [hpow_eq]
          exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = C₀ * (2 * L / ε) ^ d * Real.log (4 * r₀ / ε) := by dsimp only [C₀]; ring
  have hmain_int : ∫ ε in α..r₀, g ε ≤
      √(C₀ * (2 * L) ^ d * Real.log (4 * r₀ / α)) * (2 / ((d : ℝ) - 2)) *
        α ^ (1 - (d : ℝ) / 2) :=
    (intervalIntegral.integral_mono_on hα_le_r₀ hg_int_αr₀ hh_int hpt_main).trans
      (integral_sqrt_mul_inv_pow_mul_log_le hdim hα_pos hα_le_r₀ hC₀_pos hL)
  have hlog_eq : Real.log (4 * r₀ / α) = Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ) := by
    rw [div_eq_mul_inv, show α⁻¹ = (n : ℝ) ^ (1 / (d : ℝ)) by
        dsimp only [α]; rw [Real.rpow_neg hn_pos.le, inv_inv],
      Real.log_mul (by positivity) (Real.rpow_pos_of_pos hn_pos _).ne',
      Real.log_rpow hn_pos]
  have hα_pow_eq : α ^ (1 - (d : ℝ) / 2) = √(n : ℝ) / (n : ℝ) ^ (1 / (d : ℝ)) := by
    dsimp only [α]
    rw [← Real.rpow_mul hn_pos.le]
    have hexp : -(1 / (d : ℝ)) * (1 - (d : ℝ) / 2) = 1 / 2 - 1 / (d : ℝ) := by
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hd0]; ring
    rw [hexp, Real.rpow_sub hn_pos, Real.sqrt_eq_rpow]
  have hα_eq_div : 4 * α = 4 / (n : ℝ) ^ (1 / (d : ℝ)) := by
    dsimp only [α]
    rw [one_div, Real.rpow_neg hn_pos.le, ← div_eq_mul_inv]
  have hrad_comb :
      (12 / √(n : ℝ)) * (√(C₀ * (2 * L) ^ d * Real.log (4 * r₀ / α)) * (2 / ((d : ℝ) - 2)) *
          α ^ (1 - (d : ℝ) / 2)) =
        12 * √(C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))) *
          (2 / ((d : ℝ) - 2)) / (n : ℝ) ^ (1 / (d : ℝ)) := by
    rw [hlog_eq, hα_pow_eq]
    have hsn0 : √(n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
    field_simp [hsn0]
  calc populationRademacherComplexity (Fin n) μ ℱ
      ≤ 4 * α + (12 / √(n : ℝ)) * ((∫ ε in α..r₀, g ε) + ∫ ε in r₀..B, g ε) := by
        rw [← hsplit]; exact hdud
    _ ≤ 4 * α + (12 / √(n : ℝ)) *
          ((√(C₀ * (2 * L) ^ d * Real.log (4 * r₀ / α)) * (2 / ((d : ℝ) - 2)) *
              α ^ (1 - (d : ℝ) / 2)) + M_tail * B) := by
        gcongr
    _ = 4 / (n : ℝ) ^ (1 / (d : ℝ)) +
          12 * √(C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))) *
            (2 / ((d : ℝ) - 2)) / (n : ℝ) ^ (1 / (d : ℝ)) +
          12 * M_tail * B / √(n : ℝ) := by
        rw [mul_add, ← add_assoc, hα_eq_div, hrad_comb]; ring

/-- Asymptotic $\mathcal{O}\!\left(n^{-1/d}\sqrt{d\log(L\sqrt{n}) + \psi(\kappa_{\max}, L)}\right)$
rate bound for `populationRademacherComplexity` on compact smooth boundaryless Riemannian manifolds
of dimension $d \ge 3$ (`main.tex:132`). -/
theorem populationRademacherComplexity_isBigO_rademacherRateTerm_of_dim_ge_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M]
    [MeasurableSpace M] [BorelSpace M]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (hdim : 3 ≤ Module.finrank ℝ E)
    {κ_min κ_max : ℝ} (hcurv : HasSectionalCurvatureBounds I M κ_min κ_max)
    (μ : Measure M) [IsProbabilityMeasure μ]
    {L B : ℝ} (hL : 0 < L) (hB : 0 < B)
    {ℱ : Set (M → ℝ)} (hℱ : ℱ ⊆ Metric.lipschitzBoundedBySet M L B) :
    (fun n : ℕ ↦ populationRademacherComplexity (Fin n) μ ℱ) =O[atTop]
      (fun n : ℕ ↦ rademacherRateTerm (Module.finrank ℝ E) κ_max L n) := by
  let d := Module.finrank ℝ E
  obtain ⟨r_inj, -, hr_enn, hr_lt⟩ :=
    ENNReal.lt_iff_exists_real_btwn.mp (injectivityRadius_pos_of_compactSpace (I := I) (M := M))
  have hr_pos : 0 < r_inj := ENNReal.ofReal_pos.mp hr_enn
  obtain ⟨hr₀_pos, hC₀_pos, hM_nn, hbound⟩ :=
    populationRademacherComplexity_le_of_dim_ge_three hdim hcurv μ hL hB hℱ hr_pos hr_lt.le
  let r₀ := min B (4 * L * r_inj)
  let C₀ := (TauCeti.riemannianTotalVolume I M / euclideanUnitBallVolume d) *
    (2 : ℝ) ^ d * Real.exp (((d : ℝ) / 4) * curvaturePenalty κ_max L * B) *
    (Real.log (B / r₀) + 1)
  let M_tail := √(Real.log ((supCoveringNumber univ r₀ ℱ).toNat : ℝ))
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  let K_log : ℝ := |Real.log (4 * r₀)| + 2 * |Real.log L| + 1
  let C_total : ℝ := 4 + 12 * √(C₀ * (2 * L) ^ d * K_log) * (2 / ((d : ℝ) - 2)) + 12 * M_tail * B
  refine Asymptotics.IsBigO.of_bound C_total ?_
  let N₀ : ℕ := max 1 (max (Nat.ceil (r₀ ^ (-(d : ℝ))) + 1)
    (max (Nat.ceil ((2 / L) ^ 2) + 1) (Nat.ceil (Real.exp (K_log + 2 * |Real.log L|)) + 1)))
  rw [eventually_atTop]
  refine ⟨N₀, fun n hnN ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_left _ _).trans hnN
  have hn_pos : 0 < n := by omega
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn_real_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hα_le_r₀ : (n : ℝ) ^ (-(1 / (d : ℝ))) ≤ r₀ := by
    have h1 : (Nat.ceil (r₀ ^ (-(d : ℝ))) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hnN
    have hrpow_gt : r₀ ^ (-(d : ℝ)) < (n : ℝ) := (Nat.le_ceil _).trans_lt (by linarith)
    have hbase : r₀ = (r₀ ^ (-(d : ℝ))) ^ (-(1 / (d : ℝ))) := by
      rw [← Real.rpow_mul hr₀_pos.le, neg_mul_neg, mul_one_div_cancel hd_pos.ne', Real.rpow_one]
    rw [hbase]
    exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr₀_pos _) hrpow_gt.le
      (neg_nonpos.mpr (div_nonneg zero_le_one hd_pos.le))
  have hLsn_ge2 : 2 ≤ L * √(n : ℝ) := by
    have h1 : (Nat.ceil ((2 / L) ^ 2) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans
        hnN
    have h2 : (2 / L) ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by linarith)
    have h3 : 2 / L ≤ √(n : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / L)]
      exact Real.sqrt_le_sqrt h2
    exact (div_le_iff₀ hL).mp h3 |>.trans_eq (mul_comm _ _)
  have hlog_n_ge : K_log + 2 * |Real.log L| ≤ Real.log (n : ℝ) := by
    have h1 : (Nat.ceil (Real.exp (K_log + 2 * |Real.log L|)) : ℝ) + 1 ≤ (n : ℝ) := by
      exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _) |>.trans (le_max_right _ _)).trans
        hnN
    have hexp_lt : Real.exp (K_log + 2 * |Real.log L|) < (n : ℝ) :=
      (Nat.le_ceil _).trans_lt (by linarith)
    have hlt := Real.log_lt_log (Real.exp_pos _) hexp_lt
    rw [Real.log_exp] at hlt
    exact hlt.le
  have hlogLsn_ge : (1 / 2 : ℝ) ≤ Real.log (L * √(n : ℝ)) := by
    have h2e : Real.exp (1 / 2 : ℝ) < 2 := by
      have h1 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; norm_num
      have h2 : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := h1 ▸ Real.exp_one_lt_three.trans (by norm_num)
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h2
    have hle := Real.log_le_log (Real.exp_pos _) (h2e.le.trans hLsn_ge2)
    rwa [Real.log_exp] at hle
  have harg_ge1 : 1 ≤ (d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L := by
    have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
    nlinarith [curvaturePenalty_nonneg (κ := κ_max) hL.le]
  have hsqrt_ge1 : 1 ≤ √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
    simpa [Real.sqrt_one] using Real.sqrt_le_sqrt harg_ge1
  have hlog_n_eq : Real.log (n : ℝ) = 2 * Real.log (L * √(n : ℝ)) - 2 * Real.log L := by
    rw [Real.log_mul hL.ne' (Real.sqrt_pos.mpr hn_real_pos).ne', Real.log_sqrt hn_real_pos.le]
    ring
  have hlog_cmp : Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ) ≤
      K_log * ((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
    have h4r₀ : Real.log (4 * r₀) ≤ |Real.log (4 * r₀)| := le_abs_self _
    have h2L : -Real.log L ≤ |Real.log L| := neg_le_abs _
    have hlogLsn_nn : 0 ≤ Real.log (L * √(n : ℝ)) := by linarith
    have h1d : (1 / (d : ℝ)) * Real.log (n : ℝ) ≤ Real.log (n : ℝ) := by
      have hd1 : (1 : ℝ) ≤ (d : ℝ) := by linarith [show (3 : ℝ) ≤ (d : ℝ) by exact_mod_cast hdim]
      exact mul_le_of_le_one_left (Real.log_nonneg hn_ge1) ((div_le_one hd_pos).mpr hd1)
    have hlogn_bd : Real.log (n : ℝ) ≤ 2 * Real.log (L * √(n : ℝ)) + 2 * |Real.log L| := by
      linarith [hlog_n_eq, h2L]
    have hpart1 : |Real.log (4 * r₀)| + 2 * |Real.log L| ≤ Real.log (n : ℝ) := by
      dsimp only [K_log] at hlog_n_ge; linarith [abs_nonneg (Real.log L)]
    have hmain_arg : Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ) ≤
        K_log * ((d : ℝ) * Real.log (L * √(n : ℝ))) := by
      have hsum_le : |Real.log (4 * r₀)| + (1 / (d : ℝ)) * Real.log (n : ℝ) ≤
          (|Real.log (4 * r₀)| + 2 * |Real.log L|) + 2 * Real.log (L * √(n : ℝ)) := by
        linarith
      have hA : |Real.log (4 * r₀)| + 2 * |Real.log L| ≤
          (|Real.log (4 * r₀)| + 2 * |Real.log L|) * ((d : ℝ) * Real.log (L * √(n : ℝ))) := by
        have h32 : (1 : ℝ) ≤ (d : ℝ) * Real.log (L * √(n : ℝ)) := by
          have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
          nlinarith
        exact le_mul_of_one_le_right (by positivity) h32
      have hB_term : 2 * Real.log (L * √(n : ℝ)) ≤ 1 * ((d : ℝ) * Real.log (L * √(n : ℝ))) := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 2 ≤ d)
        nlinarith
      dsimp only [K_log]
      linarith
    exact hmain_arg.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (curvaturePenalty_nonneg hL.le)) (by dsimp only [K_log]; positivity))
  have hsqrt_n_le : (n : ℝ) ^ (1 / (d : ℝ)) ≤ √(n : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) (by exact_mod_cast (by omega : 2 ≤ d)))
  have h_fin := hbound hn_pos hα_le_r₀
  have hrad_nn : 0 ≤ populationRademacherComplexity (Fin n) μ ℱ := by
    have hsep := hasCountablePointwiseDense_of_subset_lipschitzSet (hℱ.trans fun _ hf ↦ hf.2)
    obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    have hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ B := fun f hf z ↦ (hℱ hf).1 z
    rw [populationRademacherComplexity_eq_of_pointwiseDense μ (Fin n) hsub hbdd hlim,
      populationRademacherComplexity_def]
    exact integral_nonneg fun x ↦ by
      rw [← empiricalRademacherComplexity_eq_of_pointwiseDense hsub hbdd hlim x]
      exact empiricalRademacherComplexity_nonneg ⟨B, fun f hf i ↦ hbdd f hf (x i)⟩
  have hterm1 : 4 / (n : ℝ) ^ (1 / (d : ℝ)) ≤ 4 * rademacherRateTerm d κ_max L n := by
    rw [rademacherRateTerm_def]
    calc 4 / (n : ℝ) ^ (1 / (d : ℝ))
        = 4 * (1 / (n : ℝ) ^ (1 / (d : ℝ))) := by ring
      _ ≤ 4 * (√((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) /
            (n : ℝ) ^ (1 / (d : ℝ))) := by
          gcongr
  have hterm2 : 12 * √(C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))) *
      (2 / ((d : ℝ) - 2)) / (n : ℝ) ^ (1 / (d : ℝ)) ≤
      (12 * √(C₀ * (2 * L) ^ d * K_log) * (2 / ((d : ℝ) - 2))) *
        rademacherRateTerm d κ_max L n := by
    rw [rademacherRateTerm_def]
    have hsq : √(C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))) ≤
        √(C₀ * (2 * L) ^ d * K_log) *
          √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by
      rw [← Real.sqrt_mul (mul_nonneg (mul_nonneg hC₀_pos.le (pow_nonneg (by positivity) d))
        (by dsimp only [K_log]; positivity))]
      refine Real.sqrt_le_sqrt ?_
      calc C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))
          ≤ C₀ * (2 * L) ^ d *
              (K_log * ((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L)) :=
            mul_le_mul_of_nonneg_left hlog_cmp
              (mul_nonneg hC₀_pos.le (pow_nonneg (by positivity) d))
        _ = (C₀ * (2 * L) ^ d * K_log) *
              ((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) := by ring
    have hd2_nn : 0 ≤ 2 / ((d : ℝ) - 2) := by
      have : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hdim
      exact div_nonneg zero_le_two (by linarith)
    calc 12 * √(C₀ * (2 * L) ^ d * (Real.log (4 * r₀) + (1 / (d : ℝ)) * Real.log (n : ℝ))) *
          (2 / ((d : ℝ) - 2)) / (n : ℝ) ^ (1 / (d : ℝ))
        ≤ 12 * (√(C₀ * (2 * L) ^ d * K_log) *
            √((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L)) *
            (2 / ((d : ℝ) - 2)) / (n : ℝ) ^ (1 / (d : ℝ)) := by
          gcongr
      _ = (12 * √(C₀ * (2 * L) ^ d * K_log) * (2 / ((d : ℝ) - 2))) *
            (√((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) /
              (n : ℝ) ^ (1 / (d : ℝ))) := by ring
  have hterm3 : 12 * M_tail * B / √(n : ℝ) ≤
      (12 * M_tail * B) * rademacherRateTerm d κ_max L n := by
    rw [rademacherRateTerm_def]
    have hinv : 1 / √(n : ℝ) ≤ 1 / (n : ℝ) ^ (1 / (d : ℝ)) :=
      one_div_le_one_div_of_le (Real.rpow_pos_of_pos hn_real_pos _) hsqrt_n_le
    calc 12 * M_tail * B / √(n : ℝ)
        = (12 * M_tail * B) * (1 / √(n : ℝ)) := by ring
      _ ≤ (12 * M_tail * B) * (1 / (n : ℝ) ^ (1 / (d : ℝ))) := by gcongr
      _ ≤ (12 * M_tail * B) *
            (√((d : ℝ) * Real.log (L * √(n : ℝ)) + curvaturePenalty κ_max L) /
              (n : ℝ) ^ (1 / (d : ℝ))) := by
          gcongr
  rw [Real.norm_of_nonneg hrad_nn, Real.norm_of_nonneg (rademacherRateTerm_nonneg d κ_max L n)]
  dsimp only [C_total]
  linarith

end DimGeThreeRademacher

end Papers.arxiv_2507_02999

end
