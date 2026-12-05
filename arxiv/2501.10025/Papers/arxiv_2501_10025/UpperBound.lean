module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaolong Liu, Matey Neykov, "Robust density
   estimation over star-shaped density classes", arXiv:2501.10025,
   https://arxiv.org/abs/2501.10025. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_10025.SieveEstimator

import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Kernel.Composition.Comp
import Mathlib.Probability.Kernel.Composition.CompNotation

/-!
# Minimax Upper Bound (`arxiv-2501.10025`)

Formalizes the integrated tail risk bound `lemma:lemma3.10 in prasadan`, Theorem `upper bound`
(for both deterministic and randomized adversarial corruptions `robustMinimaxRiskDet` and
`robustMinimaxRiskRand`, including the canonical `buildPrunedSieveTree` instantiation at depth
`J̄`), and the local-entropy parameter-matching remark (`main.tex:568-574`).

## Main declarations

- `sieve_expected_sq_error_bound`: integrated tail risk bound (`lemma:lemma3.10 in prasadan`).
- `sieveUpperBoundConst`, `sieveUpperBoundConst_pos`: explicit upper-bound constant.
- `multistage_sieve_upper_bound_rand`, `multistage_sieve_upper_bound_det`: Theorem `upper bound`.
- `multistage_sieve_upper_bound_tree_exists`, `multistage_sieve_upper_bound_tree_uncond`: explicit
  `buildPrunedSieveTree` existence and unconditional corollaries.
- `sieveCondProp_le_of_two_mul`, `sieveStopLevel_le_of_two_mul`: local-entropy parameter matching
  remark (`main.tex:568-574`).

## Source correspondence

Formalizes `main.tex` (`arXiv:2501.10025v1`):
- Lemma `lemma:lemma3.10 in prasadan` (`main.tex:998-1048`): `sieve_expected_sq_error_bound`.
- Theorem `upper bound` (`main.tex:549-563, 1052-1115`): `multistage_sieve_upper_bound_rand`,
  `multistage_sieve_upper_bound_det`, `multistage_sieve_upper_bound_tree_exists`,
  `multistage_sieve_upper_bound_tree_uncond`.
- Parameter-matching remark (`main.tex:568-574`): `sieveStopLevel_le_of_two_mul`.

## Formalization Notes

None in this module; the `j₀ > 2` edge branch (`main.tex:1104-1109`) is formalized cleanly without
weakening any bound, and `sieveCondProp` matches `2 \log [M_loc]^2 = 4 \log M_loc` in
`main.tex:554, 571, 989`. All results use standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2501_10025
/-! ### 1. Integrated Tail Risk Bound (`lemma:lemma3.10 in prasadan`) -/

section IntegratedRisk

variable {B : Type*} [MeasurableSpace B]

private lemma memLp_sieveLevelDensity {μ : Measure B} [IsProbabilityMeasure μ]
    {F : Set (B → ℝ)} {α β C : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ)
    (j : ℕ) (hj1 : 1 ≤ j) (hjJ : j ≤ J_max) (y : Fin N → B) :
    MemLp (sieveLevelDensity T N ε j hj1 hjJ y) 2 μ := by
  rw [sieveLevelDensity_def]
  exact memLp_two_of_mem_ambientDensityClass hα (hF (T.levelNode_mem j hj1 hjJ _))

private lemma memLp_sieveEstimatorFun {μ : Measure B} [IsProbabilityMeasure μ]
    {F : Set (B → ℝ)} {α β C : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) (y : Fin N → B) :
    MemLp (sieveEstimatorFun T N ε y) 2 μ := by
  rw [sieveEstimatorFun_def]
  exact memLp_sieveLevelDensity hα hF T N ε J_max T.depth_pos le_rfl y

private lemma sieveLevelDensity_path_dist_le {μ : Measure B} [IsProbabilityMeasure μ]
    {F : Set (B → ℝ)} {α β C : ℝ} (hα : 0 ≤ α)
    (hF : F ⊆ ambientDensityClass μ α β) (hC : -1 < C) {ν₁ : B → ℝ} {J_max : ℕ}
    (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max) (N : ℕ) (ε : ℝ) (y : Fin N → B)
    {j m : ℕ} (hj1 : 1 ≤ j) (hjm : j ≤ m) (hmJ : m ≤ J_max) :
    l2Norm μ (sieveLevelDensity T N ε m (by omega) hmJ y -
        sieveLevelDensity T N ε j hj1 (hjm.trans hmJ) y) ≤
      l2Diam μ F * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ j) := by
  have hc0 : 0 < 2 * (C + 1) := by linarith
  have hstep : ∀ s (hs2 : 2 ≤ s) (hsJ : s ≤ J_max),
      ∃ k : Fin (T.offspringCard s (sieveTraverseIdx T N ε (s - 1) (by omega) (by omega) y)),
        sieveTraverseIdx T N ε s (by omega) hsJ y =
          T.offspringIdx s (sieveTraverseIdx T N ε (s - 1) (by omega) (by omega) y) k := by
    intro s hs2 hsJ
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    exact ⟨_, sieveTraverseIdx_succ T N ε (by omega : 1 ≤ m) hsJ y⟩
  have hpath := prunedTree_indexPath_dist_le hα hF hc0 T
    (fun s hs1 hsJ ↦ sieveTraverseIdx T N ε s hs1 hsJ y) hstep hj1 hjm hmJ
  simpa [sieveLevelDensity_def, show (4 : ℝ) * (2 * (C + 1)) + 2 = 8 * (C + 1) + 2 by ring]
    using hpath

private lemma integral_Ioi_x_exp_neg_sq {N : ℕ} (hN : 1 ≤ N) (a : ℝ) (ha : 0 ≤ a) :
    ∫ x in Set.Ioi a, x * Real.exp (-(N : ℝ) * x ^ 2 / 2) =
      (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * a ^ 2 / 2) := by
  have hNpos : (0 : ℝ) < N := by positivity
  let Ffun : ℝ → ℝ := fun x ↦ -(1 / (N : ℝ)) * Real.exp (-(N : ℝ) * x ^ 2 / 2)
  let F' : ℝ → ℝ := fun x ↦ x * Real.exp (-(N : ℝ) * x ^ 2 / 2)
  have hderiv : ∀ x ∈ Set.Ici a, HasDerivAt Ffun (F' x) x := fun x _ ↦ by
    have hpoly : HasDerivAt (fun t : ℝ ↦ -(N : ℝ) * t ^ 2 / 2) (-(N : ℝ) * x) x := by
      have hp := (hasDerivAt_pow 2 x).const_mul (-(N : ℝ))
      simpa using (hp.div_const 2).congr_deriv (by ring)
    have hexp := hpoly.exp.const_mul (-(1 / (N : ℝ)))
    refine hexp.congr_deriv ?_
    dsimp only [F']; field_simp [hNpos.ne']
  have hnonneg : ∀ x ∈ Set.Ioi a, 0 ≤ F' x := fun x hx ↦
    mul_nonneg (ha.trans hx.le) (Real.exp_pos _).le
  have htend : Tendsto Ffun atTop (𝓝 0) := by
    have hpoly : Tendsto (fun x : ℝ ↦ (N : ℝ) * x ^ 2 / 2) atTop atTop :=
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hNpos).atTop_div_const
        (by norm_num)
    have hneg : Tendsto (fun x : ℝ ↦ -((N : ℝ) * x ^ 2 / 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hpoly
    have he := Real.tendsto_exp_atBot.comp hneg
    have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(N : ℝ) * x ^ 2 / 2)) atTop (𝓝 0) := by
      refine he.congr fun x ↦ ?_
      dsimp only [Function.comp_def]; ring_nf
    simpa [Ffun] using hexp.const_mul (-(1 / (N : ℝ)))
  have hres := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htend
  dsimp only [Ffun, F'] at hres
  linarith

/-- **Integrated tail risk bound (`lemma:lemma3.10 in prasadan`, `main.tex:998-1048`)**:
for any `1 ≤ J̃ ≤ J_bar ≤ J_max` satisfying `sieveCondProp ... (4 * (C + 1)) J_bar` and
`corruptDeltaConst α β C φ * √ε ≤ δ_{J̃}`, the sieve estimator risk under any Markov corruption
kernel `κ_c` with `IsRandCorrupt N ε κ_c` satisfies
$$E_f \|\nu^*(\mathbf{X}) - f\|_2^2 \le \frac{(10C + 12)^2}{C_{10}} \tau_{\tilde J}^2
+ \frac{4(10C + 12)^2}{C_{10}} \mathbf{1}(\bar J > 1) \frac{1}{N} \exp(-N \tau_{\tilde J}^2 / 2).$$
(Note `(5c + 2) = 10C + 12` when `c = 2(C + 1)`.) -/
theorem sieve_expected_sq_error_bound {μ : Measure B} [IsProbabilityMeasure μ] {α β C φ ε : ℝ}
    (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N) {f : B → ℝ} (hf : f ∈ F) {J_tilde J_bar : ℕ}
    (hJt1 : 1 ≤ J_tilde) (hJtJb : J_tilde ≤ J_bar) (hJbM : J_bar ≤ J_max)
    (hcond : sieveCondProp μ F α β C φ N (4 * (C + 1)) J_bar)
    (hdelta : corruptDeltaConst α β C φ * Real.sqrt ε ≤ sieveStepDelta μ F C J_tilde)
    (κ_c : Kernel (Fin N → B) (Fin N → B)) (hκc : IsRandCorrupt N ε κ_c) :
    corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c ⟨f, hf⟩ ≤
      ENNReal.ofReal
        (((10 * C + 12) ^ 2 / corruptRate α β C φ) *
            sieveRateThreshold μ F α β C φ J_tilde ^ 2 +
          (if 1 < J_bar then
            (4 * (10 * C + 12) ^ 2 / corruptRate α β C φ) * (1 / (N : ℝ)) *
              Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2)
          else 0)) := by
  classical
  have hc_pos : 0 < 4 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC_pos : 0 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC0 : 0 < C + 1 := by linarith
  have hrate := corruptRate_pos hα hαβ hC hφ32
  have : IsMarkovKernel (sieveEstimatorKernel hα.le hF T N ε) := by
    rw [sieveEstimatorKernel_def]; infer_instance
  rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
  · have hmem_f := memLp_two_of_mem_ambientDensityClass hα.le (hF hf)
    have hloss_zero : ∀ y : L2Member μ, y ∈ toL2MemSet μ F →
        l2SqLoss μ (toL2Member μ f hmem_f) y = 0 := fun y hy ↦ by
      rw [l2SqLoss_def, dist_l2Member_eq, toL2Member_toFun]
      have hle := l2Norm_sub_le_l2Diam hF hy hf
      rw [← hd0] at hle
      have h0 : l2Norm μ (y.toFun - f) = 0 := le_antisymm hle (l2Norm_nonneg _ _)
      simp [h0]
    rw [corruptedKernelRisk_def]
    have hint0 : (∫⁻ y : L2Member μ, l2SqLoss μ (toL2Member μ f hmem_f) y
        ∂((sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N)) = 0 := by
      have hm_meas : Measurable (l2SqLoss μ (toL2Member μ f hmem_f)) := measurable_l2SqLoss _ _
      have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
        isProbabilityMeasure_iidDensityProduct hα.le (hF hf) N
      have := hκc.1
      rw [Measure.lintegral_bind (Kernel.aemeasurable _) hm_meas.aemeasurable]
      refine lintegral_eq_zero_iff' (hm_meas.lintegral_kernel).aemeasurable |>.mpr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _) hm_meas.aemeasurable]
      refine lintegral_eq_zero_iff' (hm_meas.lintegral_kernel).aemeasurable |>.mpr
        (ae_of_all _ fun y ↦ ?_)
      dsimp only
      rw [sieveEstimatorKernel_def, Kernel.deterministic_apply, lintegral_dirac' _ hm_meas]
      exact hloss_zero _ (T.levelNode_mem J_max T.depth_pos le_rfl _)
    rw [hint0]
    exact bot_le
  · have hmem_f := memLp_two_of_mem_ambientDensityClass hα.le (hF hf)
    have hcond_Jt := sieveCondProp_mono_down hα hαβ hF hf₀ hstar hC hφ32 hc_pos hd_pos
      hJt1 hJtJb hcond
    let c : ℝ := 2 * (C + 1)
    let η : ℝ := (1 + 3 * c) / (2 * Real.sqrt (corruptRate α β C φ))
    let ω : ℝ := (10 * C + 12) / Real.sqrt (corruptRate α β C φ)
    have hc_gt2 : 2 < c := by dsimp [c]; linarith
    have hsqrt_pos : 0 < Real.sqrt (corruptRate α β C φ) := Real.sqrt_pos.mpr hrate
    have hη_pos : 0 < η := by dsimp [η]; positivity
    have hω_pos : 0 < ω := by dsimp [ω]; positivity
    have hω_sq : ω ^ 2 = (10 * C + 12) ^ 2 / corruptRate α β C φ := by
      dsimp [ω]; rw [div_pow, Real.sq_sqrt hrate.le]
    have hω_eq : (2 + (4 * c + 2) / (3 * c + 1)) * η = ω := by
      have hc1_ne : (3 * c + 1 : ℝ) ≠ 0 := by linarith
      have hc_id : 4 * c + 2 + 2 * (3 * c + 1) = 10 * c + 4 := by ring
      have hc_sub : 10 * c + 4 = 2 * (10 * C + 12) := by dsimp [c]; ring
      dsimp [η, ω]
      calc (2 + (4 * c + 2) / (3 * c + 1)) * ((1 + 3 * c) / (2 * Real.sqrt (corruptRate α β C φ)))
          = (2 * (3 * c + 1) + (4 * c + 2)) / (2 * Real.sqrt (corruptRate α β C φ)) := by
            field_simp [hc1_ne, hsqrt_pos.ne']; ring
        _ = (10 * C + 12) / Real.sqrt (corruptRate α β C φ) := by
            rw [add_comm (2 * (3 * c + 1)), hc_id, hc_sub]; ring
    have hpath_Jb : ∀ y : Fin N → B,
        l2Norm μ (sieveEstimatorFun T N ε y - sieveLevelDensity T N ε J_bar (by omega) hJbM y) ≤
          ((4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ F α β C φ J_bar := by
      intro y
      have h1 := sieveLevelDensity_path_dist_le hα.le hF hC1 T N ε y
        (by omega : 1 ≤ J_bar) hJbM le_rfl
      have hle2 : l2Diam μ F * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ J_bar) ≤
          l2Diam μ F * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ (J_bar - 1)) := by
        refine div_le_div_of_nonneg_left
          (mul_nonneg (l2Diam_nonneg μ F) (by linarith)) (by positivity)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le J_bar 1))
            (by positivity))
      refine (h1.trans hle2).trans_eq ?_
      have hc_ne : c ≠ 0 := by linarith
      have hc1_ne : 3 * c + 1 ≠ 0 := by linarith
      have hrate_ne : Real.sqrt (corruptRate α β C φ) ≠ 0 := hsqrt_pos.ne'
      dsimp [η, c]
      rw [sieveRateThreshold_def]
      field_simp [hc_ne, hc1_ne, hrate_ne]
      ring
    have htail_level : ∀ j : ℕ, 1 ≤ j → j ≤ J_tilde →
        ∃ Ej : Set (Fin N → B), MeasurableSet Ej ∧
          (iidDensityProduct μ f N).real Ej ≤
            (if 1 < J_bar then
              2 * Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ j ^ 2 / 2)
            else 0) ∧
          ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
            x ∉ Ej →
            l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - f) ≤
              η * sieveRateThreshold μ F α β C φ j := by
      intro j hj1 hjJt
      obtain ⟨Ej, hEj_meas, hEj_prob, hEj_imp⟩ :=
        sieve_level_concentration_clean_event hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN hf
          hJt1 (hJtJb.trans hJbM) hcond_Jt hdelta hj1 hjJt
      refine ⟨Ej, hEj_meas, ?_, fun x y hcorr hxE ↦ ?_⟩
      · refine hEj_prob.trans ?_
        split_ifs with h1j h1Jb
        · exact le_rfl
        · omega
        · exact mul_nonneg (by norm_num) (Real.exp_pos _).le
        · exact le_rfl
      · have hy_j := hEj_imp x y hcorr hxE
        have hy_Jb := sieveLevelDensity_path_dist_le hα.le hF hC1 T N ε y
          hj1 (hjJt.trans hJtJb) hJbM
        have htri := l2Norm_add_le
          ((memLp_sieveLevelDensity hα.le hF T N ε J_bar (by omega) hJbM y).sub
            (memLp_sieveLevelDensity hα.le hF T N ε j hj1 ((hjJt.trans hJtJb).trans hJbM) y))
          ((memLp_sieveLevelDensity hα.le hF T N ε j hj1 ((hjJt.trans hJtJb).trans hJbM) y).sub
            hmem_f)
        rw [show (sieveLevelDensity T N ε J_bar (by omega) hJbM y -
              sieveLevelDensity T N ε j hj1 _ y) +
            (sieveLevelDensity T N ε j hj1 _ y - f) =
            sieveLevelDensity T N ε J_bar (by omega) hJbM y - f by ext z; simp] at htri
        have hsum_eq : l2Diam μ F * (8 * (C + 1) + 2) / ((2 * (C + 1)) * 2 ^ j) +
            l2Diam μ F / 2 ^ (j - 1) = η * sieveRateThreshold μ F α β C φ j := by
          have hexp2 : (2 : ℝ) ^ j = 2 * 2 ^ (j - 1) := by
            conv_lhs => rw [show j = (j - 1) + 1 by omega, pow_succ']
          have hc1pos : 0 < C + 1 := hC0
          dsimp [η, c]
          rw [sieveRateThreshold_def, hexp2]
          field_simp [hc1pos.ne', hsqrt_pos.ne']
          ring
        linarith
    have htail_x : ∀ t : ℝ, sieveRateThreshold μ F α β C φ J_tilde ≤ t →
        ∃ Et : Set (Fin N → B), MeasurableSet Et ∧
          (iidDensityProduct μ f N).real Et ≤
            (if 1 < J_bar then 2 * Real.exp (-(N : ℝ) * t ^ 2 / 2) else 0) ∧
          ∀ x y : Fin N → B, {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) →
            x ∉ Et →
            l2Norm μ (sieveEstimatorFun T N ε y - f) ≤ ω * t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le
        (sieveRateThreshold_pos μ F hα hαβ hC hφ32 hd_pos J_tilde) ht
      by_cases ht_ge_tau1 : sieveRateThreshold μ F α β C φ 1 ≤ t
      · refine ⟨∅, MeasurableSet.empty,
          by simp only [measureReal_empty, neg_mul]; split_ifs <;> positivity, fun x y _ _ ↦ ?_⟩
        have htri := l2Norm_add_le
          ((memLp_sieveEstimatorFun hα.le hF T N ε y).sub
            (memLp_sieveLevelDensity hα.le hF T N ε J_bar (by omega) hJbM y))
          ((memLp_sieveLevelDensity hα.le hF T N ε J_bar (by omega) hJbM y).sub hmem_f)
        rw [show (sieveEstimatorFun T N ε y - sieveLevelDensity T N ε J_bar (by omega) hJbM y) +
            (sieveLevelDensity T N ε J_bar (by omega) hJbM y - f) =
            sieveEstimatorFun T N ε y - f by ext z; simp] at htri
        have hJb_le : l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - f) ≤
            l2Diam μ F := by
          rw [sieveLevelDensity_def]
          exact l2Norm_sub_le_l2Diam hF (T.levelNode_mem J_bar (by omega) hJbM _) hf
        have hη1 : l2Diam μ F ≤ η * sieveRateThreshold μ F α β C φ 1 := by
          dsimp [η, c]
          rw [sieveRateThreshold_def, Nat.sub_self, pow_zero, one_mul]
          have h1 : l2Diam μ F * (2 * (C + 1)) ≤ l2Diam μ F * (1 + 6 * (C + 1)) := by
            nlinarith [l2Diam_nonneg μ F]
          have h2 : (l2Diam μ F * (2 * (C + 1))) / (2 * (C + 1)) ≤
              (l2Diam μ F * (1 + 6 * (C + 1))) / (2 * (C + 1)) :=
            div_le_div_of_nonneg_right h1 (by positivity)
          have hL : (l2Diam μ F * (2 * (C + 1))) / (2 * (C + 1)) = l2Diam μ F := by
            field_simp [hC0.ne']
          have hR : (l2Diam μ F * (1 + 6 * (C + 1))) / (2 * (C + 1)) =
              (1 + 3 * (2 * (C + 1))) / (2 * Real.sqrt (corruptRate α β C φ)) *
                (Real.sqrt (corruptRate α β C φ) * l2Diam μ F / (C + 1)) := by
            field_simp [hC0.ne', hsqrt_pos.ne']; ring
          linarith
        have hpath1 : l2Norm μ (sieveEstimatorFun T N ε y -
            sieveLevelDensity T N ε J_bar (by omega) hJbM y) ≤
            ((4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ F α β C φ 1 :=
          (hpath_Jb y).trans (mul_le_mul_of_nonneg_left
            (sieveRateThreshold_anti hC1 le_rfl (by omega)) (by positivity))
        have hsum : (l2Norm μ (sieveEstimatorFun T N ε y - f)) ≤
            (1 + (4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ F α β C φ 1 := by
          linarith [htri, hJb_le, hη1, hpath1]
        have hle_2 : (1 + (4 * c + 2) / (3 * c + 1)) ≤ (2 + (4 * c + 2) / (3 * c + 1)) := by
          linarith
        calc l2Norm μ (sieveEstimatorFun T N ε y - f)
            ≤ (1 + (4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ F α β C φ 1 := hsum
          _ ≤ (2 + (4 * c + 2) / (3 * c + 1)) * η * sieveRateThreshold μ F α β C φ 1 :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_2 hη_pos.le)
                (sieveRateThreshold_nonneg μ F hC1 1)
          _ = ω * sieveRateThreshold μ F α β C φ 1 := by rw [hω_eq]
          _ ≤ ω * t := mul_le_mul_of_nonneg_left ht_ge_tau1 hω_pos.le
      · push Not at ht_ge_tau1
        have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ J_tilde ∧
            sieveRateThreshold μ F α β C φ j ≤ t ∧
            (j = 1 ∨ t < sieveRateThreshold μ F α β C φ (j - 1)) := by
          let A := (Finset.Icc 1 J_tilde).filter fun j ↦ sieveRateThreshold μ F α β C φ j ≤ t
          have hAne : A.Nonempty :=
            ⟨J_tilde, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hJt1, le_rfl⟩, ht⟩⟩
          let j₀ := A.min' hAne
          have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem A hAne)
          have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
          refine ⟨j₀, hj₀_Icc.1, hj₀_Icc.2, hj₀_mem.2, ?_⟩
          rcases eq_or_lt_of_le hj₀_Icc.1 with h1 | h2
          · exact Or.inl h1.symm
          · right
            by_contra! hle
            have hpred : j₀ - 1 ∈ A := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
            have := Finset.min'_le A (j₀ - 1) hpred
            omega
        obtain ⟨j, hj1, hjJt, hj_le_t, hj_prev⟩ := hex
        rcases hj_prev with rfl | hj_gt
        · exfalso; exact ht_ge_tau1.not_ge hj_le_t
        · have hj2 : 2 ≤ j := by
            by_contra! hle
            obtain rfl : j = 1 := by omega
            exact ht_ge_tau1.not_ge hj_le_t
          obtain ⟨Ej, hEj_meas, hEj_prob, hEj_imp⟩ := htail_level (j - 1) (by omega) (by omega)
          have hτ_double : sieveRateThreshold μ F α β C φ (j - 1) =
              2 * sieveRateThreshold μ F α β C φ j := by
            have := sieveRateThreshold_succ (μ := μ) (F := F) (α := α) (β := β) (C := C) (φ := φ)
              (j := j - 1) (by omega)
            rwa [show j - 1 + 1 = j by omega] at this
          have hτ_le_2t : sieveRateThreshold μ F α β C φ (j - 1) ≤ 2 * t := by
            rw [hτ_double]; linarith
          have ht_le_prev : t ≤ sieveRateThreshold μ F α β C φ (j - 1) := hj_gt.le
          refine ⟨Ej, hEj_meas, hEj_prob.trans ?_, fun x y hcorr hxE ↦ ?_⟩
          · split_ifs with h1Jb
            · refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
              have hsq : t ^ 2 ≤ sieveRateThreshold μ F α β C φ (j - 1) ^ 2 :=
                pow_le_pow_left₀ ht_pos.le ht_le_prev 2
              nlinarith [Nat.cast_nonneg (α := ℝ) N]
            · exact le_rfl
          · have hJb_f := hEj_imp x y hcorr hxE
            have htri := l2Norm_add_le
              ((memLp_sieveEstimatorFun hα.le hF T N ε y).sub
                (memLp_sieveLevelDensity hα.le hF T N ε J_bar (by omega) hJbM y))
              ((memLp_sieveLevelDensity hα.le hF T N ε J_bar (by omega) hJbM y).sub hmem_f)
            rw [show (sieveEstimatorFun T N ε y - sieveLevelDensity T N ε J_bar (by omega) hJbM y) +
                (sieveLevelDensity T N ε J_bar (by omega) hJbM y - f) =
                sieveEstimatorFun T N ε y - f by ext z; simp] at htri
            have hpath_t : l2Norm μ (sieveEstimatorFun T N ε y -
                sieveLevelDensity T N ε J_bar (by omega) hJbM y) ≤
                ((4 * c + 2) / (3 * c + 1)) * η * t :=
              (hpath_Jb y).trans (mul_le_mul_of_nonneg_left
                ((sieveRateThreshold_anti hC1 hJt1 hJtJb).trans ht) (by positivity))
            have hJb_t :
                l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - f) ≤ 2 * η * t := by
              calc l2Norm μ (sieveLevelDensity T N ε J_bar (by omega) hJbM y - f)
                  ≤ η * sieveRateThreshold μ F α β C φ (j - 1) := hJb_f
                _ ≤ η * (2 * t) := mul_le_mul_of_nonneg_left hτ_le_2t hη_pos.le
                _ = 2 * η * t := by ring
            calc l2Norm μ (sieveEstimatorFun T N ε y - f)
                ≤ ((4 * c + 2) / (3 * c + 1)) * η * t + 2 * η * t := by linarith
              _ = (2 + (4 * c + 2) / (3 * c + 1)) * η * t := by ring
              _ = ω * t := by rw [hω_eq]
    have hrisk_prob : ∀ u : ℝ, 0 < u →
        ((sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N).real
            {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} ≤
          (if (ω * sieveRateThreshold μ F α β C φ J_tilde < u) then
            (if 1 < J_bar then
              2 * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)
            else 0)
          else 1) := by
      intro u hu
      let Mout := (sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N
      have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
        isProbabilityMeasure_iidDensityProduct hα.le (hF hf) N
      have := hκc.1
      have : IsMarkovKernel (sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) := inferInstance
      have : IsProbabilityMeasure Mout :=
        isProbabilityMeasure_bind (Kernel.aemeasurable _) (ae_of_all _ fun _ ↦ inferInstance)
      by_cases hu_big : ω * sieveRateThreshold μ F α β C φ J_tilde < u
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hu_big h]
        have hu_div : sieveRateThreshold μ F α β C φ J_tilde ≤ u / ω :=
          (le_div_iff₀ hω_pos).mpr (by linarith)
        obtain ⟨Eu, hEu_meas, hEu_prob, hEu_imp⟩ := htail_x (u / ω) hu_div
        let S : Set (L2Member μ) := {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)}
        have hS_meas : MeasurableSet S :=
          measurableSet_lt measurable_const (continuous_id.dist continuous_const).measurable
        have hMout_S : Mout S ≤ (iidDensityProduct μ f N) Eu := by
          rw [Measure.bind_apply hS_meas (Kernel.aemeasurable _)]
          calc ∫⁻ x, (sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) x S ∂iidDensityProduct μ f N
              ≤ ∫⁻ x, (if x ∈ Eu then (1 : ℝ≥0∞) else 0) ∂iidDensityProduct μ f N := by
                refine lintegral_mono fun x ↦ ?_
                by_cases hxEu : x ∈ Eu
                · simp only [hxEu, ↓reduceIte]
                  exact prob_le_one
                · simp only [hxEu, ↓reduceIte]
                  rw [Kernel.comp_apply, Measure.bind_apply hS_meas (Kernel.aemeasurable _)]
                  refine le_of_eq (lintegral_eq_zero_iff'
                    (Kernel.measurable_coe (sieveEstimatorKernel hα.le hF T N ε)
                      hS_meas).aemeasurable
                    |>.mpr ?_)
                  have hcompl_zero := hκc.2 x
                  have hae : ∀ᵐ y ∂(κ_c x),
                      {i : Fin N | y i ≠ x i}.ncard ≤ Nat.floor (ε * N) := by
                    rw [ae_iff]; simpa [not_le] using hcompl_zero
                  filter_upwards [hae] with y hy_corr
                  rw [sieveEstimatorKernel_def, Kernel.deterministic_apply,
                    Measure.dirac_apply' _ hS_meas]
                  by_cases hyS : sieveEstimatorL2 hα.le hF T N ε y ∈ S
                  · exfalso
                    have hnorm : u < l2Norm μ (sieveEstimatorFun T N ε y - f) := by
                      simpa [S, dist_l2Member_eq, sieveEstimatorL2_toFun] using hyS
                    have hle := hEu_imp x y hy_corr hxEu
                    rw [mul_div_cancel₀ _ hω_pos.ne'] at hle
                    exact hnorm.not_ge hle
                  · simp [hyS]
            _ = (iidDensityProduct μ f N) Eu := by
                rw [show (fun x ↦ if x ∈ Eu then (1 : ℝ≥0∞) else 0) = Eu.indicator (fun _ ↦ 1) by
                  ext x; simp [Set.indicator], lintegral_indicator hEu_meas, setLIntegral_one]
        refine (ENNReal.toReal_mono (measure_ne_top _ _) hMout_S).trans ?_
        exact hEu_prob
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu_big]
        exact measureReal_le_one
    let Pout := (sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) ∘ₘ iidDensityProduct μ f N
    have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
      isProbabilityMeasure_iidDensityProduct hα.le (hF hf) N
    have := hκc.1
    have : IsMarkovKernel (sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) := inferInstance
    have : IsProbabilityMeasure Pout :=
      isProbabilityMeasure_bind (Kernel.aemeasurable _) (ae_of_all _ fun _ ↦ inferInstance)
    let Z : L2Member μ → ℝ := fun z ↦ dist z (toL2Member μ f hmem_f) ^ 2
    have hZ_meas : Measurable Z := ((continuous_id.dist continuous_const).pow 2).measurable
    have hZ_nn : 0 ≤ Z := fun z ↦ sq_nonneg _
    have hlayer : (∫⁻ z : L2Member μ, ENNReal.ofReal (Z z) ∂Pout) =
        ∫⁻ s in Set.Ioi (0 : ℝ), Pout {z : L2Member μ | s < Z z} :=
      lintegral_eq_lintegral_meas_lt Pout (ae_of_all _ hZ_nn) hZ_meas.aemeasurable
    have hM_bound : ∀ z : L2Member μ, z ∈ toL2MemSet μ F → Z z ≤ l2Diam μ F ^ 2 := fun z hz ↦ by
      dsimp only [Z]
      rw [dist_l2Member_eq, toL2Member_toFun]
      exact pow_le_pow_left₀ (l2Norm_nonneg _ _) (l2Norm_sub_le_l2Diam hF hz hf) 2
    let t0 : ℝ := sieveRateThreshold μ F α β C φ J_tilde
    have ht0_pos : 0 < t0 := sieveRateThreshold_pos μ F hα hαβ hC hφ32 hd_pos J_tilde
    have hlayer_u : ∀ z : L2Member μ,
        ENNReal.ofReal (dist z (toL2Member μ f hmem_f) ^ 2) =
          ENNReal.ofReal (∫ u in 0..dist z (toL2Member μ f hmem_f), 2 * u) := fun z ↦ by
      congr 1
      rw [intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
      ring
    have hZ_norm_nn : 0 ≤ᵐ[Pout] fun z : L2Member μ ↦ dist z (toL2Member μ f hmem_f) :=
      ae_of_all _ fun _ ↦ dist_nonneg
    have hZ_norm_meas : AEMeasurable (fun z : L2Member μ ↦ dist z (toL2Member μ f hmem_f)) Pout :=
      (continuous_id.dist continuous_const).measurable.aemeasurable
    have hlayer2 : (∫⁻ z : L2Member μ, ENNReal.ofReal (dist z (toL2Member μ f hmem_f) ^ 2) ∂Pout) =
        ∫⁻ u in Set.Ioi (0 : ℝ),
          Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u) := by
      simp_rw [hlayer_u]
      refine lintegral_comp_eq_lintegral_meas_lt_mul Pout hZ_norm_nn hZ_norm_meas
        (fun t _ ↦ (continuous_const.mul continuous_id).intervalIntegrable 0 t) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg zero_le_two hu.le
    have hlayer_cut : (∫⁻ u in Set.Ioi (0 : ℝ),
          Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u)) =
        (∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0),
            Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u)) +
          ∫⁻ u in Set.Ioi (ω * t0),
            Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} *
              ENNReal.ofReal (2 * u) := by
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) (ω * t0)) (Set.Ioi (ω * t0)) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_gt h2
      have hunion : Set.Ioi (0 : ℝ) = Set.Ioc (0 : ℝ) (ω * t0) ∪ Set.Ioi (ω * t0) := by
        ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
        exact ⟨fun hu ↦ (le_or_gt u (ω * t0)).imp (fun h ↦ ⟨hu, h⟩) id,
          fun h ↦ h.elim And.left ((mul_pos hω_pos ht0_pos).trans)⟩
      rw [hunion, lintegral_union measurableSet_Ioi hdisj]
    have hpart1 : (∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0),
          Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u)) ≤
        ENNReal.ofReal (ω ^ 2 * t0 ^ 2) := by
      have hint_2u : IntegrableOn (fun u : ℝ ↦ 2 * u) (Set.Ioc 0 (ω * t0)) :=
        ((continuous_const.mul continuous_id).continuousOn.integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      have h2u_nn : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) (ω * t0)), 0 ≤ 2 * u := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact mul_nonneg zero_le_two hu.1.le
      calc (∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0),
            Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u))
          ≤ ∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0), 1 * ENNReal.ofReal (2 * u) :=
            lintegral_mono fun _ ↦ mul_le_mul_of_nonneg_right prob_le_one bot_le
        _ = ∫⁻ u in Set.Ioc (0 : ℝ) (ω * t0), ENNReal.ofReal (2 * u) := by simp
        _ = ENNReal.ofReal (∫ u in Set.Ioc (0 : ℝ) (ω * t0), 2 * u) :=
            (ofReal_integral_eq_lintegral_ofReal hint_2u h2u_nn).symm
        _ = ENNReal.ofReal (ω ^ 2 * t0 ^ 2) := by
            rw [← intervalIntegral.integral_of_le (mul_pos hω_pos ht0_pos).le,
              intervalIntegral.integral_const_mul, integral_id, zero_pow two_ne_zero, sub_zero]
            congr 1; ring
    have hpart2 : (∫⁻ u in Set.Ioi (ω * t0),
          Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u)) ≤
        ENNReal.ofReal (if 1 < J_bar then
          4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2) else 0) := by
      by_cases h1Jb : 1 < J_bar
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1Jb h]
        let F_u : ℝ → ℝ := fun u ↦
          -(4 * ω ^ 2 / (N : ℝ)) * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)
        let F_u' : ℝ → ℝ := fun u ↦ 4 * u * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)
        have hNpos : (0 : ℝ) < N := by positivity
        have hderiv_u : ∀ u ∈ Set.Ici (ω * t0), HasDerivAt F_u (F_u' u) u := fun u _ ↦ by
          have hlin : HasDerivAt (fun t : ℝ ↦ t / ω) (1 / ω) u := (hasDerivAt_id' u).div_const ω
          have hsq : HasDerivAt (fun t : ℝ ↦ (t / ω) ^ 2) (2 * (u / ω) * (1 / ω)) u := by
            simpa [Function.comp_def] using (hasDerivAt_pow 2 (u / ω)).comp u hlin
          have harg : HasDerivAt (fun t : ℝ ↦ -(N : ℝ) * (t / ω) ^ 2 / 2)
              (-(N : ℝ) * u / ω ^ 2) u := by
            refine ((hsq.const_mul (-(N : ℝ))).div_const 2).congr_deriv ?_
            field_simp [hω_pos.ne']
          refine (harg.exp.const_mul (-(4 * ω ^ 2 / (N : ℝ)))).congr_deriv ?_
          dsimp only [F_u']; field_simp [hNpos.ne', hω_pos.ne']
        have htend_u : Tendsto F_u atTop (𝓝 0) := by
          have hdiv_top : Tendsto (fun u : ℝ ↦ u / ω) atTop atTop :=
            tendsto_id.atTop_div_const hω_pos
          have hpoly : Tendsto (fun u : ℝ ↦ (N : ℝ) * (u / ω) ^ 2 / 2) atTop atTop :=
            (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv_top).const_mul_atTop
              hNpos).atTop_div_const (by norm_num)
          have hneg : Tendsto (fun u : ℝ ↦ -((N : ℝ) * (u / ω) ^ 2 / 2)) atTop atBot :=
            tendsto_neg_atTop_atBot.comp hpoly
          have he := Real.tendsto_exp_atBot.comp hneg
          have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)) atTop (𝓝 0) := by
            refine he.congr fun u ↦ ?_
            dsimp only [Function.comp_def]
            ring_nf
          simpa [F_u] using hexp.const_mul (-(4 * ω ^ 2 / (N : ℝ)))
        have hnonneg_u : ∀ u ∈ Set.Ioi (ω * t0), 0 ≤ F_u' u := fun u hu ↦ by
          have hu_pos : 0 < u := (mul_pos hω_pos ht0_pos).trans hu
          dsimp only [F_u']; positivity
        have hF_u'_int : IntegrableOn F_u' (Set.Ioi (ω * t0)) :=
          integrableOn_Ioi_deriv_of_nonneg' hderiv_u hnonneg_u htend_u
        have hF_u'_val : ∫ u in Set.Ioi (ω * t0), F_u' u =
            4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2) := by
          have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv_u hnonneg_u htend_u
          rw [hval]
          dsimp only [F_u]
          rw [mul_div_cancel_left₀ _ hω_pos.ne']
          ring
        have hmono_lint : (∫⁻ u in Set.Ioi (ω * t0),
              Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u)) ≤
            ∫⁻ u in Set.Ioi (ω * t0), ENNReal.ofReal (F_u' u) := by
          refine setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ fun u hu ↦ ?_)
          have hu_pos : 0 < u := (mul_pos hω_pos ht0_pos).trans hu
          have hu_gt : ω * sieveRateThreshold μ F α β C φ J_tilde < u := hu
          have hprob := hrisk_prob u hu_pos
          simp only [hu_gt, h1Jb, ↓reduceIte] at hprob
          calc Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} * ENNReal.ofReal (2 * u)
              ≤ ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * (u / ω) ^ 2 / 2)) *
                  ENNReal.ofReal (2 * u) := by
                refine mul_le_mul_of_nonneg_right ?_ bot_le
                rw [← ofReal_measureReal (measure_ne_top _ _)]
                exact ENNReal.ofReal_le_ofReal hprob
            _ = ENNReal.ofReal (F_u' u) := by
                rw [← ENNReal.ofReal_mul (by positivity)]
                congr 1; dsimp only [F_u']; ring
        have hF_u'_ae : ∀ᵐ u ∂volume.restrict (Set.Ioi (ω * t0)), 0 ≤ F_u' u := by
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact hnonneg_u u hu
        refine hmono_lint.trans_eq ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hF_u'_int hF_u'_ae, hF_u'_val]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1Jb, ENNReal.ofReal_zero]
        have hzero : ∀ u ∈ Set.Ioi (ω * t0),
            Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} *
              ENNReal.ofReal (2 * u) = 0 := fun u hu ↦ by
          have hu_pos : 0 < u := (mul_pos hω_pos ht0_pos).trans hu
          have hu_gt : ω * sieveRateThreshold μ F α β C φ J_tilde < u := hu
          have hprob := hrisk_prob u hu_pos
          simp only [hu_gt, h1Jb, ↓reduceIte] at hprob
          have hzero_real : Pout.real {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} = 0 :=
            le_antisymm hprob measureReal_nonneg
          have hzero_m : Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} = 0 := by
            rw [← ofReal_measureReal (measure_ne_top _ _), hzero_real, ENNReal.ofReal_zero]
          change Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} *
              ENNReal.ofReal (2 * u) = 0
          rw [hzero_m, zero_mul]
        have hzero_int : (∫⁻ u in Set.Ioi (ω * t0),
              Pout {z : L2Member μ | u < dist z (toL2Member μ f hmem_f)} *
                ENNReal.ofReal (2 * u)) = 0 :=
          (setLIntegral_congr_fun measurableSet_Ioi hzero).trans (by simp)
        rw [hzero_int]
    rw [corruptedKernelRisk_def]
    change (∫⁻ z : L2Member μ, ENNReal.ofReal (dist z (toL2Member μ f hmem_f) ^ 2) ∂Pout) ≤ _
    rw [hlayer2, hlayer_cut]
    refine (add_le_add hpart1 hpart2).trans ?_
    have hnn1 : 0 ≤ ω ^ 2 * t0 ^ 2 := by positivity
    have hnn2 : 0 ≤ (if 1 < J_bar then
        4 * ω ^ 2 * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * t0 ^ 2 / 2) else 0) := by
      split_ifs <;> positivity
    rw [← ENNReal.ofReal_add hnn1 hnn2]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    dsimp only [t0]
    rw [hω_sq]
    split_ifs <;> ring

end IntegratedRisk

/-! ### 2. Minimax Upper Bound (`Theorem upper bound`, `main.tex:549-563, 1052-1115`) -/

section MainUpperBound

variable {B : Type*} [MeasurableSpace B]

/-- Explicit upper-bound constant in Theorem `upper bound` (`main.tex:560, 1087, 1112`),
combining Cases `(1)` and `(2)` into `C_up * (min (max (τ_J̄^2) ε) d^2)`. -/
noncomputable def sieveUpperBoundConst (α β C φ : ℝ) : ℝ :=
  max (max 1 (4 * (C + 1) ^ 2 * corruptDeltaConst α β C φ ^ 2))
    (max
      (((10 * C + 12) ^ 2 / corruptRate α β C φ) *
        (1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))))
      (4 * (10 * C + 12) ^ 2 * corruptDeltaConst α β C φ ^ 2 *
        (1 + 4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)))

lemma sieveUpperBoundConst_def (α β C φ : ℝ) :
    sieveUpperBoundConst α β C φ =
      max (max 1 (4 * (C + 1) ^ 2 * corruptDeltaConst α β C φ ^ 2))
        (max
          (((10 * C + 12) ^ 2 / corruptRate α β C φ) *
            (1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))))
          (4 * (10 * C + 12) ^ 2 * corruptDeltaConst α β C φ ^ 2 *
            (1 + 4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2))) := by rfl

lemma sieveUpperBoundConst_pos {α β C φ : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2) :
    0 < sieveUpperBoundConst α β C φ := by
  have _ := hα; have _ := hαβ; have _ := hC; have _ := hφ
  dsimp only [sieveUpperBoundConst]
  exact lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans (le_max_left _ _))

private lemma sieveUpperBoundConst_ge_one (α β C φ : ℝ) :
    1 ≤ sieveUpperBoundConst α β C φ := (le_max_left _ _).trans (le_max_left _ _)

private lemma sieve_upper_bound_risk_single {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N)
    (hJbM : sieveStopLevel μ F α β C φ N (4 * (C + 1)) ≤ J_max)
    {f : B → ℝ} (hf : f ∈ F) (κ_c : Kernel (Fin N → B) (Fin N → B)) (hκc : IsRandCorrupt N ε κ_c) :
    corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c ⟨f, hf⟩ ≤
      ENNReal.ofReal (sieveUpperBoundConst α β C φ *
        min (max (sieveRateThreshold μ F α β C φ
          (sieveStopLevel μ F α β C φ N (4 * (C + 1))) ^ 2) ε) (l2Diam μ F ^ 2)) := by
  set J_bar := sieveStopLevel μ F α β C φ N (4 * (C + 1))
  set C₁ := corruptDeltaConst α β C φ
  set C₁₀ := corruptRate α β C φ
  set τ_Jb := sieveRateThreshold μ F α β C φ J_bar
  have hc_pos : 0 < 4 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hC0 : 0 < C + 1 := by linarith
  have hrate := corruptRate_pos hα hαβ hC hφ32
  have hC₁_pos := corruptDeltaConst_pos (φ := φ) hα hαβ hC
  have hJb1 : 1 ≤ J_bar := one_le_sieveStopLevel μ F α β C φ N (4 * (C + 1))
  have hdiam_bound :
      corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c ⟨f, hf⟩ ≤
        ENNReal.ofReal (l2Diam μ F ^ 2) := by
    have hmem_f := memLp_two_of_mem_ambientDensityClass hα.le (hF hf)
    have : IsProbabilityMeasure (iidDensityProduct μ f N) :=
      isProbabilityMeasure_iidDensityProduct hα.le (hF hf) N
    have := hκc.1
    rw [corruptedKernelRisk_def]
    have hpt : ∀ x : Fin N → B, ∫⁻ y : L2Member μ, l2SqLoss μ (toL2Member μ f hmem_f) y
        ∂((sieveEstimatorKernel hα.le hF T N ε ∘ₖ κ_c) x) ≤ ENNReal.ofReal (l2Diam μ F ^ 2) :=
        fun x ↦ by
      rw [Kernel.comp_apply, Measure.lintegral_bind (Kernel.aemeasurable _)
        (measurable_l2SqLoss _ _).aemeasurable]
      calc ∫⁻ z, ∫⁻ y, l2SqLoss μ (toL2Member μ f hmem_f) y
              ∂(sieveEstimatorKernel hα.le hF T N ε z) ∂(κ_c x)
          ≤ ∫⁻ _, ENNReal.ofReal (l2Diam μ F ^ 2) ∂(κ_c x) := by
            refine lintegral_mono fun z ↦ ?_
            rw [sieveEstimatorKernel_def, Kernel.deterministic_apply,
              lintegral_dirac' _ (measurable_l2SqLoss _ _), l2SqLoss_def,
              dist_l2Member_eq, toL2Member_toFun, sieveEstimatorL2_toFun]
            exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (l2Norm_nonneg _ _)
              (l2Norm_sub_le_l2Diam hF (T.levelNode_mem J_max T.depth_pos le_rfl _) hf) 2)
        _ = ENNReal.ofReal (l2Diam μ F ^ 2) := by simp
    rw [Measure.lintegral_bind (Kernel.aemeasurable _) (measurable_l2SqLoss _ _).aemeasurable]
    exact (lintegral_mono hpt).trans_eq (by simp)
  have htriv_d : ENNReal.ofReal (l2Diam μ F ^ 2) ≤ ENNReal.ofReal (sieveUpperBoundConst α β C φ *
      l2Diam μ F ^ 2) := ENNReal.ofReal_le_ofReal
    (le_mul_of_one_le_left (sq_nonneg _) (sieveUpperBoundConst_ge_one α β C φ))
  have hle_d : l2Diam μ F ^ 2 ≤ max (τ_Jb ^ 2) ε →
      corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c ⟨f, hf⟩ ≤
        ENNReal.ofReal (sieveUpperBoundConst α β C φ * min (max (τ_Jb ^ 2) ε) (l2Diam μ F ^ 2)) :=
      fun h ↦ by
    rw [min_eq_right h]; exact hdiam_bound.trans htriv_d
  by_cases hd0 : l2Diam μ F = 0
  · refine hle_d ?_; rw [hd0, zero_pow two_ne_zero]; exact le_max_of_le_right hε0
  have hd_pos : 0 < l2Diam μ F := lt_of_le_of_ne (l2Diam_nonneg μ F) (Ne.symm hd0)
  by_cases hJb_eq1 : J_bar = 1
  · have hτ1_eq : τ_Jb = Real.sqrt C₁₀ * l2Diam μ F / (C + 1) := by
      dsimp only [τ_Jb, C₁₀]
      simp only [sieveRateThreshold_def, hJb_eq1, Nat.sub_self, pow_zero, one_mul]
    have hconst_d : l2Diam μ F ^ 2 = ((C + 1) ^ 2 / C₁₀) * τ_Jb ^ 2 := by
      rw [hτ1_eq, div_pow, mul_pow, Real.sq_sqrt hrate.le]; dsimp only [C₁₀]
      field_simp [hrate.ne', hC0.ne']
    have hcoeff_le : (C + 1) ^ 2 / C₁₀ ≤ sieveUpperBoundConst α β C φ := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hexp_nn : 0 ≤ 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2)) := by positivity
      have h1_le : 1 ≤ 1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2)) := by linarith
      have hC_sq : (C + 1) ^ 2 ≤ (10 * C + 12) ^ 2 :=
        pow_le_pow_left₀ hC0.le (by linarith) 2
      have hmul : (C + 1) ^ 2 / C₁₀ ≤ (10 * C + 12) ^ 2 / C₁₀ :=
        div_le_div_of_nonneg_right hC_sq hrate.le
      have h2 := le_mul_of_one_le_right (a := (10 * C + 12) ^ 2 / C₁₀)
        (div_nonneg (sq_nonneg _) hrate.le) h1_le
      exact (hmul.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    refine hdiam_bound.trans (ENNReal.ofReal_le_ofReal ?_)
    rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ F ^ 2) with hmin | hmin
    · rw [min_eq_left hmin, hconst_d]
      exact mul_le_mul hcoeff_le (le_max_left _ _) (sq_nonneg _)
        (sieveUpperBoundConst_pos hα hαβ hC hφ32).le
    · rw [min_eq_right hmin]
      exact le_mul_of_one_le_left (sq_nonneg _) (sieveUpperBoundConst_ge_one α β C φ)
  have hJb_gt1 : 1 < J_bar := lt_of_le_of_ne hJb1 (Ne.symm hJb_eq1)
  have hcond_Jb : sieveCondProp μ F α β C φ N (4 * (C + 1)) J_bar :=
    sieveCondProp_of_le_stopLevel hα hαβ hF hf₀ hstar hC hφ32 hc_pos hd_pos hJb_gt1 hJb1 le_rfl
  by_cases hAll : C₁ * Real.sqrt ε ≤ sieveStepDelta μ F C J_bar
  · have hrisk := sieve_expected_sq_error_bound hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN hf
      hJb1 le_rfl hJbM hcond_Jb hAll κ_c hκc
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hJb_gt1 h] at hrisk
    have hlog2 := sieveCondProp_imp_log_two_lt hcond_Jb
    have h1N_le : 1 / (N : ℝ) ≤ τ_Jb ^ 2 / Real.log 2 := by
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hNpos : (0 : ℝ) < N := by positivity
      rw [one_div, le_div_iff₀ hlog2_pos, inv_mul_le_iff₀ hNpos]
      linarith
    have hexp_le : Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤ Real.exp (-(Real.log 2 / 2)) :=
      Real.exp_le_exp.mpr (by linarith)
    have hterm_le : ((10 * C + 12) ^ 2 / C₁₀) * τ_Jb ^ 2 +
        (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤
        sieveUpperBoundConst α β C φ * τ_Jb ^ 2 := by
      have hsub1 : (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
          Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤
          ((10 * C + 12) ^ 2 / C₁₀) * (4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) *
            τ_Jb ^ 2 := by
        have hmul1 : (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2) ≤
            (τ_Jb ^ 2 / Real.log 2) * Real.exp (-(Real.log 2 / 2)) :=
          mul_le_mul h1N_le hexp_le (Real.exp_pos _).le (div_nonneg (sq_nonneg _)
            (Real.log_pos (by norm_num)).le)
        have hnn : 0 ≤ 4 * (10 * C + 12) ^ 2 / C₁₀ := by positivity
        calc (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
              Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2)
            = (4 * (10 * C + 12) ^ 2 / C₁₀) *
                ((1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2)) := by ring
          _ ≤ (4 * (10 * C + 12) ^ 2 / C₁₀) *
                ((τ_Jb ^ 2 / Real.log 2) * Real.exp (-(Real.log 2 / 2))) :=
              mul_le_mul_of_nonneg_left hmul1 hnn
          _ = ((10 * C + 12) ^ 2 / C₁₀) * (4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) *
                τ_Jb ^ 2 := by ring
      have hfactor : ((10 * C + 12) ^ 2 / C₁₀) *
          (1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) ≤ sieveUpperBoundConst α β C φ :=
        (le_max_left _ _).trans (le_max_right _ _)
      calc ((10 * C + 12) ^ 2 / C₁₀) * τ_Jb ^ 2 +
            (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) * Real.exp (-(N : ℝ) * τ_Jb ^ 2 / 2)
          ≤ ((10 * C + 12) ^ 2 / C₁₀) *
              (1 + 4 / Real.log 2 * Real.exp (-(Real.log 2 / 2))) * τ_Jb ^ 2 := by linarith
        _ ≤ sieveUpperBoundConst α β C φ * τ_Jb ^ 2 :=
            mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
    rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ F ^ 2) with hmin | hmin
    · rw [min_eq_left hmin]
      refine hrisk.trans (ENNReal.ofReal_le_ofReal (hterm_le.trans ?_))
      exact mul_le_mul_of_nonneg_left (le_max_left _ _)
        (sieveUpperBoundConst_pos hα hαβ hC hφ32).le
    · exact hle_d hmin
  · push Not at hAll
    let Sbad := (Finset.Icc 1 J_bar).filter fun j ↦ sieveStepDelta μ F C j < C₁ * Real.sqrt ε
    have hSbad_ne : Sbad.Nonempty := ⟨J_bar, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hJb1, le_rfl⟩, hAll⟩⟩
    let j₀ := Sbad.min' hSbad_ne
    have hj₀_mem := Finset.mem_filter.mp (Finset.min'_mem Sbad hSbad_ne)
    have hj₀_Icc := Finset.mem_Icc.mp hj₀_mem.1
    have hj₀_lt : sieveStepDelta μ F C j₀ < C₁ * Real.sqrt ε := hj₀_mem.2
    have hε_pos : 0 < ε := by
      have h0 : 0 < sieveStepDelta μ F C j₀ := sieveStepDelta_pos μ F hC1 hd_pos j₀
      exact Real.sqrt_pos.mp (by nlinarith [hC₁_pos])
    have hj₀_sq : sieveStepDelta μ F C j₀ ^ 2 < C₁ ^ 2 * ε := by
      have h := pow_lt_pow_left₀ hj₀_lt (sieveStepDelta_pos μ F hC1 hd_pos j₀).le two_ne_zero
      rwa [mul_pow, Real.sq_sqrt hε0] at h
    by_cases hj₀_le2 : j₀ ≤ 2
    · have hd_sq_le : l2Diam μ F ^ 2 ≤ 4 * (C + 1) ^ 2 * sieveStepDelta μ F C j₀ ^ 2 := by
        rw [sieveStepDelta_def, div_pow, mul_pow]
        have hpow : (2 : ℝ) ^ (j₀ - 1) ≤ 2 := by
          have : j₀ - 1 ≤ 1 := by omega
          have h1 : (2 : ℝ) ^ (j₀ - 1) ≤ (2 : ℝ) ^ (1 : ℕ) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) this
          simpa using h1
        have hsq : ((2 : ℝ) ^ (j₀ - 1)) ^ 2 ≤ 4 := by
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (j₀ - 1) by positivity]
        have h1 : l2Diam μ F ^ 2 = ((2 : ℝ) ^ (j₀ - 1)) ^ 2 * (C + 1) ^ 2 *
            (l2Diam μ F ^ 2 / (((2 : ℝ) ^ (j₀ - 1)) ^ 2 * (C + 1) ^ 2)) := by
          field_simp [hC0.ne']
        have hle := mul_le_mul_of_nonneg_right (a := (C + 1) ^ 2 *
            (l2Diam μ F ^ 2 / (((2 : ℝ) ^ (j₀ - 1)) ^ 2 * (C + 1) ^ 2))) hsq
          (by positivity)
        linarith
      have hcoef : 4 * (C + 1) ^ 2 * C₁ ^ 2 ≤ sieveUpperBoundConst α β C φ :=
        (le_max_right 1 _).trans (le_max_left _ _)
      refine hdiam_bound.trans (ENNReal.ofReal_le_ofReal ?_)
      rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ F ^ 2) with hmin | hmin
      · rw [min_eq_left hmin]
        have hde : l2Diam μ F ^ 2 ≤ (4 * (C + 1) ^ 2 * C₁ ^ 2) * ε := by
          calc l2Diam μ F ^ 2 ≤ 4 * (C + 1) ^ 2 * sieveStepDelta μ F C j₀ ^ 2 := hd_sq_le
            _ ≤ 4 * (C + 1) ^ 2 * (C₁ ^ 2 * ε) :=
                mul_le_mul_of_nonneg_left hj₀_sq.le (by positivity)
            _ = (4 * (C + 1) ^ 2 * C₁ ^ 2) * ε := by ring
        exact hde.trans (mul_le_mul hcoef (le_max_right _ _) hε0
          (sieveUpperBoundConst_pos hα hαβ hC hφ32).le)
      · rw [min_eq_right hmin]
        exact le_mul_of_one_le_left (sq_nonneg _) (sieveUpperBoundConst_ge_one α β C φ)
    · have hj₀_ge3 : 3 ≤ j₀ := by omega
      let J_tilde : ℕ := j₀ - 1
      have hJt1 : 1 ≤ J_tilde := by omega
      have hJtJb : J_tilde ≤ J_bar := by omega
      have hdelta_Jt : C₁ * Real.sqrt ε ≤ sieveStepDelta μ F C J_tilde := by
        by_contra! hlt
        have hmem : J_tilde ∈ Sbad := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hJt1, hJtJb⟩, hlt⟩
        have := Finset.min'_le Sbad J_tilde hmem
        omega
      have hrisk := sieve_expected_sq_error_bound hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN hf
        hJt1 hJtJb hJbM hcond_Jb hdelta_Jt κ_c hκc
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hJb_gt1 h] at hrisk
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2_Jb : Real.log 2 < (N : ℝ) * τ_Jb ^ 2 := sieveCondProp_imp_log_two_lt hcond_Jb
      have hτJt_eq : sieveRateThreshold μ F α β C φ J_tilde =
          2 * sieveRateThreshold μ F α β C φ j₀ := by
        have := sieveRateThreshold_succ (μ := μ) (F := F) (α := α) (β := β) (C := C) (φ := φ)
          (j := J_tilde) hJt1
        rwa [show J_tilde + 1 = j₀ by omega] at this
      have hτJt_ge_τJb : τ_Jb ≤ sieveRateThreshold μ F α β C φ J_tilde :=
        sieveRateThreshold_anti hC1 hJt1 hJtJb
      have hNτJt_ge : Real.log 2 ≤ (N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 := by
        have hsq : τ_Jb ^ 2 ≤ sieveRateThreshold μ F α β C φ J_tilde ^ 2 :=
          pow_le_pow_left₀ (sieveRateThreshold_nonneg μ F hC1 J_bar) hτJt_ge_τJb 2
        nlinarith [Nat.cast_nonneg (α := ℝ) N]
      have hNpos : (0 : ℝ) < N := by positivity
      have hexp_le : Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2) ≤
          Real.exp (-(Real.log 2 / 2)) :=
        Real.exp_le_exp.mpr (by linarith)
      have hτJt_sq_le : sieveRateThreshold μ F α β C φ J_tilde ^ 2 ≤ 4 * C₁₀ * C₁ ^ 2 * ε := by
        have hj₀_tau : sieveRateThreshold μ F α β C φ j₀ ^ 2 =
            C₁₀ * sieveStepDelta μ F C j₀ ^ 2 := by
          rw [sieveRateThreshold_eq_sqrt_mul_delta, mul_pow, Real.sq_sqrt hrate.le]
        rw [hτJt_eq, mul_pow, hj₀_tau]
        calc (2 : ℝ) ^ 2 * (C₁₀ * sieveStepDelta μ F C j₀ ^ 2)
            ≤ 4 * (C₁₀ * (C₁ ^ 2 * ε)) := by nlinarith [hj₀_sq.le, hrate.le]
          _ = 4 * C₁₀ * C₁ ^ 2 * ε := by ring
      have h1N_le : 1 / (N : ℝ) ≤ (4 * C₁₀ * C₁ ^ 2 / Real.log 2) * ε := by
        have h1 : (N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 ≤
            (N : ℝ) * (4 * C₁₀ * C₁ ^ 2 * ε) :=
          mul_le_mul_of_nonneg_left hτJt_sq_le hNpos.le
        have h2 : Real.log 2 ≤ (N : ℝ) * (4 * C₁₀ * C₁ ^ 2 * ε) := hNτJt_ge.trans h1
        rw [one_div, inv_le_iff_one_le_mul₀ hNpos]
        have h3 : 1 ≤ (4 * C₁₀ * C₁ ^ 2 * ε * (N : ℝ)) / Real.log 2 :=
          (one_le_div hlog2_pos).mpr (by linarith)
        exact h3.trans_eq (by ring)
      have hsum_le : ((10 * C + 12) ^ 2 / C₁₀) *
            sieveRateThreshold μ F α β C φ J_tilde ^ 2 +
          (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
            Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2) ≤
          sieveUpperBoundConst α β C φ * ε := by
        have hterm1 : ((10 * C + 12) ^ 2 / C₁₀) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 ≤
            4 * (10 * C + 12) ^ 2 * C₁ ^ 2 * ε := by
          calc ((10 * C + 12) ^ 2 / C₁₀) * sieveRateThreshold μ F α β C φ J_tilde ^ 2
              ≤ ((10 * C + 12) ^ 2 / C₁₀) * (4 * C₁₀ * C₁ ^ 2 * ε) :=
                mul_le_mul_of_nonneg_left hτJt_sq_le (by positivity)
            _ = 4 * (10 * C + 12) ^ 2 * C₁ ^ 2 * ε := by
                have hne : C₁₀ ≠ 0 := hrate.ne'
                field_simp [hne]
        have hterm2 : (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
            Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2) ≤
            (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
              (4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε := by
          have hmul1 : (1 / (N : ℝ)) *
              Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2) ≤
              ((4 * C₁₀ * C₁ ^ 2 / Real.log 2) * ε) * Real.exp (-(Real.log 2 / 2)) :=
            mul_le_mul h1N_le hexp_le (Real.exp_pos _).le (by positivity)
          have hnn : 0 ≤ 4 * (10 * C + 12) ^ 2 / C₁₀ := by positivity
          have hmul2 := mul_le_mul_of_nonneg_left hmul1 hnn
          calc (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
                Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2)
              = (4 * (10 * C + 12) ^ 2 / C₁₀) * ((1 / (N : ℝ)) *
                  Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2)) := by ring
            _ ≤ (4 * (10 * C + 12) ^ 2 / C₁₀) *
                  (((4 * C₁₀ * C₁ ^ 2 / Real.log 2) * ε) * Real.exp (-(Real.log 2 / 2))) := hmul2
            _ = (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
                  (4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε := by
                have hne : C₁₀ ≠ 0 := hrate.ne'
                field_simp [hne]
        have hfactor : 4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
            (1 + 4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2) ≤
            sieveUpperBoundConst α β C φ :=
          (le_max_right _ _).trans (le_max_right _ _)
        calc ((10 * C + 12) ^ 2 / C₁₀) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 +
              (4 * (10 * C + 12) ^ 2 / C₁₀) * (1 / (N : ℝ)) *
                Real.exp (-(N : ℝ) * sieveRateThreshold μ F α β C φ J_tilde ^ 2 / 2)
            ≤ 4 * (10 * C + 12) ^ 2 * C₁ ^ 2 * ε +
                (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
                  (4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε :=
              add_le_add hterm1 hterm2
          _ = (4 * (10 * C + 12) ^ 2 * C₁ ^ 2 *
                (1 + 4 * Real.exp (-(Real.log 2 / 2)) / Real.log 2)) * ε := by ring
          _ ≤ sieveUpperBoundConst α β C φ * ε := mul_le_mul_of_nonneg_right hfactor hε0
      rcases le_total (max (τ_Jb ^ 2) ε) (l2Diam μ F ^ 2) with hmin | hmin
      · rw [min_eq_left hmin]
        refine hrisk.trans (ENNReal.ofReal_le_ofReal (hsum_le.trans ?_))
        exact mul_le_mul_of_nonneg_left (le_max_right _ _)
          (sieveUpperBoundConst_pos hα hαβ hC hφ32).le
      · exact hle_d hmin

/-- **Theorem `upper bound` (randomized adversarial corruption, `main.tex:549-563, 1052-1115`)**:
for any pruned sieve tree `T` of depth `J_max ≥ J̄`, the multistage sieve estimator
`sieveEstimatorKernel` achieves worst-case corrupted risk over `F` and all randomized
`ε`-corruptions `κ_c` bounded by `C_up * min (max (τ_J̄ ^ 2) ε) (l2Diam μ F ^ 2)`. -/
theorem multistage_sieve_upper_bound_rand {μ : Measure B} [IsProbabilityMeasure μ]
    {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N)
    (hJbM : sieveStopLevel μ F α β C φ N (4 * (C + 1)) ≤ J_max) :
    robustMinimaxRiskRand μ hα.le F hF N ε ≤
      ENNReal.ofReal (sieveUpperBoundConst α β C φ *
        min (max (sieveRateThreshold μ F α β C φ
          (sieveStopLevel μ F α β C φ N (4 * (C + 1))) ^ 2) ε) (l2Diam μ F ^ 2)) := by
  rw [robustMinimaxRiskRand_def]
  have : IsMarkovKernel (sieveEstimatorKernel hα.le hF T N ε) := by
    rw [sieveEstimatorKernel_def]; infer_instance
  refine iInf₂_le_of_le (sieveEstimatorKernel hα.le hF T N ε) this ?_
  exact iSup_le fun f ↦ iSup₂_le fun κ_c hκc ↦
    sieve_upper_bound_risk_single hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN hJbM f.2 κ_c hκc

/-- **Theorem `upper bound` (deterministic adversarial corruption, `main.tex:549-563, 1052-1115`)**:
deterministic corruption minimax risk is bounded by the same multistage sieve upper bound. -/
theorem multistage_sieve_upper_bound_det {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F)
    {ν₁ : B → ℝ} {J_max : ℕ} (T : PrunedSieveTree μ F ν₁ (2 * (C + 1)) J_max)
    {N : ℕ} (hN : 1 ≤ N)
    (hJbM : sieveStopLevel μ F α β C φ N (4 * (C + 1)) ≤ J_max) :
    robustMinimaxRiskDet μ hα.le F hF N ε ≤
      ENNReal.ofReal (sieveUpperBoundConst α β C φ *
        min (max (sieveRateThreshold μ F α β C φ
          (sieveStopLevel μ F α β C φ N (4 * (C + 1))) ^ 2) ε) (l2Diam μ F ^ 2)) :=
  (robustMinimaxRiskDet_le_robustMinimaxRiskRand μ hα.le F hF N ε).trans
    (multistage_sieve_upper_bound_rand hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN hJbM)

/-- Canonical `buildPrunedSieveTree` instantiation at depth `J̄`: assuming finite local packing
numbers up to scale `J̄`, there exists an explicit `PrunedSieveTree` of depth `J̄` whose sieve
estimator achieves the Theorem `upper bound` minimax risk bound (for both `robustMinimaxRiskRand`
and `robustMinimaxRiskDet`). -/
theorem multistage_sieve_upper_bound_tree_exists {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N)
    (hpack_fin : ∀ j : ℕ, 2 ≤ j → j ≤ sieveStopLevel μ F α β C φ N (4 * (C + 1)) →
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * (2 * (C + 1))) < ⊤) :
    let J_bar := sieveStopLevel μ F α β C φ N (4 * (C + 1))
    ∃ T : PrunedSieveTree μ F f₀ (2 * (C + 1)) J_bar,
      (∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
        corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c f ≤
          ENNReal.ofReal (sieveUpperBoundConst α β C φ *
            min (max (sieveRateThreshold μ F α β C φ J_bar ^ 2) ε) (l2Diam μ F ^ 2))) ∧
      robustMinimaxRiskRand μ hα.le F hF N ε ≤
        ENNReal.ofReal (sieveUpperBoundConst α β C φ *
          min (max (sieveRateThreshold μ F α β C φ J_bar ^ 2) ε) (l2Diam μ F ^ 2)) ∧
      robustMinimaxRiskDet μ hα.le F hF N ε ≤
        ENNReal.ofReal (sieveUpperBoundConst α β C φ *
          min (max (sieveRateThreshold μ F α β C φ J_bar ^ 2) ε) (l2Diam μ F ^ 2)) := by
  intro J_bar
  have hc_gt2 : 2 < 2 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  let T : PrunedSieveTree μ F f₀ (2 * (C + 1)) J_bar :=
    buildPrunedSieveTree hα.le hF hf₀ hc_gt2 (one_le_sieveStopLevel μ F α β C φ N _) hpack_fin
  refine ⟨T, fun f κ_c hκc ↦ sieve_upper_bound_risk_single hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar
      T hN le_rfl f.2 κ_c hκc,
    multistage_sieve_upper_bound_rand hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN le_rfl,
    multistage_sieve_upper_bound_det hα hαβ hC hφ1 hφ32 hε0 hε1 hF hf₀ hstar T hN le_rfl⟩

/-- At `J̄` (`sieveStopLevel ... (4 * (C + 1))`), `sieveCondProp` already supplies the local
packing finiteness required by `multistage_sieve_upper_bound_tree_exists` when `1 < J̄` (and
vacuously when `J̄ = 1`), giving an unconditional `PrunedSieveTree` upper-bound instantiation at
depth `J̄`. -/
theorem multistage_sieve_upper_bound_tree_uncond {μ : Measure B} [IsProbabilityMeasure μ]
    [MeasurableSingletonClass B] {α β C φ ε : ℝ} (hα : 0 < α) (hαβ : α < β)
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ1 : 1 < φ) (hφ32 : φ < 3 / 2)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 3) {F : Set (B → ℝ)} (hF : F ⊆ ambientDensityClass μ α β)
    {f₀ : B → ℝ} (hf₀ : f₀ ∈ F) (hstar : StarConvex ℝ f₀ F) (N : ℕ) (hN : 1 ≤ N) :
    let J_bar := sieveStopLevel μ F α β C φ N (4 * (C + 1))
    ∃ T : PrunedSieveTree μ F f₀ (2 * (C + 1)) J_bar,
      (∀ (f : F) (κ_c : Kernel (Fin N → B) (Fin N → B)), IsRandCorrupt N ε κ_c →
        corruptedKernelRisk μ hα.le F hF N (sieveEstimatorKernel hα.le hF T N ε) κ_c f ≤
          ENNReal.ofReal (sieveUpperBoundConst α β C φ *
            min (max (sieveRateThreshold μ F α β C φ J_bar ^ 2) ε) (l2Diam μ F ^ 2))) ∧
      robustMinimaxRiskRand μ hα.le F hF N ε ≤
        ENNReal.ofReal (sieveUpperBoundConst α β C φ *
          min (max (sieveRateThreshold μ F α β C φ J_bar ^ 2) ε) (l2Diam μ F ^ 2)) ∧
      robustMinimaxRiskDet μ hα.le F hF N ε ≤
        ENNReal.ofReal (sieveUpperBoundConst α β C φ *
          min (max (sieveRateThreshold μ F α β C φ J_bar ^ 2) ε) (l2Diam μ F ^ 2)) := by
  intro J_bar
  have hc_pos : 0 < 4 * (C + 1) := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  have hpack_fin : ∀ j : ℕ, 2 ≤ j → j ≤ J_bar →
      localPackingNumber μ F (l2Diam μ F / 2 ^ (j - 2)) (2 * (2 * (C + 1))) < ⊤ := by
    intro j hj2 hjJb
    have hJb_gt1 : 1 < J_bar := lt_of_lt_of_le (by omega) hjJb
    have hd_pos : 0 < l2Diam μ F := by
      rcases eq_or_lt_of_le (l2Diam_nonneg μ F) with hd0 | hd_pos
      · exfalso
        have hne : {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N (4 * (C + 1)) J}.Nonempty := by
          classical
          by_contra hnot
          have h1 : J_bar = 1 := by simp [J_bar, sieveStopLevel_def, hnot]
          omega
        obtain ⟨J, hJ⟩ := hne
        have hlog := sieveCondProp_imp_log_two_lt hJ.2
        rw [sieveRateThreshold_def, ← hd0, mul_zero, zero_div, zero_pow two_ne_zero,
          mul_zero] at hlog
        linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      · exact hd_pos
    have hcond_j := sieveCondProp_of_le_stopLevel hα hαβ hF hf₀ hstar hC hφ32 hc_pos hd_pos
      hJb_gt1 (by omega) hjJb
    have hlt := sieveCondProp_imp_localPacking_lt_top μ F α β C φ N (4 * (C + 1)) hcond_j
    rw [sieveRateThreshold_mul_c_div_sqrt_eq hα hαβ hC hφ32 hj2] at hlt
    simpa [show 2 * (2 * (C + 1)) = 4 * (C + 1) by ring] using hlt
  exact multistage_sieve_upper_bound_tree_exists hα hαβ hC hφ1 hφ32 hε0 hε1
    hF hf₀ hstar N hN hpack_fin

end MainUpperBound

/-! ### 3. Local-Entropy Parameter Matching (`main.tex:568-574`) -/

section ParamMatching

variable {B : Type*} [MeasurableSpace B]

/-- Parameter-matching comparison for `sieveCondProp` (`main.tex:568-574`): because
`localMetricEntropy μ F _ c ≤ localMetricEntropy μ F _ (2 * c)`, every stopping level satisfying
`sieveCondProp` under `2 * c` also satisfies `sieveCondProp` under `c`, so `J̄(2c) ≤ J̄(c)`,
`τ_{J̄(c)} ≤ τ_{J̄(2c)}`, and the upper bound under `2 * c` dominates the upper bound under `c`. -/
theorem sieveCondProp_le_of_two_mul {μ : Measure B} {F : Set (B → ℝ)} {α β C φ : ℝ}
    (hC : -1 < C) {N : ℕ} {c : ℝ} (hc : 0 < c) {J : ℕ}
    (hJ : sieveCondProp μ F α β C φ N (2 * c) J) :
    sieveCondProp μ F α β C φ N c J := by
  have hτ_nn : 0 ≤ sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) /
      Real.sqrt (corruptRate α β C φ) :=
    div_nonneg (mul_nonneg (sieveRateThreshold_nonneg μ F hC J) (by linarith)) (Real.sqrt_nonneg _)
  have hent : localMetricEntropy μ F
      (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) /
        Real.sqrt (corruptRate α β C φ)) c ≤
      localMetricEntropy μ F
        (sieveRateThreshold μ F α β C φ J * (2 * (C + 1)) /
          Real.sqrt (corruptRate α β C φ)) (2 * c) :=
    monotone_enatLog (localPackingNumber_mono_c F hτ_nn hc (by linarith))
  rw [sieveCondProp_iff] at hJ ⊢
  refine lt_of_le_of_lt ?_ hJ
  exact max_le ((mul_le_mul_of_nonneg_left hent (by norm_num)).trans (le_max_left _ _))
    (le_max_right _ _)

theorem sieveStopLevel_le_of_two_mul {μ : Measure B} {α β C φ : ℝ}
    (hα : 0 < α) (hαβ : α < β) (F : Set (B → ℝ))
    (hC : 1 + Real.sqrt (1 / (α * klLowerConst α β)) < C) (hφ : φ < 3 / 2)
    (N : ℕ) {c : ℝ} (hc : 0 < c) :
    sieveStopLevel μ F α β C φ N (2 * c) ≤ sieveStopLevel μ F α β C φ N c := by
  classical
  have hC1 : -1 < C := by linarith [Real.sqrt_nonneg (1 / (α * klLowerConst α β))]
  set S₂ := {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N (2 * c) J}
  set S₁ := {J : ℕ | 1 ≤ J ∧ sieveCondProp μ F α β C φ N c J}
  have hsub : S₂ ⊆ S₁ := fun J hJ ↦ ⟨hJ.1, sieveCondProp_le_of_two_mul hC1 hc hJ.2⟩
  have hbd₁ : BddAbove S₁ := sieveCondProp_bddAbove μ hα hαβ F hC hφ N c
  have hbd₂ : BddAbove S₂ := sieveCondProp_bddAbove μ hα hαβ F hC hφ N (2 * c)
  by_cases hne₂ : S₂.Nonempty
  · have hne₁ : S₁.Nonempty := hne₂.mono hsub
    rw [sieveStopLevel_def, sieveStopLevel_def]
    split_ifs with h₂ h₁
    · exact csSup_le_csSup hbd₁ hne₂ hsub
    · exact False.elim (h₁ ⟨hne₁, hbd₁⟩)
    · exact False.elim (h₂ ⟨hne₂, hbd₂⟩)
    · exact False.elim (h₂ ⟨hne₂, hbd₂⟩)
  · rw [sieveStopLevel_def]
    split_ifs with h₂
    · exact False.elim (hne₂ h₂.1)
    · exact one_le_sieveStopLevel μ F α β C φ N c

end ParamMatching

end Papers.arxiv_2501_10025


