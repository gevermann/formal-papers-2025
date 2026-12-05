module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dang Duc Trong, Bui Thanh Duy, Nguyen Dang
   Minh, "A Source Identification Problem for the Bi-Parabolic Equation Containing a
   Poly-harmonic Operator", arXiv:2509.24470 (arXiv:2509.24470v1),
   https://arxiv.org/abs/2509.24470, DOI: https://doi.org/10.1016/j.bulsci.2025.103736.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_24470.ErrorDecomposition
import Mathlib.Analysis.Asymptotics.Theta

/-!
# Qualitative `H^s(ℝ^d)` Convergence of Modified Truncated Regularization

This module formalizes the qualitative `H^s(ℝ^d)` convergence theory of the modified truncated
regularization operator `R_{α(ε),ψTilde}` as `ε → 0⁺` under standard Lean axioms for
`arXiv:2509.24470v1`.

## Main declarations

* `tendsto_setIntegral_freqSublevelSet_zero`, `tendsto_setIntegral_noisy_freqSublevelSet_zero`:
  dominated-convergence vanishing of the `H^s(ℝ^d)` Fourier tail over `π_ψ(r)` and `π_{ψTilde}(α)`.
* `tendsto_div_zero_of_tendsto_div_rpow_zero`, `sobolevNorm_truncRegOp_sub_sq_le_mul_div_rpow_sq`:
  parameter scaling `ε / α(ε) → 0` and uniform `O((ε / α^{1 + s/a})²)` data-perturbation bound.
* `tendsto_sobolevNorm_sub_truncRegOp_zero_of_rpow_bound`,
  `tendsto_sobolevNorm_sub_truncRegOp_zero`,
  `tendsto_sobolevNorm_sub_truncRegOp_zero_of_not_ae_eq_zero`, `tendsto_truncRegOp_sobolevHs`:
  qualitative `H^s(ℝ^d)` convergence under general polynomial kernel decay and unconditional
  `a = 2σ` bi-parabolic decay, plus bundled `SobolevHs` convergence.
* `tendsto_norm_sub_truncRegOp_zero`, `tendsto_truncRegOp_lp`, `tendsto_add_mul_div_self_one`,
  `tendsto_sub_mul_div_self_one`, `isTheta_add_mul_self`, `isTheta_sub_mul_self`: `L²(ℝ^d)`
  (`s = 0`) convergence and `=Θ` stability of `α(ε) ± C ε` under `ε = o(α(ε))`.
* `tendsto_rpow_regParam`, `exists_admissible_truncRegOp_convergence`: explicit power-law schedule
  and joint non-vacuity on `ℝ^d` (`d ≥ 1`) with nonzero `H^s` source and noisy data.

## Source correspondence

Formalizes Section 4 from `arXiv:2509.24470v1`
(`DDT-source_bulletin-Duy-04-09-20h30.tex`):
* Main qualitative `H^s(ℝ^d)` convergence theorem: Section 4, lines 538–556 and 577–729.
* `L²(ℝ^d)` specialization (`s = 0`) and `α(ε) ± C ε` equivalence: Section 4, lines 558–575.
* Sublevel Sobolev tail vanishing (`I₂ → 0`) via `m_d(𝒵_ψ) = 0`: Section 4, lines 657–697.
* Polynomial-decay `I₃` bound `\label{I3-general}` and general-`a` proof: Section 4, lines 698–729.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_24470

open MeasureTheory Set Filter Asymptotics
open scoped ENNReal Topology

/-! ### 1. Sublevel Sobolev tail vanishing via dominated convergence -/

/-- Dominated-convergence vanishing of the `H^s(ℝ^d)` Fourier tail over the exact frequency
sublevel set `π_ψ(r i)` as `r i → 0`: since `m_d(𝒵_ψ) = 0` when `m(N_ψ) > 0`, almost every
frequency `z` satisfies `|H_ψ(‖z‖^{2σ})| > 0` and eventually leaves `π_ψ(r i)`. -/
theorem tendsto_setIntegral_freqSublevelSet_zero {d : ℕ} (hd : 1 ≤ d) {σ T s : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ))
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ} (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ z in freqSublevelSet d σ T ψ (r i),
      (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2)
      l (𝓝 0) := by
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦
    (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2
  have hint_w : Integrable w volume := (sobolevNorm_sq_eq_integral hf).1
  have hind_eq (i : ι) : (∫ z in freqSublevelSet d σ T ψ (r i), w z) =
      ∫ z, (freqSublevelSet d σ T ψ (r i)).indicator w z :=
    (integral_indicator (measurableSet_freqSublevelSet d σ T ψ (r i))).symm
  change Tendsto (fun i ↦ ∫ z in freqSublevelSet d σ T ψ (r i), w z) l (𝓝 0)
  simp_rw [hind_eq]; rw [← integral_zero (EuclideanSpace ℝ (Fin d)) ℝ (μ := volume)]
  refine tendsto_integral_filter_of_dominated_convergence w
    (Eventually.of_forall fun i ↦
      hint_w.aestronglyMeasurable.indicator (measurableSet_freqSublevelSet d σ T ψ (r i)))
    (Eventually.of_forall fun i ↦ ae_of_all _ fun z ↦
      (norm_indicator_le_norm_self w z).trans_eq (Real.norm_of_nonneg (by positivity : 0 ≤ w z)))
    hint_w ?_
  filter_upwards [ae_biParabolicKernel_ne_zero hd hT hσ hψ hpos] with z hz
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hr.eventually (gt_mem_nhds (abs_pos.mpr hz))] with i hi
  rw [Set.indicator_of_notMem (by rw [mem_freqSublevelSet_iff]; exact not_le.mpr hi)]

/-- Vanishing of the `H^s(ℝ^d)` Fourier tail over the perturbed frequency sublevel sets
`π_{ψTilde i}(α i)` whenever `l1DistOnIoo T ψ (ψTilde i) ≤ εF i`, `α i → 0`, and `εF i → 0`. -/
theorem tendsto_setIntegral_noisy_freqSublevelSet_zero {d : ℕ} (hd : 1 ≤ d) {σ T s : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ))
    {f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {α εF : ι → ℝ} {ψTilde : ι → ℝ → ℝ}
    (hα_lim : Tendsto α l (𝓝 0)) (hε_lim : Tendsto εF l (𝓝 0))
    (hψTilde : ∀ᶠ i in l, IntegrableOn (ψTilde i) (Set.Ioo 0 T) volume)
    (hdist : ∀ᶠ i in l, l1DistOnIoo T ψ (ψTilde i) ≤ εF i) :
    Tendsto (fun i ↦ ∫ z in freqSublevelSet d σ T (ψTilde i) (α i),
      (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2)
      l (𝓝 0) := by
  have hr_lim : Tendsto (fun i ↦ α i + εF i * T) l (𝓝 0) := by
    simpa using hα_lim.add (hε_lim.mul_const T)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_setIntegral_freqSublevelSet_zero hd hT hσ hψ hpos hf hr_lim)
    (Eventually.of_forall fun i ↦ setIntegral_nonneg
      (measurableSet_freqSublevelSet d σ T (ψTilde i) (α i)) fun _ _ ↦ by positivity) ?_
  filter_upwards [hψTilde, hdist] with i hψT hd_i
  exact setIntegral_mono_set (sobolevNorm_sq_eq_integral hf).1.integrableOn
    (ae_of_all _ fun _ ↦ by positivity)
    (ae_of_all _ fun _ hz ↦ freqSublevelSet_subset_of_l1DistOnIoo_le hT hψ hψT hd_i hz)

/-! ### 2. Parameter scaling and uniform polynomial-decay `I₃` bound -/

/-- When `0 < a`, `0 ≤ s`, `0 < α ε` eventually, `α ε → 0`, and `ε / (α ε) ^ (1 + s / a) → 0` as
`ε → 0⁺`, the ratio `ε / α ε` also tends to `0`. -/
theorem tendsto_div_zero_of_tendsto_div_rpow_zero {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {α : ℝ → ℝ} (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / (α ε) ^ (1 + s / a)) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (fun ε ↦ ε / α ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hexp : 1 ≤ 1 + s / a := le_add_of_nonneg_right (div_nonneg hs ha.le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hα_rate ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hα_pos] with ε hε hα
    exact div_nonneg (Set.mem_Ioi.mp hε).le hα.le
  · filter_upwards [self_mem_nhdsWithin, hα_pos, hα_lim.eventually (gt_mem_nhds zero_lt_one)]
      with ε hε hα hα1
    exact div_le_div_of_nonneg_left (Set.mem_Ioi.mp hε).le (Real.rpow_pos_of_pos hα _)
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hα hα1.le hexp)

private lemma max_sq_le_add_sq {u v : ℝ} : (max u v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
  rcases max_choice u v with h | h <;> rw [h] <;> nlinarith

/-- Explicit small-parameter `I₃` data-stability bound under polynomial kernel decay: for
`0 < α ≤ 1`, `ε * T ≤ α / 2`, `l1DistOnIoo T ψ ψTilde ≤ ε`, and `‖h₁ - h₂‖ ≤ ε`,
`‖R_{α,ψTilde} h₁ - R_{α,ψTilde} h₂‖_{H^s}² ≤ (1 + z₁² + (4 c₀)^{2/a})^s * (ε / α^{1 + s/a})²`. -/
theorem sobolevNorm_truncRegOp_sub_sq_le_mul_div_rpow_sq {d : ℕ} {σ T a z₁ c₀ ε α s : ℝ}
    {ψ ψTilde : ℝ → ℝ} (hT : 0 < T) (hσ : 0 < σ) (ha : 0 < a) (hz₁ : 0 ≤ z₁) (hc₀ : 0 ≤ c₀)
    (hs : 0 ≤ s) (hα : 0 < α) (hα1 : α ≤ 1) (hεT : ε * T ≤ α / 2)
    (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) (hψTilde : IntegrableOn ψTilde (Set.Ioo 0 T) volume)
    (hdist : l1DistOnIoo T ψ ψTilde ≤ ε)
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d),
      z₁ ≤ ‖z‖ → ‖z‖ ^ a * |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ 2 * c₀)
    {h₁ h₂ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hh : ‖h₁ - h₂‖ ≤ ε) :
    (sobolevNorm d s (truncRegOp d σ T α ψTilde h₁ - truncRegOp d σ T α ψTilde h₂)) ^ 2 ≤
      (1 + z₁ ^ 2 + (4 * c₀) ^ (2 / a)) ^ s * (ε / α ^ (1 + s / a)) ^ 2 := by
  have hbase := sobolevNorm_truncRegOp_sub_sq_le_of_rpow_bound hT hσ ha hz₁ hc₀ hs hα hψ
    hψTilde hdist (by linarith) hbound h₁ h₂
  let u : ℝ := 2 * c₀ / (α - ε * T); let v : ℝ := 4 * c₀ / α
  have hu : 0 ≤ u := div_nonneg (by positivity) (by linarith)
  have hv : 0 ≤ v := div_nonneg (by positivity) hα.le
  have huv : u ≤ v :=
    (div_le_div_of_nonneg_left (by positivity) (half_pos hα) (by linarith)).trans_eq (by ring)
  have hurpow_sq : (u ^ (1 / a)) ^ 2 ≤ (4 * c₀) ^ (2 / a) / α ^ (2 / a) := by
    calc (u ^ (1 / a)) ^ 2 ≤ (v ^ (1 / a)) ^ 2 :=
          pow_le_pow_left₀ (Real.rpow_nonneg hu _) (Real.rpow_le_rpow hu huv (by positivity)) 2
      _ = v ^ (2 / a) := by
          rw [← Real.rpow_natCast (v ^ (1 / a)) 2, ← Real.rpow_mul hv]; congr 1; ring
      _ = (4 * c₀) ^ (2 / a) / α ^ (2 / a) := Real.div_rpow (by positivity) hα.le (2 / a)
  let K : ℝ := 1 + z₁ ^ 2 + (4 * c₀) ^ (2 / a)
  have hα_rpow_pos : 0 < α ^ (2 / a) := Real.rpow_pos_of_pos hα _
  have hone_le : 1 ≤ 1 / α ^ (2 / a) :=
    one_le_one_div hα_rpow_pos (Real.rpow_le_one hα.le hα1 (by positivity))
  have hinner : 1 + (max z₁ (u ^ (1 / a))) ^ 2 ≤ K / α ^ (2 / a) := by
    calc 1 + (max z₁ (u ^ (1 / a))) ^ 2 ≤ 1 + (z₁ ^ 2 + (4 * c₀) ^ (2 / a) / α ^ (2 / a)) :=
            (add_le_add_right max_sq_le_add_sq 1).trans (by gcongr)
      _ = (1 + z₁ ^ 2) * 1 + (4 * c₀) ^ (2 / a) * (1 / α ^ (2 / a)) := by ring
      _ ≤ (1 + z₁ ^ 2) * (1 / α ^ (2 / a)) + (4 * c₀) ^ (2 / a) * (1 / α ^ (2 / a)) := by gcongr
      _ = K / α ^ (2 / a) := by dsimp only [K]; ring
  have hrpow_s : (1 + (max z₁ (u ^ (1 / a))) ^ 2) ^ s ≤ K ^ s / α ^ (2 * s / a) := by
    calc (1 + (max z₁ (u ^ (1 / a))) ^ 2) ^ s
          ≤ (K / α ^ (2 / a)) ^ s := Real.rpow_le_rpow (by positivity) hinner hs
      _ = K ^ s / (α ^ (2 / a)) ^ s := Real.div_rpow (by positivity) hα_rpow_pos.le s
      _ = K ^ s / α ^ (2 * s / a) := by rw [← Real.rpow_mul hα.le]; congr 2; ring
  have hdenom : α ^ 2 * α ^ (2 * s / a) = (α ^ (1 + s / a)) ^ 2 := by
    rw [← Real.rpow_natCast α 2, ← Real.rpow_add hα,
      ← Real.rpow_natCast (α ^ (1 + s / a)) 2, ← Real.rpow_mul hα.le]; congr 1; ring
  calc (sobolevNorm d s (truncRegOp d σ T α ψTilde h₁ - truncRegOp d σ T α ψTilde h₂)) ^ 2
        ≤ (1 / α ^ 2) * (1 + (max z₁ (u ^ (1 / a))) ^ 2) ^ s * ‖h₁ - h₂‖ ^ 2 := hbase
    _ ≤ (1 / α ^ 2) * (K ^ s / α ^ (2 * s / a)) * ε ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hrpow_s (by positivity))
            (pow_le_pow_left₀ (norm_nonneg _) hh 2) (sq_nonneg _) (by positivity)
    _ = K ^ s * (ε ^ 2 / (α ^ 2 * α ^ (2 * s / a))) := by ring
    _ = K ^ s * (ε / α ^ (1 + s / a)) ^ 2 := by rw [hdenom, div_pow]

/-! ### 3. Qualitative `H^s(ℝ^d)` convergence theorems -/

/-- Qualitative `H^s(ℝ^d)` convergence of modified truncated regularization under a general
polynomial kernel upper bound `‖z‖ ^ a * |H_ψ(‖z‖^{2σ})| ≤ 2 * c₀` for `‖z‖ ≥ z₁`: if `α(ε) > 0`,
`α(ε) → 0`, `ε / α(ε)^{1 + s/a} → 0`, and `‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε`, then
`sobolevNorm d s (f - R_{α(ε),ψTilde(ε)} (hTilde ε)) → 0` as `ε → 0⁺`. -/
theorem tendsto_sobolevNorm_sub_truncRegOp_zero_of_rpow_bound {d : ℕ} (hd : 1 ≤ d)
    {σ T a z₁ c₀ s : ℝ} (hT : 0 < T) (hσ : 0 < σ) (ha : 0 < a) (hz₁ : 0 ≤ z₁) (hc₀ : 0 ≤ c₀)
    (hs : 0 ≤ s) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ))
    (hbound : ∀ z : EuclideanSpace ℝ (Fin d),
      z₁ ≤ ‖z‖ → ‖z‖ ^ a * |biParabolicKernel T ψ (‖z‖ ^ (2 * σ))| ≤ 2 * c₀)
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f)
    (hsol : forwardOp d σ T ψ f = h) {α : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
    {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / (α ε) ^ (1 + s / a)) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψTilde : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε) :
    Tendsto (fun ε ↦ sobolevNorm d s (f - truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hε_div_α := tendsto_div_zero_of_tendsto_div_rpow_zero ha hs hα_pos hα_lim hα_rate
  let C₃ : ℝ := (1 + z₁ ^ 2 + (4 * c₀) ^ (2 / a)) ^ s
  let U : ℝ → ℝ := fun ε ↦ 2 * ((T ^ 2 * (ε / α ε) ^ 2) * (sobolevNorm d s f) ^ 2 +
    (∫ z in freqSublevelSet d σ T (ψTilde ε) (α ε),
      (1 + ‖z‖ ^ 2) ^ s * ‖(unitaryFourier d f : EuclideanSpace ℝ (Fin d) → ℂ) z‖ ^ 2) +
    C₃ * (ε / (α ε) ^ (1 + s / a)) ^ 2)
  have hU₁ : Tendsto (fun ε ↦ (T ^ 2 * (ε / α ε) ^ 2) * (sobolevNorm d s f) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using ((hε_div_α.pow 2).const_mul (T ^ 2)).mul_const ((sobolevNorm d s f) ^ 2)
  have hU₂ := tendsto_setIntegral_noisy_freqSublevelSet_zero (εF := fun ε ↦ ε) hd hT hσ hψ hpos hf
    hα_lim (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) hψTilde
    (hdata.mono fun ε hd_ε ↦ by linarith [norm_nonneg (h - hTilde ε)])
  have hU₃ : Tendsto (fun ε ↦ C₃ * (ε / (α ε) ^ (1 + s / a)) ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hα_rate.pow 2).const_mul C₃
  have hU_lim : Tendsto U (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [U] using ((hU₁.add hU₂).add hU₃).const_mul 2
  have hsq_lim : Tendsto
      (fun ε ↦ (sobolevNorm d s (f - truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε))) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU_lim
      (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_
    filter_upwards [hα_pos, hα_lim.eventually (gt_mem_nhds zero_lt_one),
      hε_div_α.eventually (gt_mem_nhds (by positivity : 0 < 1 / (2 * T))), hψTilde, hdata]
      with ε hα_ε hα1 hsm hψT_ε hd_ε
    have hdist_ε : l1DistOnIoo T ψ (ψTilde ε) ≤ ε := by linarith [norm_nonneg (h - hTilde ε)]
    have hh_ε : ‖h - hTilde ε‖ ≤ ε := by linarith [l1DistOnIoo_nonneg T ψ (ψTilde ε)]
    have hεT : ε * T ≤ α ε / 2 := by
      have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ hα_ε).mp hsm) hT
      linarith [show 1 / (2 * T) * α ε * T = α ε / 2 by field_simp [hT.ne']]
    have h3 := sobolevNorm_sub_truncRegOp_sq_le_three_terms (hTilde := hTilde ε)
      hT hσ hα_ε hψ hψT_ε hdist_ε hf hsol
    have hI3 := sobolevNorm_truncRegOp_sub_sq_le_mul_div_rpow_sq hT hσ ha hz₁ hc₀ hs hα_ε
      hα1.le hεT hψ hψT_ε hdist_ε hbound hh_ε
    rw [show T ^ 2 * ε ^ 2 / (α ε) ^ 2 = T ^ 2 * (ε / α ε) ^ 2 by rw [div_pow, mul_div_assoc]]
      at h3
    dsimp only [U, C₃]; linarith
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt; exact hsqrt.congr fun _ ↦ Real.sqrt_sq (sobolevNorm_nonneg d s _)

/-- Main qualitative `H^s(ℝ^d)` convergence theorem for the bi-parabolic source identification
problem: for `1 ≤ d`, `0 < T`, `0 < σ`, `0 ≤ s`, `ψ ∈ L¹(0, T)` with `m(N_ψ) > 0`, and
`f ∈ H^s(ℝ^d)` solving `𝐊_ψ f = h`, if `α(ε) > 0`, `α(ε) → 0`, and `ε / α(ε)^{1 + s/(2σ)} → 0`
as `ε → 0⁺`, then `sobolevNorm d s (f - R_{α(ε),ψTilde(ε)} (hTilde ε)) → 0`. -/
theorem tendsto_sobolevNorm_sub_truncRegOp_zero {d : ℕ} (hd : 1 ≤ d) {σ T s : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) (hs : 0 ≤ s) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ))
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f)
    (hsol : forwardOp d σ T ψ f = h) {α : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
    {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / (α ε) ^ (1 + s / (2 * σ))) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψTilde : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε) :
    Tendsto (fun ε ↦ sobolevNorm d s (f - truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let I : ℝ := Real.exp (-1) * ∫ t in Set.Ioo 0 T, |ψ t|
  have hI : 0 ≤ I := mul_nonneg (Real.exp_pos (-1)).le
    (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ abs_nonneg _)
  refine tendsto_sobolevNorm_sub_truncRegOp_zero_of_rpow_bound hd hT hσ (by positivity) le_rfl
    (div_nonneg hI zero_le_two) hs hψ hpos (fun z _ ↦ ?_) hf hsol hα_pos hα_lim hα_rate hψTilde
    hdata
  linarith [mul_abs_biParabolicKernel_le hT hψ (Real.rpow_nonneg (norm_nonneg z) (2 * σ))]

/-- Variant of `tendsto_sobolevNorm_sub_truncRegOp_zero` assuming directly that `ψ` is not almost
everywhere zero on `(0, T)`. -/
theorem tendsto_sobolevNorm_sub_truncRegOp_zero_of_not_ae_eq_zero {d : ℕ} (hd : 1 ≤ d) {σ T s : ℝ}
    (hT : 0 < T) (hσ : 0 < σ) (hs : 0 ≤ s) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hψ_ne : ¬ (ψ =ᵐ[volume.restrict (Set.Ioo 0 T)] 0))
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f)
    (hsol : forwardOp d σ T ψ f = h) {α : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
    {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / (α ε) ^ (1 + s / (2 * σ))) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψTilde : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε) :
    Tendsto (fun ε ↦ sobolevNorm d s (f - truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_sobolevNorm_sub_truncRegOp_zero hd hT hσ hs hψ
    ((measure_supportTimeSet_pos_iff_not_ae_eq_zero T ψ).mpr hψ_ne) hf hsol hα_pos hα_lim hα_rate
    hψTilde hdata

/-- For `0 < T`, `0 < σ`, any threshold `α : ℝ`, and `ϑ` integrable on `(0, T)`, the regularized
output `truncRegOp d σ T α ϑ g` lies in `H^s(ℝ^d)` (vanishing when `α ≤ 0`). -/
theorem memSobolevHs_truncRegOp_of_integrableOn {d : ℕ} {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    (α s : ℝ) {ϑ : ℝ → ℝ} (hϑ : IntegrableOn ϑ (Set.Ioo 0 T) volume)
    (g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :
    MemSobolevHs d s (truncRegOp d σ T α ϑ g) := by
  rcases lt_or_ge 0 α with hα | hα
  · exact memSobolevHs_truncRegOp hT hσ hα s hϑ g
  · rw [truncRegOp_of_nonpos d σ T hα ϑ, zero_apply]; exact memSobolevHs_zero_fun d s

/-- Bundled convergence in the fractional Sobolev Hilbert space `SobolevHs d s`: under the
hypotheses of `tendsto_sobolevNorm_sub_truncRegOp_zero`, the regularized approximations converge
to `⟨f, hf⟩` in the norm topology of `SobolevHs d s`. -/
theorem tendsto_truncRegOp_sobolevHs {d : ℕ} (hd : 1 ≤ d) {σ T s : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    (hs : 0 ≤ s) {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume)
    (hpos : 0 < volume (supportTimeSet T ψ))
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hf : MemSobolevHs d s f)
    (hsol : forwardOp d σ T ψ f = h) {α : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
    {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / (α ε) ^ (1 + s / (2 * σ))) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψTilde : ∀ ε, IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε) :
    Tendsto (fun ε ↦ (⟨truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε),
      memSobolevHs_truncRegOp_of_integrableOn hT hσ (α ε) s (hψTilde ε) (hTilde ε)⟩ :
        SobolevHs d s)) (𝓝[>] (0 : ℝ)) (𝓝 ⟨f, hf⟩) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_sobolevNorm_sub_truncRegOp_zero hd hT hσ hs hψ hpos hf hsol hα_pos hα_lim
    hα_rate (Eventually.of_forall hψTilde) hdata).congr fun _ ↦ ?_
  rw [norm_sub_rev, SobolevHs.norm_eq_sobolevNorm, SobolevHs.val_sub]

/-! ### 4. `L²(ℝ^d)` specialization (`s = 0`) and `ε = o(α(ε))` asymptotic equivalence -/

/-- Qualitative `L²(ℝ^d)` norm convergence (`s = 0`) of modified truncated regularization under
`α(ε) → 0` and `ε / α(ε) → 0` as `ε → 0⁺`. -/
theorem tendsto_norm_sub_truncRegOp_zero {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) (hpos : 0 < volume (supportTimeSet T ψ))
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hsol : forwardOp d σ T ψ f = h)
    {α : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
    {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / α ε) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψTilde : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε) :
    Tendsto (fun ε ↦ ‖f - truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε)‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hrate0 : Tendsto (fun ε ↦ ε / (α ε) ^ (1 + (0 : ℝ) / (2 * σ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [zero_div, add_zero, Real.rpow_one] using hα_rate
  simpa only [sobolevNorm_zero] using tendsto_sobolevNorm_sub_truncRegOp_zero hd hT hσ le_rfl hψ
    hpos (memSobolevHs_zero d f) hsol hα_pos hα_lim hrate0 hψTilde hdata

/-- Topological `L²(ℝ^d)` convergence `R_{α(ε),ψTilde(ε)} (hTilde ε) → f` as `ε → 0⁺` under
`α(ε) → 0` and `ε / α(ε) → 0`. -/
theorem tendsto_truncRegOp_lp {d : ℕ} (hd : 1 ≤ d) {σ T : ℝ} (hT : 0 < T) (hσ : 0 < σ)
    {ψ : ℝ → ℝ} (hψ : IntegrableOn ψ (Set.Ioo 0 T) volume) (hpos : 0 < volume (supportTimeSet T ψ))
    {f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))} (hsol : forwardOp d σ T ψ f = h)
    {α : ℝ → ℝ} {ψTilde : ℝ → ℝ → ℝ}
    {hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hα_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < α ε) (hα_lim : Tendsto α (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hα_rate : Tendsto (fun ε ↦ ε / α ε) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hψTilde : ∀ᶠ ε in 𝓝[>] (0 : ℝ), IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume)
    (hdata : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) ≤ ε) :
    Tendsto (fun ε ↦ truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε)) (𝓝[>] (0 : ℝ)) (𝓝 f) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact (tendsto_norm_sub_truncRegOp_zero hd hT hσ hψ hpos hsol hα_pos hα_lim hα_rate hψTilde
    hdata).congr fun _ ↦ norm_sub_rev f _

private lemma eventually_ne_zero_of_id_isLittleO {α : ℝ → ℝ}
    (h : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] α) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), α ε ≠ 0 := by
  filter_upwards [h.bound zero_lt_one, self_mem_nhdsWithin] with ε hle hε hzero
  rw [Real.norm_of_nonneg (Set.mem_Ioi.mp hε).le, hzero, norm_zero, mul_zero] at hle
  linarith [Set.mem_Ioi.mp hε]

/-- If `ε = o(α(ε))` as `ε → 0⁺`, then `(α(ε) + C * ε) / α(ε) → 1` for every `C : ℝ`. -/
theorem tendsto_add_mul_div_self_one {α : ℝ → ℝ} (h : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] α)
    (C : ℝ) : Tendsto (fun ε ↦ (α ε + C * ε) / α ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have hlin : Tendsto (fun ε ↦ 1 + C * (ε / α ε)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa using tendsto_const_nhds.add (h.tendsto_div_nhds_zero.const_mul C)
  refine hlin.congr' ?_
  filter_upwards [eventually_ne_zero_of_id_isLittleO h] with ε hne; field_simp [hne]

/-- If `ε = o(α(ε))` as `ε → 0⁺`, then `(α(ε) - C * ε) / α(ε) → 1` for every `C : ℝ`. -/
theorem tendsto_sub_mul_div_self_one {α : ℝ → ℝ} (h : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] α)
    (C : ℝ) : Tendsto (fun ε ↦ (α ε - C * ε) / α ε) (𝓝[>] (0 : ℝ)) (𝓝 1) :=
  (tendsto_add_mul_div_self_one h (-C)).congr fun _ ↦ by ring

/-- If `ε = o(α(ε))` as `ε → 0⁺`, then `(fun ε ↦ α(ε) + C * ε) =Θ[𝓝[>] 0] α` for every `C : ℝ`. -/
theorem isTheta_add_mul_self {α : ℝ → ℝ} (h : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] α) (C : ℝ) :
    (fun ε ↦ α ε + C * ε) =Θ[𝓝[>] (0 : ℝ)] α := by
  have hratio := tendsto_add_mul_div_self_one h C
  have hlow := hratio.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hupp := hratio.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 3 / 2))
  refine ⟨isBigO_iff.mpr ⟨3 / 2, ?_⟩, isBigO_iff.mpr ⟨2, ?_⟩⟩
  · filter_upwards [eventually_ne_zero_of_id_isLittleO h, hlow, hupp] with ε hne hl hu
    have habs : |(α ε + C * ε) / α ε| ≤ 3 / 2 := by rw [abs_of_pos (by linarith)]; exact hu.le
    rw [abs_div] at habs; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact (div_le_iff₀ (abs_pos.mpr hne)).mp habs
  · filter_upwards [eventually_ne_zero_of_id_isLittleO h, hlow] with ε hne hl
    have habs : (1 / 2 : ℝ) ≤ |(α ε + C * ε) / α ε| := by
      rw [abs_of_pos (by linarith)]; exact hl.le
    rw [abs_div] at habs; rw [Real.norm_eq_abs, Real.norm_eq_abs]
    linarith [(le_div_iff₀ (abs_pos.mpr hne)).mp habs]

/-- If `ε = o(α(ε))` as `ε → 0⁺`, then `(fun ε ↦ α(ε) - C * ε) =Θ[𝓝[>] 0] α` for every `C : ℝ`. -/
theorem isTheta_sub_mul_self {α : ℝ → ℝ} (h : (fun ε : ℝ ↦ ε) =o[𝓝[>] (0 : ℝ)] α) (C : ℝ) :
    (fun ε ↦ α ε - C * ε) =Θ[𝓝[>] (0 : ℝ)] α := by
  rw [show (fun ε ↦ α ε - C * ε) = fun ε ↦ α ε + -C * ε by ext ε; ring]
  exact isTheta_add_mul_self h (-C)

/-! ### 5. Explicit power-law parameter schedule and joint non-vacuity -/

/-- For `0 < a` and `0 ≤ s`, the power-law schedule `α(ε) = ε ^ (1 / (2 * (1 + s / a)))` satisfies
`0 < α(ε)` on `(0, ∞)`, `α(ε) → 0`, and `ε / α(ε)^{1 + s/a} → 0` as `ε → 0⁺`. -/
theorem tendsto_rpow_regParam {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    let p : ℝ := 1 / (2 * (1 + s / a))
    (∀ ε : ℝ, 0 < ε → 0 < ε ^ p) ∧ Tendsto (fun ε : ℝ ↦ ε ^ p) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
      Tendsto (fun ε : ℝ ↦ ε / (ε ^ p) ^ (1 + s / a)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  intro p
  have hq : 0 < 1 + s / a := by positivity
  have hp : 0 < p := by dsimp [p]; positivity
  have hrpow0 (r : ℝ) (hr : 0 < r) : Tendsto (fun ε : ℝ ↦ ε ^ r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc := (Real.continuousAt_rpow_const 0 r (Or.inr hr.le)).tendsto
    rw [Real.zero_rpow hr.ne'] at hc; exact tendsto_nhdsWithin_of_tendsto_nhds hc
  refine ⟨fun _ hε ↦ Real.rpow_pos_of_pos hε p, hrpow0 p hp,
    (hrpow0 (1 / 2) (by norm_num)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := Set.mem_Ioi.mp hε
  have hpq : p * (1 + s / a) = 1 / 2 := by dsimp [p]; field_simp [hq.ne']
  have hsq : ε ^ (1 / 2 : ℝ) * ε ^ (1 / 2 : ℝ) = ε := by
    rw [← Real.rpow_add hε_pos, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, Real.rpow_one]
  rw [← Real.rpow_mul hε_pos.le, hpq, eq_div_iff (Real.rpow_pos_of_pos hε_pos _).ne', hsq]

/-- Joint non-vacuity of `tendsto_sobolevNorm_sub_truncRegOp_zero` on `ℝ^d` (`d ≥ 1`): for every
`0 < T`, `0 < σ`, and `0 ≤ s`, there exist `ψ ∈ L¹(0, T)` with `m(N_ψ) > 0`, a nonzero source
`f ∈ H^s(ℝ^d)` with exact data `h = 𝐊_ψ f`, an explicit schedule `α`, and genuinely noisy data
`(ψTilde ε, hTilde ε)` attaining `‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) = ε` whose truncated
regularizations converge to `f` in `H^s(ℝ^d)`. -/
theorem exists_admissible_truncRegOp_convergence {d : ℕ} (hd : 1 ≤ d) {σ T s : ℝ} (hT : 0 < T)
    (hσ : 0 < σ) (hs : 0 ≤ s) :
    ∃ (ψ : ℝ → ℝ) (f h : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))
      (α : ℝ → ℝ) (ψTilde : ℝ → ℝ → ℝ)
      (hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))),
      IntegrableOn ψ (Set.Ioo 0 T) volume ∧ 0 < volume (supportTimeSet T ψ) ∧
      f ≠ 0 ∧ MemSobolevHs d s f ∧ forwardOp d σ T ψ f = h ∧
      (∀ ε : ℝ, 0 < ε → IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume ∧
        ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) = ε) ∧
      Tendsto (fun ε ↦ sobolevNorm d s (f - truncRegOp d σ T (α ε) (ψTilde ε) (hTilde ε)))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let ψ : ℝ → ℝ := fun _ ↦ 1
  have hIoo_fin : volume (Set.Ioo 0 T) ≠ ∞ := measure_Ioo_lt_top.ne
  have hψ : IntegrableOn ψ (Set.Ioo 0 T) volume := integrableOn_const (hs := hIoo_fin)
  have hpos : 0 < volume (supportTimeSet T ψ) := by
    rw [show supportTimeSet T ψ = Set.Ioo 0 T by ext t; simp [ψ], Real.volume_Ioo, sub_zero]
    exact ENNReal.ofReal_pos.mpr hT
  let B : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB_fin : volume B ≠ ∞ := Metric.isBounded_ball.measure_lt_top.ne
  have hg_mem : MemLp (B.indicator fun _ ↦ (1 : ℂ)) 2 volume :=
    memLp_indicator_const 2 measurableSet_ball.nullMeasurableSet (1 : ℂ) (Or.inr hB_fin)
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := hg_mem.toLp _
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := unitaryFourierInv d g
  have hf_pos : 0 < ‖f‖ := by
    rw [LinearIsometryEquiv.norm_map, Lp.norm_toLp,
      eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet two_ne_zero ENNReal.ofNat_ne_top]
    simp only [eNorm_one, one_mul, ENNReal.toReal_ofNat]
    exact ENNReal.toReal_pos
      (ENNReal.rpow_pos (Metric.measure_ball_pos volume 0 zero_lt_one) hB_fin).ne'
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hB_fin).ne
  have hf_Hs : MemSobolevHs d s f := by
    refine memSobolevHs_of_integrable ?_
    rw [show unitaryFourier d f = g from unitaryFourier_unitaryFourierInv d g]
    have hw : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖z‖ ^ 2) ^ s :=
      (by fun_prop : Continuous fun z : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖z‖ ^ 2).rpow_const
        fun _ ↦ Or.inl (by positivity : (0 : ℝ) < _).ne'
    refine (((Lp.memLp g).integrable_norm_pow two_ne_zero).const_mul ((2 : ℝ) ^ s)).mono'
      (hw.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable g).norm.pow 2)) ?_
    filter_upwards [hg_mem.coeFn_toLp] with z hz; rw [Real.norm_of_nonneg (by positivity)]
    by_cases hmem : z ∈ B
    · have hle1 : ‖z‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hmem).le
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (by nlinarith [norm_nonneg z]) hs) (sq_nonneg _)
    · rw [hz, Set.indicator_of_notMem hmem, norm_zero, zero_pow two_ne_zero, mul_zero, mul_zero]
  let h := forwardOp d σ T ψ f
  obtain ⟨hα_pos', hα_lim, hα_rate⟩ := tendsto_rpow_regParam (by positivity : 0 < 2 * σ) hs
  let ψTilde : ℝ → ℝ → ℝ := fun ε t ↦ ψ t - ε / (2 * T)
  let hTilde : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun ε ↦ h - (((ε / (2 * ‖f‖)) : ℝ) : ℂ) • f
  have hnoisy (ε : ℝ) (hε : 0 < ε) : IntegrableOn (ψTilde ε) (Set.Ioo 0 T) volume ∧
      ‖h - hTilde ε‖ + l1DistOnIoo T ψ (ψTilde ε) = ε := by
    refine ⟨hψ.sub (integrableOn_const (hs := hIoo_fin)), ?_⟩
    have hh_diff : ‖h - hTilde ε‖ = ε / 2 := by
      rw [show h - hTilde ε = (((ε / (2 * ‖f‖)) : ℝ) : ℂ) • f from sub_sub_cancel _ _,
        norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; field_simp [hf_pos.ne']
    have hψ_diff : l1DistOnIoo T ψ (ψTilde ε) = ε / 2 := by
      rw [l1DistOnIoo_def, show (fun t ↦ |ψ t - ψTilde ε t|) = fun _ ↦ ε / (2 * T) by
        ext t; simp only [ψ, ψTilde, sub_sub_cancel]; exact abs_of_pos (by positivity)]
      rw [setIntegral_const, Measure.real, Real.volume_Ioo, sub_zero,
        ENNReal.toReal_ofReal hT.le, smul_eq_mul]; field_simp [hT.ne']
    linarith
  refine ⟨ψ, f, h, fun ε ↦ ε ^ (1 / (2 * (1 + s / (2 * σ)))), ψTilde, hTilde,
    hψ, hpos, norm_pos_iff.mp hf_pos, hf_Hs, rfl, hnoisy, ?_⟩
  exact tendsto_sobolevNorm_sub_truncRegOp_zero hd hT hσ hs hψ hpos hf_Hs rfl
    (eventually_nhdsWithin_of_forall fun ε hε ↦ hα_pos' ε (Set.mem_Ioi.mp hε)) hα_lim hα_rate
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (hnoisy ε (Set.mem_Ioi.mp hε)).1)
    (eventually_nhdsWithin_of_forall fun ε hε ↦ (hnoisy ε (Set.mem_Ioi.mp hε)).2.le)

end Papers.arxiv_2509_24470
end
