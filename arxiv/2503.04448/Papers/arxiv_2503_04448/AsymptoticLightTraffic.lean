module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Engels, Ivo Adan, Onno Boxma, Jacques
   Resing, "Polling on a circle with non-uniform batch arrivals", arXiv:2503.04448v1,
   https://arxiv.org/abs/2503.04448v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_04448.HeavyTrafficSpread

import Papers.arxiv_2503_04448.CircleTransforms

/-!
# Light-Traffic Globally Gated, Auxiliary, and Spread Limits

Light-traffic limits ($\lambda \downarrow 0$) for globally gated cycle moments and performance
measures, exhaustive auxiliary expectations ($\mathbb{E}[L]$, $\mathbb{E}[S(x, y)]$,
$\mathbb{E}[T(x, y)]$), normalized customer-spread densities $f_K(x, y) / (\lambda \mathbb{E}[K])$
and $f(x, y) / (\lambda \mathbb{E}[K])$ (including the uniform specialization), and a counterexample
witness to the prose remark on `main.tex` line 934 for Tim Engels, Ivo Adan, Onno Boxma, and
Jacques Resing, *Polling on a circle with non-uniform batch arrivals* (`arXiv:2503.04448`), proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2503.04448».PollingCircle.tendsto_one_sub_withRate_rho_nhdsGT_zero`.
* `Papers.«arxiv-2503.04448».PollingCircle.tendsto_lightTraffic_meanCycle`,
  `tendsto_lightTraffic_secondCycle`, `tendsto_lightTraffic_meanSizeBiasedCycle`,
  `tendsto_lightTraffic_meanGGBatchSojourn`, `tendsto_lightTraffic_meanGGDelivery`.
* `Papers.«arxiv-2503.04448».PollingCircle.tendsto_lightTraffic_expectedQueueLength_zero`,
  `tendsto_lightTraffic_expectedQueueLength_div`, `tendsto_lightTraffic_expectedS`,
  `tendsto_lightTraffic_expectedT`.
* `Papers.«arxiv-2503.04448».PollingCircle.tendsto_lightTraffic_fKSolution_div`,
  `tendsto_lightTraffic_fSolution_div`, `tendsto_lightTraffic_fSolution_div_of_pi_eq_one`.
* `Papers.«arxiv-2503.04448».exists_pollingCircle_lightTraffic_expectedT_ne_circleDist`:
  counterexample witnessing $\lim_{\lambda \downarrow 0} \mathbb{E}[T(0, 1/2)] = 1 \ne 1/2$
  when $\alpha = 2$.

## Source correspondence

* Section 7.1 (`main.tex`, lines 899–911): globally gated
  light-traffic limits for $\mathbb{E}[C]$, $\mathbb{E}[C^2]$, $\mathbb{E}[C^*]$, $\mathbb{E}[S^B]$,
  and $\mathbb{E}[D]$.
* Section 7.2 (`main.tex`, lines 930–966): auxiliary light-traffic remarks on $\mathbb{E}[L]$,
  $\mathbb{E}[S(x, y)]$, and $\mathbb{E}[T(x, y)]$; Proposition `\ref{prop:lighttraffic}`
  (`\eqref{eq:lighttraffic}`), the $f_K$ remark, and Example 3.
-/

public section

noncomputable section

open Filter Set Topology MeasureTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2503_04448

section Helpers

private abbrev I01 : Set ℝ := Set.Icc (0 : ℝ) 1

private lemma zero_mem_I01 : (0 : ℝ) ∈ I01 := ⟨le_rfl, zero_le_one⟩

private lemma one_mem_I01 : (1 : ℝ) ∈ I01 := ⟨zero_le_one, le_rfl⟩

private lemma abs_circleIntegral_le_const_of_norm_le {a b B : ℝ}
    (ha : a ∈ I01) (hb : b ∈ I01) (hB : 0 ≤ B) {g : ℝ → ℝ}
    (hbd : ∀ x ∈ I01, |g x| ≤ B) : |circleIntegral a b g| ≤ B := by
  have hbnd : ∀ c d : ℝ, c ∈ I01 → d ∈ I01 → c ≤ d →
      ‖∫ x in c..d, g x‖ ≤ B * (d - c) := fun c d hc hd hcd ↦ by
    have hnorm : ∀ x ∈ Set.uIoc c d, ‖g x‖ ≤ B := fun x hx ↦ by
      rw [Set.uIoc_of_le hcd] at hx
      exact (Real.norm_eq_abs _).trans_le (hbd x ⟨hc.1.trans hx.1.le, hx.2.trans hd.2⟩)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hcd)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hnorm
  rw [circleIntegral_def]
  split_ifs with hab
  · calc |∫ x in a..b, g x| = ‖∫ x in a..b, g x‖ := (Real.norm_eq_abs _).symm
      _ ≤ B * (b - a) := hbnd a b ha hb hab
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith [ha.1, hb.2]) hB
      _ = B := mul_one B
  · have hba : b < a := lt_of_not_ge hab
    have h1 := hbnd a 1 ha one_mem_I01 ha.2
    have h2 := hbnd 0 b zero_mem_I01 hb hb.1
    rw [Real.norm_eq_abs] at h1 h2
    calc |(∫ x in a..1, g x) + ∫ x in 0..b, g x|
        ≤ |∫ x in a..1, g x| + |∫ x in 0..b, g x| := abs_add_le _ _
      _ ≤ B * (1 - a) + B * (b - 0) := add_le_add h1 h2
      _ = B * (1 - a + b) := by ring
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left (by linarith [hba]) hB
      _ = B := mul_one B

private lemma tendsto_real_exp_comp {f : ℝ → ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ Real.exp (f x)) l (𝓝 (Real.exp a)) := by
  simpa only [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hf

private lemma tendsto_div_nhdsGT {f g : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hb : b ≠ 0) :
    Tendsto (fun x ↦ f x / g x) l (𝓝 (a / b)) := by
  simpa only [Pi.div_def] using hf.div hg hb

private lemma tendsto_mul_nhdsGT {f g : ℝ → ℝ} {l : Filter ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) :
    Tendsto (fun x ↦ f x * g x) l (𝓝 (a * b)) := by
  simpa only [Pi.mul_def] using hf.mul hg

private lemma tendsto_pow_nhdsGT {f : ℝ → ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (n : ℕ) :
    Tendsto (fun x ↦ f x ^ n) l (𝓝 (a ^ n)) := by
  simpa only [Pi.pow_def] using hf.pow n

private lemma tendsto_inv_nhdsGT {f : ℝ → ℝ} {l : Filter ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) (ha : a ≠ 0) :
    Tendsto (fun x ↦ (f x)⁻¹) l (𝓝 a⁻¹) := by
  simpa only [Pi.inv_def] using hf.inv₀ ha

end Helpers

namespace PollingCircle

section GloballyGatedLightTraffic

/-- In light traffic $\lambda' \downarrow 0$, `1 - (pc.withRate lam').rho → 1`. -/
theorem tendsto_one_sub_withRate_rho_nhdsGT_zero (pc : PollingCircle) :
    Tendsto (fun lam' ↦ 1 - (pc.withRate lam').rho) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
    pc.tendsto_withRate_rho_nhdsGT_zero

/-- Light-traffic limit of the globally gated mean cycle length $\mathbb{E}[C] \to \alpha$ as
$\lambda' \downarrow 0$. -/
theorem tendsto_lightTraffic_meanCycle (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanCycle) (𝓝[>] (0 : ℝ)) (𝓝 pc.α) := by
  have heq : (fun lam' ↦ (pc.withRate lam').meanCycle) =
      fun lam' ↦ pc.α / (1 - (pc.withRate lam').rho) := by
    ext lam'; rw [(pc.withRate lam').meanCycle_eq, withRate_α]
  rw [heq]
  simpa only [div_one] using tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.α))
    pc.tendsto_one_sub_withRate_rho_nhdsGT_zero one_ne_zero

/-- Light-traffic limit of the globally gated second cycle moment
$\mathbb{E}[C^2] \to \alpha^2$ as $\lambda' \downarrow 0$. -/
theorem tendsto_lightTraffic_secondCycle (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').secondCycle) (𝓝[>] (0 : ℝ)) (𝓝 (pc.α ^ 2)) := by
  have heq : (fun lam' ↦ (pc.withRate lam').secondCycle) = fun lam' ↦
      (1 - (pc.withRate lam').rho ^ 2)⁻¹ *
        (pc.α ^ 2 + 2 * (pc.withRate lam').rho * pc.α * (pc.withRate lam').meanCycle +
          (pc.withRate lam').lam * pc.meanBatch * pc.secondService *
            (pc.withRate lam').meanCycle +
          (pc.withRate lam').lam * pc.meanService ^ 2 * pc.secondFactBatch *
            (pc.withRate lam').meanCycle) := by
    ext lam'
    rw [(pc.withRate lam').secondCycle_eq]
    simp only [withRate_α, withRate_meanBatch, withRate_secondService, withRate_meanService,
      withRate_secondFactBatch]
  rw [heq]
  have h1 := tendsto_inv_nhdsGT ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_pow_nhdsGT pc.tendsto_withRate_rho_nhdsGT_zero 2)) (by norm_num)
  have ha := tendsto_mul_nhdsGT
    ((pc.tendsto_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)).mul_const pc.α)
    pc.tendsto_lightTraffic_meanCycle
  have hb := tendsto_mul_nhdsGT ((pc.tendsto_withRate_lam_nhdsGT_zero.mul_const
    pc.meanBatch).mul_const pc.secondService) pc.tendsto_lightTraffic_meanCycle
  have hc := tendsto_mul_nhdsGT ((pc.tendsto_withRate_lam_nhdsGT_zero.mul_const
    (pc.meanService ^ 2)).mul_const pc.secondFactBatch) pc.tendsto_lightTraffic_meanCycle
  have h2 := (((tendsto_const_nhds (x := pc.α ^ 2)).add ha).add hb).add hc
  simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, inv_one,
    mul_zero, zero_mul, add_zero, one_mul] using tendsto_mul_nhdsGT h1 h2

/-- Light-traffic limit of the globally gated mean size-biased cycle length
$\mathbb{E}[C^*] \to \alpha$ as $\lambda' \downarrow 0$. -/
theorem tendsto_lightTraffic_meanSizeBiasedCycle (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanSizeBiasedCycle) (𝓝[>] (0 : ℝ)) (𝓝 pc.α) := by
  have heq : (fun lam' ↦ (pc.withRate lam').meanSizeBiasedCycle) =
      fun lam' ↦ (pc.withRate lam').secondCycle / (pc.withRate lam').meanCycle := by
    ext lam'; exact (pc.withRate lam').meanSizeBiasedCycle_eq
  rw [heq]
  have hdiv := tendsto_div_nhdsGT pc.tendsto_lightTraffic_secondCycle
    pc.tendsto_lightTraffic_meanCycle pc.hα.ne'
  have hlim : pc.α ^ 2 / pc.α = pc.α := by field_simp [pc.hα.ne']
  rwa [hlim] at hdiv

private lemma tendsto_lightTraffic_meanResidualCycle (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanResidualCycle) (𝓝[>] (0 : ℝ)) (𝓝 (pc.α / 2)) := by
  have heq : (fun lam' ↦ (pc.withRate lam').meanResidualCycle) =
      fun lam' ↦ (pc.withRate lam').meanSizeBiasedCycle / 2 := by
    ext lam'
    rw [(pc.withRate lam').meanResidualCycle_eq, (pc.withRate lam').meanSizeBiasedCycle_eq]; ring
  rw [heq]
  exact pc.tendsto_lightTraffic_meanSizeBiasedCycle.div_const 2

/-- Light-traffic limit of the globally gated mean batch sojourn time as $\lambda' \downarrow 0$:
$\mathbb{E}[S^B] \to \mathbb{E}[B]\mathbb{E}[K] + \frac{3}{2}\alpha -
\alpha \int_0^1 \tilde{K}(\Pi(x))\,\mathrm{d}x$. -/
theorem tendsto_lightTraffic_meanGGBatchSojourn (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanGGBatchSojourn) (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
        pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)))) := by
  have heq : (fun lam' ↦ (pc.withRate lam').meanGGBatchSojourn) = fun lam' ↦
      pc.meanService * pc.meanBatch + (pc.withRate lam').meanResidualCycle + pc.α -
        pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) +
        (pc.withRate lam').rho * (pc.withRate lam').meanSizeBiasedCycle * pc.batchRatioMean := by
    ext lam'
    rw [(pc.withRate lam').meanGGBatchSojourn_eq]
    simp only [withRate_meanService, withRate_meanBatch, withRate_α, withRate_pgfK,
      withRate_arrivalCDF, withRate_batchRatioMean]
  rw [heq]
  have h1 := ((pc.tendsto_lightTraffic_meanResidualCycle.const_add
    (pc.meanService * pc.meanBatch)).add_const pc.α).sub
    (tendsto_const_nhds (x := pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x))))
  have h2 := (tendsto_mul_nhdsGT pc.tendsto_withRate_rho_nhdsGT_zero
    pc.tendsto_lightTraffic_meanSizeBiasedCycle).mul_const pc.batchRatioMean
  have hlim : pc.meanService * pc.meanBatch + pc.α / 2 + pc.α -
      pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) + 0 * pc.α * pc.batchRatioMean =
      pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α -
        pc.α * (∫ x in (0 : ℝ)..1, pc.pgfK (pc.arrivalCDF x)) := by ring
  simpa only [hlim] using h1.add h2

/-- Light-traffic limit of the globally gated mean time to delivery as $\lambda' \downarrow 0$:
$\mathbb{E}[D] \to \mathbb{E}[B]\mathbb{E}[K] + \frac{3}{2}\alpha$. -/
theorem tendsto_lightTraffic_meanGGDelivery (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').meanGGDelivery) (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α)) := by
  have heq : (fun lam' ↦ (pc.withRate lam').meanGGDelivery) = fun lam' ↦
      pc.meanService * pc.meanBatch + pc.α +
        (1 + 2 * (pc.withRate lam').rho) * (pc.withRate lam').meanResidualCycle := by
    ext lam'
    rw [(pc.withRate lam').meanGGDelivery_eq]
    simp only [withRate_meanService, withRate_meanBatch, withRate_α]
  rw [heq]
  have h12 : Tendsto (fun lam' ↦ 1 + 2 * (pc.withRate lam').rho) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    simpa only [mul_zero, add_zero] using
      (pc.tendsto_withRate_rho_nhdsGT_zero.const_mul 2).const_add 1
  have h1 := tendsto_mul_nhdsGT h12 pc.tendsto_lightTraffic_meanResidualCycle
  have hlim : pc.meanService * pc.meanBatch + pc.α + 1 * (pc.α / 2) =
      pc.meanService * pc.meanBatch + (3 / 2 : ℝ) * pc.α := by ring
  simpa only [hlim] using h1.const_add (pc.meanService * pc.meanBatch + pc.α)

end GloballyGatedLightTraffic

section AuxiliaryLightTraffic

private lemma piCirc_mem_I01 (pc : PollingCircle) {u v : ℝ} (hu : u ∈ I01) (hv : v ∈ I01) :
    circleIntegral u v pc.pi ∈ I01 :=
  ⟨circleIntegral_nonneg hu hv pc.hpi_nonneg,
    (circleIntegral_le_integral_zero_one hu hv pc.pi_intervalIntegrable pc.hpi_nonneg).trans_eq
      pc.hpi_int⟩

/-- In light traffic $\lambda' \downarrow 0$, the exhaustive mean queue length
$\mathbb{E}[L]$ converges to `0`. -/
theorem tendsto_lightTraffic_expectedQueueLength_zero (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').expectedQueueLength) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have heq : (fun lam' ↦ (pc.withRate lam').expectedQueueLength) = fun lam' ↦
      (pc.withRate lam').lam * pc.meanBatch / (2 * (1 - (pc.withRate lam').rho)) *
        (pc.α + (pc.withRate lam').rho * pc.secondService / pc.meanService +
          pc.meanService * pc.secondFactBatch / pc.meanBatch) := by
    ext lam'
    rw [(pc.withRate lam').expectedQueueLength_def]
    simp only [withRate_meanBatch, withRate_α, withRate_secondService, withRate_meanService,
      withRate_secondFactBatch]
  rw [heq]
  have hq := tendsto_div_nhdsGT (pc.tendsto_withRate_lam_nhdsGT_zero.mul_const pc.meanBatch)
    (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)) (by norm_num)
  have hfac := (((pc.tendsto_withRate_rho_nhdsGT_zero.mul_const pc.secondService).div_const
    pc.meanService).const_add pc.α).add_const (pc.meanService * pc.secondFactBatch / pc.meanBatch)
  simpa only [zero_mul, mul_one, zero_div] using tendsto_mul_nhdsGT hq hfac

/-- Normalized light-traffic limit of the exhaustive mean queue length
$\mathbb{E}[L] / \lambda'$ as $\lambda' \downarrow 0$. -/
theorem tendsto_lightTraffic_expectedQueueLength_div (pc : PollingCircle) :
    Tendsto (fun lam' ↦ (pc.withRate lam').expectedQueueLength / lam') (𝓝[>] (0 : ℝ))
      (𝓝 ((pc.meanBatch / 2) *
        (pc.α + pc.meanService * pc.secondFactBatch / pc.meanBatch))) := by
  have h1 := tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.meanBatch))
    (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ)) (by norm_num)
  have h2 := (((pc.tendsto_withRate_rho_nhdsGT_zero.mul_const pc.secondService).div_const
    pc.meanService).const_add pc.α).add_const (pc.meanService * pc.secondFactBatch / pc.meanBatch)
  have hlim := tendsto_mul_nhdsGT h1 h2
  have h_eq : pc.meanBatch / (2 * 1) *
      (pc.α + 0 * pc.secondService / pc.meanService +
        pc.meanService * pc.secondFactBatch / pc.meanBatch) =
      (pc.meanBatch / 2) * (pc.α + pc.meanService * pc.secondFactBatch / pc.meanBatch) := by ring
  rw [h_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
  rw [(pc.withRate lam').expectedQueueLength_def, pc.withRate_lam hlam']
  simp only [withRate_meanBatch, withRate_α, withRate_secondService, withRate_meanService,
    withRate_secondFactBatch]
  field_simp [hlam'.1.ne']

/-- Light-traffic limit of the branching service-time contribution
$\mathbb{E}[S(x, y)] \to \mathbb{E}[B]$ as $\lambda' \downarrow 0$ for $x, y \in [0, 1]$. -/
theorem tendsto_lightTraffic_expectedS (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (pc.withRate lam').expectedS x y) (𝓝[>] (0 : ℝ))
      (𝓝 pc.meanService) := by
  have hci := pc.piCirc_mem_I01 hx hy
  have hbd : ∀ lam' : ℝ,
      |(pc.withRate lam').expectedS x y - pc.meanService| ≤
        pc.meanService * (Real.exp (pc.withRate lam').rho - 1) := fun lam' ↦ by
    let q := pc.withRate lam'
    rw [q.expectedS_def, withRate_meanService, withRate_pi,
      show pc.meanService * Real.exp (q.rho * circleIntegral x y pc.pi) - pc.meanService =
        pc.meanService * (Real.exp (q.rho * circleIntegral x y pc.pi) - 1) by ring,
      abs_mul, abs_of_pos pc.meanService_pos,
      abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg q.rho_pos.le hci.1)))]
    exact mul_le_mul_of_nonneg_left
      (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right q.rho_pos.le hci.2)) 1)
      pc.meanService_pos.le
  have hbound_lim : Tendsto (fun lam' ↦ pc.meanService * (Real.exp (pc.withRate lam').rho - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.exp_zero, sub_self, mul_zero] using
      ((tendsto_real_exp_comp pc.tendsto_withRate_rho_nhdsGT_zero).sub_const 1).const_mul
        pc.meanService
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun lam' ↦ (Real.norm_eq_abs _).trans_le (hbd lam')) hbound_lim

/-- Light-traffic limit of the branching travel-time contribution
$\mathbb{E}[T(x, y)] \to \alpha d(x, y)$ as $\lambda' \downarrow 0$ for $x, y \in [0, 1]$. -/
theorem tendsto_lightTraffic_expectedT (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (pc.withRate lam').expectedT x y) (𝓝[>] (0 : ℝ))
      (𝓝 (pc.α * circleDist x y)) := by
  have hbd : ∀ lam' : ℝ,
      |(pc.withRate lam').expectedT x y - pc.α * circleDist x y| ≤
        pc.α * (Real.exp (pc.withRate lam').rho - 1) := fun lam' ↦ by
    let q := pc.withRate lam'
    have hbr := (q.expectedT_eq_branching hx hy).2
    simp only [q, withRate_α, withRate_pi] at hbr
    rw [hbr, add_sub_cancel_left, abs_mul, abs_of_pos pc.hα]
    refine mul_le_mul_of_nonneg_left ?_ pc.hα.le
    refine abs_circleIntegral_le_const_of_norm_le hx hy
      (sub_nonneg.mpr (Real.one_le_exp q.rho_pos.le)) fun u hu ↦ ?_
    have hci := pc.piCirc_mem_I01 hu hy
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg q.rho_pos.le hci.1)))]
    exact sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right q.rho_pos.le hci.2)) 1
  have hbound_lim : Tendsto (fun lam' ↦ pc.α * (Real.exp (pc.withRate lam').rho - 1))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.exp_zero, sub_self, mul_zero] using
      ((tendsto_real_exp_comp pc.tendsto_withRate_rho_nhdsGT_zero).sub_const 1).const_mul pc.α
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun lam' ↦ (Real.norm_eq_abs _).trans_le (hbd lam')) hbound_lim

end AuxiliaryLightTraffic

section ExhaustiveSpreadLightTraffic

private lemma supNormIcc2_bK_le (q : PollingCircle) {M : ℝ}
    (hM : ∀ z ∈ I01, |q.pi z| ≤ M) :
    supNormIcc2 q.bK ≤ q.rho * (q.secondFactBatch * M / q.meanBatch) := by
  refine supNormIcc2_le fun x hx y hy ↦ ?_
  have hci : circleIntegral x y q.serverDensity ≤ 1 :=
    (circleIntegral_le_integral_zero_one hx hy q.serverDensity_intervalIntegrable
      fun _ hz ↦ q.serverDensity_nonneg hz).trans_eq q.integral_serverDensity
  rw [abs_of_nonneg (q.bK_nonneg hx hy), q.bK_def]
  have hpiy : q.pi y ≤ M := (le_abs_self _).trans (hM y hy)
  have hnn : 0 ≤ q.rho * q.secondFactBatch := mul_nonneg q.rho_pos.le q.secondFactBatch_nonneg
  calc (q.rho * q.secondFactBatch * q.pi y / q.meanBatch) * circleIntegral x y q.serverDensity
      ≤ (q.rho * q.secondFactBatch * q.pi y / q.meanBatch) * 1 :=
        mul_le_mul_of_nonneg_left hci (div_nonneg (mul_nonneg hnn (q.hpi_nonneg y hy))
          q.meanBatch_pos.le)
    _ ≤ q.rho * q.secondFactBatch * M / q.meanBatch := by
        rw [mul_one]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpiy hnn) q.meanBatch_pos.le
    _ = q.rho * (q.secondFactBatch * M / q.meanBatch) := by ring

private lemma supNormIcc2_gKSolution_le (q : PollingCircle) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ I01, |q.pi z| ≤ M) :
    supNormIcc2 q.gKSolution ≤
      (1 + 2 * q.rho * (1 + q.rho) * M / (1 - q.rho)) *
        (q.rho * (q.secondFactBatch * M / q.meanBatch)) := by
  refine supNormIcc2_le fun x hx y hy ↦ ?_
  rw [q.gKSolution_def]
  have h1 := q.abs_picardLimit_le q.bddMeasIcc2_bK hx hy
  have hb := q.supNormIcc2_bK_le hM
  have hpiy : q.pi y ≤ M := (le_abs_self _).trans (hM y hy)
  have hr0 := q.rho_pos.le
  have hmul_pi : 2 * q.rho * (1 + q.rho) * q.pi y / (1 - q.rho) ≤
      2 * q.rho * (1 + q.rho) * M / (1 - q.rho) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpiy (by positivity)) q.one_sub_rho_pos.le
  have hnn_lhs : 0 ≤ 1 + 2 * q.rho * (1 + q.rho) * M / (1 - q.rho) :=
    add_nonneg zero_le_one (div_nonneg (mul_nonneg (by positivity) hM0) q.one_sub_rho_pos.le)
  calc |q.picardLimit q.bK x y|
      ≤ (1 + 2 * q.rho * (1 + q.rho) * q.pi y / (1 - q.rho)) * supNormIcc2 q.bK := by linarith
    _ ≤ (1 + 2 * q.rho * (1 + q.rho) * M / (1 - q.rho)) *
          (q.rho * (q.secondFactBatch * M / q.meanBatch)) :=
        mul_le_mul (add_le_add le_rfl hmul_pi) hb (supNormIcc2_nonneg _) hnn_lhs

/-- In light traffic $\lambda' \downarrow 0$, `supNormIcc2 (pc.withRate lam').gKSolution → 0`. -/
theorem tendsto_supNormIcc2_gKSolution_zero (pc : PollingCircle) :
    Tendsto (fun lam' ↦ supNormIcc2 (pc.withRate lam').gKSolution) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨M, hM0, hM⟩ := pc.abs_pi_bdd
  have hnum := (tendsto_mul_nhdsGT (pc.tendsto_withRate_rho_nhdsGT_zero.const_mul (2 : ℝ))
    (pc.tendsto_withRate_rho_nhdsGT_zero.const_add 1)).mul_const M
  have h1 := (tendsto_div_nhdsGT hnum pc.tendsto_one_sub_withRate_rho_nhdsGT_zero
    one_ne_zero).const_add 1
  have h2 := pc.tendsto_withRate_rho_nhdsGT_zero.mul_const (pc.secondFactBatch * M / pc.meanBatch)
  have h_up : Tendsto (fun lam' ↦
      (1 + 2 * (pc.withRate lam').rho * (1 + (pc.withRate lam').rho) * M /
          (1 - (pc.withRate lam').rho)) *
        ((pc.withRate lam').rho * (pc.secondFactBatch * M / pc.meanBatch)))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero, zero_div] using tendsto_mul_nhdsGT h1 h2
  refine squeeze_zero (fun _ ↦ supNormIcc2_nonneg _) (fun lam' ↦ ?_) h_up
  simpa only [withRate_pi, withRate_secondFactBatch, withRate_meanBatch] using
    (pc.withRate lam').supNormIcc2_gKSolution_le hM0 fun z hz ↦ by
      rw [withRate_pi]; exact hM z hz

private lemma tendsto_withRate_serverDensity_gt (pc : PollingCircle) (y : ℝ) :
    Tendsto (fun lam' ↦ (pc.withRate lam').serverDensity y) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  have heq : (fun lam' ↦ (pc.withRate lam').serverDensity y) =
      fun lam' ↦ (pc.withRate lam').rho * pc.pi y + (1 - (pc.withRate lam').rho) :=
    funext fun lam' ↦ pc.withRate_serverDensity lam' y
  rw [heq]
  simpa only [zero_mul, zero_add] using
    (pc.tendsto_withRate_rho_nhdsGT_zero.mul_const (pc.pi y)).add
      pc.tendsto_one_sub_withRate_rho_nhdsGT_zero

private lemma tendsto_circleIntegral_withRate_serverDensity_gt (pc : PollingCircle)
    {x y : ℝ} (hx : x ∈ I01) (hy : y ∈ I01) :
    Tendsto (fun lam' ↦ circleIntegral x y (pc.withRate lam').serverDensity)
      (𝓝[>] (0 : ℝ)) (𝓝 (circleDist x y)) := by
  have heq : (fun lam' ↦ circleIntegral x y (pc.withRate lam').serverDensity) =
      fun lam' ↦ (pc.withRate lam').rho * circleIntegral x y pc.pi +
        (1 - (pc.withRate lam').rho) * circleDist x y := by
    ext lam'
    have hfn : (pc.withRate lam').serverDensity =
        fun u ↦ (pc.withRate lam').rho * pc.pi u + (1 - (pc.withRate lam').rho) * (1 : ℝ) := by
      ext u; rw [pc.withRate_serverDensity]; ring
    rw [hfn, circleIntegral_add hx hy (pc.pi_intervalIntegrable.const_mul _)
        (intervalIntegrable_const.const_mul _),
      circleIntegral_smul, circleIntegral_smul, circleIntegral_const_one]
  rw [heq]
  simpa only [zero_mul, one_mul, zero_add] using
    (pc.tendsto_withRate_rho_nhdsGT_zero.mul_const (circleIntegral x y pc.pi)).add
      (pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const (circleDist x y))

/-- Normalized light-traffic limit of the batch-excess customer-spread component
$f_K(x, y) / (\lambda' \mathbb{E}[K])$ as $\lambda' \downarrow 0$ for $x, y \in [0, 1]$. -/
theorem tendsto_lightTraffic_fKSolution_div (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (pc.withRate lam').fKSolution x y / (lam' * pc.meanBatch))
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y *
        circleDist x y)) := by
  let bTerm : ℝ → ℝ := fun lam' ↦
    pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi y *
      circleIntegral x y (pc.withRate lam').serverDensity
  let pTerm : ℝ → ℝ := fun lam' ↦
    (pc.withRate lam').picardKernel (pc.withRate lam').gKSolution x y / (lam' * pc.meanBatch)
  have hb_lim : Tendsto bTerm (𝓝[>] (0 : ℝ))
      (𝓝 (pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi y * circleDist x y)) :=
    (pc.tendsto_circleIntegral_withRate_serverDensity_gt hx hy).const_mul _
  have hp_lim : Tendsto pTerm (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hupper : Tendsto (fun lam' ↦ 2 * pc.meanService * pc.pi y *
        supNormIcc2 (pc.withRate lam').gKSolution) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [mul_zero] using pc.tendsto_supNormIcc2_gKSolution_zero.const_mul
        (2 * pc.meanService * pc.pi y)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
    filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
    let q := pc.withRate lam'
    have hrho : q.rho = lam' * pc.meanBatch * pc.meanService := pc.withRate_rho_eq_mul hlam'
    have hkern := q.abs_picardKernel_le q.bddMeasIcc2_gKSolution hx hy
    rw [sub_zero, Real.norm_eq_abs]
    dsimp only [pTerm]
    rw [abs_div, abs_of_pos (mul_pos hlam'.1 pc.meanBatch_pos)]
    have hstep := div_le_div_of_nonneg_right hkern (mul_pos hlam'.1 pc.meanBatch_pos).le
    refine hstep.trans_eq ?_
    dsimp only [q] at hrho ⊢
    rw [hrho, withRate_pi]
    field_simp [hlam'.1.ne', pc.meanBatch_pos.ne']
  have hsd_lim : Tendsto (fun lam' ↦ pc.pi x / (pc.withRate lam').serverDensity y)
      (𝓝[>] (0 : ℝ)) (𝓝 (pc.pi x)) := by
    simpa only [div_one] using tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.pi x))
      (pc.tendsto_withRate_serverDensity_gt y) one_ne_zero
  have hprod := tendsto_mul_nhdsGT hsd_lim (hb_lim.add hp_lim)
  have hlim_eq : pc.pi x * (pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi y *
      circleDist x y + 0) =
      pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y *
        circleDist x y := by ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
  let q := pc.withRate lam'
  have hsol := (q.isPicardSolution_iff _ _).mp q.isPicardSolution_gKSolution x hx y hy
  have hrho : q.rho = lam' * pc.meanBatch * pc.meanService := pc.withRate_rho_eq_mul hlam'
  rw [q.fKSolution_def, q.fOfG_def, hsol, q.picardStep_def, q.bK_def]
  simp only [q, withRate_pi, withRate_secondFactBatch, withRate_meanBatch, bTerm, pTerm] at hrho ⊢
  have hmK : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
  have hlam0 : lam' ≠ 0 := hlam'.1.ne'
  rw [hrho]
  field_simp [hmK, hlam0]
  ring

/-- Normalized light-traffic limit of the full customer-spread density
$f(x, y) / (\lambda' \mathbb{E}[K])$ as $\lambda' \downarrow 0$ for $x, y \in [0, 1]$. -/
theorem tendsto_lightTraffic_fSolution_div (pc : PollingCircle) {x y : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (pc.withRate lam').fSolution x y / (lam' * pc.meanBatch))
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.α * pc.pi x * circleDist x y +
        pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y *
          circleDist x y)) := by
  let aTerm : ℝ → ℝ := fun lam' ↦
    (pc.pi x * pc.α / (1 - (pc.withRate lam').rho)) *
      circleIntegral x y (pc.withRate lam').serverDensity
  let bTerm : ℝ → ℝ := fun lam' ↦ (pc.withRate lam').fBR x y / (lam' * pc.meanBatch)
  have ha_lim : Tendsto aTerm (𝓝[>] (0 : ℝ)) (𝓝 (pc.α * pc.pi x * circleDist x y)) := by
    have h1a : Tendsto (fun lam' ↦ pc.pi x * pc.α / (1 - (pc.withRate lam').rho))
        (𝓝[>] (0 : ℝ)) (𝓝 (pc.pi x * pc.α)) := by
      simpa only [div_one] using tendsto_div_nhdsGT (tendsto_const_nhds (x := pc.pi x * pc.α))
        pc.tendsto_one_sub_withRate_rho_nhdsGT_zero one_ne_zero
    have h1 := tendsto_mul_nhdsGT h1a (pc.tendsto_circleIntegral_withRate_serverDensity_gt hx hy)
    have h_eq : pc.pi x * pc.α * circleDist x y = pc.α * pc.pi x * circleDist x y := by ring
    rwa [h_eq] at h1
  have hb_lim : Tendsto bTerm (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hbr_lim : Tendsto (fun lam' ↦
        ((pc.withRate lam').rho * pc.pi y / (pc.withRate lam').serverDensity y) *
          (pc.pi x * pc.secondService / (2 * pc.meanService)) +
        ((pc.withRate lam').rho * pc.pi y / (pc.withRate lam').serverDensity y) *
          (pc.pi x * (pc.withRate lam').rho * pc.secondService /
            ((1 - (pc.withRate lam').rho) * pc.meanService)) * circleIntegral x y pc.pi)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hfac : Tendsto (fun lam' ↦
          (pc.withRate lam').rho * pc.pi y / (pc.withRate lam').serverDensity y)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [zero_mul, zero_div] using
          tendsto_div_nhdsGT (pc.tendsto_withRate_rho_nhdsGT_zero.mul_const (pc.pi y))
            (pc.tendsto_withRate_serverDensity_gt y) one_ne_zero
      have h1 := hfac.mul_const (pc.pi x * pc.secondService / (2 * pc.meanService))
      have h2a : Tendsto (fun lam' ↦
          pc.pi x * (pc.withRate lam').rho * pc.secondService /
            ((1 - (pc.withRate lam').rho) * pc.meanService)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have hnum := (pc.tendsto_withRate_rho_nhdsGT_zero.const_mul (pc.pi x)).mul_const
          pc.secondService
        have hden := pc.tendsto_one_sub_withRate_rho_nhdsGT_zero.mul_const pc.meanService
        simpa only [mul_zero, zero_mul, one_mul, zero_div] using
          tendsto_div_nhdsGT hnum hden (by simp [pc.meanService_pos.ne'])
      have h2 := (tendsto_mul_nhdsGT hfac h2a).mul_const (circleIntegral x y pc.pi)
      simpa only [zero_mul, add_zero] using h1.add h2
    refine hbr_lim.congr' ?_
    filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
    let q := pc.withRate lam'
    dsimp only [bTerm]
    rw [q.fBR_def, pc.withRate_lam hlam']
    simp only [q, withRate_pi, withRate_meanBatch, withRate_secondService, withRate_meanService]
    have hlam0 : lam' ≠ 0 := hlam'.1.ne'
    have hmK : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
    field_simp [hlam0, hmK]
  have hsum := (ha_lim.add hb_lim).add (pc.tendsto_lightTraffic_fKSolution_div hx hy)
  have h_eq : pc.α * pc.pi x * circleDist x y + 0 +
      pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y *
        circleDist x y =
      pc.α * pc.pi x * circleDist x y +
        pc.meanService * (pc.secondFactBatch / pc.meanBatch) * pc.pi x * pc.pi y *
          circleDist x y := by ring
  rw [h_eq] at hsum
  refine hsum.congr' ?_
  filter_upwards [pc.Ioo_zero_critLam_mem_nhdsGT] with lam' hlam'
  let q := pc.withRate lam'
  rw [q.fSolution_def, q.fAlpha_def, pc.withRate_lam hlam']
  simp only [q, withRate_meanBatch, withRate_pi, withRate_α, aTerm, bTerm]
  have hlam0 : lam' ≠ 0 := hlam'.1.ne'
  have hmK : pc.meanBatch ≠ 0 := pc.meanBatch_pos.ne'
  field_simp [hlam0, hmK]

/-- Light-traffic limit of $f(x, y) / (\lambda' \mathbb{E}[K])$ under uniform arrival locations
$\pi \equiv 1$ on `[0, 1]`. -/
theorem tendsto_lightTraffic_fSolution_div_of_pi_eq_one (pc : PollingCircle)
    (hpi : ∀ z ∈ Set.Icc (0 : ℝ) 1, pc.pi z = 1)
    {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun lam' ↦ (pc.withRate lam').fSolution x y / (lam' * pc.meanBatch))
      (𝓝[>] (0 : ℝ))
      (𝓝 (pc.α * circleDist x y +
        pc.meanService * (pc.secondFactBatch / pc.meanBatch) * circleDist x y)) := by
  simpa only [hpi x hx, hpi y hy, mul_one] using pc.tendsto_lightTraffic_fSolution_div hx hy

end ExhaustiveSpreadLightTraffic

end PollingCircle

section ErrataWitness

/-- Counterexample witnessing that $\mathbb{E}[T(0, 1/2)] \to \alpha d(0, 1/2) = 1 \ne 1/2 =
d(0, 1/2)$ when $\alpha = 2$, refuting the factor-free prose statement on `main.tex` line 934. -/
theorem exists_pollingCircle_lightTraffic_expectedT_ne_circleDist :
    ∃ pc : PollingCircle, pc.α = 2 ∧
      Tendsto (fun lam' ↦ (pc.withRate lam').expectedT 0 (1 / 2)) (𝓝[>] (0 : ℝ)) (𝓝 1) ∧
      circleDist 0 (1 / 2) = 1 / 2 ∧
      ¬ Tendsto (fun lam' ↦ (pc.withRate lam').expectedT 0 (1 / 2)) (𝓝[>] (0 : ℝ))
        (𝓝 (circleDist 0 (1 / 2))) := by
  let pc : PollingCircle :=
    { α := 2, lam := 1 / 2, batchLaw := Measure.dirac 1, serviceLaw := Measure.dirac (1 : ℝ≥0),
      pi := fun _ ↦ 1, hα := by norm_num, hlam := by norm_num, hbatch_prob := inferInstance,
      hbatch_pos := by simp, hbatch_sq := integrable_dirac eNorm_lt_top,
      hservice_prob := inferInstance, hservice_pos := by simp,
      hservice_sq := integrable_dirac eNorm_lt_top, hpi_meas := measurable_const,
      hpi_nonneg := fun _ _ ↦ zero_le_one, hpi_bdd := ⟨1, fun _ _ ↦ le_rfl⟩,
      hpi_int := by simp, hρ := by simp; norm_num }
  have hdist : circleDist 0 (1 / 2) = 1 / 2 := by
    rw [circleDist_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hlim := pc.tendsto_lightTraffic_expectedT (x := 0) (y := 1 / 2)
    zero_mem_I01 ⟨by norm_num, by norm_num⟩
  rw [show pc.α * circleDist 0 (1 / 2) = 1 by rw [hdist]; change (2 : ℝ) * (1 / 2) = 1; norm_num]
    at hlim
  refine ⟨pc, rfl, hlim, hdist, fun hbad ↦ ?_⟩
  have hne : (1 : ℝ) ≠ 1 / 2 := by norm_num
  exact hne (hdist ▸ tendsto_nhds_unique hlim hbad)

end ErrataWitness

end Papers.arxiv_2503_04448
