module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Maronikolakis, "Simultaneous
   Approximation by Finite Blaschke Products and Bounded Universal Functions", arXiv:2511.06543,
   https://arxiv.org/abs/2511.06543. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06543.FisherCaratheodory

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Singular Inner Base Infrastructure and Simultaneous Circle Approximation

Core singular-inner function infrastructure, nowhere-vanishing approximation on arclength-zero
compact subsets of $S^1$, Cayley-transform target reduction, simultaneous approximation on
$K \subseteq S^1$ ($\mu_H^1(K) = 0$) and compact $L \subseteq B(0, 1)$ by singular inner functions
extending continuously to $K$, and compiling counterexamples to the unphased singular-inner formula
in Konstantinos Maronikolakis,
*Simultaneous Approximation by Finite Blaschke Products and Bounded Universal Functions*
(`Blaschke.tex`).

## Main declarations

- **Cayley-exponentials and closure properties of singular inner functions**:
  - `Papers.arxiv_2511_06543.expCayleyFiniteBlaschke`: continuous map
    $z \mapsto \exp((B(z) + 1) / (B(z) - 1))$ on $B(0, 1)$ attached to a finite Blaschke product
    $B$.
  - `Papers.arxiv_2511_06543.isSingularInnerOnDisc_exp_cayley_finiteBlaschke`: every finite
    Blaschke product $B$ induces a singular inner function `expCayleyFiniteBlaschke B hB` on
    $B(0, 1)$.
  - `Papers.arxiv_2511_06543.isSingularInnerOnDisc_mul`: pointwise products of singular inner
    functions on $B(0, 1)$ are singular inner functions.
  - `Papers.arxiv_2511_06543.isSingularInnerOnDisc_of_tendsto_prod`: pointwise limits of partial
    products of singular inner functions $S_k$ with $\sum_k \|S_k(0) - 1\| < \infty$ are singular
    inner functions.
- **Nowhere-vanishing approximation and Cayley reduction**:
  - `Papers.arxiv_2511_06543.exists_nonvanishing_approx_unitBallContinuousOn`: uniform
    approximation of any $\varphi \in BC(K)$ on compact $K \subseteq S^1$ with $\mu_H^1(K) = 0$ by
    a nowhere-vanishing $\psi \in BC(K)$.
  - `Papers.arxiv_2511_06543.exists_cayley_approx_targets_of_zeroFree`: lifts a nowhere-vanishing
    boundary target $\varphi \in BC(K)$ and $f \in \mathcal{S}$ via the inverse Cayley-exponential
    map to targets $\varphi_0 \in BC(K)$ and $f_0 \in \mathcal{B}$ with uniform modulus of
    continuity away from $1$.
- **Simultaneous singular inner approximation and unphased counterexamples**:
  - `Papers.arxiv_2511_06543.exists_singularInner_simul_approx_circle`: simultaneous uniform
    approximation of unimodular $\varphi \in C(K, \mathbb{C})$ on $K \subseteq S^1$
    ($\mu_H^1(K) = 0$) and $f \in \mathcal{S}$ on compact $L \subseteq B(0, 1)$ by a singular
    inner function extending continuously to $K$.
  - `Papers.arxiv_2511_06543.not_sim_approx_sing_a_without_phase`,
    `Papers.arxiv_2511_06543.not_sim_approx_sing_b_without_phase`: refutations of both parts of
    the simultaneous singular inner approximation theorem if singular inner functions are
    restricted to the unphased form $z \mapsto \exp(-\int_{\mathbb{T}} \frac{w + z}{w - z}\,
    d\mu(w))$ without a unimodular phase factor.

## Source correspondence

- `Blaschke.tex`:
  - Section 2.4 (`\label{sim_approx_sing}`, `lines 349–370`):
    `isSingularInnerOnDisc_exp_cayley_finiteBlaschke`,
    `exists_cayley_approx_targets_of_zeroFree`,
    `exists_singularInner_simul_approx_circle`,
    `not_sim_approx_sing_a_without_phase`,
    `not_sim_approx_sing_b_without_phase`.

## Formalization Notes

- **Errata #2 (`\label{sim_approx_sing}`, `Blaschke.tex` lines 350–360)**: The paper defines
  singular inner functions on line 351 without a unimodular constant factor, as
  $S(z) = \exp(-\int_{\mathbb{T}} \frac{w + z}{w - z}\, d\mu(w))$. Every function of this unphased
  form satisfies $S(0) = \exp(-\mu(\mathbb{T})) \in (0, 1]$, so $\|S(0) - (-1)\| = 1 + S(0) > 1$.
  Consequently, both part (a) and part (b) fail for $K = \{1\}$, $L = \{0\}$, $\varphi \equiv 1$,
  $f \equiv -1$, and $\varepsilon = 1$ (`not_sim_approx_sing_a_without_phase` and
  `not_sim_approx_sing_b_without_phase`). Including the standard unimodular phase factor
  $u \in \mathbb{T}$ in `IsSingularInnerOnDisc` restores both parts (and matches the
  Cayley-exponential $z \mapsto \exp((B(z) + 1)/(B(z) - 1))$ used in the paper's own proof).
-/

@[expose] public section

namespace Papers.arxiv_2511_06543

open Complex Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ComplexConjugate ENNReal NNReal Topology

/-! ### 1. Finite Blaschke Cayley-exponentials and products of singular inner functions -/

section SingularInnerProducts

private lemma isFiniteMeasure_circleDensityMeasure_one :
    IsFiniteMeasure (TauCeti.circleDensityMeasure 1) :=
  TauCeti.isFiniteMeasure_circleDensityMeasure (circleIntegrable_const _ _ _)

private lemma cont_int {α E : Type*} [TopologicalSpace α] [CompactSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α)
    [IsFiniteMeasure μ] {f : α → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private lemma circleDensityMeasure_one_singleton (ζ : Circle) :
    TauCeti.circleDensityMeasure 1 {ζ} = 0 := by
  have := isFiniteMeasure_circleDensityMeasure_one
  suffices hreal : (TauCeti.circleDensityMeasure 1).real {ζ} = 0 from
    (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal
  let g : ℂ → ℝ := ({(ζ : ℂ)} : Set ℂ).indicator 1
  have hind : (fun z : Circle ↦ g (z : ℂ)) = ({ζ} : Set Circle).indicator 1 := by
    ext z
    by_cases hz : z = ζ
    · subst hz; simp [g]
    · have hne : (z : ℂ) ≠ (ζ : ℂ) := fun h ↦ hz (Subtype.ext h)
      simp [g, hz, hne]
  have hL : ∫ z : Circle, g (z : ℂ) ∂TauCeti.circleDensityMeasure 1 =
      (TauCeti.circleDensityMeasure 1).real {ζ} := by
    rw [hind, integral_indicator_one (measurableSet_singleton ζ)]
  have hR := TauCeti.integral_circleDensityMeasure (φ := (1 : ℂ → ℝ))
    aestronglyMeasurable_const (fun _ _ ↦ zero_le_one) g
  rw [hL] at hR
  rw [hR, Real.circleAverage_def, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [Pi.one_apply, one_smul]
  have hζ_mem : (ζ : ℂ) ∈ sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [abs_one, mem_sphere_zero_iff_norm, Circle.norm_coe]
  obtain ⟨θ₀, _, hθ₀⟩ := (image_circleMap_Ioc 0 1).symm.subset hζ_mem
  have hpre_ctbl : ((circleMap 0 1) ⁻¹' {(ζ : ℂ)}).Countable := by
    refine (Set.countable_range fun n : ℤ ↦ θ₀ + (n : ℝ) * (2 * Real.pi)).mono fun θ hθ ↦ ?_
    have heq : circleMap 0 1 θ = circleMap 0 1 θ₀ := (mem_singleton_iff.mp hθ).trans hθ₀.symm
    obtain ⟨n, hn⟩ := (circleMap_eq_circleMap_iff 0 one_ne_zero).mp heq
    exact ⟨n, by simpa using (congrArg Complex.im hn).symm⟩
  have hnull : volume ((circleMap 0 1) ⁻¹' {(ζ : ℂ)}) = 0 := hpre_ctbl.measure_zero volume
  have hae : (fun θ : ℝ ↦ g (circleMap 0 1 θ)) =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))]
      fun _ : ℝ ↦ (0 : ℝ) := by
    have hnot : ∀ᵐ θ ∂volume, circleMap 0 1 θ ≠ (ζ : ℂ) := by
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with θ hθ
      exact fun heq ↦ hθ heq
    filter_upwards [ae_restrict_of_ae hnot] with θ hθ
    simp [g, hθ]
  rw [integral_congr_ae hae, integral_zero, smul_zero]

private lemma circleDensityMeasure_one_real_univ :
    (TauCeti.circleDensityMeasure 1).real univ = 1 := by
  have h := TauCeti.integral_circleDensityMeasure (φ := (1 : ℂ → ℝ))
    aestronglyMeasurable_const (fun _ _ ↦ zero_le_one) (fun _ : ℂ ↦ (1 : ℝ))
  simp only [integral_const, smul_eq_mul, mul_one, Pi.one_apply] at h
  rw [Real.circleAverage_const] at h
  exact h

private lemma integral_poissonKernel_circleDensityMeasure_one {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∫ s : Circle, poissonKernel 0 w (s : ℂ) ∂TauCeti.circleDensityMeasure 1 = 1 := by
  have h := TauCeti.integral_circleDensityMeasure (φ := (1 : ℂ → ℝ))
    aestronglyMeasurable_const (fun _ _ ↦ zero_le_one) (poissonKernel 0 w)
  simp only [Pi.one_apply, one_smul] at h
  rw [h]
  exact TauCeti.circleAverage_poissonKernel (by simpa using hw)

private lemma continuous_herglotzKernel {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Continuous fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w) :=
  (continuous_subtype_val.add continuous_const).div (continuous_subtype_val.sub continuous_const)
    fun z h0 ↦ by
      rw [sub_eq_zero] at h0
      have hz1 : ‖(z : ℂ)‖ = 1 := Circle.norm_coe z
      rw [← h0, mem_ball_zero_iff] at hw
      linarith

private lemma re_herglotz_eq_int_poissonKernel (μ : Measure Circle) [IsFiniteMeasure μ]
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (μ.herglotzTransform w).re = ∫ z : Circle, poissonKernel 0 w (z : ℂ) ∂μ := by
  have hint : Integrable (fun z : Circle ↦ ((z : ℂ) + w) / ((z : ℂ) - w)) μ :=
    cont_int μ (continuous_herglotzKernel hw)
  rw [Measure.herglotzTransform_def, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
  exact integral_congr_ae (Eventually.of_forall fun z ↦ by
    change (((z : ℂ) + w) / ((z : ℂ) - w)).re = poissonKernel 0 w (z : ℂ)
    rw [poissonKernel_eq_re_herglotzRieszKernel]
    simp [herglotzRieszKernel_def])

private lemma poissonKernel_circle_symm {r : ℝ} (z ζ : Circle) :
    poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (z : ℂ) =
      poissonKernel 0 ((r : ℂ) * (z : ℂ)) (ζ : ℂ) := by
  simp only [poissonKernel_def, sub_zero, norm_mul, Circle.norm_coe, mul_one]
  congr 2
  have hfac (a b : Circle) :
      (a : ℂ) - (r : ℂ) * (b : ℂ) = (b : ℂ) * ((a : ℂ) * starRingEnd ℂ (b : ℂ) - (r : ℂ)) := by
    have hb : (b : ℂ) * starRingEnd ℂ (b : ℂ) = 1 := by
      rw [Complex.mul_conj', Circle.norm_coe]
      norm_num
    linear_combination -(a : ℂ) * hb
  rw [hfac z ζ, hfac ζ z, norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul,
    ← Complex.norm_conj ((z : ℂ) * starRingEnd ℂ (ζ : ℂ) - (r : ℂ)), map_sub, map_mul,
    Complex.conj_ofReal, starRingEnd_self_apply, mul_comm]

private lemma mul_circle_mem_ball {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (z : Circle) :
    (r : ℂ) * (z : ℂ) ∈ ball (0 : ℂ) 1 := by
  rwa [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg hr0.le]

private lemma dist_mul_circle_self {r : ℝ} (hr1 : r ≤ 1) (z : Circle) :
    dist ((r : ℂ) * (z : ℂ)) (z : ℂ) = 1 - r := by
  rw [dist_eq_norm,
    show (r : ℂ) * (z : ℂ) - (z : ℂ) = -(((1 - r : ℝ) : ℂ) * (z : ℂ)) by push_cast; ring,
    norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_of_nonneg (sub_nonneg.mpr hr1)]

private lemma poissonKernel_tail_le {r δ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hδ : 0 < δ)
    {z s : Circle} (hdist : δ ≤ ‖(s : ℂ) - (r : ℂ) * (z : ℂ)‖) :
    poissonKernel 0 ((r : ℂ) * (z : ℂ)) (s : ℂ) ≤ (1 - r ^ 2) / δ ^ 2 := by
  simp only [poissonKernel_def, sub_zero, Circle.norm_coe, one_pow, norm_mul, mul_one,
    Complex.norm_of_nonneg hr0.le]
  exact div_le_div_of_nonneg_left (by nlinarith) (by positivity) (pow_le_pow_left₀ hδ.le hdist 2)

private lemma measure_eq_zero_of_uniform_re_herglotzTransform_le
    {μ : Measure Circle} [IsFiniteMeasure μ] (ζ₁ : Circle) {δ : ℝ} (hδ : 0 < δ)
    (hunif : ∀ ε > 0, ∃ r₀ : ℝ, r₀ < 1 ∧ ∀ r ∈ Ioo r₀ 1, ∀ z : Circle,
      dist (z : ℂ) (ζ₁ : ℂ) ≤ δ → (μ.herglotzTransform ((r : ℂ) * (z : ℂ))).re ≤ ε) :
    μ {z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < δ / 2} = 0 := by
  let ν : Measure Circle := TauCeti.circleDensityMeasure 1
  have : IsFiniteMeasure ν := isFiniteMeasure_circleDensityMeasure_one
  let K₀ : Set Circle := {z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < δ / 2}
  let S : Set Circle := {s : Circle | dist (s : ℂ) (ζ₁ : ℂ) ≤ δ}
  have hK₀_meas : MeasurableSet K₀ :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const : Continuous fun z : Circle ↦
      dist (z : ℂ) (ζ₁ : ℂ)) continuous_const).measurableSet
  have hS_meas : MeasurableSet S :=
    (isClosed_le (continuous_subtype_val.dist continuous_const : Continuous fun s : Circle ↦
      dist (s : ℂ) (ζ₁ : ℂ)) continuous_const).measurableSet
  suffices hreal : μ.real K₀ = 0 from (measureReal_eq_zero_iff (measure_ne_top μ K₀)).mp hreal
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨r₀, hr₀, hr₀_bd⟩ := hunif (ε / 2) (by positivity)
  let r : ℝ := max (max r₀ 0) (1 - min (δ / 4) (δ ^ 2 / 64))
  have hr_lt1 : r < 1 :=
    max_lt (max_lt hr₀ zero_lt_one) (sub_lt_self 1 (lt_min (by positivity) (by positivity)))
  have hr_nn : 0 ≤ r := (le_max_right r₀ 0).trans (le_max_left (max r₀ 0) _)
  have hr_ge_r0 : r₀ ≤ r := (le_max_left r₀ 0).trans (le_max_left (max r₀ 0) _)
  have hr_ge_δ : 1 - min (δ / 4) (δ ^ 2 / 64) ≤ r := le_max_right (max r₀ 0) _
  let r' : ℝ := (r + 1) / 2
  have hr'_pos : 0 < r' := by dsimp only [r']; linarith
  have hr'_lt1 : r' < 1 := by dsimp only [r']; linarith
  have hr'_gt_r0 : r₀ < r' := by dsimp only [r']; linarith
  have hr'_ge_δ : 1 - r' ≤ δ / 4 := by
    have : 1 - δ / 4 ≤ r := (sub_le_sub_left (min_le_left (δ / 4) (δ ^ 2 / 64)) 1).trans hr_ge_δ
    dsimp only [r']; linarith
  have hr'_tail : (1 - r' ^ 2) / (δ / 4) ^ 2 ≤ 1 / 2 := by
    have h2 : 1 - r' ≤ δ ^ 2 / 64 := by
      have : 1 - δ ^ 2 / 64 ≤ r :=
        (sub_le_sub_left (min_le_right (δ / 4) (δ ^ 2 / 64)) 1).trans hr_ge_δ
      dsimp only [r']; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hReH_int : Integrable (fun s : Circle ↦ (μ.herglotzTransform ((r' : ℂ) * (s : ℂ))).re) ν :=
    cont_int ν (Complex.continuous_re.comp <|
      μ.differentiableOn_herglotzTransform.continuousOn.comp_continuous
        (continuous_const.mul (continuous_subtype_val : Continuous fun s : Circle ↦ (s : ℂ)))
        fun _ ↦ mul_circle_mem_ball hr'_pos hr'_lt1 _)
  have hν_le_one : ∀ A : Set Circle, ν.real A ≤ 1 := fun A ↦
    (measureReal_mono (Set.subset_univ A)).trans_eq circleDensityMeasure_one_real_univ
  have hLHS_le : ∫ s in S, (μ.herglotzTransform ((r' : ℂ) * (s : ℂ))).re ∂ν ≤ ε / 2 := calc
    _ ≤ ∫ _ in S, (ε / 2) ∂ν := setIntegral_mono_on hReH_int.integrableOn integrableOn_const
          hS_meas fun s hs ↦ hr₀_bd r' ⟨hr'_gt_r0, hr'_lt1⟩ s hs
    _ ≤ 1 * (ε / 2) := by
        rw [setIntegral_const, smul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hν_le_one S) (by positivity)
    _ = ε / 2 := one_mul _
  let P : Circle × Circle → ℝ := fun p ↦ poissonKernel 0 ((r' : ℂ) * (p.1 : ℂ)) (p.2 : ℂ)
  have hP_cont : Continuous P :=
    (((by fun_prop : Continuous fun p : Circle × Circle ↦
        ‖(p.2 : ℂ) - 0‖ ^ 2 - ‖(r' : ℂ) * (p.1 : ℂ) - 0‖ ^ 2).div (by fun_prop) fun p ↦ by
      have htri := norm_sub_norm_le (p.2 : ℂ) ((r' : ℂ) * (p.1 : ℂ))
      rw [Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_of_nonneg hr'_pos.le] at htri
      simp only [sub_zero]
      exact pow_ne_zero 2 (by linarith)).congr fun p ↦ (poissonKernel_def _ _ _).symm)
  have hP_int : Integrable P ((ν.restrict S).prod μ) := cont_int _ hP_cont
  have hswap : ∫ s in S, (μ.herglotzTransform ((r' : ℂ) * (s : ℂ))).re ∂ν =
      ∫ z : Circle, (∫ s in S, P (s, z) ∂ν) ∂μ :=
    (setIntegral_congr_fun hS_meas fun s _ ↦
      re_herglotz_eq_int_poissonKernel μ (mul_circle_mem_ball hr'_pos hr'_lt1 s)).trans
      (integral_integral_swap hP_int)
  have hinner_ge (z : Circle) (hz : z ∈ K₀) : (1 / 2 : ℝ) ≤ ∫ s in S, P (s, z) ∂ν := by
    rw [show (fun s : Circle ↦ P (s, z)) =
        fun s : Circle ↦ poissonKernel 0 ((r' : ℂ) * (z : ℂ)) (s : ℂ) from
      funext fun s ↦ poissonKernel_circle_symm z s]
    have hw := mul_circle_mem_ball hr'_pos hr'_lt1 z
    have hK_cont : Continuous fun s : Circle ↦ poissonKernel 0 ((r' : ℂ) * (z : ℂ)) (s : ℂ) :=
      (TauCeti.continuousOn_poissonKernel (c := 0) (w := (r' : ℂ) * (z : ℂ)) (s := sphere 0 1)
        fun h ↦ (mem_ball_zero_iff.mp hw).ne (mem_sphere_zero_iff_norm.mp h)).comp_continuous
          continuous_subtype_val fun s ↦ by rw [mem_sphere_zero_iff_norm, Circle.norm_coe]
    have hK_int : Integrable (fun s : Circle ↦ poissonKernel 0 ((r' : ℂ) * (z : ℂ)) (s : ℂ)) ν :=
      cont_int ν hK_cont
    have hsplit := integral_add_compl hS_meas hK_int
    rw [integral_poissonKernel_circleDensityMeasure_one hw] at hsplit
    have hcompl_le :
        ∫ s in Sᶜ, poissonKernel 0 ((r' : ℂ) * (z : ℂ)) (s : ℂ) ∂ν ≤ 1 / 2 := calc
      _ ≤ ∫ _ in Sᶜ, (1 - r' ^ 2) / (δ / 4) ^ 2 ∂ν :=
          setIntegral_mono_on hK_int.integrableOn integrableOn_const hS_meas.compl fun s hs ↦ by
            have hs' : δ < dist (s : ℂ) (ζ₁ : ℂ) := not_le.mp hs
            have hdz : δ / 2 < dist (s : ℂ) (z : ℂ) := by
              linarith [dist_triangle (s : ℂ) (z : ℂ) (ζ₁ : ℂ),
                show dist (z : ℂ) (ζ₁ : ℂ) < δ / 2 from hz]
            have htri := dist_triangle (s : ℂ) ((r' : ℂ) * (z : ℂ)) (z : ℂ)
            rw [dist_mul_circle_self hr'_lt1.le z] at htri
            exact poissonKernel_tail_le hr'_pos hr'_lt1 (by positivity)
              (by rw [← dist_eq_norm]; linarith)
      _ ≤ 1 * (1 / 2) := by
          rw [setIntegral_const, smul_eq_mul]
          exact mul_le_mul (hν_le_one Sᶜ) hr'_tail (div_nonneg (by nlinarith) (by positivity))
            zero_le_one
      _ = 1 / 2 := one_mul _
    linarith
  have hRHS_ge : (1 / 2) * μ.real K₀ ≤ ∫ z : Circle, (∫ s in S, P (s, z) ∂ν) ∂μ := calc
    _ = ∫ _ in K₀, (1 / 2 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ ∫ z in K₀, (∫ s in S, P (s, z) ∂ν) ∂μ := setIntegral_mono_on integrableOn_const
        hP_int.integral_prod_right.integrableOn hK₀_meas hinner_ge
    _ ≤ _ := setIntegral_le_integral hP_int.integral_prod_right (Eventually.of_forall fun z ↦
        integral_nonneg fun s ↦ TauCeti.poissonKernel_nonneg (by
          rw [sub_zero, sub_zero, Circle.norm_coe, norm_mul, Circle.norm_coe, mul_one,
            Complex.norm_of_nonneg hr'_pos.le]
          exact hr'_lt1.le))
  linarith [hswap, hLHS_le, hRHS_ge]

private lemma finite_circle_eq_one_of_isFiniteBlaschkeProduct {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) : {ζ : Circle | B (ζ : ℂ) = 1}.Finite := by
  classical
  rcases isFiniteBlaschkeProduct_iff.mp hB with ⟨u₀, A, hA, hA_ne, rfl⟩
  let N_A : Polynomial ℂ := (A.map fun c ↦ Polynomial.X - Polynomial.C c).prod
  let D_A : Polynomial ℂ :=
    (A.map fun c ↦ 1 - Polynomial.C (starRingEnd ℂ c) * Polynomial.X).prod
  have hNA_eval : ∀ z : ℂ, N_A.eval z = (A.map fun c ↦ z - c).prod := fun z ↦ by
    dsimp only [N_A]
    clear hA hA_ne hB D_A
    induction A using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [ih]
  have hDA_eval : ∀ z : ℂ, D_A.eval z = (A.map fun c ↦ 1 - starRingEnd ℂ c * z).prod := fun z ↦ by
    dsimp only [D_A]
    clear hA hA_ne hB N_A hNA_eval
    induction A using Multiset.induction_on with
    | empty => simp
    | cons c s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
      rw [ih]
  have hDA_ne : ∀ z ∈ closedBall (0 : ℂ) 1, D_A.eval z ≠ 0 := fun z hz ↦ by
    rw [hDA_eval]
    refine Multiset.prod_ne_zero fun h0 ↦ ?_
    obtain ⟨c, hc, hc0⟩ := Multiset.mem_map.mp h0
    exact one_sub_conj_mul_ne_zero_of_isUnitDiscBlaschkeZeros hA hc hz hc0
  have hbp_div : ∀ z : ℂ, blaschkeProduct u₀ A z = ((u₀ : ℂ) * N_A.eval z) / D_A.eval z :=
    fun z ↦ by
      rw [blaschkeProduct_def, hNA_eval, hDA_eval, mul_div_assoc]
      congr 1
      clear hA hA_ne hB N_A D_A hNA_eval hDA_eval hDA_ne
      induction A using Multiset.induction_on with
      | empty => simp
      | cons c s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          Multiset.map_cons, Multiset.prod_cons, ih, blaschkeFactor_def, div_mul_div_comm]
  let R : Polynomial ℂ := Polynomial.C (u₀ : ℂ) * N_A - D_A
  have hR_ne : R ≠ 0 := by
    intro hR0
    have h0 := congrArg (Polynomial.eval 0) hR0
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_zero, sub_eq_zero] at h0
    have hB0 : blaschkeProduct u₀ A 0 = 1 := by
      rw [hbp_div 0, h0, div_self (hDA_ne 0 (mem_closedBall_self zero_le_one))]
    have hlt := hB.norm_lt_one_of_mem_ball (mem_ball_self zero_lt_one)
    rw [hB0, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hsub : (Subtype.val : Circle → ℂ) '' {ζ : Circle | blaschkeProduct u₀ A (ζ : ℂ) = 1} ⊆
      (R.roots.toFinset : Set ℂ) := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hR_ne, Polynomial.IsRoot.def]
    simp only [R, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, sub_eq_zero]
    have hD_ne := hDA_ne (ζ : ℂ) (sphere_subset_closedBall ζ.2)
    have h1 : blaschkeProduct u₀ A (ζ : ℂ) = 1 := hζ
    rw [hbp_div (ζ : ℂ), div_eq_one_iff_eq hD_ne] at h1
    exact h1
  exact ((R.roots.toFinset.finite_toSet).subset hsub).of_finite_image
    (Subtype.val_injective.injOn)

/-- The continuous map $z \mapsto \exp\left(\frac{B(z) + 1}{B(z) - 1}\right)$ on the open unit disc
$B(0, 1)$ associated to a finite Blaschke product $B$. -/
noncomputable def expCayleyFiniteBlaschke (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    C(ball (0 : ℂ) 1, ℂ) where
  toFun z := exp ((B z.1 + 1) / (B z.1 - 1))
  continuous_toFun := by
    have hBc : Continuous fun z : ball (0 : ℂ) 1 ↦ B z.1 :=
      hB.differentiableOn_ball.continuousOn.domRestrict
    refine Complex.continuous_exp.comp ((hBc.add continuous_const).div (hBc.sub continuous_const)
      fun z h0 ↦ ?_)
    have hlt := hB.norm_lt_one_of_mem_ball z.2
    rw [sub_eq_zero.mp h0, norm_one] at hlt
    exact lt_irrefl _ hlt

/-- Explicit formula for `Complex.expCayleyFiniteBlaschke`. -/
theorem expCayleyFiniteBlaschke_def (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B) :
    (expCayleyFiniteBlaschke B hB : ball (0 : ℂ) 1 → ℂ) =
      fun z ↦ exp ((B z.1 + 1) / (B z.1 - 1)) := rfl

/-- Pointwise evaluation of `Complex.expCayleyFiniteBlaschke`. -/
@[simp, grind =]
theorem expCayleyFiniteBlaschke_apply (B : ℂ → ℂ) (hB : IsFiniteBlaschkeProduct B)
    (z : ball (0 : ℂ) 1) :
    expCayleyFiniteBlaschke B hB z = exp ((B z.1 + 1) / (B z.1 - 1)) := rfl

/-- For every finite Blaschke product $B$, the Cayley-exponential map
$z \mapsto \exp\left(\frac{B(z) + 1}{B(z) - 1}\right)$ (`Complex.expCayleyFiniteBlaschke B hB`)
is a singular inner function on $B(0, 1)$. -/
theorem isSingularInnerOnDisc_exp_cayley_finiteBlaschke {B : ℂ → ℂ}
    (hB : IsFiniteBlaschkeProduct B) :
    IsSingularInnerOnDisc (expCayleyFiniteBlaschke B hB) := by
  let F : ℂ → ℂ := fun z ↦ (1 + B z) / (1 - B z)
  have h1sub_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - B z ≠ 0 := fun z hz h0 ↦ by
    have hlt := hB.norm_lt_one_of_mem_ball hz
    rw [← sub_eq_zero.mp h0, norm_one] at hlt
    exact lt_irrefl _ hlt
  have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
    ((differentiableOn_const 1).add hB.differentiableOn_ball).div
      ((differentiableOn_const 1).sub hB.differentiableOn_ball) h1sub_ne
  have hF_re_eq : ∀ z : ℂ, (F z).re = (1 - ‖B z‖ ^ 2) / ‖1 - B z‖ ^ 2 := fun z ↦ by
    have hp := congrFun (poissonKernel_eq_re_herglotzRieszKernel (c := 0) (w := B z)) (1 : ℂ)
    simp only [Function.comp_apply, poissonKernel_def, herglotzRieszKernel_def, sub_zero,
      norm_one, one_pow] at hp
    exact hp.symm
  have hF_re_nn : ∀ z ∈ ball (0 : ℂ) 1, 0 ≤ (F z).re := fun z hz ↦ by
    rw [hF_re_eq z]
    exact div_nonneg
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (hB.norm_lt_one_of_mem_ball hz).le))
      (sq_nonneg _)
  obtain ⟨μ, hμ_fin, hF_rep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add hF_diff
    hF_re_nn
  let u : Circle := Circle.exp (-(F 0).im)
  have hE_fin : {ζ : Circle | B (ζ : ℂ) = 1}.Finite :=
    finite_circle_eq_one_of_isFiniteBlaschkeProduct hB
  let E : Set Circle := {ζ : Circle | B (ζ : ℂ) = 1}
  have hdens_E : TauCeti.circleDensityMeasure 1 E = 0 := by
    have hctbl : E.Countable := hE_fin.countable
    rw [← Set.biUnion_of_singleton E]
    exact (measure_biUnion_null_iff hctbl).mpr fun ζ _ ↦ circleDensityMeasure_one_singleton ζ
  have hB_unif : UniformContinuousOn B (closedBall (0 : ℂ) 1) :=
    (isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hB.continuousOn_closedBall
  have hloc_zero : ∀ ζ₁ ∈ Eᶜ, ∃ δ > 0, μ {z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < δ / 2} = 0 := by
    intro ζ₁ hζ₁
    have hBζ₁_ne : B (ζ₁ : ℂ) ≠ 1 := hζ₁
    set c : ℝ := ‖1 - B (ζ₁ : ℂ)‖ / 2 with hc_def
    have hc_pos : 0 < c := half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hBζ₁_ne.symm))
    have hcont_at := Metric.continuousWithinAt_iff.mp
      (hB.continuousOn_closedBall (ζ₁ : ℂ) (sphere_subset_closedBall ζ₁.2)) c hc_pos
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hcont_at
    let δ : ℝ := δ₁ / 3
    have hδ_pos : 0 < δ := by positivity
    refine ⟨δ, hδ_pos, measure_eq_zero_of_uniform_re_herglotzTransform_le ζ₁ hδ_pos fun ε hε ↦ ?_⟩
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuousOn_iff.mp hB_unif (c ^ 2 * ε / 2)
      (by positivity)
    let r₀ : ℝ := max (max 0 (1 - δ)) (1 - ρ)
    have hr₀_lt1 : r₀ < 1 :=
      max_lt (max_lt zero_lt_one (sub_lt_self 1 hδ_pos)) (sub_lt_self 1 hρ_pos)
    refine ⟨r₀, hr₀_lt1, fun r hr z hz_dist ↦ ?_⟩
    have hr0 : 0 < r := ((le_max_left 0 (1 - δ)).trans (le_max_left _ _)).trans_lt hr.1
    have h1r_δ : 1 - r < δ := by
      have : 1 - δ < r := ((le_max_right 0 (1 - δ)).trans (le_max_left _ _)).trans_lt hr.1
      linarith
    have h1r_ρ : 1 - r < ρ := by
      have : 1 - ρ < r := (le_max_right _ _).trans_lt hr.1
      linarith
    have hrz_ball : (r : ℂ) * (z : ℂ) ∈ ball (0 : ℂ) 1 := mul_circle_mem_ball hr0 hr.2 z
    have hrz_cb : (r : ℂ) * (z : ℂ) ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hrz_ball
    have hdist_ζ₁ : dist ((r : ℂ) * (z : ℂ)) (ζ₁ : ℂ) < δ₁ := by
      have htri := dist_triangle ((r : ℂ) * (z : ℂ)) (z : ℂ) (ζ₁ : ℂ)
      rw [dist_mul_circle_self hr.2.le z] at htri
      dsimp only [δ] at h1r_δ hz_dist
      linarith
    have hB_close_ζ₁ : ‖B ((r : ℂ) * (z : ℂ)) - B (ζ₁ : ℂ)‖ < c := by
      simpa only [dist_eq_norm] using hδ₁ hrz_cb hdist_ζ₁
    have hden_ge : c ≤ ‖1 - B ((r : ℂ) * (z : ℂ))‖ := by
      have htri := norm_sub_norm_le (1 - B (ζ₁ : ℂ)) (B ((r : ℂ) * (z : ℂ)) - B (ζ₁ : ℂ))
      rw [show (1 - B (ζ₁ : ℂ)) - (B ((r : ℂ) * (z : ℂ)) - B (ζ₁ : ℂ)) =
        1 - B ((r : ℂ) * (z : ℂ)) by ring] at htri
      linarith [hc_def]
    have hB_close_z : ‖B ((r : ℂ) * (z : ℂ)) - B (z : ℂ)‖ < c ^ 2 * ε / 2 := by
      have hdist_z : dist ((r : ℂ) * (z : ℂ)) (z : ℂ) < ρ := by
        rwa [dist_mul_circle_self hr.2.le z]
      simpa only [dist_eq_norm] using hρ _ hrz_cb _ (sphere_subset_closedBall z.2) hdist_z
    have hnorm_z : ‖B (z : ℂ)‖ = 1 := hB.norm_eq_one_of_mem_sphere z.2
    have hnorm_rz_le : ‖B ((r : ℂ) * (z : ℂ))‖ ≤ 1 := (hB.norm_lt_one_of_mem_ball hrz_ball).le
    have h1sub_norm : 1 - ‖B ((r : ℂ) * (z : ℂ))‖ ≤ c ^ 2 * ε / 2 := by
      have htri := norm_sub_norm_le (B (z : ℂ)) (B ((r : ℂ) * (z : ℂ)))
      rw [hnorm_z, norm_sub_rev] at htri
      linarith
    have hnum_le : 1 - ‖B ((r : ℂ) * (z : ℂ))‖ ^ 2 ≤ c ^ 2 * ε := by
      have hfac : 1 - ‖B ((r : ℂ) * (z : ℂ))‖ ^ 2 =
          (1 + ‖B ((r : ℂ) * (z : ℂ))‖) * (1 - ‖B ((r : ℂ) * (z : ℂ))‖) := by ring
      rw [hfac]
      nlinarith [norm_nonneg (B ((r : ℂ) * (z : ℂ)))]
    have hre_eq : (μ.herglotzTransform ((r : ℂ) * (z : ℂ))).re = (F ((r : ℂ) * (z : ℂ))).re := by
      have h := congrArg Complex.re (hF_rep _ hrz_ball)
      simp only [add_re, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
        add_zero] at h
      exact h.symm
    rw [hre_eq, hF_re_eq]
    calc (1 - ‖B ((r : ℂ) * (z : ℂ))‖ ^ 2) / ‖1 - B ((r : ℂ) * (z : ℂ))‖ ^ 2
        ≤ (c ^ 2 * ε) / c ^ 2 :=
          div_le_div₀ (by positivity) hnum_le (by positivity)
            (pow_le_pow_left₀ hc_pos.le hden_ge 2)
      _ = ε := mul_div_cancel_left₀ ε (pow_ne_zero 2 hc_pos.ne')
  have hμ_compl : μ Eᶜ = 0 := by
    let U : Circle → Set Circle := fun ζ₁ ↦
      if h : ζ₁ ∈ Eᶜ then {z : Circle | dist (z : ℂ) (ζ₁ : ℂ) < (hloc_zero ζ₁ h).choose / 2}
      else ∅
    have hU_open : ∀ ζ₁ ∈ Eᶜ, IsOpen (U ζ₁) := fun ζ₁ hζ₁ ↦ by
      simp only [U, hζ₁, ↓reduceDIte]
      exact isOpen_lt (continuous_subtype_val.dist continuous_const : Continuous fun z : Circle ↦
        dist (z : ℂ) (ζ₁ : ℂ)) continuous_const
    obtain ⟨T, hT_sub, hT_ctbl, hT_eq⟩ := isOpen_biUnion_countable Eᶜ U hU_open
    have hEc_sub : Eᶜ ⊆ ⋃ ζ₁ ∈ T, U ζ₁ := by
      rw [hT_eq]
      intro ζ₁ hζ₁
      refine mem_biUnion hζ₁ ?_
      simp only [U, hζ₁, ↓reduceDIte, Set.mem_ofPred_eq, dist_self]
      exact half_pos (hloc_zero ζ₁ hζ₁).choose_spec.1
    have hU_null : ∀ ζ₁ ∈ T, μ (U ζ₁) = 0 := fun ζ₁ hζ₁ ↦ by
      have hζ₁' : ζ₁ ∈ Eᶜ := hT_sub hζ₁
      simp only [U, hζ₁', ↓reduceDIte]
      exact (hloc_zero ζ₁ hζ₁').choose_spec.2
    exact measure_mono_null hEc_sub ((measure_biUnion_null_iff hT_ctbl).mpr hU_null)
  have hsing : μ ⟂ₘ TauCeti.circleDensityMeasure 1 :=
    ⟨Eᶜ, hE_fin.measurableSet.compl, hμ_compl, by simpa only [compl_compl] using hdens_E⟩
  refine isSingularInnerOnDisc_iff.mpr ⟨u, μ, hμ_fin, hsing, fun z ↦ ?_⟩
  rw [expCayleyFiniteBlaschke_apply, singularInnerFunc_def]
  have hnegF : (B z.1 + 1) / (B z.1 - 1) = -F z.1 := by
    dsimp only [F]
    rw [show 1 - B z.1 = -(B z.1 - 1) by ring, div_neg, neg_neg, add_comm]
  rw [hnegF, hF_rep z.1 z.2, neg_add, Complex.exp_add, mul_comm]
  congr 1
  dsimp only [u]
  rw [Circle.coe_exp, Complex.ofReal_neg, neg_mul]

/-- The pointwise product of two singular inner functions on $B(0, 1)$ is a singular inner
function on $B(0, 1)$. -/
theorem isSingularInnerOnDisc_mul {S₁ S₂ : C(ball (0 : ℂ) 1, ℂ)}
    (h₁ : IsSingularInnerOnDisc S₁) (h₂ : IsSingularInnerOnDisc S₂) :
    IsSingularInnerOnDisc (S₁ * S₂) := by
  rcases isSingularInnerOnDisc_iff.mp h₁ with ⟨u₁, μ₁, hfin₁, hsing₁, hS₁⟩
  rcases isSingularInnerOnDisc_iff.mp h₂ with ⟨u₂, μ₂, hfin₂, hsing₂, hS₂⟩
  refine isSingularInnerOnDisc_iff.mpr
    ⟨u₁ * u₂, μ₁ + μ₂, inferInstance, hsing₁.add_left hsing₂, fun z ↦ ?_⟩
  have hcont := continuous_herglotzKernel z.2
  have hint₁ : Integrable (fun w : Circle ↦ ((w : ℂ) + z.1) / ((w : ℂ) - z.1)) μ₁ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint₂ : Integrable (fun w : Circle ↦ ((w : ℂ) + z.1) / ((w : ℂ) - z.1)) μ₂ :=
    hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hH_add : (μ₁ + μ₂).herglotzTransform z.1 =
      μ₁.herglotzTransform z.1 + μ₂.herglotzTransform z.1 := by
    rw [Measure.herglotzTransform_def, Measure.herglotzTransform_def, Measure.herglotzTransform_def,
      integral_add_measure hint₁ hint₂]
  change S₁ z * S₂ z = singularInnerFunc (u₁ * u₂) (μ₁ + μ₂) z.1
  rw [hS₁ z, hS₂ z, singularInnerFunc_def, singularInnerFunc_def, singularInnerFunc_def,
    Circle.coe_mul, hH_add, neg_add, Complex.exp_add]
  ring

private lemma norm_prod_sub_one_le_sum_norm_sub_one {ι : Type*} (s : Finset ι) (a : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ = 1) : ‖(∏ i ∈ s, a i) - 1‖ ≤ ∑ i ∈ s, ‖a i - 1‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    have hprod_norm : ‖∏ i ∈ s, a i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have hid : a x * (∏ i ∈ s, a i) - 1 =
        (a x - 1) * (∏ i ∈ s, a i) + ((∏ i ∈ s, a i) - 1) := by ring
    calc ‖a x * (∏ i ∈ s, a i) - 1‖
        ≤ ‖(a x - 1) * (∏ i ∈ s, a i)‖ + ‖(∏ i ∈ s, a i) - 1‖ := hid ▸ norm_add_le _ _
      _ = ‖a x - 1‖ + ‖(∏ i ∈ s, a i) - 1‖ := by rw [norm_mul, hprod_norm, mul_one]
      _ ≤ ‖a x - 1‖ + ∑ i ∈ s, ‖a i - 1‖ :=
          add_le_add_right (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)) _

/-- If a sequence $S : \mathbb{N} \to C(B(0, 1), \mathbb{C})$ of singular inner functions satisfies
$\sum_{k = 0}^\infty \|S_k(0) - 1\| < \infty$ and its partial products
$\prod_{k < n} S_k(z)$ converge pointwise on $B(0, 1)$ to $F \in C(B(0, 1), \mathbb{C})$, then
$F$ is a singular inner function on $B(0, 1)$. -/
theorem isSingularInnerOnDisc_of_tendsto_prod {S : ℕ → C(ball (0 : ℂ) 1, ℂ)}
    {F : C(ball (0 : ℂ) 1, ℂ)}
    (hS : ∀ k, IsSingularInnerOnDisc (S k))
    (hsum : Summable fun k ↦ ‖S k ⟨0, mem_ball_self zero_lt_one⟩ - 1‖)
    (hlim : ∀ z : ball (0 : ℂ) 1,
      Tendsto (fun n ↦ ∏ k ∈ Finset.range n, S k z) atTop (𝓝 (F z))) :
    IsSingularInnerOnDisc F := by
  choose u μ hfin hsing hSk using fun k ↦ isSingularInnerOnDisc_iff.mp (hS k)
  let z₀ : ball (0 : ℂ) 1 := ⟨0, mem_ball_self zero_lt_one⟩
  let m : ℕ → ℝ := fun k ↦ (μ k).real univ
  have hm_nn : ∀ k, 0 ≤ m k := fun k ↦ measureReal_nonneg
  have hSk0 : ∀ k, S k z₀ = (u k : ℂ) * ((Real.exp (-m k) : ℝ) : ℂ) := fun k ↦ by
    rw [hSk k z₀, singularInnerFunc_def, Measure.herglotzTransform_zero]
    simp [m, Complex.ofReal_exp]
  have hnorm_Sk0 : ∀ k, ‖S k z₀‖ = Real.exp (-m k) := fun k ↦ by
    rw [hSk0 k, norm_mul, Circle.norm_coe, one_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
  have hm_summable : Summable m := by
    have hev : ∀ᶠ k in atTop, ‖m k‖ ≤ 2 * ‖S k z₀ - 1‖ := by
      have hsmall : ∀ᶠ k in atTop, ‖S k z₀ - 1‖ ≤ 1 / 2 :=
        hsum.tendsto_atTop_zero.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hsmall] with k hk
      rw [Real.norm_of_nonneg (hm_nn k)]
      have htri : 1 - ‖S k z₀‖ ≤ ‖S k z₀ - 1‖ := by
        have h := norm_sub_norm_le (1 : ℂ) (S k z₀)
        rw [norm_one, norm_sub_rev] at h
        exact h
      have hexp_ge : 1 / 2 ≤ Real.exp (-m k) := by rw [← hnorm_Sk0 k]; linarith
      have hexp_pos : 0 < Real.exp (-m k) := Real.exp_pos _
      have hexp_le2 : Real.exp (m k) ≤ 2 := by
        rw [show Real.exp (m k) = (Real.exp (-m k))⁻¹ by rw [Real.exp_neg, inv_inv]]
        exact inv_le_of_inv_le₀ (by norm_num) (by simpa using hexp_ge)
      have h1sub_nn : 0 ≤ 1 - Real.exp (-m k) :=
        sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hm_nn k)))
      have hm_le : m k ≤ Real.exp (m k) * (1 - Real.exp (-m k)) := by
        have h1 : m k + 1 ≤ Real.exp (m k) := Real.add_one_le_exp (m k)
        have h2 : Real.exp (m k) * (1 - Real.exp (-m k)) = Real.exp (m k) - 1 := by
          rw [mul_sub, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
        linarith
      calc m k ≤ Real.exp (m k) * (1 - Real.exp (-m k)) := hm_le
        _ ≤ 2 * (1 - Real.exp (-m k)) := mul_le_mul_of_nonneg_right hexp_le2 h1sub_nn
        _ = 2 * (1 - ‖S k z₀‖) := by rw [hnorm_Sk0 k]
        _ ≤ 2 * ‖S k z₀ - 1‖ := by linarith
    exact Summable.of_norm_bounded_eventually_nat (hsum.mul_left 2) hev
  let μ_sum : Measure Circle := Measure.sum μ
  have hμ_sum_fin : IsFiniteMeasure μ_sum := by
    refine ⟨?_⟩
    rw [Measure.sum_apply _ MeasurableSet.univ]
    have hconv : (fun k ↦ μ k univ) = fun k ↦ ENNReal.ofReal (m k) :=
      funext fun k ↦ (ofReal_measureReal (measure_ne_top (μ k) univ)).symm
    rw [hconv, ← ENNReal.ofReal_tsum_of_nonneg hm_nn hm_summable]
    exact ENNReal.ofReal_lt_top
  have hμ_sum_sing : μ_sum ⟂ₘ TauCeti.circleDensityMeasure 1 :=
    Measure.MutuallySingular.sum_left.mpr hsing
  have hu_summable : Summable fun k ↦ ‖(u k : ℂ) - 1‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hm_summable.add hsum)
    have hdiff : ‖(u k : ℂ) - S k z₀‖ ≤ m k := by
      rw [hSk0 k, show (u k : ℂ) - (u k : ℂ) * ((Real.exp (-m k) : ℝ) : ℂ) =
          (u k : ℂ) * (((1 - Real.exp (-m k) : ℝ) : ℂ)) by push_cast; ring,
        norm_mul, Circle.norm_coe, one_mul, Complex.norm_of_nonneg
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hm_nn k))))]
      linarith [Real.add_one_le_exp (-m k)]
    calc ‖(u k : ℂ) - 1‖
        ≤ ‖(u k : ℂ) - S k z₀‖ + ‖S k z₀ - 1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ m k + ‖S k z₀ - 1‖ := add_le_add_left hdiff _
  have hu_cauchy : CauchySeq fun n ↦ ∏ k ∈ Finset.range n, (u k : ℂ) := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsum_cauchy : CauchySeq fun n ↦ ∑ k ∈ Finset.range n, ‖(u k : ℂ) - 1‖ :=
      hu_summable.hasSum.tendsto_sum_nat.cauchySeq
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hsum_cauchy ε hε
    refine ⟨N, fun n hn l hl ↦ ?_⟩
    have hdist_le : ∀ {p q : ℕ}, N ≤ p → p ≤ q →
        dist (∏ k ∈ Finset.range p, (u k : ℂ)) (∏ k ∈ Finset.range q, (u k : ℂ)) < ε := by
      intro p q hp hpq
      rw [dist_comm, dist_eq_norm, ← Finset.prod_range_mul_prod_Ico _ hpq,
        show (∏ k ∈ Finset.range p, (u k : ℂ)) * (∏ k ∈ Finset.Ico p q, (u k : ℂ)) -
            ∏ k ∈ Finset.range p, (u k : ℂ) =
          (∏ k ∈ Finset.range p, (u k : ℂ)) * ((∏ k ∈ Finset.Ico p q, (u k : ℂ)) - 1) by ring,
        norm_mul, norm_prod, Finset.prod_eq_one fun _ _ ↦ Circle.norm_coe _, one_mul]
      calc ‖(∏ k ∈ Finset.Ico p q, (u k : ℂ)) - 1‖
          ≤ ∑ k ∈ Finset.Ico p q, ‖(u k : ℂ) - 1‖ :=
            norm_prod_sub_one_le_sum_norm_sub_one _ _ fun _ _ ↦ Circle.norm_coe _
        _ = dist (∑ k ∈ Finset.range q, ‖(u k : ℂ) - 1‖)
              (∑ k ∈ Finset.range p, ‖(u k : ℂ) - 1‖) := by
            rw [Real.dist_eq, ← Finset.sum_range_add_sum_Ico _ hpq, add_sub_cancel_left,
              abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
        _ < ε := hN q (hp.trans hpq) p hp
    rcases le_total n l with hnl | hln
    · exact hdist_le hn hnl
    · rw [dist_comm]; exact hdist_le hl hln
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  have hc_norm : ‖c‖ = 1 := by
    have hn_lim : Tendsto (fun n ↦ ‖∏ k ∈ Finset.range n, (u k : ℂ)‖) atTop (𝓝 ‖c‖) :=
      continuous_norm.continuousAt.tendsto.comp hc_lim
    have hconst : (fun n ↦ ‖∏ k ∈ Finset.range n, (u k : ℂ)‖) = fun _ ↦ (1 : ℝ) :=
      funext fun n ↦ by rw [norm_prod]; exact Finset.prod_eq_one fun _ _ ↦ Circle.norm_coe _
    rw [hconst] at hn_lim
    exact tendsto_nhds_unique hn_lim tendsto_const_nhds
  let u_lim : Circle := ⟨c, mem_sphere_zero_iff_norm.mpr hc_norm⟩
  refine isSingularInnerOnDisc_iff.mpr ⟨u_lim, μ_sum, hμ_sum_fin, hμ_sum_sing, fun z ↦ ?_⟩
  have hint_sum : Integrable (fun w : Circle ↦ ((w : ℂ) + z.1) / ((w : ℂ) - z.1)) μ_sum :=
    (continuous_herglotzKernel z.2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hH_lim : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (μ k).herglotzTransform z.1) atTop
      (𝓝 (μ_sum.herglotzTransform z.1)) := by
    have hhs := hasSum_integral_measure hint_sum
    simp_rw [← Measure.herglotzTransform_def] at hhs
    exact hhs.tendsto_sum_nat
  have hprod_lim : Tendsto (fun n ↦ ∏ k ∈ Finset.range n, S k z) atTop
      (𝓝 (singularInnerFunc u_lim μ_sum z.1)) := by
    have hrew : (fun n ↦ ∏ k ∈ Finset.range n, S k z) =
        fun n ↦ (∏ k ∈ Finset.range n, (u k : ℂ)) *
          exp (-(∑ k ∈ Finset.range n, (μ k).herglotzTransform z.1)) := by
      ext n
      simp_rw [hSk _ z, singularInnerFunc_def, Finset.prod_mul_distrib, ← Complex.exp_sum,
        Finset.sum_neg_distrib]
    rw [hrew, singularInnerFunc_def]
    exact hc_lim.mul (Complex.continuous_exp.continuousAt.tendsto.comp hH_lim.neg)
  exact tendsto_nhds_unique (hlim z) hprod_lim

end SingularInnerProducts

/-! ### 2. Nowhere-vanishing approximation on arclength-zero compact sets -/

section NonvanishingApproximation

/-- Every continuous function $\varphi \in BC(K)$ (`Complex.unitBallContinuousOn K`) on a compact
subset $K \subseteq S^1$ of one-dimensional Hausdorff (arclength) measure $0$ can be uniformly
approximated within any $\varepsilon > 0$ by a nowhere-vanishing function $\psi \in BC(K)$. -/
theorem exists_nonvanishing_approx_unitBallContinuousOn {K : Set ℂ} {φ : C(K, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hφ : φ ∈ unitBallContinuousOn K) (hε : 0 < ε) :
    ∃ ψ : C(K, ℂ), ψ ∈ unitBallContinuousOn K ∧ (∀ z : K, ψ z ≠ 0) ∧
      ∀ z : K, ‖ψ z - φ z‖ < ε := by
  classical
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  rcases isEmpty_or_nonempty K with _ | hK_ne
  · exact ⟨⟨fun z ↦ isEmptyElim z, continuous_iff_continuousAt.mpr fun z ↦ isEmptyElim z⟩,
      fun z ↦ isEmptyElim z, fun z ↦ isEmptyElim z, fun z ↦ isEmptyElim z⟩
  let η : ℝ := min (ε / 2) 1
  have hη_pos : 0 < η := lt_min (half_pos hε) zero_lt_one
  have hη_le_one : η ≤ 1 := min_le_right _ _
  have hη_le_half : η ≤ ε / 2 := min_le_left _ _
  obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous φ.continuous) (η / 2) (half_pos hη_pos)
  obtain ⟨M, V, hV_open, hV_disj, hV_cov, hV_diam⟩ :=
    exists_clopen_small_diam_partition hK_sub hK_comp hK_null hρ_pos
  let basePt : Fin M → K := fun i ↦ if h : (V i).Nonempty then h.some else hK_ne.some
  have hbasePt_mem : ∀ {i : Fin M}, (V i).Nonempty → basePt i ∈ V i := fun {i} hne ↦ by
    dsimp only [basePt]
    split_ifs
    exact hne.some_mem
  let val : Fin M → ℂ := fun i ↦ if φ (basePt i) = 0 then ((η / 4 : ℝ) : ℂ) else φ (basePt i)
  have hval_ne : ∀ i : Fin M, val i ≠ 0 := fun i ↦ by
    dsimp only [val]
    split_ifs with h0
    · exact Complex.ofReal_ne_zero.mpr (by positivity)
    · exact h0
  have hval_norm : ∀ i : Fin M, ‖val i‖ ≤ 1 := fun i ↦ by
    dsimp only [val]
    split_ifs with h0
    · rw [Complex.norm_of_nonneg (by positivity)]
      linarith
    · exact hφ (basePt i)
  have hval_close : ∀ i : Fin M, ‖val i - φ (basePt i)‖ < η / 2 := fun i ↦ by
    dsimp only [val]
    split_ifs with h0
    · rw [h0, sub_zero, Complex.norm_of_nonneg (by positivity)]
      linarith
    · rw [sub_self, norm_zero]
      exact half_pos hη_pos
  let idx : K → Fin M := fun z ↦ (hV_cov z).choose
  have hidx_mem : ∀ z : K, z ∈ V (idx z) := fun z ↦ (hV_cov z).choose_spec
  have hidx_eq : ∀ {z : K} {i : Fin M}, z ∈ V i → idx z = i := fun hzi ↦ by
    by_contra hne
    exact Set.disjoint_left.mp (hV_disj hne) (hidx_mem _) hzi
  let ψ_fun : K → ℂ := fun z ↦ val (idx z)
  have hψ_cont : Continuous ψ_fun := by
    rw [continuous_iff_continuousAt]
    intro z₀
    exact continuousAt_const.congr_of_eventuallyEq <|
      Filter.eventually_of_mem ((hV_open (idx z₀)).mem_nhds (hidx_mem z₀)) fun z hz ↦ by
        dsimp only [ψ_fun]
        rw [hidx_eq hz]
  refine ⟨⟨ψ_fun, hψ_cont⟩, fun z ↦ hval_norm (idx z), fun z ↦ hval_ne (idx z), fun z ↦ ?_⟩
  change ‖val (idx z) - φ z‖ < ε
  have hdist_z : dist (basePt (idx z)) z < ρ :=
    hV_diam (hbasePt_mem ⟨z, hidx_mem z⟩) (hidx_mem z)
  have hφ_close : ‖φ (basePt (idx z)) - φ z‖ < η / 2 := by
    simpa only [dist_eq_norm] using hρ hdist_z
  calc ‖val (idx z) - φ z‖
      ≤ ‖val (idx z) - φ (basePt (idx z))‖ + ‖φ (basePt (idx z)) - φ z‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < η / 2 + η / 2 := add_lt_add (hval_close (idx z)) hφ_close
    _ = η := add_halves η
    _ ≤ ε / 2 := hη_le_half
    _ < ε := half_lt_self hε

end NonvanishingApproximation

/-! ### 3. Cayley-transform target reduction and simultaneous circle approximation -/

section CayleyTargetsAndSimApprox

private lemma cayley_sub_one_ne_zero {w : ℂ} (hw : w.re ≤ 0) : w - 1 ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  simp only [sub_re, one_re, zero_re] at hre
  linarith

private lemma norm_cayley_le_one {w : ℂ} (hw : w.re ≤ 0) : ‖(w + 1) / (w - 1)‖ ≤ 1 := by
  have hne : w - 1 ≠ 0 := cayley_sub_one_ne_zero hw
  rw [norm_div, div_le_one (norm_pos_iff.mpr hne)]
  have hsq : ‖w + 1‖ ^ 2 ≤ ‖w - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im,
      sub_zero]
    nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma norm_cayley_eq_one {w : ℂ} (hw : w.re = 0) : ‖(w + 1) / (w - 1)‖ = 1 := by
  have hne : w - 1 ≠ 0 := cayley_sub_one_ne_zero hw.le
  rw [norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hne)]
  have hsq : ‖w + 1‖ ^ 2 = ‖w - 1‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply, add_re, one_re, add_im, one_im, add_zero, sub_re, sub_im,
      sub_zero, hw]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma cayley_ne_one {w : ℂ} (hw : w.re ≤ 0) : (w + 1) / (w - 1) ≠ 1 := fun h1 ↦ by
  have heq := (div_eq_one_iff_eq (cayley_sub_one_ne_zero hw)).mp h1
  have hre := congrArg Complex.re heq
  simp only [add_re, sub_re, one_re] at hre
  linarith

private lemma cayley_involutive {w : ℂ} (hw : w.re ≤ 0) :
    ((w + 1) / (w - 1) + 1) / ((w + 1) / (w - 1) - 1) = w := by
  have hne1 : w - 1 ≠ 0 := cayley_sub_one_ne_zero hw
  have hne2 : (w + 1) / (w - 1) - 1 ≠ 0 := sub_ne_zero.mpr (cayley_ne_one hw)
  have hnum : (w + 1) / (w - 1) + 1 = (2 * w) / (w - 1) := by field_simp [hne1]; ring
  have hden : (w + 1) / (w - 1) - 1 = 2 / (w - 1) := by field_simp [hne1]; ring
  rw [hnum, hden, div_div_div_cancel_right₀ hne1, mul_div_cancel_left₀ w two_ne_zero]

/-- Given compact $K \subseteq S^1$ with $\mu_H^1(K) = 0$, compact $L \subseteq B(0, 1)$, a
nowhere-vanishing boundary target $\varphi \in BC(K)$, a zero-free disc target
$f \in \mathcal{S}$ (`Complex.zeroFreeUnitBallHInfty`), and $\varepsilon > 0$, constructs Cayley
preimage targets $\varphi_0 \in BC(K)$ (preserving unimodularity pointwise) and
$f_0 \in \mathcal{B}$ together with $\delta > 0$ such that any $w \in \overline{B(0, 1)}$ within
$\delta$ of $\varphi_0(z)$ ($z \in K$) or $f_0(z)$ ($z \in L$) avoids $1$ and maps under
$w \mapsto \exp((w + 1) / (w - 1))$ within $\varepsilon$ of $\varphi(z)$ or $f(z)$. -/
theorem exists_cayley_approx_targets_of_zeroFree {K L : Set ℂ} {φ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ_mem : φ ∈ unitBallContinuousOn K) (hφ_ne : ∀ z : K, φ z ≠ 0)
    (hf : f ∈ zeroFreeUnitBallHInfty) (hε : 0 < ε) :
    ∃ (φ₀ : C(K, ℂ)) (f₀ : C(ball (0 : ℂ) 1, ℂ)) (δ : ℝ),
      φ₀ ∈ unitBallContinuousOn K ∧
      (∀ z : K, ‖φ z‖ = 1 → ‖φ₀ z‖ = 1) ∧
      f₀ ∈ unitBallHInfty ∧
      0 < δ ∧
      (∀ z : K, ∀ w ∈ closedBall (0 : ℂ) 1, ‖w - φ₀ z‖ < δ →
        w ≠ 1 ∧ ‖exp ((w + 1) / (w - 1)) - φ z‖ < ε) ∧
      ∀ z : L, ∀ w ∈ closedBall (0 : ℂ) 1, ‖w - f₀ ⟨z.1, hL_sub z.2⟩‖ < δ →
        w ≠ 1 ∧ ‖exp ((w + 1) / (w - 1)) - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL_comp
  obtain ⟨logφ, hlogφ_exp, hlogφ_re_le, hlogφ_re_eq⟩ :=
    exists_continuous_log_of_hausdorffMeasure_zero hK_sub hK_comp hK_null φ hφ_ne
  obtain ⟨logf, hlogf_diff, hlogf_re_le, hlogf_exp⟩ :=
    exists_holomorphic_log_of_mem_zeroFreeUnitBallHInfty hf
  let φ₀ : C(K, ℂ) :=
    ⟨fun z ↦ (logφ z + 1) / (logφ z - 1),
      (logφ.continuous.add continuous_const).div (logφ.continuous.sub continuous_const) fun z ↦
        cayley_sub_one_ne_zero (hlogφ_re_le z (hφ_mem z))⟩
  have hφ₀_mem : φ₀ ∈ unitBallContinuousOn K := fun z ↦
    norm_cayley_le_one (hlogφ_re_le z (hφ_mem z))
  have hφ₀_unit : ∀ z : K, ‖φ z‖ = 1 → ‖φ₀ z‖ = 1 := fun z hz ↦
    norm_cayley_eq_one (hlogφ_re_eq z hz)
  have hφ₀_ne1 : ∀ z : K, φ₀ z ≠ 1 := fun z ↦
    cayley_ne_one (hlogφ_re_le z (hφ_mem z))
  have hφ₀_inv : ∀ z : K, exp ((φ₀ z + 1) / (φ₀ z - 1)) = φ z := fun z ↦ by
    change exp (((logφ z + 1) / (logφ z - 1) + 1) / ((logφ z + 1) / (logφ z - 1) - 1)) = φ z
    rw [cayley_involutive (hlogφ_re_le z (hφ_mem z)), hlogφ_exp z]
  let f₀ : C(ball (0 : ℂ) 1, ℂ) :=
    ⟨fun z ↦ (logf z + 1) / (logf z - 1),
      (logf.continuous.add continuous_const).div (logf.continuous.sub continuous_const) fun z ↦
        cayley_sub_one_ne_zero (hlogf_re_le z)⟩
  have hf₀_mem : f₀ ∈ unitBallHInfty := by
    refine ⟨?_, fun z ↦ norm_cayley_le_one (hlogf_re_le z)⟩
    have hdiff : DifferentiableOn ℂ
        (fun z ↦ (discExtendZero logf z + 1) / (discExtendZero logf z - 1)) (ball (0 : ℂ) 1) :=
      (hlogf_diff.add (differentiableOn_const 1)).div
        (hlogf_diff.sub (differentiableOn_const 1)) fun z hz ↦ by
          rw [discExtendZero_of_mem logf hz]
          exact cayley_sub_one_ne_zero (hlogf_re_le ⟨z, hz⟩)
    refine hdiff.congr fun z hz ↦ ?_
    rw [discExtendZero_of_mem f₀ hz, discExtendZero_of_mem logf hz]
    rfl
  have hf₀_ne1 : ∀ z : ball (0 : ℂ) 1, f₀ z ≠ 1 := fun z ↦
    cayley_ne_one (hlogf_re_le z)
  have hf₀_inv : ∀ z : ball (0 : ℂ) 1, exp ((f₀ z + 1) / (f₀ z - 1)) = f z := fun z ↦ by
    change exp (((logf z + 1) / (logf z - 1) + 1) / ((logf z + 1) / (logf z - 1) - 1)) = f z
    rw [cayley_involutive (hlogf_re_le z), hlogf_exp z]
  let S_img : Set ℂ := Set.range φ₀ ∪ Set.range (fun z : L ↦ f₀ ⟨z.1, hL_sub z.2⟩)
  have hS_comp : IsCompact S_img :=
    (isCompact_range φ₀.continuous).union
      (isCompact_range (f₀.continuous.comp (continuous_subtype_val.subtype_mk _)))
  have hS_ne1 : ∀ y ∈ S_img, y ≠ 1 := by
    rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact hφ₀_ne1 z
    · exact hf₀_ne1 ⟨z.1, hL_sub z.2⟩
  have hS_cb : S_img ⊆ closedBall (0 : ℂ) 1 := by
    rintro y (⟨z, rfl⟩ | ⟨z, rfl⟩)
    · exact mem_closedBall_zero_iff.mpr (hφ₀_mem z)
    · exact mem_closedBall_zero_iff.mpr ((mem_unitBallHInfty_iff.mp hf₀_mem).2 _)
  have hex_δ₀ : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ y ∈ S_img, 2 * δ₀ ≤ ‖y - 1‖ := by
    rcases S_img.eq_empty_or_nonempty with hemp | hne
    · exact ⟨1, zero_lt_one, fun y hy ↦ False.elim (by rw [hemp] at hy; exact hy)⟩
    · obtain ⟨y_min, hy_min_mem, hy_min⟩ := hS_comp.exists_isMinOn hne
        (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn
      have hpos : 0 < ‖y_min - 1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hS_ne1 y_min hy_min_mem))
      refine ⟨‖y_min - 1‖ / 2, half_pos hpos, fun y hy ↦ ?_⟩
      have hle : ‖y_min - 1‖ ≤ ‖y - 1‖ := hy_min hy
      linarith
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hex_δ₀
  let A : Set ℂ := closedBall (0 : ℂ) 1 ∩ {w : ℂ | δ₀ ≤ ‖w - 1‖}
  have hA_comp : IsCompact A :=
    (isCompact_closedBall (0 : ℂ) 1).inter_right
      (isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const)))
  have hA_ne1 : ∀ w ∈ A, w ≠ 1 := fun w hw h1 ↦ by
    have hge : δ₀ ≤ ‖w - 1‖ := hw.2
    rw [h1, sub_self, norm_zero] at hge
    linarith
  let G : ℂ → ℂ := fun w ↦ exp ((w + 1) / (w - 1))
  have hG_cont : ContinuousOn G A :=
    ((continuousOn_id.add continuousOn_const).div (continuousOn_id.sub continuousOn_const)
      fun w hw ↦ sub_ne_zero.mpr (hA_ne1 w hw)).cexp
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.uniformContinuousOn_iff.mp
    (hA_comp.uniformContinuousOn_of_continuous hG_cont) ε hε
  let δ : ℝ := min δ₀ δ₁
  have hδ_pos : 0 < δ := lt_min hδ₀_pos hδ₁_pos
  have hstep : ∀ y ∈ S_img, ∀ w ∈ closedBall (0 : ℂ) 1, ‖w - y‖ < δ →
      w ≠ 1 ∧ ‖G w - G y‖ < ε := by
    intro y hy w hw_cb hwy
    have hyA : y ∈ A := ⟨hS_cb hy, by change δ₀ ≤ ‖y - 1‖; linarith [hδ₀ y hy]⟩
    have hwA : w ∈ A := by
      refine ⟨hw_cb, ?_⟩
      change δ₀ ≤ ‖w - 1‖
      have htri := norm_sub_norm_le (y - 1) (y - w)
      rw [show (y - 1) - (y - w) = w - 1 by ring, norm_sub_rev y w] at htri
      have hlt : ‖w - y‖ < δ₀ := hwy.trans_le (min_le_left _ _)
      linarith [hδ₀ y hy]
    refine ⟨hA_ne1 w hwA, ?_⟩
    have hdist : dist w y < δ₁ := by
      rw [dist_eq_norm]
      exact hwy.trans_le (min_le_right _ _)
    simpa only [dist_eq_norm] using hδ₁ w hwA y hyA hdist
  refine ⟨φ₀, f₀, δ, hφ₀_mem, hφ₀_unit, hf₀_mem, hδ_pos, fun z w hw_cb hlt ↦ ?_,
    fun z w hw_cb hlt ↦ ?_⟩
  · have h := hstep (φ₀ z) (Or.inl ⟨z, rfl⟩) w hw_cb hlt
    rwa [show G (φ₀ z) = φ z from hφ₀_inv z] at h
  · have h := hstep (f₀ ⟨z.1, hL_sub z.2⟩) (Or.inr ⟨z, rfl⟩) w hw_cb hlt
    rwa [show G (f₀ ⟨z.1, hL_sub z.2⟩) = f ⟨z.1, hL_sub z.2⟩ from hf₀_inv ⟨z.1, hL_sub z.2⟩] at h

/-- **Simultaneous approximation on $K \subseteq S^1$ and $L \subseteq B(0, 1)$ by singular inner
functions**: for every compact subset $K \subseteq S^1$ of one-dimensional Hausdorff measure $0$,
every compact subset $L \subseteq B(0, 1)$, every unimodular continuous function
$\varphi \in C(K, \mathbb{C})$ ($\|\varphi(z)\| = 1$ on $K$), every zero-free
$f \in \mathcal{S}$ (`Complex.zeroFreeUnitBallHInfty`), and every $\varepsilon > 0$, there exists a
singular inner function $S$ on $B(0, 1)$ that extends continuously to $B(0, 1) \cup K$ and
simultaneously approximates $\varphi$ within $\varepsilon$ on $K$ and $f$ within $\varepsilon$ on
$L$. -/
theorem exists_singularInner_simul_approx_circle {K L : Set ℂ} {φ : C(K, ℂ)}
    {f : C(ball (0 : ℂ) 1, ℂ)} {ε : ℝ}
    (hK_sub : K ⊆ sphere (0 : ℂ) 1) (hK_comp : IsCompact K) (hK_null : μH[1] K = 0)
    (hL_sub : L ⊆ ball (0 : ℂ) 1) (hL_comp : IsCompact L)
    (hφ : ∀ z : K, ‖φ z‖ = 1) (hf : f ∈ zeroFreeUnitBallHInfty) (hε : 0 < ε) :
    ∃ (S : C(ball (0 : ℂ) 1, ℂ)) (S_ext : ℂ → ℂ),
      IsSingularInnerOnDisc S ∧
      ContinuousOn S_ext (ball (0 : ℂ) 1 ∪ K) ∧
      (∀ z : ball (0 : ℂ) 1, S_ext z.1 = S z) ∧
      (∀ z : K, ‖S_ext z.1 - φ z‖ < ε) ∧
      ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  have hφ_mem : φ ∈ unitBallContinuousOn K := fun z ↦ (hφ z).le
  have hφ_ne : ∀ z : K, φ z ≠ 0 := fun z h0 ↦ by
    have hn := hφ z
    rw [h0, norm_zero] at hn
    exact zero_ne_one hn
  obtain ⟨φ₀, f₀, δ, _, hφ₀_unit, hf₀_mem, hδ_pos, hK_δ, hL_δ⟩ :=
    exists_cayley_approx_targets_of_zeroFree hK_sub hK_comp hK_null hL_sub hL_comp hφ_mem hφ_ne hf
      hε
  obtain ⟨B, hB, hB_K, hB_L⟩ := exists_finiteBlaschke_simul_approx_circle hK_sub hK_comp hK_null
    hL_sub hL_comp (fun z ↦ hφ₀_unit z (hφ z)) hf₀_mem hδ_pos
  let S : C(ball (0 : ℂ) 1, ℂ) := expCayleyFiniteBlaschke B hB
  let S_ext : ℂ → ℂ := fun z ↦ exp ((B z + 1) / (B z - 1))
  have hBK_cb : ∀ z : K, B z.1 ∈ closedBall (0 : ℂ) 1 := fun z ↦
    mem_closedBall_zero_iff.mpr (hB.norm_eq_one_of_mem_sphere (hK_sub z.2)).le
  have hBL_cb : ∀ z : L, B z.1 ∈ closedBall (0 : ℂ) 1 := fun z ↦
    mem_closedBall_zero_iff.mpr (hB.norm_lt_one_of_mem_ball (hL_sub z.2)).le
  have hB_cont_union : ContinuousOn B (ball (0 : ℂ) 1 ∪ K) :=
    hB.continuousOn_closedBall.mono
      (union_subset ball_subset_closedBall (hK_sub.trans sphere_subset_closedBall))
  have hB_ne1_union : ∀ z ∈ ball (0 : ℂ) 1 ∪ K, B z - 1 ≠ 0 := by
    rintro z (hz_ball | hz_K)
    · intro h0
      have hlt := hB.norm_lt_one_of_mem_ball hz_ball
      rw [sub_eq_zero.mp h0, norm_one] at hlt
      exact lt_irrefl _ hlt
    · exact sub_ne_zero.mpr (hK_δ ⟨z, hz_K⟩ (B z) (hBK_cb ⟨z, hz_K⟩) (hB_K ⟨z, hz_K⟩)).1
  refine ⟨S, S_ext, isSingularInnerOnDisc_exp_cayley_finiteBlaschke hB,
    ((hB_cont_union.add continuousOn_const).div (hB_cont_union.sub continuousOn_const)
      hB_ne1_union).cexp,
    fun _ ↦ rfl,
    fun z ↦ (hK_δ z (B z.1) (hBK_cb z) (hB_K z)).2,
    fun z ↦ (hL_δ z (B z.1) (hBL_cb z) (hB_L z)).2⟩

end CayleyTargetsAndSimApprox

/-! ### 4. Compiling counterexamples to unphased singular inner approximation
(`README.md#formalization-notes` #2) -/

section UnphasedCounterexamples

private lemma one_lt_norm_singularInnerFunc_one_zero_sub_neg_one (μ : Measure Circle) :
    1 < ‖singularInnerFunc 1 μ 0 - (-1 : ℂ)‖ := by
  rw [singularInnerFunc_def, Circle.coe_one, one_mul, Measure.herglotzTransform_zero]
  have hid : exp (-((μ.real univ : ℝ) : ℂ)) - (-1 : ℂ) =
      ((Real.exp (-μ.real univ) + 1 : ℝ) : ℂ) := by
    rw [sub_neg_eq_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_add,
      Complex.ofReal_one]
  rw [hid, Complex.norm_of_nonneg (by positivity)]
  linarith [Real.exp_pos (-μ.real univ)]

private lemma const_neg_one_mem_zeroFreeUnitBallHInfty :
    ContinuousMap.const (ball (0 : ℂ) 1) (-1 : ℂ) ∈ zeroFreeUnitBallHInfty := by
  refine ⟨⟨(differentiableOn_const (-1 : ℂ)).congr fun z hz ↦ ?_, fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
  · simp [hz]
  · simp
  · simp

/-- **Refutation of unphased simultaneous singular inner approximation on the circle
(`README.md#formalization-notes`
#2)**: restricting singular inner functions to the unphased form `Complex.singularInnerFunc 1 μ`
without a unimodular constant factor makes simultaneous approximation false, as witnessed by
$K = \{1\}$, $L = \{0\}$, $\varphi \equiv 1$, $f \equiv -1$, and $\varepsilon = 1$. -/
theorem not_sim_approx_sing_a_without_phase :
    ¬ ∀ (K L : Set ℂ) (φ : C(K, ℂ)) (f : C(ball (0 : ℂ) 1, ℂ)) (ε : ℝ)
      (hL_sub : L ⊆ ball (0 : ℂ) 1),
      K ⊆ sphere (0 : ℂ) 1 → IsCompact K → μH[1] K = 0 → IsCompact L →
      (∀ z : K, ‖φ z‖ = 1) → f ∈ zeroFreeUnitBallHInfty → 0 < ε →
      ∃ (S : C(ball (0 : ℂ) 1, ℂ)) (S_ext : ℂ → ℂ) (μ : Measure Circle),
        IsFiniteMeasure μ ∧ μ ⟂ₘ TauCeti.circleDensityMeasure 1 ∧
        (∀ z : ball (0 : ℂ) 1, S z = singularInnerFunc 1 μ z.1) ∧
        ContinuousOn S_ext (ball (0 : ℂ) 1 ∪ K) ∧
        (∀ z : ball (0 : ℂ) 1, S_ext z.1 = S z) ∧
        (∀ z : K, ‖S_ext z.1 - φ z‖ < ε) ∧
        ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  intro hall
  have hK_sub : ({(1 : ℂ)} : Set ℂ) ⊆ sphere (0 : ℂ) 1 := singleton_subset_iff.mpr (by simp)
  have hK_null : μH[1] ({(1 : ℂ)} : Set ℂ) = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    exact measure_singleton (1 : ℂ)
  have hL_sub : ({(0 : ℂ)} : Set ℂ) ⊆ ball (0 : ℂ) 1 :=
    singleton_subset_iff.mpr (mem_ball_self zero_lt_one)
  let φ : C(↥({(1 : ℂ)} : Set ℂ), ℂ) := ContinuousMap.const _ (1 : ℂ)
  let f : C(ball (0 : ℂ) 1, ℂ) := ContinuousMap.const _ (-1 : ℂ)
  obtain ⟨S, _, μ, _, _, hS_eq, _, _, _, hL_approx⟩ :=
    hall {(1 : ℂ)} {(0 : ℂ)} φ f 1 hL_sub hK_sub isCompact_singleton hK_null isCompact_singleton
      (fun _ ↦ by simp [φ]) const_neg_one_mem_zeroFreeUnitBallHInfty zero_lt_one
  have h0 := hL_approx ⟨0, mem_singleton 0⟩
  rw [hS_eq ⟨0, hL_sub (mem_singleton 0)⟩] at h0
  exact not_lt.mpr h0.le (one_lt_norm_singularInnerFunc_one_zero_sub_neg_one μ)

/-- **Refutation of unphased radial simultaneous singular inner approximation
(`README.md#formalization-notes` #2)**:
restricting singular inner functions to the unphased form `Complex.singularInnerFunc 1 μ` without a
unimodular constant factor makes radial simultaneous approximation false, as witnessed by
$K = \{1\}$, $L = \{0\}$, $\varphi \equiv 1$, $f \equiv -1$, and $\varepsilon = 1$. -/
theorem not_sim_approx_sing_b_without_phase :
    ¬ ∀ (K L : Set ℂ) (φ : C(K, ℂ)) (f : C(ball (0 : ℂ) 1, ℂ)) (ε : ℝ)
      (hL_sub : L ⊆ ball (0 : ℂ) 1),
      K ⊆ sphere (0 : ℂ) 1 → IsCompact K → μH[1] K = 0 → IsCompact L →
      φ ∈ unitBallContinuousOn K → f ∈ zeroFreeUnitBallHInfty → 0 < ε →
      ∃ r₀ ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioo r₀ 1,
        ∃ (S : C(ball (0 : ℂ) 1, ℂ)) (μ : Measure Circle),
          IsFiniteMeasure μ ∧ μ ⟂ₘ TauCeti.circleDensityMeasure 1 ∧
          (∀ z : ball (0 : ℂ) 1, S z = singularInnerFunc 1 μ z.1) ∧
          (∀ z : K, ‖discExtendZero S ((r : ℂ) * z.1) - φ z‖ < ε) ∧
          ∀ z : L, ‖S ⟨z.1, hL_sub z.2⟩ - f ⟨z.1, hL_sub z.2⟩‖ < ε := by
  intro hall
  have hK_sub : ({(1 : ℂ)} : Set ℂ) ⊆ sphere (0 : ℂ) 1 := singleton_subset_iff.mpr (by simp)
  have hK_null : μH[1] ({(1 : ℂ)} : Set ℂ) = 0 := by
    have := Measure.nullSingletonClass_hausdorff ℂ zero_lt_one
    exact measure_singleton (1 : ℂ)
  have hL_sub : ({(0 : ℂ)} : Set ℂ) ⊆ ball (0 : ℂ) 1 :=
    singleton_subset_iff.mpr (mem_ball_self zero_lt_one)
  let φ : C(↥({(1 : ℂ)} : Set ℂ), ℂ) := ContinuousMap.const _ (1 : ℂ)
  let f : C(ball (0 : ℂ) 1, ℂ) := ContinuousMap.const _ (-1 : ℂ)
  obtain ⟨r₀, hr₀, hr_all⟩ :=
    hall {(1 : ℂ)} {(0 : ℂ)} φ f 1 hL_sub hK_sub isCompact_singleton hK_null isCompact_singleton
      (fun _ ↦ by simp [φ]) const_neg_one_mem_zeroFreeUnitBallHInfty zero_lt_one
  obtain ⟨S, μ, _, _, hS_eq, _, hL_approx⟩ :=
    hr_all ((r₀ + 1) / 2) ⟨by linarith [hr₀.2], by linarith [hr₀.2]⟩
  have h0 := hL_approx ⟨0, mem_singleton 0⟩
  rw [hS_eq ⟨0, hL_sub (mem_singleton 0)⟩] at h0
  exact not_lt.mpr h0.le (one_lt_norm_singularInnerFunc_one_zero_sub_neg_one μ)

end UnphasedCounterexamples

end Papers.arxiv_2511_06543
