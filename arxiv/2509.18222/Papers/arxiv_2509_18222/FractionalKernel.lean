module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasily E. Tarasov, "Predator-prey models
   with memory and kicks: Exact solution and discrete maps with memory", arXiv:2509.18222 (v1),
   https://arxiv.org/abs/2509.18222, DOI: https://doi.org/10.1002/mma.7510. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Measure.Sum

import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Power-Law Memory Kernels, Impulsive Fractional Integrals, and Discrete Volterra Sums

Develops the shared analytical ingredients for the kicked predator–prey models with power-law
memory of Vasily E. Tarasov (`arXiv:2509.18222v1`):

- the discrete memory kernel $\mathcal{V}_\alpha(z) = (z + 1)^{\alpha - 1} - z^{\alpha - 1}$ and
  its sign, evaluation at $\alpha = 1$, and limiting behavior as $\alpha \to 1^-$;
- the power-law memory weight $M_\alpha(t, \tau) = \frac{(t - \tau)^{-\alpha}}{\Gamma(1 - \alpha)}$
  and its identification with the left-sided Caputo fractional derivative
  `MeasureTheory.caputoDeriv`;
- the periodic Dirac kick measure `kickMeasure` representing
  $\sum_{k=1}^\infty \delta(\tau/T - k)\,d\tau$, its exact sifting identity on $(0, t)$, and
  Riemann–Liouville fractional integrals of kicked impulses;
- evaluation of Riemann–Liouville fractional integrals and derivatives for constant drifts and
  finite linear combinations of shifted singular impulse kernels
  `(Ioi 0).indicator (fun _ ↦ 1) (s - kT) * (s - kT)^{\alpha - 1}`, establishing both the exact
  inter-kick jump and annihilation of the Riemann–Liouville fractional derivative on open
  inter-kick intervals, together with left-limit convergence at kick times;
- the discrete Volterra step-difference identity reducing cumulative fractional sums to
  memory-kernel recurrences.

## Main declarations

- `Papers.arxiv_2509_18222.memoryKernel`, `Papers.arxiv_2509_18222.memoryKernel_def`,
  `Papers.arxiv_2509_18222.memoryKernel_one`,
  `Papers.arxiv_2509_18222.tendsto_memoryKernel_nhdsLT_one`,
  `Papers.arxiv_2509_18222.tendsto_memoryKernel_add_one_nhdsLT_one`,
  `Papers.arxiv_2509_18222.one_add_sum_memoryKernel`: discrete memory kernel
  $\mathcal{V}_\alpha(z)$, its telescoping identity, and its memoryless limit as $\alpha \to 1^-$.
- `Papers.arxiv_2509_18222.powerLawMemoryWeight`,
  `Papers.arxiv_2509_18222.integral_powerLawMemoryWeight_mul_deriv_eq_caputoDeriv`: power-law
  memory kernel representation of the Caputo fractional derivative.
- `Papers.arxiv_2509_18222.kickMeasure`,
  `Papers.arxiv_2509_18222.setIntegral_dirac_kick_of_mem`,
  `Papers.arxiv_2509_18222.integral_Ioo_kickMeasure`,
  `Papers.arxiv_2509_18222.integral_Ioc_kickMeasure`,
  `Papers.arxiv_2509_18222.riemannLiouvilleKickIntegral`,
  `Papers.arxiv_2509_18222.riemannLiouvilleKickIntegral_eq_sum`: periodic Dirac kick measure,
  sifting identity, and Riemann–Liouville fractional kick integral.
- `Papers.arxiv_2509_18222.shiftedImpulseKernel`,
  `Papers.arxiv_2509_18222.rlIntegral_one_sub_shiftedImpulseKernel_of_le`,
  `Papers.arxiv_2509_18222.rlIntegral_one_sub_shiftedImpulseKernel_of_gt`,
  `Papers.arxiv_2509_18222.rlDeriv_shiftedImpulseKernel_of_gt`,
  `Papers.arxiv_2509_18222.rlIntegral_one_sub_drift_add_impulses`,
  `Papers.arxiv_2509_18222.rlDeriv_drift_add_impulses`,
  `Papers.arxiv_2509_18222.tendsto_drift_add_impulses_nhdsLT`: fractional integral jump,
  inter-kick derivative evaluation, and kick-time left limits.
- `Papers.arxiv_2509_18222.volterraSum_succ_sub`: step-difference decomposition for discrete
  Volterra sums.

## Source correspondence

* `Lotka-Volterra_ArXiV_.tex` (`arXiv:2509.18222v1`):
  - Equation (9) and kick sifting (Eqs. (7)–(11),
    Eqs. (34)–(37), Eqs. (56)–(59)):
    `kickMeasure`, `setIntegral_dirac_kick_of_mem`, `integral_Ioo_kickMeasure`,
    `integral_Ioc_kickMeasure`, `riemannLiouvilleKickIntegral`,
    `riemannLiouvilleKickIntegral_eq_sum`.
  - Equations (25), (26), (29):
    `powerLawMemoryWeight`, `integral_powerLawMemoryWeight_mul_deriv_eq_caputoDeriv`.
  - Equations (30), (31), (32), and power rule (line 429):
    `rlIntegral_const_zero`, `caputoDeriv_const_add_rpow`, `rlIntegral_caputoDeriv_zero`.
  - Impulse-response kernel `(t - kT)^{\alpha - 1} \theta(t - kT)` in Eq. (36) and
    Eq. (58): `shiftedImpulseKernel`,
    `rlIntegral_one_sub_shiftedImpulseKernel_of_le`,
    `rlIntegral_one_sub_shiftedImpulseKernel_of_gt`, `rlDeriv_shiftedImpulseKernel_of_gt`,
    `rlIntegral_one_sub_drift_add_impulses`, `rlDeriv_drift_add_impulses`,
    `tendsto_drift_add_impulses_nhdsLT`.
  - Memory difference function `\mathcal{V}_\alpha(z)` (lines 489, 637) and step subtraction
    (Eqs. (41)–(45), Eqs. (60)–(64)):
    `memoryKernel`, `memoryKernel_one`, `tendsto_memoryKernel_nhdsLT_one`,
    `tendsto_memoryKernel_add_one_nhdsLT_one`, `one_add_sum_memoryKernel`, `volterraSum_succ_sub`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

namespace Papers.arxiv_2509_18222

/-! ### Discrete Memory Difference Kernel $\mathcal{V}_\alpha(z)$ -/

/-- The discrete power-law memory difference kernel
$\mathcal{V}_\alpha(z) = (z + 1)^{\alpha - 1} - z^{\alpha - 1}$ for $\alpha \in \mathbb{R}$ and
$z > 0$. -/
@[nolint defsWithUnderscore]
noncomputable def memoryKernel (α z : ℝ) : ℝ :=
  (z + 1) ^ (α - 1) - z ^ (α - 1)

/-- Definitional unfolding of `memoryKernel`. -/
lemma memoryKernel_def (α z : ℝ) :
    memoryKernel α z = (z + 1) ^ (α - 1) - z ^ (α - 1) := by
  unfold memoryKernel; rfl

/-- At the memoryless order $\alpha = 1$, $\mathcal{V}_1(z) = 0$ identically. -/
@[simp, grind =] theorem memoryKernel_one (z : ℝ) :
    memoryKernel 1 z = 0 := by
  simp [memoryKernel_def]

/-- Shifted-index identity $\mathcal{V}_{\alpha + 1}(z) = (z + 1)^\alpha - z^\alpha$. -/
theorem memoryKernel_add_one (α z : ℝ) :
    memoryKernel (α + 1) z = (z + 1) ^ α - z ^ α := by
  simp [memoryKernel_def]

/-- For $\alpha < 1$ and $z > 0$, the memory kernel $\mathcal{V}_\alpha(z)$ is strictly
negative. -/
theorem memoryKernel_neg_of_lt_one {α z : ℝ} (hα : α < 1) (hz : 0 < z) :
    memoryKernel α z < 0 := by
  rw [memoryKernel_def, sub_neg]
  have hz1 : 0 < z + 1 := by linarith
  have h1 : (z + 1) ^ (α - 1) = ((z + 1)⁻¹) ^ (1 - α) := by
    rw [Real.inv_rpow hz1.le, ← Real.rpow_neg hz1.le, neg_sub]
  have h2 : z ^ (α - 1) = (z⁻¹) ^ (1 - α) := by
    rw [Real.inv_rpow hz.le, ← Real.rpow_neg hz.le, neg_sub]
  rw [h1, h2]
  exact Real.rpow_lt_rpow (by positivity) (inv_strictAnti₀ hz (by linarith)) (by linarith)

/-- For $\alpha > 1$ and $z > 0$, the memory kernel $\mathcal{V}_\alpha(z)$ is strictly
positive. -/
theorem memoryKernel_pos_of_one_lt {α z : ℝ} (hα : 1 < α) (hz : 0 < z) :
    0 < memoryKernel α z := by
  rw [memoryKernel_def, sub_pos]
  exact Real.rpow_lt_rpow hz.le (by linarith) (by linarith)

/-- In the memoryless limit $\alpha \to 1^-$, $\mathcal{V}_\alpha(z) \to 0$ for every $z > 0$. -/
theorem tendsto_memoryKernel_nhdsLT_one {z : ℝ} (hz : 0 < z) :
    Tendsto (fun α ↦ memoryKernel α z) (𝓝[<] (1 : ℝ)) (𝓝 0) := by
  have h1 : Tendsto (fun α : ℝ ↦ (z + 1) ^ (α - 1)) (𝓝[<] (1 : ℝ))
      (𝓝 ((z + 1) ^ ((1 : ℝ) - 1))) :=
    ((Real.continuousAt_const_rpow (by linarith : z + 1 ≠ 0)).comp
      (continuousAt_id.sub continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun α : ℝ ↦ z ^ (α - 1)) (𝓝[<] (1 : ℝ)) (𝓝 (z ^ ((1 : ℝ) - 1))) :=
    ((Real.continuousAt_const_rpow hz.ne').comp
      (continuousAt_id.sub continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  simpa [memoryKernel_def] using h1.sub h2

/-- In the memoryless limit $\alpha \to 1^-$, $\mathcal{V}_{\alpha + 1}(z) \to 1$ for every
$z > 0$. -/
theorem tendsto_memoryKernel_add_one_nhdsLT_one {z : ℝ} (hz : 0 < z) :
    Tendsto (fun α ↦ memoryKernel (α + 1) z) (𝓝[<] (1 : ℝ)) (𝓝 1) := by
  have h1 : Tendsto (fun α : ℝ ↦ (z + 1) ^ α) (𝓝[<] (1 : ℝ)) (𝓝 ((z + 1) ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow (by linarith : z + 1 ≠ 0)).tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun α : ℝ ↦ z ^ α) (𝓝[<] (1 : ℝ)) (𝓝 (z ^ (1 : ℝ))) :=
    (Real.continuousAt_const_rpow hz.ne').tendsto.mono_left nhdsWithin_le_nhds
  have hsub := h1.sub h2
  simp only [Real.rpow_one] at hsub
  simpa [memoryKernel_add_one] using hsub

/-! ### Power-Law Memory Weight and Caputo–Volterra Identities -/

/-- The power-law fading memory weight
$M_\alpha(t, \tau) = \frac{1}{\Gamma(1 - \alpha)} (t - \tau)^{-\alpha}$. -/
@[nolint defsWithUnderscore]
noncomputable def powerLawMemoryWeight (α t τ : ℝ) : ℝ :=
  (t - τ) ^ (-α) / Real.Gamma (1 - α)

/-- Definitional unfolding of `powerLawMemoryWeight`. -/
lemma powerLawMemoryWeight_def (α t τ : ℝ) :
    powerLawMemoryWeight α t τ = (t - τ) ^ (-α) / Real.Gamma (1 - α) := by
  unfold powerLawMemoryWeight; rfl

/-- Integrating `deriv f` against the power-law memory weight $M_\alpha(t, \tau)$ on $(a, t)$
equals the left-sided Caputo fractional derivative `MeasureTheory.caputoDeriv α a f t`. -/
theorem integral_powerLawMemoryWeight_mul_deriv_eq_caputoDeriv (α a t : ℝ) (f : ℝ → ℝ) :
    (∫ τ in Ioo a t, powerLawMemoryWeight α t τ * deriv f τ) = caputoDeriv α a f t := by
  rw [caputoDeriv_def, riemannLiouvilleIntegral_def]
  refine setIntegral_congr_fun measurableSet_Ioo fun τ _ ↦ ?_
  rw [powerLawMemoryWeight_def, smul_eq_mul, show (1 - α) - 1 = -α by ring]

/-- Left-sided Riemann–Liouville fractional integral of a constant $c \in \mathbb{R}$ anchored at
$0$: $(I_{0^+}^\alpha c)(t) = \frac{c}{\Gamma(\alpha + 1)} t^\alpha$ for $\alpha > 0$ and
$t \ge 0$. -/
theorem rlIntegral_const_zero {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) (c : ℝ) :
    riemannLiouvilleIntegral α 0 (fun _ ↦ c) t = c * t ^ α / Real.Gamma (α + 1) := by
  rw [riemannLiouvilleIntegral_const hα ht c, sub_zero, smul_eq_mul]
  ring

/-- Left-sided Caputo fractional derivative of $s \mapsto c_0 + \frac{c_1}{\Gamma(\alpha + 1)}
s^\alpha$ anchored at $0$ equals $c_1$ for $0 < \alpha < 1$ and $t > 0$. -/
theorem caputoDeriv_const_add_rpow {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : 0 < t)
    (c₀ c₁ : ℝ) :
    caputoDeriv α 0 (fun s ↦ c₀ + c₁ * s ^ α / Real.Gamma (α + 1)) t = c₁ := by
  have hGα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
  have hGα1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [caputoDeriv_def]
  have hcongr : riemannLiouvilleIntegral (1 - α) 0
      (deriv fun s : ℝ ↦ c₀ + c₁ * s ^ α / Real.Gamma (α + 1)) t =
      riemannLiouvilleIntegral (1 - α) 0
        ((c₁ * α / Real.Gamma (α + 1)) • fun s : ℝ ↦ (s - 0) ^ (α - 1)) t := by
    refine riemannLiouvilleIntegral_congr fun s hs ↦ ?_
    have hd : HasDerivAt (fun u : ℝ ↦ c₀ + c₁ * u ^ α / Real.Gamma (α + 1))
        (0 + c₁ * (1 * α * s ^ (α - 1)) / Real.Gamma (α + 1)) s :=
      (hasDerivAt_const s c₀).add
        (((hasDerivAt_id' s).rpow_const (Or.inl hs.1.ne') |>.const_mul c₁).div_const _)
    rw [hd.deriv]
    simp only [Pi.smul_apply, sub_zero, smul_eq_mul]
    ring
  rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
    riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht,
    show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
    show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one,
    Real.Gamma_add_one hα0.ne']
  field_simp [hα0.ne', hGα, hGα1]

/-- Caputo–Volterra inversion anchored at $0$: for $0 < \alpha < 1$, $f \in C^1([0, b])$, and
$t \in [0, b]$, $(I_{0^+}^\alpha ({}^C D_{0^+}^\alpha f))(t) = f(t) - f(0)$. -/
theorem rlIntegral_caputoDeriv_zero {α b t : ℝ} {f : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hf : ContDiffOn ℝ 1 f (Icc 0 b)) (ht : t ∈ Icc 0 b) :
    riemannLiouvilleIntegral α 0 (caputoDeriv α 0 f) t = f t - f 0 :=
  riemannLiouvilleIntegral_caputoDeriv hα0 hα1 hf ht

/-! ### Shifted Singular Impulse Response Kernel -/

/-- The causal shifted impulse response kernel
$K_{k,T,\alpha}(s) = \theta(s - kT)(s - kT)^{\alpha - 1}$ activated strictly after kick time
$kT$, where $\theta = \mathbf{1}_{(0, \infty)}$ is `Set.indicator (Ioi (0 : ℝ)) (fun _ ↦ 1)`. -/
@[nolint defsWithUnderscore]
noncomputable def shiftedImpulseKernel (k : ℕ) (T α s : ℝ) : ℝ :=
  (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (s - k * T) * (s - k * T) ^ (α - 1)

/-- Definitional unfolding of `shiftedImpulseKernel`. -/
lemma shiftedImpulseKernel_def (k : ℕ) (T α s : ℝ) :
    shiftedImpulseKernel k T α s =
      (Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (s - k * T) * (s - k * T) ^ (α - 1) := by
  unfold shiftedImpulseKernel; rfl

/-- Up to and including kick time $kT$, the causal impulse kernel vanishes identically. -/
theorem shiftedImpulseKernel_of_le {k : ℕ} {T α s : ℝ} (hs : s ≤ k * T) :
    shiftedImpulseKernel k T α s = 0 := by
  rw [shiftedImpulseKernel_def, indicator_of_notMem (by simp [hs]), zero_mul]

/-- Before kick time $kT$, the causal impulse kernel vanishes identically. -/
theorem shiftedImpulseKernel_of_lt {k : ℕ} {T α s : ℝ} (hs : s < k * T) :
    shiftedImpulseKernel k T α s = 0 :=
  shiftedImpulseKernel_of_le hs.le

/-- After kick time $kT$, the causal impulse kernel reduces to $(s - kT)^{\alpha - 1}$. -/
theorem shiftedImpulseKernel_of_gt {k : ℕ} {T α s : ℝ} (hs : k * T < s) :
    shiftedImpulseKernel k T α s = (s - k * T) ^ (α - 1) := by
  rw [shiftedImpulseKernel_def, indicator_of_mem (by simp [hs]), one_mul]

/-- Up to kick time $t \le kT$, the $(1 - \alpha)$-order Riemann–Liouville fractional integral
of `shiftedImpulseKernel k T α` vanishes identically. -/
theorem rlIntegral_one_sub_shiftedImpulseKernel_of_le {k : ℕ} {T α t : ℝ} (ht : t ≤ k * T) :
    riemannLiouvilleIntegral (1 - α) 0 (shiftedImpulseKernel k T α) t = 0 := by
  have hcongr : riemannLiouvilleIntegral (1 - α) 0 (shiftedImpulseKernel k T α) t =
      riemannLiouvilleIntegral (1 - α) 0 (0 : ℝ → ℝ) t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ shiftedImpulseKernel_of_lt (hs.2.trans_le ht)
  rw [hcongr, riemannLiouvilleIntegral_zero]

/-- After kick time $t > kT$ (with $k \ge 1$, $T > 0$, $0 < \alpha < 1$), the $(1 - \alpha)$-order
Riemann–Liouville fractional integral of `shiftedImpulseKernel k T α` equals $\Gamma(\alpha)$,
recording the Dirac-impulse jump at $s = kT$. -/
theorem rlIntegral_one_sub_shiftedImpulseKernel_of_gt {k : ℕ} {T α t : ℝ}
    (hk : 1 ≤ k) (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (ht : k * T < t) :
    riemannLiouvilleIntegral (1 - α) 0 (shiftedImpulseKernel k T α) t = Real.Gamma α := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkT_pos : 0 < (k : ℝ) * T := mul_pos hk_pos hT
  have hsplit : riemannLiouvilleIntegral (1 - α) 0 (shiftedImpulseKernel k T α) t =
      riemannLiouvilleIntegral (1 - α) ((k : ℝ) * T) (fun s ↦ (s - k * T) ^ (α - 1)) t := by
    rw [riemannLiouvilleIntegral_def, riemannLiouvilleIntegral_def,
      ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    refine integral_congr_ae ?_
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (k : ℝ) * T := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs_ne
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hnot : s ∉ Ioo ((k : ℝ) * T) t := fun h ↦ hlt.not_gt h.1
      by_cases hs0 : s ∈ Ioo 0 t
      · simp [indicator_of_mem hs0, indicator_of_notMem hnot, shiftedImpulseKernel_of_lt hlt]
      · simp [indicator_of_notMem hs0, indicator_of_notMem hnot]
    · by_cases hst : s < t
      · have hm1 : s ∈ Ioo 0 t := ⟨hkT_pos.trans hgt, hst⟩
        have hm2 : s ∈ Ioo ((k : ℝ) * T) t := ⟨hgt, hst⟩
        simp [indicator_of_mem hm1, indicator_of_mem hm2, shiftedImpulseKernel_of_gt hgt]
      · have hn1 : s ∉ Ioo 0 t := fun h ↦ hst h.2
        have hn2 : s ∉ Ioo ((k : ℝ) * T) t := fun h ↦ hst h.2
        simp [indicator_of_notMem hn1, indicator_of_notMem hn2]
  rw [hsplit, riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht,
    show α - 1 + 1 = α by ring, show 1 - α + (α - 1) + 1 = 1 by ring,
    show 1 - α + (α - 1) = 0 by ring, Real.Gamma_one, div_one, Real.rpow_zero, mul_one]

/-- Integrability of `shiftedImpulseKernel k T α` for the order `1 - α` Riemann–Liouville
fractional integral at every `t ∈ ℝ`. -/
theorem riemannLiouvilleIntegrable_one_sub_shiftedImpulseKernel {k : ℕ} {T α t : ℝ}
    (hk : 1 ≤ k) (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) :
    RiemannLiouvilleIntegrable (1 - α) 0 (shiftedImpulseKernel k T α) t := by
  rcases le_or_gt t ((k : ℝ) * T) with ht | ht
  · rw [riemannLiouvilleIntegrable_iff]
    refine (integrableOn_zero (μ := volume) (s := Ioo 0 t)).congr_fun (fun s hs ↦ ?_)
      measurableSet_Ioo
    simp [shiftedImpulseKernel_of_lt (hs.2.trans_le ht)]
  · have hbase := MeasureTheory.riemannLiouvilleIntegrable_sub_rpow
      (α := 1 - α) (β := α - 1) (by linarith) (by linarith) ((k : ℝ) * T) t
    rw [riemannLiouvilleIntegrable_iff, ← integrable_indicator_iff measurableSet_Ioo] at hbase ⊢
    have hkT_pos : 0 < (k : ℝ) * T := mul_pos (Nat.cast_pos.mpr (by omega)) hT
    refine hbase.congr ?_
    have hne : ∀ᵐ s ∂(volume : Measure ℝ), s ≠ (k : ℝ) * T := by rw [ae_iff]; simp
    filter_upwards [hne] with s hs_ne
    rcases lt_or_gt_of_ne hs_ne with hlt | hgt
    · have hnot : s ∉ Ioo ((k : ℝ) * T) t := fun h ↦ hlt.not_gt h.1
      by_cases hs0 : s ∈ Ioo 0 t
      · simp [indicator_of_mem hs0, indicator_of_notMem hnot, shiftedImpulseKernel_of_lt hlt]
      · simp [indicator_of_notMem hs0, indicator_of_notMem hnot]
    · by_cases hst : s < t
      · have hm1 : s ∈ Ioo 0 t := ⟨hkT_pos.trans hgt, hst⟩
        have hm2 : s ∈ Ioo ((k : ℝ) * T) t := ⟨hgt, hst⟩
        simp [indicator_of_mem hm1, indicator_of_mem hm2, shiftedImpulseKernel_of_gt hgt]
      · have hn1 : s ∉ Ioo 0 t := fun h ↦ hst h.2
        have hn2 : s ∉ Ioo ((k : ℝ) * T) t := fun h ↦ hst h.2
        simp [indicator_of_notMem hn1, indicator_of_notMem hn2]

/-- On every open inter-kick interval $(kT, \infty)$ ($k \ge 1$, $T > 0$, $0 < \alpha < 1$), the
left-sided Riemann–Liouville fractional derivative of order $\alpha$ annihilates the causal
impulse response `shiftedImpulseKernel k T α`. -/
theorem rlDeriv_shiftedImpulseKernel_of_gt {k : ℕ} {T α t : ℝ}
    (hk : 1 ≤ k) (hT : 0 < T) (hα0 : 0 < α) (hα1 : α < 1) (ht : k * T < t) :
    riemannLiouvilleDeriv α 0 (shiftedImpulseKernel k T α) t = 0 := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) 0 (shiftedImpulseKernel k T α) =ᶠ[𝓝 t]
      fun _ ↦ Real.Gamma α := by
    filter_upwards [Ioi_mem_nhds ht] with y hy
    exact rlIntegral_one_sub_shiftedImpulseKernel_of_gt hk hT hα0 hα1 (mem_Ioi.mp hy)
  exact ((hasDerivAt_const t (Real.Gamma α)).congr_of_eventuallyEq hev).deriv

/-! ### Periodic Dirac Kick Measure and Fractional Sifting -/

/-- The scaled periodic Dirac kick measure
$\mu_T = T \sum_{k=1}^\infty \delta_{kT}$ representing the formal Dirac comb
$\sum_{k=1}^\infty \delta(\tau / T - k)\,d\tau$ on $(0, \infty)$. -/
@[nolint defsWithUnderscore]
noncomputable def kickMeasure (T : ℝ) : Measure ℝ :=
  Measure.sum fun k : ℕ ↦ (ENNReal.ofReal T) • Measure.dirac (((k + 1 : ℕ) : ℝ) * T)

/-- Definitional unfolding of `kickMeasure`. -/
lemma kickMeasure_def (T : ℝ) :
    kickMeasure T =
      Measure.sum fun k : ℕ ↦ (ENNReal.ofReal T) • Measure.dirac (((k + 1 : ℕ) : ℝ) * T) := by
  unfold kickMeasure; rfl

/-- Single-kick Dirac sifting identity (Eq. (9)): for $k \ge 1$, $T > 0$, and
$kT < t$, integrating $f$ over $(0, t)$ against $T \delta_{kT}$ yields $T f(kT)$. -/
theorem setIntegral_dirac_kick_of_mem {k : ℕ} {T t : ℝ} (hk : 1 ≤ k) (hT : 0 < T)
    (ht : (k : ℝ) * T < t) (f : ℝ → ℝ) :
    (∫ τ in Ioo 0 t, f τ ∂((ENNReal.ofReal T) • Measure.dirac ((k : ℝ) * T))) =
      T * f ((k : ℝ) * T) := by
  have hkT_pos : 0 < (k : ℝ) * T := mul_pos (Nat.cast_pos.mpr (by omega)) hT
  rw [Measure.restrict_smul, integral_smul_measure, setIntegral_dirac,
    ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hkT_pos, ht⟩ h),
    ENNReal.toReal_ofReal hT.le, smul_eq_mul]

/-- Integrating $f$ over $(0, t)$ against `kickMeasure T` when $nT < t \le (n+1)T$ sifts
the first $n$ kick values $T \sum_{k=1}^n f(kT)$. -/
theorem integral_Ioo_kickMeasure {T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t ≤ ((n + 1 : ℕ) : ℝ) * T) (f : ℝ → ℝ) :
    (∫ τ in Ioo 0 t, f τ ∂(kickMeasure T)) = T * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) * T) := by
  rw [kickMeasure_def, ← integral_indicator measurableSet_Ioo,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have htsum : (∑' k : ℕ, (ENNReal.ofReal T).toReal •
        (Ioo 0 t).indicator f (((k + 1 : ℕ) : ℝ) * T)) =
      ∑ k ∈ Finset.range n, T * f (((k + 1 : ℕ) : ℝ) * T) := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) * T := mul_pos (Nat.cast_pos.mpr (by omega)) hT
      have hlt_t : ((k + 1 : ℕ) : ℝ) * T < t := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt
        exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht₁
      rw [ENNReal.toReal_ofReal hT.le, smul_eq_mul, indicator_of_mem (s := Ioo 0 t) ⟨hpos, hlt_t⟩]
    · intro k hk
      have hn_le : n ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      have hnot : ((k + 1 : ℕ) : ℝ) * T ∉ Ioo 0 t := by
        intro hmem
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hn_le
        have : t ≤ ((k + 1 : ℕ) : ℝ) * T := ht₂.trans (mul_le_mul_of_nonneg_right hle hT.le)
        linarith [hmem.2]
      rw [indicator_of_notMem hnot, smul_zero]
  rw [htsum, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc]
    have := Finset.mem_range.mp hk
    omega
  · intro a _ b _ h; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-- Integrating $f$ over $(0, t]$ against `kickMeasure T` when $nT \le t < (n+1)T$ sifts
the first $n$ kick values $T \sum_{k=1}^n f(kT)$. -/
theorem integral_Ioc_kickMeasure {T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T ≤ t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) (f : ℝ → ℝ) :
    (∫ τ in Ioc 0 t, f τ ∂(kickMeasure T)) = T * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) * T) := by
  rw [kickMeasure_def, ← integral_indicator measurableSet_Ioc,
    integral_sum_dirac (fun _ ↦ ENNReal.ofReal_ne_top)]
  have htsum : (∑' k : ℕ, (ENNReal.ofReal T).toReal •
        (Ioc 0 t).indicator f (((k + 1 : ℕ) : ℝ) * T)) =
      ∑ k ∈ Finset.range n, T * f (((k + 1 : ℕ) : ℝ) * T) := by
    rw [tsum_eq_sum (s := Finset.range n)]
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_lt : k < n := Finset.mem_range.mp hk
      have hpos : 0 < ((k + 1 : ℕ) : ℝ) * T := mul_pos (Nat.cast_pos.mpr (by omega)) hT
      have hle_t : ((k + 1 : ℕ) : ℝ) * T ≤ t := by
        have hle : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk_lt
        exact (mul_le_mul_of_nonneg_right hle hT.le).trans ht₁
      rw [ENNReal.toReal_ofReal hT.le, smul_eq_mul, indicator_of_mem (s := Ioc 0 t) ⟨hpos, hle_t⟩]
    · intro k hk
      have hn_le : n ≤ k := not_lt.mp (Finset.mem_range.not.mp hk)
      have hnot : ((k + 1 : ℕ) : ℝ) * T ∉ Ioc 0 t := by
        intro hmem
        have hle : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_succ hn_le
        have : t < ((k + 1 : ℕ) : ℝ) * T := ht₂.trans_le (mul_le_mul_of_nonneg_right hle hT.le)
        linarith [hmem.2]
      rw [indicator_of_notMem hnot, smul_zero]
  rw [htsum, ← Finset.mul_sum]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc]
    have := Finset.mem_range.mp hk
    omega
  · intro a _ b _ h; omega
  · intro j hj
    rw [Finset.mem_Icc] at hj
    exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
  · intro k _; rfl

/-- Left-sided Riemann–Liouville fractional integral of order $\alpha$ of a function $f$
multiplied by the periodic Dirac kick comb `kickMeasure T`:
$\frac{1}{\Gamma(\alpha)} \int_{(0, t)} (t - \tau)^{\alpha - 1} f(\tau)\,d\mu_T(\tau)$. -/
@[nolint defsWithUnderscore]
noncomputable def riemannLiouvilleKickIntegral (α T : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) * f τ ∂(kickMeasure T)

/-- Definitional unfolding of `riemannLiouvilleKickIntegral`. -/
lemma riemannLiouvilleKickIntegral_def (α T : ℝ) (f : ℝ → ℝ) (t : ℝ) :
    riemannLiouvilleKickIntegral α T f t =
      ∫ τ in Ioo 0 t, ((t - τ) ^ (α - 1) / Real.Gamma α) * f τ ∂(kickMeasure T) := by
  unfold riemannLiouvilleKickIntegral; rfl

/-- Evaluation of `riemannLiouvilleKickIntegral α T f t` on $(nT, (n+1)T]$:
it equals $\frac{T}{\Gamma(\alpha)} \sum_{k=1}^n f(kT) (t - kT)^{\alpha - 1}$. -/
theorem riemannLiouvilleKickIntegral_eq_sum {α T t : ℝ} {n : ℕ} (hT : 0 < T)
    (ht₁ : (n : ℝ) * T < t) (ht₂ : t ≤ ((n + 1 : ℕ) : ℝ) * T) (f : ℝ → ℝ) :
    riemannLiouvilleKickIntegral α T f t =
      (T / Real.Gamma α) * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) * T) * (t - (k : ℝ) * T) ^ (α - 1) := by
  rw [riemannLiouvilleKickIntegral_def, integral_Ioo_kickMeasure hT ht₁ ht₂]
  have hpull : (∑ k ∈ Finset.Icc 1 n,
        ((t - (k : ℝ) * T) ^ (α - 1) / Real.Gamma α) * f ((k : ℝ) * T)) =
      (Real.Gamma α)⁻¹ * ∑ k ∈ Finset.Icc 1 n, f ((k : ℝ) * T) * (t - (k : ℝ) * T) ^ (α - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hpull]
  ring

/-! ### Inter-Kick Fractional Integral, Derivative, and Left Limits for Drift + Impulse Sums -/

private lemma rlIntegrable_finset_sum {α a t : ℝ} (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k ∈ s, RiemannLiouvilleIntegrable α a (g k) t) :
    RiemannLiouvilleIntegrable α a (fun x ↦ ∑ k ∈ s, g k x) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
      have heq : (fun x ↦ ∑ j ∈ insert k s, g j x) = g k + fun x ↦ ∑ j ∈ s, g j x := by
        ext x; simp [Finset.sum_insert hk]
      rw [heq]
      exact (hg k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma rlIntegral_finset_sum {α a t : ℝ} (s : Finset ℕ) (g : ℕ → ℝ → ℝ)
    (hg : ∀ k ∈ s, RiemannLiouvilleIntegrable α a (g k) t) :
    riemannLiouvilleIntegral α a (fun x ↦ ∑ k ∈ s, g k x) t =
      ∑ k ∈ s, riemannLiouvilleIntegral α a (g k) t := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      exact riemannLiouvilleIntegral_zero α a t
  | @insert k s hk ih =>
      have heq : (fun x ↦ ∑ j ∈ insert k s, g j x) = g k + fun x ↦ ∑ j ∈ s, g j x := by
        ext x; simp [Finset.sum_insert hk]
      rw [heq, Finset.sum_insert hk,
        riemannLiouvilleIntegral_add (hg k (Finset.mem_insert_self k s))
          (rlIntegrable_finset_sum s g fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj)]

/-- Exact $(1 - \alpha)$-order Riemann–Liouville fractional integral of a power-law drift plus
finite causal impulse sum on $(nT, (n+1)T)$ ($n \le N$). -/
theorem rlIntegral_one_sub_drift_add_impulses {α T c₀ c₁ t : ℝ} {n N : ℕ}
    (w : ℕ → ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hnN : n ≤ N) (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleIntegral (1 - α) 0
        (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1) +
          c₁ * ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t =
      c₀ * t + c₁ * Real.Gamma α * ∑ k ∈ Finset.Icc 1 n, w k := by
  have ht_pos : 0 < t := lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg n) hT.le) ht₁
  have hdrift_cont : ContinuousOn (fun s : ℝ ↦ c₀ * s ^ α / Real.Gamma (α + 1)) (Icc 0 t) := by
    have hpow : ContinuousOn (fun s : ℝ ↦ s ^ α) (Icc 0 t) :=
      ContinuousOn.rpow_const continuousOn_id fun _ _ ↦ Or.inr hα0.le
    exact (continuousOn_const.mul hpow).div_const _
  have hdrift_int : RiemannLiouvilleIntegrable (1 - α) 0
      (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1)) t :=
    ContinuousOn.riemannLiouvilleIntegrable (by linarith) hdrift_cont
  have himp_int_each : ∀ k ∈ Finset.Icc 1 N,
      RiemannLiouvilleIntegrable (1 - α) 0 (fun s ↦ w k * shiftedImpulseKernel k T α s) t := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    simpa [Pi.smul_apply, smul_eq_mul] using
      (riemannLiouvilleIntegrable_one_sub_shiftedImpulseKernel hk1 hT hα0 hα1).smul (w k)
  have himp_sum_int : RiemannLiouvilleIntegrable (1 - α) 0
      (fun s ↦ ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t :=
    rlIntegrable_finset_sum (Finset.Icc 1 N) _ himp_int_each
  have himp_int : RiemannLiouvilleIntegrable (1 - α) 0
      (c₁ • fun s ↦ ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t :=
    himp_sum_int.smul c₁
  have hadd : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1) +
        c₁ * ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t =
      riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1)) t +
        c₁ * riemannLiouvilleIntegral (1 - α) 0
          (fun s ↦ ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t := by
    change riemannLiouvilleIntegral (1 - α) 0
      ((fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1)) +
        c₁ • fun s ↦ ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t = _
    rw [riemannLiouvilleIntegral_add hdrift_int himp_int,
      riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  have hdrift_val : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1)) t = c₀ * t := by
    have hcongr : (fun s : ℝ ↦ c₀ * s ^ α / Real.Gamma (α + 1)) =
        (c₀ / Real.Gamma (α + 1)) • fun s : ℝ ↦ (s - 0) ^ α := by
      ext s; simp only [Pi.smul_apply, sub_zero, smul_eq_mul]; ring
    rw [hcongr, riemannLiouvilleIntegral_const_smul, smul_eq_mul,
      riemannLiouvilleIntegral_sub_rpow (by linarith) (by linarith) ht_pos,
      sub_zero, show 1 - α + α + 1 = (1 : ℝ) + 1 by ring, show 1 - α + α = 1 by ring,
      Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one, Real.rpow_one, div_one]
    have hG : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    field_simp [hG]
  have himp_val : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t =
      Real.Gamma α * ∑ k ∈ Finset.Icc 1 n, w k := by
    rw [rlIntegral_finset_sum (Finset.Icc 1 N) _ himp_int_each]
    have hterm : ∀ k ∈ Finset.Icc 1 N,
        riemannLiouvilleIntegral (1 - α) 0 (fun s ↦ w k * shiftedImpulseKernel k T α s) t =
        if k ≤ n then w k * Real.Gamma α else 0 := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      change riemannLiouvilleIntegral (1 - α) 0 (w k • shiftedImpulseKernel k T α) t = _
      rw [riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      split_ifs with hkn
      · have hkt : (k : ℝ) * T < t := by
          have hle : (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hkn
          exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht₁
        rw [rlIntegral_one_sub_shiftedImpulseKernel_of_gt hk1 hT hα0 hα1 hkt]
      · have htk : t ≤ (k : ℝ) * T := by
          have hle : ((n + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k)
          exact ht₂.le.trans (mul_le_mul_of_nonneg_right hle hT.le)
        rw [rlIntegral_one_sub_shiftedImpulseKernel_of_le htk, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    have hfilter : (Finset.Icc 1 N).filter (· ≤ n) = Finset.Icc 1 n := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.sum_filter, hfilter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  rw [hadd, hdrift_val, himp_val]
  ring

/-- On every open inter-kick interval $(nT, (n+1)T)$ ($n \le N$), the Riemann–Liouville
fractional derivative of order $\alpha$ of the drift-plus-impulse solution equals $c_0$. -/
theorem rlDeriv_drift_add_impulses {α T c₀ c₁ t : ℝ} {n N : ℕ}
    (w : ℕ → ℝ) (hα0 : 0 < α) (hα1 : α < 1) (hT : 0 < T)
    (hnN : n ≤ N) (ht₁ : (n : ℝ) * T < t) (ht₂ : t < ((n + 1 : ℕ) : ℝ) * T) :
    riemannLiouvilleDeriv α 0
        (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1) +
          c₁ * ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) t = c₀ := by
  rw [riemannLiouvilleDeriv_def]
  have hev : riemannLiouvilleIntegral (1 - α) 0
      (fun s ↦ c₀ * s ^ α / Real.Gamma (α + 1) +
        c₁ * ∑ k ∈ Finset.Icc 1 N, w k * shiftedImpulseKernel k T α s) =ᶠ[𝓝 t]
      fun y ↦ c₀ * y + c₁ * Real.Gamma α * ∑ k ∈ Finset.Icc 1 n, w k := by
    filter_upwards [Ioo_mem_nhds ht₁ ht₂] with y hy
    exact rlIntegral_one_sub_drift_add_impulses w hα0 hα1 hT hnN hy.1 hy.2
  have hd : HasDerivAt (fun y : ℝ ↦ c₀ * y + c₁ * Real.Gamma α * ∑ k ∈ Finset.Icc 1 n, w k)
      c₀ t := by
    simpa using ((hasDerivAt_id' t).const_mul c₀).add_const
      (c₁ * Real.Gamma α * ∑ k ∈ Finset.Icc 1 n, w k)
  exact (hd.congr_of_eventuallyEq hev).deriv

private lemma tendsto_finset_sum_nhdsWithin {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (L : ι → ℝ) {S : Set ℝ} {a : ℝ} (hf : ∀ i ∈ s, Tendsto (f i) (𝓝[S] a) (𝓝 (L i))) :
    Tendsto (fun t ↦ ∑ i ∈ s, f i t) (𝓝[S] a) (𝓝 (∑ i ∈ s, L i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert k s hk ih =>
      simp_rw [Finset.sum_insert hk]
      exact (hf k (Finset.mem_insert_self k s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Left-limit convergence at kick time $kT$ ($k \ge 1$, $k - 1 \le N$) for a drift-plus-impulse
sum as $t \to (kT)^-$. -/
theorem tendsto_drift_add_impulses_nhdsLT {α T c₀ c₁ : ℝ} {k N : ℕ}
    (w : ℕ → ℝ) (hk : 1 ≤ k) (hkN : k - 1 ≤ N) (hT : 0 < T) :
    Tendsto
      (fun t : ℝ ↦ c₀ * t ^ α / Real.Gamma (α + 1) +
        c₁ * ∑ j ∈ Finset.Icc 1 N, w j * shiftedImpulseKernel j T α t)
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (c₀ * ((k : ℝ) * T) ^ α / Real.Gamma (α + 1) +
        c₁ * T ^ (α - 1) * ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α - 1)))) := by
  have hkT_pos : 0 < (k : ℝ) * T := mul_pos (Nat.cast_pos.mpr (by omega)) hT
  have hdrift : Tendsto (fun t : ℝ ↦ c₀ * t ^ α / Real.Gamma (α + 1)) (𝓝[<] ((k : ℝ) * T))
      (𝓝 (c₀ * ((k : ℝ) * T) ^ α / Real.Gamma (α + 1))) := by
    have hpow : ContinuousAt (fun t : ℝ ↦ t ^ α) ((k : ℝ) * T) :=
      (continuousAt_id.rpow_const (Or.inl hkT_pos.ne'))
    exact ((continuousAt_const.mul hpow).div_const _).tendsto.mono_left nhdsWithin_le_nhds
  have hsum : Tendsto
      (fun t : ℝ ↦ c₁ * ∑ j ∈ Finset.Icc 1 N, w j * shiftedImpulseKernel j T α t)
      (𝓝[<] ((k : ℝ) * T))
      (𝓝 (c₁ * T ^ (α - 1) * ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α - 1)))) := by
    have hev : (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 N, w j * shiftedImpulseKernel j T α t) =ᶠ[
        𝓝[<] ((k : ℝ) * T)]
        fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 (k - 1), w j * (t - (j : ℝ) * T) ^ (α - 1) := by
      have hmem : Ioo (((k - 1 : ℕ) : ℝ) * T) ((k : ℝ) * T) ∈ 𝓝[<] ((k : ℝ) * T) := by
        refine Ioo_mem_nhdsLT ?_
        have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
        exact mul_lt_mul_of_pos_right hlt hT
      filter_upwards [hmem] with t ht
      have hterm : ∀ j ∈ Finset.Icc 1 N,
          w j * shiftedImpulseKernel j T α t =
          if j ≤ k - 1 then w j * (t - (j : ℝ) * T) ^ (α - 1) else 0 := by
        intro j _
        split_ifs with hjk
        · have hjt : (j : ℝ) * T < t := by
            have hle : (j : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast hjk
            exact (mul_le_mul_of_nonneg_right hle hT.le).trans_lt ht.1
          rw [shiftedImpulseKernel_of_gt hjt]
        · have htj : t < (j : ℝ) * T := by
            have hle : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast (by omega : k ≤ j)
            exact ht.2.trans_le (mul_le_mul_of_nonneg_right hle hT.le)
          rw [shiftedImpulseKernel_of_lt htj, mul_zero]
      rw [Finset.sum_congr rfl hterm]
      have hfilter : (Finset.Icc 1 N).filter (· ≤ k - 1) = Finset.Icc 1 (k - 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [← Finset.sum_filter, hfilter]
    have hlim_sum : Tendsto
        (fun t : ℝ ↦ ∑ j ∈ Finset.Icc 1 (k - 1), w j * (t - (j : ℝ) * T) ^ (α - 1))
        (𝓝[<] ((k : ℝ) * T))
        (𝓝 (∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k : ℝ) * T - (j : ℝ) * T) ^ (α - 1))) := by
      refine tendsto_finset_sum_nhdsWithin (Finset.Icc 1 (k - 1)) _ _ fun j hj ↦ ?_
      have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      have hkj_pos : 0 < (k : ℝ) * T - (j : ℝ) * T := by
        have hlt : (j : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : j < k)
        exact sub_pos.mpr (mul_lt_mul_of_pos_right hlt hT)
      have hpow : ContinuousAt (fun t : ℝ ↦ (t - (j : ℝ) * T) ^ (α - 1)) ((k : ℝ) * T) :=
        (continuousAt_id.sub continuousAt_const).rpow_const (Or.inl hkj_pos.ne')
      exact (continuousAt_const.mul hpow).tendsto.mono_left nhdsWithin_le_nhds
    have hfactor : (∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k : ℝ) * T - (j : ℝ) * T) ^ (α - 1)) =
        T ^ (α - 1) * ∑ j ∈ Finset.Icc 1 (k - 1), w j * ((k - j : ℝ) ^ (α - 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      have hkj_nonneg : (0 : ℝ) ≤ (k : ℝ) - (j : ℝ) := by
        have : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : j ≤ k)
        linarith
      rw [show (k : ℝ) * T - (j : ℝ) * T = ((k : ℝ) - (j : ℝ)) * T by ring,
        Real.mul_rpow hkj_nonneg hT.le]
      ring
    simpa [mul_assoc, hfactor] using (hlim_sum.congr' hev.symm).const_mul c₁
  exact hdrift.add hsum

/-! ### Discrete Volterra Step-Difference and Telescoping Identities -/

/-- Step-difference decomposition for discrete Volterra sums: for any sequence $w : \mathbb{N} \to
\mathbb{R}$ and $n \ge 1$,
$$\sum_{k=1}^{n} w_k (n + 1 - k)^{\alpha - 1} - \sum_{k=1}^{n-1} w_k (n - k)^{\alpha - 1}
  = w_n + \sum_{k=1}^{n-1} w_k \mathcal{V}_\alpha(n - k).$$ -/
theorem volterraSum_succ_sub (α : ℝ) (w : ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ Finset.Icc 1 n, w k * ((n + 1 - k : ℝ) ^ (α - 1))) -
      (∑ k ∈ Finset.Icc 1 (n - 1), w k * ((n - k : ℝ) ^ (α - 1))) =
    w n + ∑ k ∈ Finset.Icc 1 (n - 1), w k * memoryKernel α (n - k) := by
  have hIcc : Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnotmem : n ∉ Finset.Icc 1 (n - 1) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hIcc, Finset.sum_insert hnotmem]
  have hlast : w n * (((n : ℝ) + 1 - (n : ℝ)) ^ (α - 1)) = w n := by
    have : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
    rw [this, Real.one_rpow, mul_one]
  rw [hlast, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [memoryKernel_def, ← mul_sub]
  congr 1
  ring_nf

/-- Telescoping identity for unit-weight memory kernel sums: for every $n \ge 1$,
$$1 + \sum_{k=1}^{n-1} \mathcal{V}_\alpha(n - k) = n^{\alpha - 1}.$$ -/
theorem one_add_sum_memoryKernel (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    1 + ∑ k ∈ Finset.Icc 1 (n - 1), memoryKernel α ((n : ℝ) - k) = (n : ℝ) ^ (α - 1) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hIcc : Finset.Icc 1 (m + 1 - 1) = insert 1 (Finset.Icc 2 m) := by
        ext k
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : 1 ∉ Finset.Icc 2 m := by simp
      have hsub : (∑ k ∈ Finset.Icc 2 m, memoryKernel α (((m + 1 : ℕ) : ℝ) - k)) =
          ∑ k ∈ Finset.Icc 1 (m - 1), memoryKernel α ((m : ℝ) - k) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
        · intro a ha b hb h
          rw [Finset.mem_Icc] at ha hb
          omega
        · intro j hj
          rw [Finset.mem_Icc] at hj
          exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
        · intro k hk
          rw [Finset.mem_Icc] at hk
          congr 1
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
          push_cast
          rw [hcast]
          ring
      rw [hIcc, Finset.sum_insert hnot, hsub, ← add_assoc, add_comm 1 (memoryKernel α _),
        add_assoc, ih]
      rw [memoryKernel_def]
      push_cast
      ring_nf

end Papers.arxiv_2509_18222
