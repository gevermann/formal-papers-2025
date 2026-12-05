module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2509.19177/README.md.
-/

public import Papers.arxiv_2509_19177.AlphaStableIntegrals
public import Papers.arxiv_2509_19177.ErrataTaylorRate
public import Papers.arxiv_2509_19177.ExampleTwoConeAsymptotics
public import Papers.arxiv_2509_19177.GeneratorDecomposition

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Bounded-Kernel and $\alpha$-Stable Kernel Counterexamples for arXiv:2509.19177v1

This module formalizes explicit kernel and symbol counterexamples for Section 1 and Section 4
(Examples 1 and 2) of Yana Mokanu, *On ergodic property of some Lévy-type processes in
$\mathbb{R}^d$* (`arXiv:2509.19177v1`):

1. **Bounded 1D symmetric driftless kernels (`erratum_bounded_1d_symmetric_counterexample`,
   `erratum_bounded_1d_symmetric_interior_counterexample`)**: for a constant symmetric finite jump
   kernel on $\mathbb{R}$, $\phi^{\mathrm{ball}}_-(x) = c \|x\|^{p - 2}$ decays as
   $|x| \to \infty$ instead of satisfying a positive power-law lower bound, and $LV(x) \to 0$ as
   $|x| \to \infty$.
2. **Symmetric $\alpha$-stable drift cancellation
   (`erratum_symmetric_alphaStable_drift_counterexample`)**: a radially symmetric $\alpha$-stable
   kernel has vanishing annulus drift integral, so for every $\zeta > 0$ the negative drift
   inequality $\mathcal{L}^{\mathrm{drift}} V(x) \le -p\zeta \phi^{\mathrm{drift}}(x)$ fails
   eventually as $\|x\| \to \infty$ (both for zero drift and for inward drift `drift4`).
3. **State-variable oscillatory factor in $q(x, \xi)$
   (`erratum_symbol_state_variable_nonintegrable`)**: replacing the jump variable $u$ by the state
   variable $x$ inside $1 - e^{i \langle \xi, x \rangle}$ produces a non-integrable integrand near
   $u = 0$ for every $\alpha \in (0, 1)$.
4. **Domain non-integrability for $\alpha \le p < 1$
   (`erratum_alphaStable_integrability_counterexample`)**: for $0 < \alpha \le p < 1$,
   $V(x) = 1 + \varphi(x)^p \notin \mathcal{D}_0$ for the $\alpha$-stable jump kernel.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2509_19177

/-! ### 1. Bounded 1D Symmetric Driftless Kernels -/

section Bounded1DSymmetricCounterexample

private lemma cobounded_neBot_dim_local {d : ℕ} (hd : 0 < d) :
    (cobounded (EuclideanSpace ℝ (Fin d))).NeBot :=
  cobounded_neBot_dim hd

private lemma eventually_norm_gt_cobounded_local {d : ℕ} (R : ℝ) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)), R < ‖x‖ :=
  eventually_norm_gt_cobounded R

private lemma not_hasBallNegLowerBound_of_le_rpow_neg {d : ℕ} (hd : 0 < d)
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d))) (p lam : ℝ)
    (hle : ∀ x : EuclideanSpace ℝ (Fin d), 1 < ‖x‖ →
      phiBallNeg ν p lam x ≤ ‖x‖ ^ (-(3 / 2 : ℝ))) :
    ∀ K > (0 : ℝ), ∀ γ > (0 : ℝ), ¬ HasBallNegLowerBound ν p lam K γ := by
  intro K hK γ hγ hlow
  have hle1 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      K * ‖x‖ ^ γ ≤ 1 := by
    filter_upwards [eventually_norm_gt_cobounded_local 1, hlow.2.2] with x hx hx_low
    have hpow := Real.rpow_le_one_of_one_le_of_nonpos hx.le (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    linarith [hle x hx]
  have htop : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ K * ‖x‖ ^ γ)
      (cobounded (EuclideanSpace ℝ (Fin d))) atTop :=
    ((tendsto_rpow_atTop hγ).comp tendsto_norm_cobounded_atTop).const_mul_atTop hK
  have : (cobounded (EuclideanSpace ℝ (Fin d))).NeBot := cobounded_neBot_dim_local hd
  obtain ⟨x, hx1, hx2⟩ := (hle1.and (htop.eventually (eventually_gt_atTop 1))).exists
  linarith

private lemma tendsto_norm_add_rpow_half_sub_cobounded {d : ℕ}
    (u : EuclideanSpace ℝ (Fin d)) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x + u‖ ^ (1 / 2 : ℝ) - ‖x‖ ^ (1 / 2 : ℝ))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have h0 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (-(1 / 2 : ℝ)))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_norm_cobounded_atTop
  refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using h0.const_mul ‖u‖)
  filter_upwards [eventually_norm_gt_cobounded_local 0] with x hx
  set s₁ : ℝ := ‖x + u‖ ^ (1 / 2 : ℝ)
  set s₂ : ℝ := ‖x‖ ^ (1 / 2 : ℝ)
  have hs₁ : 0 ≤ s₁ := Real.rpow_nonneg (norm_nonneg _) _
  have hs₂ : 0 < s₂ := Real.rpow_pos_of_pos hx _
  have hsum : 0 < s₁ + s₂ := by linarith
  have hs₁_sq : s₁ ^ 2 = ‖x + u‖ := by
    rw [← Real.rpow_natCast s₁ 2, ← Real.rpow_mul (norm_nonneg _)]; norm_num
  have hs₂_sq : s₂ ^ 2 = ‖x‖ := by
    rw [← Real.rpow_natCast s₂ 2, ← Real.rpow_mul hx.le]; norm_num
  have hsub_eq : s₁ - s₂ = (‖x + u‖ - ‖x‖) / (s₁ + s₂) := by rw [eq_div_iff hsum.ne']; nlinarith
  have htri : |‖x + u‖ - ‖x‖| ≤ ‖u‖ := by
    simpa only [add_sub_cancel_left] using abs_norm_sub_norm_le (x + u) x
  rw [Real.norm_eq_abs, hsub_eq, abs_div, abs_of_pos hsum]
  calc |‖x + u‖ - ‖x‖| / (s₁ + s₂) ≤ ‖u‖ / (s₁ + s₂) := div_le_div_of_nonneg_right htri hsum.le
    _ ≤ ‖u‖ / s₂ := div_le_div_of_nonneg_left (norm_nonneg u) hs₂ (by linarith)
    _ = ‖u‖ * ‖x‖ ^ (-(1 / 2 : ℝ)) := by rw [div_eq_mul_inv, ← Real.rpow_neg hx.le]

private lemma tendsto_levyTypeOp_const_symmDirac1D_zero {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    Tendsto (levyTypeOp 0 (fun _ ↦ symmDirac1D c r)
        (radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2))))
      (cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
  set φ : EuclideanSpace ℝ (Fin 1) → ℝ := canonicalRadialCutoff 1 (1 / 2)
  set V : EuclideanSpace ℝ (Fin 1) → ℝ := radialPowerLyapunov (1 / 2) φ
  set e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
  have hφ : IsRadialCutoff (1 / 2) φ := isRadialCutoff_canonicalRadialCutoff (by norm_num)
  have he_norm : ‖e‖ = r := by simp [e, abs_of_pos hr]
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin 1) ↦
      c * ((‖x + e‖ ^ (1 / 2 : ℝ) - ‖x‖ ^ (1 / 2 : ℝ)) +
        (‖x - e‖ ^ (1 / 2 : ℝ) - ‖x‖ ^ (1 / 2 : ℝ))))
      (cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) := by
    simpa only [add_zero, mul_zero, sub_eq_add_neg] using
      ((tendsto_norm_add_rpow_half_sub_cobounded e).add
        (tendsto_norm_add_rpow_half_sub_cobounded (-e))).const_mul c
  refine hlim.congr' ?_
  filter_upwards [eventually_norm_gt_cobounded_local (1 + r)] with x hx
  have hxe1 : 1 < ‖x + e‖ := by
    have htri : ‖x‖ ≤ ‖x + e‖ + ‖e‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + e) e
    linarith [he_norm]
  have hxe2 : 1 < ‖x - e‖ := by
    have htri : ‖x‖ ≤ ‖x - e‖ + ‖-e‖ := by
      simpa only [sub_neg_eq_add, sub_add_cancel] using norm_sub_le (x - e) (-e)
    rw [norm_neg, he_norm] at htri; linarith
  have hVxe1 : V (x + e) = 1 + ‖x + e‖ ^ (1 / 2 : ℝ) :=
    radialPowerLyapunov_eq_of_one_lt_norm (p := (1 / 2 : ℝ)) hφ.2.2.1 hxe1
  have hVxe2 : V (x - e) = 1 + ‖x - e‖ ^ (1 / 2 : ℝ) :=
    radialPowerLyapunov_eq_of_one_lt_norm (p := (1 / 2 : ℝ)) hφ.2.2.1 hxe2
  have hVx : V x = 1 + ‖x‖ ^ (1 / 2 : ℝ) :=
    radialPowerLyapunov_eq_of_one_lt_norm (p := (1 / 2 : ℝ)) hφ.2.2.1 (by linarith : 1 < ‖x‖)
  rw [levyTypeOp_apply, Pi.zero_apply, inner_zero_left, zero_add, symmDirac1D_apply,
    integral_smul_measure, ENNReal.toReal_ofReal hc,
    integral_add_measure (integrable_dirac eNorm_lt_top) (integrable_dirac eNorm_lt_top),
    integral_dirac, integral_dirac]
  change _ = c • (levyTypeIntegrand V x e + levyTypeIntegrand V x (-e))
  simp only [levyTypeIntegrand_apply, norm_neg, inner_neg_right, smul_eq_mul, ← sub_eq_add_neg]
  split_ifs <;> rw [hVxe1, hVxe2, hVx] <;> ring

private lemma symmDirac1D_half_common {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    let ν : EuclideanSpace ℝ (Fin 1) → Measure (EuclideanSpace ℝ (Fin 1)) :=
      fun _ ↦ symmDirac1D (1 / 2) r
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      radialPowerLyapunov (1 / 2) (canonicalRadialCutoff 1 (1 / 2))
    (∀ x, IsLevyMeasure (ν x)) ∧ V ∈ levyTypeDomain ν ∧
    HasBoundedContSymbol (levyTypeSymbol 0 ν) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol 0 ν) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      phiBig ν (1 / 2) (1 / 2) x = 0 ∧ phiLarge ν (1 / 2) x = 0 ∧
      phiBallNeg ν (1 / 2) (1 / 2) x = r ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
      phiBallPos ν (1 / 2) (1 / 2) x = r ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
    (∀ K > (0 : ℝ), ∀ γ > (0 : ℝ), ¬ HasBallNegLowerBound ν (1 / 2) (1 / 2) K γ) ∧
    Tendsto (levyTypeOp 0 ν V) (cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) ∧
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp 0 ν) V f K_set C := by
  intro ν V
  have hw : ∀ _ : EuclideanSpace ℝ (Fin 1), 0 ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num
  have hgrowth : ∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      phiBig ν (1 / 2) (1 / 2) x = 0 ∧ phiLarge ν (1 / 2) x = 0 ∧
      phiBallNeg ν (1 / 2) (1 / 2) x = r ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
      phiBallPos ν (1 / 2) (1 / 2) x = r ^ 2 * ‖x‖ ^ (-(3 / 2 : ℝ)) := fun x hx ↦ by
    obtain ⟨hbig, hlg, hpos, hneg, _⟩ := symmDirac1D_growth_of_ge hw hr0 hr1 hx
    exact ⟨hbig, hlg, by rw [hneg]; ring, by rw [hpos]; ring⟩
  have htend := tendsto_levyTypeOp_const_symmDirac1D_zero (by norm_num : (0 : ℝ) ≤ 1 / 2) hr0
  have hV_top : Tendsto V (cobounded (EuclideanSpace ℝ (Fin 1))) atTop :=
    tendsto_radialPowerLyapunov_cobounded (by norm_num)
      (isRadialCutoff_canonicalRadialCutoff (by norm_num)).2.2.1
  refine ⟨fun _ ↦ isLevyMeasure_symmDirac1D (1 / 2) hr0, mem_levyTypeDomain_symmDirac1D hr0,
    hasBoundedContSymbol_const 0 (isLevyMeasure_symmDirac1D (1 / 2) hr0),
    hasVanishingLargeScaleSymbol_const 0 (isLevyMeasure_symmDirac1D (1 / 2) hr0),
    hgrowth, not_hasBallNegLowerBound_of_le_rpow_neg zero_lt_one ν (1 / 2) (1 / 2)
      (fun x hx ↦ ?_), htend, not_isGeneratorLyapunov_of_tendsto_zero zero_lt_one _ hV_top htend⟩
  rw [(hgrowth x hx).2.2.1]
  exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg x) _) (by nlinarith)

/-- Constant symmetric finite jump kernel on $\mathbb{R}^1$ supported at $\pm 1$. -/
@[expose] def kernel3 (_ : EuclideanSpace ℝ (Fin 1)) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  symmDirac1D (1 / 2) 1

/-- Definitional unfolding of `kernel3`. -/
theorem kernel3_def :
    kernel3 = fun _ : EuclideanSpace ℝ (Fin 1) ↦ symmDirac1D (1 / 2) 1 := rfl

/-- Pointwise evaluation of `kernel3`. -/
@[simp, grind =]
theorem kernel3_apply (x : EuclideanSpace ℝ (Fin 1)) : kernel3 x = symmDirac1D (1 / 2) 1 := rfl

/-- **Bounded 1D symmetric driftless kernel counterexample**:
On $\mathbb{R}^1$ with $p = 1/2$, $\lambda = 1/2$, zero drift, and constant finite symmetric jump
measure `kernel3` supported on $\{\pm 1\}$, `IsLevyMeasure`, `V ∈ levyTypeDomain kernel3`,
`HasBoundedContSymbol`, and `HasVanishingLargeScaleSymbol` all hold, yet for $\|x\| > 1$,
$\phi^{\mathrm{drift}}(0, \nu_3, 1/2)(x) = \|x\|^{-1/2} \neq 0$ (as $\{\pm 1\} \subset
\mathcal{A}(1, \|x\|)$) and
$\phi^{\mathrm{ball}}_-(x) = \phi^{\mathrm{ball}}_+(x) = \|x\|^{-3/2}$, so
`HasBallNegLowerBound` fails for every $K > 0, \gamma > 0$, $LV(x) \to 0$ as $\|x\| \to \infty$,
and `IsGeneratorLyapunov` fails for every rate function $f$, compact set $K$, and constant $C$. -/
theorem erratum_bounded_1d_symmetric_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 1 p)
    (∀ x, IsLevyMeasure (kernel3 x)) ∧
    V ∈ levyTypeDomain kernel3 ∧
    HasBoundedContSymbol (levyTypeSymbol 0 kernel3) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol 0 kernel3) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      phiDrift 0 kernel3 p x = ‖x‖ ^ (-(1 / 2 : ℝ)) ∧
      phiBig kernel3 p lam x = 0 ∧
      phiLarge kernel3 p x = 0 ∧
      phiBallNeg kernel3 p lam x = ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
      phiBallPos kernel3 p lam x = ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
    (∀ K > (0 : ℝ), ∀ γ > (0 : ℝ), ¬ HasBallNegLowerBound kernel3 p lam K γ) ∧
    Tendsto (levyTypeOp 0 kernel3 V) (cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) ∧
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp 0 kernel3) V f K_set C := by
  intro p lam V
  have hw : ∀ _ : EuclideanSpace ℝ (Fin 1), 0 ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := symmDirac1D_half_common zero_lt_one le_rfl
  refine ⟨h1, h2, h3, h4, fun x hx ↦ ?_, h6, h7, h8⟩
  obtain ⟨_, _, _, _, hdr, _⟩ := symmDirac1D_growth_of_ge hw zero_lt_one le_rfl hx
  obtain ⟨hb, hl, hn, hp⟩ := h5 x hx
  rw [kernel3_def]
  refine ⟨?_, hb, hl, ?_, ?_⟩ <;> [ (rw [hdr rfl]; ring); (rw [hn]; ring); (rw [hp]; ring) ]

/-- Constant symmetric finite jump kernel on $\mathbb{R}^1$ supported at $\pm 1/2$. -/
@[expose] def kernel3Int (_ : EuclideanSpace ℝ (Fin 1)) : Measure (EuclideanSpace ℝ (Fin 1)) :=
  symmDirac1D (1 / 2) (1 / 2)

/-- Definitional unfolding of `kernel3Int`. -/
theorem kernel3Int_def :
    kernel3Int = fun _ : EuclideanSpace ℝ (Fin 1) ↦ symmDirac1D (1 / 2) (1 / 2) := rfl

/-- Pointwise evaluation of `kernel3Int`. -/
@[simp, grind =]
theorem kernel3Int_apply (x : EuclideanSpace ℝ (Fin 1)) :
    kernel3Int x = symmDirac1D (1 / 2) (1 / 2) := rfl

/-- **Interior-supported 1D symmetric driftless kernel counterexample**:
When the constant symmetric finite jump kernel `kernel3Int` on $\mathbb{R}^1$ is supported on
$\{\pm 1/2\}$, $\phi^{\mathrm{drift}}$, $\phi^{\mathrm{big}}$, and $\phi^{\mathrm{large}}$ all
vanish for $\|x\| > 1$, giving $C^{\mathrm{ball}} = 1$, $C^{\mathrm{tail}} = 0$, and
$\tilde{C}^{\mathrm{drift}}_- = \infty$, yet
$\phi^{\mathrm{ball}}_-(x) = \frac{1}{4} \|x\|^{-3/2}$ fails `HasBallNegLowerBound` and
$LV(x) \to 0$ as $\|x\| \to \infty$, refuting `IsGeneratorLyapunov`. -/
theorem erratum_bounded_1d_symmetric_interior_counterexample :
    let p : ℝ := 1 / 2
    let lam : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 1) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 1 p)
    (∀ x, IsLevyMeasure (kernel3Int x)) ∧ V ∈ levyTypeDomain kernel3Int ∧
    HasBoundedContSymbol (levyTypeSymbol 0 kernel3Int) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol 0 kernel3Int) ∧
    (∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      phiDrift 0 kernel3Int p x = 0 ∧ phiBig kernel3Int p lam x = 0 ∧
      phiLarge kernel3Int p x = 0 ∧
      phiBallNeg kernel3Int p lam x = (1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
      phiBallPos kernel3Int p lam x = (1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ))) ∧
    cBall kernel3Int p lam = 1 ∧ cTail kernel3Int p lam = 0 ∧
    cTildeDriftNeg 0 kernel3Int p lam = ⊤ ∧
    (∀ K > (0 : ℝ), ∀ γ > (0 : ℝ), ¬ HasBallNegLowerBound kernel3Int p lam K γ) ∧
    Tendsto (levyTypeOp 0 kernel3Int V) (cobounded (EuclideanSpace ℝ (Fin 1))) (𝓝 0) ∧
    ∀ (f : ℝ → ℝ) (K_set : Set (EuclideanSpace ℝ (Fin 1))) (C : ℝ),
      ¬ IsGeneratorLyapunov (levyTypeOp 0 kernel3Int) V f K_set C := by
  intro p lam V
  have hw : ∀ _ : EuclideanSpace ℝ (Fin 1), 0 ≤ (1 / 2 : ℝ) := fun _ ↦ by norm_num
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    symmDirac1D_half_common (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hk := kernel3Int_def
  have hgrowth : ∀ x : EuclideanSpace ℝ (Fin 1), 1 < ‖x‖ →
      phiDrift 0 kernel3Int p x = 0 ∧ phiBig kernel3Int p lam x = 0 ∧
      phiLarge kernel3Int p x = 0 ∧
      phiBallNeg kernel3Int p lam x = (1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) ∧
      phiBallPos kernel3Int p lam x = (1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) := fun x hx ↦ by
    obtain ⟨_, _, _, _, _, hdr⟩ := symmDirac1D_growth_of_ge hw
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) hx
    obtain ⟨hb, hl, hn, hp⟩ := h5 x hx
    rw [hk]; refine ⟨hdr (by norm_num), hb, hl, ?_, ?_⟩ <;> [ (rw [hn]; ring); (rw [hp]; ring) ]
  have hf1 : ∀ᶠ x : EuclideanSpace ℝ (Fin 1) in cobounded (EuclideanSpace ℝ (Fin 1)), 1 < ‖x‖ :=
    eventually_norm_gt_cobounded 1
  have hcBall : cBall kernel3Int p lam = 1 := by
    rw [cBall_def]
    simpa only [ENNReal.ofReal_one] using
      limsup_ofReal_div_eq_of_eventually_eq zero_lt_one _ _ 1 (hf1.mono fun x hx ↦ by
        obtain ⟨_, _, _, hneg, hpos⟩ := hgrowth x hx
        have hpos_gt : 0 < (1 / 4 : ℝ) * ‖x‖ ^ (-(3 / 2 : ℝ)) :=
          mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
        rw [hpos, hneg, ENNReal.div_self (ENNReal.ofReal_pos.mpr hpos_gt).ne'
          ENNReal.ofReal_ne_top, ENNReal.ofReal_one])
  have hcTildeNeg : cTildeDriftNeg 0 kernel3Int p lam = ⊤ := by
    have : (cobounded (EuclideanSpace ℝ (Fin 1))).NeBot := cobounded_neBot_dim zero_lt_one
    rw [cTildeDriftNeg_def]
    have hev : (fun x ↦ ENNReal.ofReal (phiBallNeg kernel3Int p lam x) /
        ENNReal.ofReal (phiDrift 0 kernel3Int p x)) =ᶠ[
        cobounded (EuclideanSpace ℝ (Fin 1))] fun _ ↦ (⊤ : ℝ≥0∞) := by
      filter_upwards [hf1] with x hx
      obtain ⟨hdr, _, _, hneg, _⟩ := hgrowth x hx
      have hpos_gt : 0 < phiBallNeg kernel3Int p lam x := by
        rw [hneg]; exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)
      rw [hdr, ENNReal.ofReal_zero, ENNReal.div_zero (ENNReal.ofReal_pos.mpr hpos_gt).ne']
    rw [Filter.liminf_congr hev, Filter.liminf_const]
  refine ⟨by simpa only [hk] using h1, by simpa only [hk] using h2,
    by simpa only [hk] using h3, by simpa only [hk] using h4, hgrowth, hcBall,
    limsup_ofReal_div_eq_zero_of_eventually_zero zero_lt_one _ _ (hf1.mono fun x hx ↦ by
      obtain ⟨_, hbig, hlg, _, _⟩ := hgrowth x hx; rw [hbig, hlg, max_self]),
    hcTildeNeg, by simpa only [hk] using h6, by simpa only [hk] using h7,
    by simpa only [hk] using h8⟩

end Bounded1DSymmetricCounterexample

/-! ### 2. Counterexample 4: $\alpha$-Stable Jump Kernels -/

section AlphaStableCounterexamples

/-- $\alpha$-stable Lévy-type jump kernel $\nu(x, \mathrm{d}u) = w(x) \|u\|^{-d - \alpha}
\mathbf{1}_{S(x)}(u)\,\mathrm{d}u$ on $\mathbb{R}^d$. -/
@[expose] def alphaStableKernel {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : Measure (EuclideanSpace ℝ (Fin d)) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
    (fun u : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (w x * ‖u‖ ^ (-(d : ℝ) - α)))).restrict
    (S x)

/-- Definitional unfolding of `alphaStableKernel`. -/
theorem alphaStableKernel_def {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    alphaStableKernel w α S = fun x ↦
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (w x * ‖u‖ ^ (-(d : ℝ) - α)))).restrict (S x) := rfl

/-- Pointwise evaluation of `alphaStableKernel`. -/
@[simp, grind =]
theorem alphaStableKernel_apply {d : ℕ} (w : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    alphaStableKernel w α S x =
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).withDensity
        (fun u : EuclideanSpace ℝ (Fin d) ↦
          ENNReal.ofReal (w x * ‖u‖ ^ (-(d : ℝ) - α)))).restrict (S x) := rfl

private lemma setIntegral_alphaStableKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 ≤ w x)
    (α : ℝ) {S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ x, MeasurableSet (S x)) {s : Set (EuclideanSpace ℝ (Fin d))} (hs : MeasurableSet s)
    (x : EuclideanSpace ℝ (Fin d)) (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u in s, g u ∂(alphaStableKernel w α S x) =
      ∫ u in s ∩ S x, (w x * ‖u‖ ^ (-(d : ℝ) - α)) • g u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [alphaStableKernel, Measure.restrict_restrict hs,
    setIntegral_withDensity_eq_setIntegral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) g (hs.inter (hS x))]
  exact setIntegral_congr_fun (hs.inter (hS x)) fun u _ ↦ by
    rw [ENNReal.toReal_ofReal (mul_nonneg (hw x) (Real.rpow_nonneg (norm_nonneg u) _))]

private lemma integral_alphaStableKernel {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 ≤ w x)
    (α : ℝ) {S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ x, MeasurableSet (S x)) (x : EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → E) :
    ∫ u, g u ∂(alphaStableKernel w α S x) =
      ∫ u in S x, (w x * ‖u‖ ^ (-(d : ℝ) - α)) • g u
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) := by
  rw [← setIntegral_univ, setIntegral_alphaStableKernel hw α hS MeasurableSet.univ,
    Set.univ_inter]

private lemma integrableOn_min_one_norm_sq_alphaStable {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2) :
    IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α)) Set.univ volume := by
  rw [← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), integrableOn_union]
  refine ⟨(integrableOn_ball_alphaStable_sq hd hα2 zero_le_one).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_),
    (integrableOn_complBall_alphaStable_rpow hd hα0 zero_lt_one).mono'
      (by fun_prop) (ae_of_all _ fun u ↦ ?_)⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg u) _))]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.rpow_nonneg (norm_nonneg u) _)
  · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_min zero_le_one (sq_nonneg _))
      (Real.rpow_nonneg (norm_nonneg u) _)), Real.rpow_zero]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (norm_nonneg u) _)

private lemma isLevyMeasure_alphaStableKernel {d : ℕ} (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 ≤ w x) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) (S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    IsLevyMeasure (alphaStableKernel w α S x) := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  refine ⟨?_, lt_of_le_of_lt (lintegral_mono' Measure.restrict_le_self le_rfl) ?_⟩
  · rw [alphaStableKernel, Measure.restrict_apply
      (measurableSet_singleton (0 : EuclideanSpace ℝ (Fin d)))]
    exact withDensity_absolutelyContinuous _ _
      (measure_mono_null Set.inter_subset_left
        (MeasureTheory.measure_singleton (0 : EuclideanSpace ℝ (Fin d))))
  · have hmw : AEMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (w x * ‖u‖ ^ (-(d : ℝ) - α))) volume :=
      (measurable_const.mul (continuous_norm.measurable.pow_const _)).ennreal_ofReal.aemeasurable
    have hmg : AEMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (min (‖u‖ ^ 2) 1)) volume :=
      ((continuous_norm.pow 2).min continuous_const).measurable.ennreal_ofReal.aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hmw hmg, ← setLIntegral_univ]
    have hfin := ((integrableOn_min_one_norm_sq_alphaStable hd hα0 hα2).const_mul
      (w x)).hasFiniteIntegral
    refine lt_of_le_of_lt (setLIntegral_mono' MeasurableSet.univ fun u _ ↦ ?_) hfin
    dsimp only [Pi.mul_apply]
    have hnn1 : 0 ≤ w x * (min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α)) :=
      mul_nonneg (hw x) (mul_nonneg (le_min zero_le_one (sq_nonneg _))
        (Real.rpow_nonneg (norm_nonneg u) _))
    rw [min_comm (‖u‖ ^ 2) 1,
      ← ENNReal.ofReal_mul (mul_nonneg (hw x) (Real.rpow_nonneg (norm_nonneg u) _)),
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hnn1, mul_assoc, mul_comm (‖u‖ ^ (-(d : ℝ) - α))]

private lemma mem_levyTypeDomain_alphaStableKernel {d : ℕ} (hd : 0 < d)
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 ≤ w x) {p α : ℝ} (hp0 : 0 < p)
    (hpα : p < α) (hα2 : α < 2)
    (S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    radialPowerLyapunov p (canonicalRadialCutoff d p) ∈
      levyTypeDomain (alphaStableKernel w α S) := by
  rw [mem_levyTypeDomain_radialPowerLyapunov_iff hp0
    (isLevyMeasure_alphaStableKernel hd hw (hp0.trans hpα) hα2 S)
    (isRadialCutoff_canonicalRadialCutoff hp0)]
  intro x
  refine IntegrableOn.mono_measure ?_ Measure.restrict_le_self
  rw [IntegrableOn, restrict_withDensity (measurableSet_complBall0 1),
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ p *
      (ENNReal.ofReal (w x * ‖u‖ ^ (-(d : ℝ) - α))).toReal) =
      fun u ↦ w x * (‖u‖ ^ p * ‖u‖ ^ (-(d : ℝ) - α)) := by
    ext u
    rw [ENNReal.toReal_ofReal (mul_nonneg (hw x) (Real.rpow_nonneg (norm_nonneg u) _))]; ring
  rw [heq, complBall0_def]
  exact (integrableOn_complBall_alphaStable_rpow hd hpα zero_lt_one).const_mul (w x)

private lemma norm_levyTypeSymbol_alphaStable_le {d : ℕ} (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw : ∀ x, 0 ≤ w x) {α : ℝ} (hα0 : 0 < α)
    (hα2 : α < 2) {S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ x, MeasurableSet (S x)) (x ξ : EuclideanSpace ℝ (Fin d)) :
    ‖levyTypeSymbol ℓ (alphaStableKernel w α S) x ξ‖ ≤
      ‖ℓ x‖ * ‖ξ‖ + (2 + 3 * ‖ξ‖ ^ 2) *
        (w x * ∫ u : EuclideanSpace ℝ (Fin d) in Set.univ,
          min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α) ∂volume) := by
  refine (norm_levyTypeSymbol_le ℓ
    (isLevyMeasure_alphaStableKernel hd hw hα0 hα2 S x) ξ).trans ?_
  gcongr
  rw [integral_alphaStableKernel hw α hS, ← integral_const_mul, setIntegral_univ]
  have heq : (fun u : EuclideanSpace ℝ (Fin d) ↦
      (w x * ‖u‖ ^ (-(d : ℝ) - α)) • min (1 : ℝ) (‖u‖ ^ 2)) =
      fun u ↦ w x * (min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α)) := by
    ext u; simp only [smul_eq_mul]; ring
  rw [heq]
  have hfull : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
      w x * (min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(d : ℝ) - α))) volume :=
    integrableOn_univ.mp ((integrableOn_min_one_norm_sq_alphaStable hd hα0 hα2).const_mul (w x))
  exact setIntegral_le_integral hfull (ae_of_all _ fun u ↦ mul_nonneg (hw x)
    (mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg u) _)))

private lemma norm_one_sub_cexp_mul_I_le (θ : ℝ) :
    ‖1 - Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ |θ| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg θ), sq_abs, Complex.sq_norm, Complex.normSq_apply]
  have h1 : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
    have hc2 := Real.cos_two_mul (θ / 2); have hcs := Real.sin_sq_add_cos_sq (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc2; linarith
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
    exact sq_le_sq' (by linarith [abs_nonneg (Real.sin (θ / 2)), abs_nonneg (θ / 2)])
      Real.abs_sin_le_abs
  rw [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.sub_im,
    Complex.one_im, Complex.exp_ofReal_mul_I_im, zero_sub]
  nlinarith

private lemma hasVanishingLargeScaleSymbol_alphaStable {d : ℕ} (hd : 0 < d)
    (ℓ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hℓ : ∀ x, ‖ℓ x‖ ≤ max 1 ‖x‖ ^ (1 / 4 : ℝ))
    {w : EuclideanSpace ℝ (Fin d) → ℝ} (hw0 : ∀ x, 0 ≤ w x)
    (hw_le : ∀ x, w x ≤ max 1 ‖x‖ ^ (3 / 4 : ℝ))
    {S : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))}
    (hS : ∀ x, MeasurableSet (S x)) :
    HasVanishingLargeScaleSymbol (levyTypeSymbol ℓ (alphaStableKernel w (3 / 2) S)) := by
  intro ε hε
  have htend : Tendsto (fun R : ℝ ↦ (1 + 8 * unitSphereArea d) * R ^ (-(1 / 4 : ℝ)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul
      (1 + 8 * unitSphereArea d)
  obtain ⟨R₁, hR₁⟩ := Metric.tendsto_atTop.mp htend ε hε
  refine ⟨max 1 R₁, lt_of_lt_of_le zero_lt_one (le_max_left 1 R₁), fun R hR x hx ξ hξ ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left 1 R₁).trans hR
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hξ1 : ‖ξ‖ ≤ 1 := hξ.trans (inv_le_one_of_one_le₀ hR1)
  rw [levyTypeSymbol_apply]
  have h1 : ‖-((⟪ℓ x, ξ⟫ : ℂ) * Complex.I)‖ ≤ R ^ (-(1 / 4 : ℝ)) := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc |⟪ℓ x, ξ⟫| ≤ ‖ℓ x‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
      _ ≤ max 1 ‖x‖ ^ (1 / 4 : ℝ) * ‖ξ‖ := mul_le_mul_of_nonneg_right (hℓ x) (norm_nonneg _)
      _ ≤ R ^ (1 / 4 : ℝ) * R⁻¹ := mul_le_mul
          (Real.rpow_le_rpow (by positivity) (max_le hR1 hx) (by norm_num))
          hξ (norm_nonneg _) (Real.rpow_nonneg hR_pos.le _)
      _ = R ^ (-(3 / 4 : ℝ)) := by rw [← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; norm_num
      _ ≤ R ^ (-(1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hR1 (by norm_num)
  let dom : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦
    if ‖u‖ < 1 then 3 * (R⁻¹) ^ 2 * (‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - 3 / 2))
    else R⁻¹ * (‖u‖ * ‖u‖ ^ (-(d : ℝ) - 3 / 2))
  have hdom_int : Integrable dom volume := by
    rw [← integrableOn_univ,
      ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1), integrableOn_union]
    have hb1 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
        3 * (R⁻¹) ^ 2 * (‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - 3 / 2))) (Metric.ball 0 1) volume :=
      (integrableOn_ball_alphaStable_sq hd (α := (3 / 2 : ℝ))
        (by norm_num) zero_le_one).const_mul (3 * (R⁻¹) ^ 2)
    have hc1 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
        R⁻¹ * (‖u‖ ^ (1 : ℝ) * ‖u‖ ^ (-(d : ℝ) - 3 / 2))) (Metric.ball 0 1)ᶜ volume :=
      (integrableOn_complBall_alphaStable_rpow hd (p := 1) (α := (3 / 2 : ℝ))
        (by norm_num) zero_lt_one).const_mul R⁻¹
    refine ⟨hb1.congr_fun (fun u hu ↦ by
        rw [Metric.mem_ball, dist_zero_right] at hu; simp [dom, hu]) measurableSet_ball,
      hc1.congr_fun (fun u hu ↦ by
        rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] at hu
        dsimp only [dom]; rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), Real.rpow_one])
        measurableSet_ball.compl⟩
  have h2 : ‖∫ u, levyTypeSymbolIntegrand ξ u ∂(alphaStableKernel w (3 / 2) S x)‖ ≤
      8 * unitSphereArea d * R ^ (-(1 / 4 : ℝ)) := by
    have hpt : ∀ u, ‖(w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) • levyTypeSymbolIntegrand ξ u‖ ≤
        w x * dom u := fun u ↦ by
      rw [norm_smul, Real.norm_of_nonneg
        (mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg u) _))]
      dsimp only [dom]; split_ifs with hu
      · have hθ : |⟪ξ, u⟫| ≤ 1 := (abs_real_inner_le_norm ξ u).trans
          (by nlinarith [norm_nonneg ξ, norm_nonneg u])
        have hneg : 1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) + (⟪ξ, u⟫ : ℂ) * Complex.I =
            -(Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) - 1 - (⟪ξ, u⟫ : ℂ) * Complex.I) := by ring
        have h1' : ‖Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I) - 1 -
            (⟪ξ, u⟫ : ℂ) * Complex.I‖ ≤ ⟪ξ, u⟫ ^ 2 := by
          simpa [Complex.norm_real, Real.norm_eq_abs] using Complex.norm_exp_sub_one_sub_id_le
            (by simpa [Complex.norm_real, Real.norm_eq_abs] using hθ :
              ‖(⟪ξ, u⟫ : ℂ) * Complex.I‖ ≤ 1)
        have hsq : ⟪ξ, u⟫ ^ 2 ≤ (R⁻¹) ^ 2 * ‖u‖ ^ 2 := by
          have habs := (abs_real_inner_le_norm ξ u).trans (mul_le_mul_of_nonneg_right hξ
            (norm_nonneg u))
          calc ⟪ξ, u⟫ ^ 2 = |⟪ξ, u⟫| ^ 2 := (sq_abs _).symm
            _ ≤ (R⁻¹ * ‖u‖) ^ 2 := sq_le_sq' (by linarith [abs_nonneg ⟪ξ, u⟫]) habs
            _ = (R⁻¹) ^ 2 * ‖u‖ ^ 2 := by ring
        rw [levyTypeSymbolIntegrand_apply, ite_eq_left_iff.mpr (fun h ↦ (h hu).elim),
          hneg, norm_neg]
        nlinarith [mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg u) (-(d : ℝ) - 3 / 2)),
          sq_nonneg (R⁻¹), sq_nonneg ‖u‖]
      · rw [levyTypeSymbolIntegrand_apply, ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), add_zero]
        have hsub : ‖1 - Complex.exp ((⟪ξ, u⟫ : ℂ) * Complex.I)‖ ≤ R⁻¹ * ‖u‖ :=
          (norm_one_sub_cexp_mul_I_le _).trans ((abs_real_inner_le_norm ξ u).trans
            (mul_le_mul_of_nonneg_right hξ (norm_nonneg u)))
        nlinarith [mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg u) (-(d : ℝ) - 3 / 2))]
    have hle_dom : ∫ u in S x, ‖(w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) •
        levyTypeSymbolIntegrand ξ u‖ ∂volume ≤ w x * ∫ u, dom u ∂volume := by
      rw [← integral_const_mul]
      have hmeas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
          ‖(w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) • levyTypeSymbolIntegrand ξ u‖) := by
        have hci : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
            ((⟪ξ, u⟫ : ℂ) * Complex.I)) :=
          ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
            continuous_const).measurable
        have hsym : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
            levyTypeSymbolIntegrand ξ u) := by
          simp_rw [levyTypeSymbolIntegrand_def]
          exact (continuous_const.sub (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
              continuous_const))).measurable.add
            (hci.ite (measurableSet_lt continuous_norm.measurable measurable_const)
              measurable_const)
        exact ((measurable_const.mul (continuous_norm.measurable.pow_const _)).smul hsym).norm
      have hint_domw : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦ w x * dom u) volume :=
        hdom_int.const_mul (w x)
      have hint_norm : Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
          ‖(w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) • levyTypeSymbolIntegrand ξ u‖)
          (volume.restrict (S x)) :=
        (hint_domw.integrableOn (s := S x)).mono' hmeas.aestronglyMeasurable
          (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt u)
      calc ∫ u in S x, ‖(w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) •
              levyTypeSymbolIntegrand ξ u‖ ∂volume
          ≤ ∫ u in S x, w x * dom u ∂volume :=
            setIntegral_mono_on hint_norm hint_domw.integrableOn (hS x) fun u _ ↦ hpt u
        _ ≤ ∫ u, w x * dom u ∂volume :=
            setIntegral_le_integral hint_domw (ae_of_all _ fun u ↦
              mul_nonneg (hw0 x) (by dsimp only [dom]; split_ifs <;> positivity))
    have hint_dom_val : ∫ u, dom u ∂volume =
        3 * (R⁻¹) ^ 2 * (2 * unitSphereArea d) + R⁻¹ * (2 * unitSphereArea d) := by
      rw [← setIntegral_univ,
        ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1),
        setIntegral_union disjoint_compl_right measurableSet_ball.compl
          hdom_int.integrableOn hdom_int.integrableOn,
        setIntegral_congr_fun measurableSet_ball (fun u hu ↦ by
            rw [Metric.mem_ball, dist_zero_right] at hu; simp [dom, hu] :
            ∀ u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1,
              dom u = (3 * (R⁻¹) ^ 2) * (‖u‖ ^ 2 * ‖u‖ ^ (-(d : ℝ) - 3 / 2))),
        setIntegral_congr_fun measurableSet_ball.compl (fun u hu ↦ by
            rw [Set.mem_compl_iff, Metric.mem_ball, dist_zero_right] at hu
            dsimp only [dom]; rw [ite_eq_right_iff.mpr (fun h ↦ (hu h).elim), Real.rpow_one] :
            ∀ u ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)ᶜ,
              dom u = R⁻¹ * (‖u‖ ^ (1 : ℝ) * ‖u‖ ^ (-(d : ℝ) - 3 / 2))),
        integral_const_mul, integral_const_mul,
        integral_ball_alphaStable_sq hd (α := (3 / 2 : ℝ))
          (by norm_num) zero_le_one,
        integral_complBall_alphaStable_rpow hd (p := 1) (α := (3 / 2 : ℝ))
          (by norm_num) zero_lt_one]
      ring
    have hRinv_sq : (R⁻¹) ^ 2 ≤ R⁻¹ :=
      pow_le_of_le_one (inv_nonneg.mpr hR_pos.le) (inv_le_one_of_one_le₀ hR1) (by norm_num)
    have hdom_le : ∫ u, dom u ∂volume ≤ 8 * unitSphereArea d * R⁻¹ := by
      rw [hint_dom_val]; nlinarith [unitSphereArea_pos hd]
    have hwx_le : w x ≤ R ^ (3 / 4 : ℝ) :=
      (hw_le x).trans (Real.rpow_le_rpow (by positivity) (max_le hR1 hx) (by norm_num))
    calc ‖∫ u, levyTypeSymbolIntegrand ξ u ∂(alphaStableKernel w (3 / 2) S x)‖
        ≤ ∫ u, ‖levyTypeSymbolIntegrand ξ u‖ ∂(alphaStableKernel w (3 / 2) S x) :=
          norm_integral_le_integral_norm _
      _ = ∫ u in S x, (w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) •
            ‖levyTypeSymbolIntegrand ξ u‖ ∂volume := integral_alphaStableKernel hw0 _ hS _ _
      _ = ∫ u in S x, ‖(w x * ‖u‖ ^ (-(d : ℝ) - 3 / 2)) •
            levyTypeSymbolIntegrand ξ u‖ ∂volume :=
          setIntegral_congr_fun (hS x) fun u _ ↦ by
            rw [norm_smul, Real.norm_of_nonneg
              (mul_nonneg (hw0 x) (Real.rpow_nonneg (norm_nonneg u) _)), smul_eq_mul]
      _ ≤ w x * ∫ u, dom u ∂volume := hle_dom
      _ ≤ R ^ (3 / 4 : ℝ) * (8 * unitSphereArea d * R⁻¹) := mul_le_mul hwx_le hdom_le
          (integral_nonneg fun u ↦ by dsimp only [dom]; split_ifs <;> positivity)
          (Real.rpow_nonneg hR_pos.le _)
      _ = 8 * unitSphereArea d * R ^ (-(1 / 4 : ℝ)) := by
          rw [mul_comm (R ^ (3 / 4 : ℝ)), mul_assoc (8 * unitSphereArea d),
            ← Real.rpow_neg_one, ← Real.rpow_add hR_pos]; norm_num
  have hdist := (hR₁ R ((le_max_right 1 R₁).trans hR)).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (add_pos zero_lt_one
    (mul_pos (by norm_num) (unitSphereArea_pos hd))).le (Real.rpow_nonneg hR_pos.le _))] at hdist
  exact ((norm_add_le _ _).trans (by linarith)).trans hdist

/-- Radially symmetric $\alpha$-stable Lévy-type jump kernel
$\nu_4(x, \mathrm{d}u) = \|x\|^{3/4} \|u\|^{-2 - 3/2}\,\mathrm{d}u$ on $\mathbb{R}^2$. -/
@[expose] def kernel4 (x : EuclideanSpace ℝ (Fin 2)) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  alphaStableKernel (fun y ↦ ‖y‖ ^ (3 / 4 : ℝ)) (3 / 2) (fun _ ↦ Set.univ) x

/-- Definitional unfolding of `kernel4`. -/
theorem kernel4_def :
    kernel4 = fun x : EuclideanSpace ℝ (Fin 2) ↦
      alphaStableKernel (fun y ↦ ‖y‖ ^ (3 / 4 : ℝ)) (3 / 2) (fun _ ↦ Set.univ) x := rfl

/-- Pointwise evaluation of `kernel4`. -/
@[simp, grind =]
theorem kernel4_apply (x : EuclideanSpace ℝ (Fin 2)) :
    kernel4 x = alphaStableKernel (fun y ↦ ‖y‖ ^ (3 / 4 : ℝ)) (3 / 2) (fun _ ↦ Set.univ) x := rfl

/-- Inward sublinear drift $\ell_4(x) = -(\max(1, \|x\|))^{-3/4} x$ on $\mathbb{R}^2$. -/
@[expose] def drift4 (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  -((max 1 ‖x‖) ^ (-(3 / 4 : ℝ))) • x

/-- Definitional unfolding of `drift4`. -/
theorem drift4_def :
    drift4 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -((max 1 ‖x‖) ^ (-(3 / 4 : ℝ))) • x := rfl

/-- Pointwise evaluation of `drift4`. -/
@[simp, grind =]
theorem drift4_apply (x : EuclideanSpace ℝ (Fin 2)) :
    drift4 x = -((max 1 ‖x‖) ^ (-(3 / 4 : ℝ))) • x := rfl

private lemma hasBoundedContSymbol_kernel4
    (ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (hℓ_cont : Continuous ℓ)
    (hℓ_le : ∀ x, ‖ℓ x‖ ≤ max 1 ‖x‖ ^ (1 / 4 : ℝ)) :
    HasBoundedContSymbol (levyTypeSymbol ℓ kernel4) := by
  set I₀ : ℝ := ∫ u : EuclideanSpace ℝ (Fin 2) in Set.univ,
      min (1 : ℝ) (‖u‖ ^ 2) * ‖u‖ ^ (-(2 : ℝ) - 3 / 2) ∂volume
  refine ⟨fun R ↦ ⟨max 1 (max R 0) ^ (1 / 4 : ℝ) * max R 0 +
      (2 + 3 * (max R 0) ^ 2) * ((max R 0) ^ (3 / 4 : ℝ) * I₀), fun x hx ξ hξ ↦ ?_⟩,
    fun ξ ↦ ?_, fun x ↦ levyTypeSymbol_zero ℓ kernel4 x⟩
  · have hxm : ‖x‖ ≤ max R 0 := hx.trans (le_max_left R 0)
    have hξm : ‖ξ‖ ≤ max R 0 := hξ.trans (le_max_left R 0)
    have hI0 : 0 ≤ I₀ := setIntegral_nonneg MeasurableSet.univ fun u _ ↦
      mul_nonneg (le_min zero_le_one (sq_nonneg _)) (Real.rpow_nonneg (norm_nonneg u) _)
    have hℓm : ‖ℓ x‖ ≤ max 1 (max R 0) ^ (1 / 4 : ℝ) :=
      (hℓ_le x).trans (Real.rpow_le_rpow (by positivity)
        (max_le (le_max_left 1 _) (hxm.trans (le_max_right 1 _))) (by norm_num))
    have hwx : ‖x‖ ^ (3 / 4 : ℝ) ≤ (max R 0) ^ (3 / 4 : ℝ) :=
      Real.rpow_le_rpow (norm_nonneg _) hxm (by norm_num)
    have hle := norm_levyTypeSymbol_alphaStable_le (by norm_num : 0 < 2) ℓ
      (w := fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ (3 / 4 : ℝ))
      (fun y ↦ Real.rpow_nonneg (norm_nonneg y) _) (α := (3 / 2 : ℝ))
      (by norm_num) (by norm_num) (fun _ ↦ MeasurableSet.univ) x ξ
    rw [show ((2 : ℕ) : ℝ) = 2 by norm_num] at hle; exact hle.trans (by gcongr)
  · have heq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ levyTypeSymbol ℓ kernel4 x ξ) =
        fun x ↦ -((⟪ℓ x, ξ⟫ : ℂ) * Complex.I) + ((‖x‖ ^ (3 / 4 : ℝ) : ℝ) : ℂ) *
          ∫ u : EuclideanSpace ℝ (Fin 2), ((‖u‖ ^ (-(2 : ℝ) - 3 / 2) : ℝ) : ℂ) *
            levyTypeSymbolIntegrand ξ u ∂volume := by
      ext x
      rw [levyTypeSymbol_apply, kernel4, integral_alphaStableKernel
        (fun y ↦ Real.rpow_nonneg (norm_nonneg y) _) _ (fun _ ↦ MeasurableSet.univ),
        setIntegral_univ, ← integral_const_mul]
      congr 1; congr 1; funext u
      rw [Complex.real_smul, Complex.ofReal_mul, Nat.cast_ofNat, mul_assoc]
    rw [heq]
    exact (((Complex.continuous_ofReal.comp (hℓ_cont.inner continuous_const)).mul
      continuous_const).neg).add ((Complex.continuous_ofReal.comp
      (continuous_norm.rpow_const fun _ ↦ Or.inr (by norm_num))).mul continuous_const)

private lemma integral_annulus_alphaStable_mul_angleCos_eq_zero {d : ℕ}
    (w α r R : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ u in annulus0 r R, (w * ‖u‖ ^ (-(d : ℝ) - α)) * (‖u‖ * angleCos x u) ∂volume = 0 := by
  let T : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := LinearIsometryEquiv.neg ℝ
  have hpre : T ⁻¹' annulus0 r R = annulus0 r R := by ext u; simp [T, mem_annulus0_iff]
  have hT := T.measurePreserving.setIntegral_preimage_emb T.toHomeomorph.measurableEmbedding
    (fun u ↦ (w * ‖u‖ ^ (-(d : ℝ) - α)) * (‖u‖ * angleCos x u)) (annulus0 r R)
  rw [hpre] at hT
  have hneg : (fun u : EuclideanSpace ℝ (Fin d) ↦
      (w * ‖T u‖ ^ (-(d : ℝ) - α)) * (‖T u‖ * angleCos x (T u))) =
      fun u ↦ -((w * ‖u‖ ^ (-(d : ℝ) - α)) * (‖u‖ * angleCos x u)) := by ext u; simp [T]
  rw [hneg, integral_neg] at hT; linarith

private lemma phiDrift_kernel4_eq {x : EuclideanSpace ℝ (Fin 2)} (hx : 1 < ‖x‖) :
    phiDrift 0 kernel4 (1 / 2) x =
      2 * unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ) * (1 - ‖x‖ ^ (-(1 / 2 : ℝ))) := by
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx
  rw [phiDrift_apply, Pi.zero_apply, norm_zero, kernel4, setIntegral_alphaStableKernel
    (fun y ↦ Real.rpow_nonneg (norm_nonneg y) _) _ (fun _ ↦ MeasurableSet.univ)
    (measurableSet_annulus0 1 ‖x‖), Set.inter_univ]
  have heq : (fun u : EuclideanSpace ℝ (Fin 2) ↦
      (‖x‖ ^ (3 / 4 : ℝ) * ‖u‖ ^ (-(2 : ℝ) - 3 / 2)) • ‖u‖) =
      fun u ↦ ‖x‖ ^ (3 / 4 : ℝ) * (‖u‖ * ‖u‖ ^ (-(2 : ℝ) - 3 / 2)) := by
    ext u; simp only [smul_eq_mul]; ring
  have hcast2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [hcast2, heq, integral_const_mul, max_eq_right (mul_nonneg (Real.rpow_nonneg hx_pos.le _)
    (setIntegral_nonneg (measurableSet_annulus0 1 ‖x‖) fun u _ ↦
      mul_nonneg (norm_nonneg u) (Real.rpow_nonneg (norm_nonneg u) _)))]
  have hi := integral_annulus_alphaStable_norm_gt_one (by norm_num : 0 < 2)
    (by norm_num : (1 : ℝ) < 3 / 2) hx (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)
  simp only [Real.rpow_zero, mul_zero, hcast2] at hi
  rw [annulus0_def, hi, show (1 : ℝ) - 3 / 2 = -(1 / 2 : ℝ) by norm_num]
  have hpow : ‖x‖ ^ (1 / 2 - 1 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ) = ‖x‖ ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; norm_num
  calc ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (‖x‖ ^ (3 / 4 : ℝ) *
      (unitSphereArea 2 / (3 / 2 - 1) * (1 - ‖x‖ ^ (-(1 / 2 : ℝ)))))
      = 2 * unitSphereArea 2 * (‖x‖ ^ (1 / 2 - 1 : ℝ) * ‖x‖ ^ (3 / 4 : ℝ)) *
        (1 - ‖x‖ ^ (-(1 / 2 : ℝ))) := by ring
    _ = 2 * unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ) * (1 - ‖x‖ ^ (-(1 / 2 : ℝ))) := by rw [hpow]

/-- **Symmetric $\alpha$-stable jump kernel and vanishing drift ratio counterexample**:
For the radially symmetric $\alpha$-stable jump kernel `kernel4` ($\alpha = 3/2$, $\beta = 3/4$)
on $\mathbb{R}^2$ with $p = 1/2$, $\lambda = 1/2$, and either zero drift or inward drift
`drift4` ($\|\ell_4(x)\| = \|x\|^{1/4}$ for $\|x\| \ge 1$), `IsLevyMeasure`,
`V ∈ levyTypeDomain kernel4`, `HasBoundedContSymbol`, and `HasVanishingLargeScaleSymbol`
all hold, yet radial symmetry kills the annulus drift integral, so for every $\zeta > 0$
the negative drift inequality $\mathcal{L}^{\mathrm{drift}} V(x) \le -p \zeta
\phi^{\mathrm{drift}}(x)$ fails eventually as $\|x\| \to \infty$ (both for zero drift and for
`drift4`). -/
theorem erratum_symmetric_alphaStable_drift_counterexample :
    let p : ℝ := 1 / 2
    let V : EuclideanSpace ℝ (Fin 2) → ℝ :=
      radialPowerLyapunov p (canonicalRadialCutoff 2 p)
    (∀ x, IsLevyMeasure (kernel4 x)) ∧
    V ∈ levyTypeDomain kernel4 ∧
    HasBoundedContSymbol (levyTypeSymbol 0 kernel4) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol 0 kernel4) ∧
    HasBoundedContSymbol (levyTypeSymbol drift4 kernel4) ∧
    HasVanishingLargeScaleSymbol (levyTypeSymbol drift4 kernel4) ∧
    (∀ x : EuclideanSpace ℝ (Fin 2), 1 < ‖x‖ →
      driftGen 0 kernel4 V x = 0 ∧
      phiDrift 0 kernel4 p x =
        2 * unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ) * (1 - ‖x‖ ^ (-(1 / 2 : ℝ)))) ∧
    (∀ ζ > (0 : ℝ), ¬ ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin 2)),
      driftGen 0 kernel4 V x ≤ -p * ζ * phiDrift 0 kernel4 p x) ∧
    (∀ ζ > (0 : ℝ), ¬ ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin 2)),
      driftGen drift4 kernel4 V x ≤ -p * ζ * phiDrift drift4 kernel4 p x) := by
  intro p V
  have hw0 : ∀ y : EuclideanSpace ℝ (Fin 2), 0 ≤ ‖y‖ ^ (3 / 4 : ℝ) :=
    fun y ↦ Real.rpow_nonneg (norm_nonneg y) _
  have hw_le : ∀ y : EuclideanSpace ℝ (Fin 2), ‖y‖ ^ (3 / 4 : ℝ) ≤ max 1 ‖y‖ ^ (3 / 4 : ℝ) :=
    fun y ↦ Real.rpow_le_rpow (norm_nonneg y) (le_max_right 1 ‖y‖) (by norm_num)
  have hd_cont : Continuous drift4 :=
    (((continuous_const.max continuous_norm).rpow_const fun y ↦
      Or.inl (by linarith [le_max_left (1 : ℝ) ‖y‖])).neg).smul continuous_id
  have hd_le : ∀ y : EuclideanSpace ℝ (Fin 2), ‖drift4 y‖ ≤ max 1 ‖y‖ ^ (1 / 4 : ℝ) := fun y ↦ by
    set M : ℝ := max 1 ‖y‖
    have hM0 : 0 < M := zero_lt_one.trans_le (le_max_left 1 ‖y‖)
    rw [drift4, norm_smul, norm_neg, Real.norm_of_nonneg (Real.rpow_nonneg hM0.le _)]
    have hpow : M ^ (-(3 / 4 : ℝ)) * M = M ^ (1 / 4 : ℝ) := by
      nth_rw 2 [← Real.rpow_one M]; rw [← Real.rpow_add hM0]; norm_num
    calc M ^ (-(3 / 4 : ℝ)) * ‖y‖ ≤ M ^ (-(3 / 4 : ℝ)) * M :=
        mul_le_mul_of_nonneg_left (le_max_right 1 ‖y‖) (Real.rpow_nonneg hM0.le _)
      _ = M ^ (1 / 4 : ℝ) := hpow
  have hS : ∀ _ : EuclideanSpace ℝ (Fin 2),
      MeasurableSet (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) := fun _ ↦ MeasurableSet.univ
  have hlevy : ∀ x, IsLevyMeasure (kernel4 x) :=
    isLevyMeasure_alphaStableKernel (by norm_num) hw0
      (α := (3 / 2 : ℝ)) (by norm_num) (by norm_num) _
  have hdom : V ∈ levyTypeDomain kernel4 := mem_levyTypeDomain_alphaStableKernel
    (by norm_num) hw0 (p := (1 / 2 : ℝ)) (α := (3 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) _
  have hj_zero : ∀ x : EuclideanSpace ℝ (Fin 2),
      ∫ u in annulus0 1 ‖x‖, ‖u‖ * angleCos x u ∂(kernel4 x) = 0 := fun x ↦ by
    rw [kernel4, setIntegral_alphaStableKernel hw0 _ hS (measurableSet_annulus0 1 ‖x‖),
      Set.inter_univ]
    simp_rw [smul_eq_mul]; exact integral_annulus_alphaStable_mul_angleCos_eq_zero _ _ 1 ‖x‖ x
  have hdrift0 : ∀ x : EuclideanSpace ℝ (Fin 2), 1 < ‖x‖ →
      driftGen 0 kernel4 V x = 0 ∧
      phiDrift 0 kernel4 p x =
        2 * unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ) * (1 - ‖x‖ ^ (-(1 / 2 : ℝ))) := fun x hx ↦ by
    dsimp only [V, p]
    rw [driftGen_radialPowerLyapunov_eq 0 (1 / 2)
      (isRadialCutoff_canonicalRadialCutoff (by norm_num)) (hlevy x) hx, Pi.zero_apply, norm_zero,
      zero_mul, zero_add, hj_zero x, mul_zero]
    exact ⟨rfl, phiDrift_kernel4_eq hx⟩
  have h4_half : ∀ {x : EuclideanSpace ℝ (Fin 2)}, 4 ≤ ‖x‖ → ‖x‖ ^ (-(1 / 2 : ℝ)) ≤ 1 / 2 := by
    intro x hx
    have h4 : (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (by norm_num)]; norm_num
    linarith [Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4) hx
      (by norm_num : -(1 / 2 : ℝ) ≤ 0)]
  have hphi4_low : ∀ x : EuclideanSpace ℝ (Fin 2), 4 ≤ ‖x‖ →
      unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ) ≤ phiDrift drift4 kernel4 p x := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := by linarith
    have hmax : phiDrift 0 kernel4 p x ≤ phiDrift drift4 kernel4 p x := by
      rw [phiDrift_apply, phiDrift_apply, Pi.zero_apply, norm_zero]
      exact mul_le_mul_of_nonneg_left (max_le_max_right _ (norm_nonneg _))
        (Real.rpow_nonneg hx_pos.le _)
    rw [(hdrift0 x (by linarith)).2] at hmax; have hpow4 := h4_half hx
    have hpos1 := mul_nonneg (unitSphereArea_nonneg 2) (Real.rpow_nonneg hx_pos.le (1 / 4 : ℝ))
    nlinarith
  have hgen4_eq : ∀ x : EuclideanSpace ℝ (Fin 2), 4 ≤ ‖x‖ →
      driftGen drift4 kernel4 V x = -(1 / 2 : ℝ) * ‖x‖ ^ (-(1 / 4 : ℝ)) := fun x hx ↦ by
    have hx_pos : 0 < ‖x‖ := by linarith
    dsimp only [V]
    rw [driftGen_radialPowerLyapunov_eq drift4 (1 / 2)
      (isRadialCutoff_canonicalRadialCutoff (by norm_num))
      (hlevy x) (by linarith : 1 < ‖x‖), hj_zero x, add_zero, drift4,
      max_eq_right (by linarith : 1 ≤ ‖x‖),
      angleCos_smul_self_of_neg (norm_ne_zero_iff.mp hx_pos.ne')
        (neg_lt_zero.mpr (Real.rpow_pos_of_pos hx_pos _)), norm_smul, norm_neg,
      Real.norm_of_nonneg (Real.rpow_nonneg hx_pos.le _)]
    have hpow : ‖x‖ ^ ((1 / 2 : ℝ) - 1) * (‖x‖ ^ (-(3 / 4 : ℝ)) * ‖x‖) =
        ‖x‖ ^ (-(1 / 4 : ℝ)) := by
      nth_rw 3 [← Real.rpow_one ‖x‖]
      rw [← Real.rpow_add hx_pos, ← Real.rpow_add hx_pos]; norm_num
    linarith
  have htop_fn : ∀ ζ > (0 : ℝ), Tendsto (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) * ζ * unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ))
      (cobounded (EuclideanSpace ℝ (Fin 2))) atTop := fun ζ hζ ↦
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp
      tendsto_norm_cobounded_atTop).const_mul_atTop
      (mul_pos (mul_pos (by norm_num) hζ) (unitSphereArea_pos (by norm_num : 0 < 2)))
  have h4f : ∀ᶠ x : EuclideanSpace ℝ (Fin 2) in cobounded (EuclideanSpace ℝ (Fin 2)), 4 ≤ ‖x‖ :=
    (eventually_norm_gt_cobounded 4).mono fun _ hx ↦ hx.le
  have hneBot : (cobounded (EuclideanSpace ℝ (Fin 2))).NeBot := cobounded_neBot_dim (by norm_num)
  refine ⟨hlevy, hdom,
    hasBoundedContSymbol_kernel4 0 continuous_zero
      (fun _ ↦ by rw [Pi.zero_apply, norm_zero]; positivity),
    hasVanishingLargeScaleSymbol_alphaStable (by norm_num) 0
      (fun _ ↦ by rw [Pi.zero_apply, norm_zero]; positivity) hw0 hw_le hS,
    hasBoundedContSymbol_kernel4 drift4 hd_cont hd_le,
    hasVanishingLargeScaleSymbol_alphaStable (by norm_num) drift4 hd_le hw0 hw_le hS,
    hdrift0, fun ζ hζ hev ↦ ?_, fun ζ hζ hev ↦ ?_⟩
  · obtain ⟨x, hx4, hx_le, hx_gt⟩ :=
      (h4f.and (hev.and ((htop_fn ζ hζ).eventually (eventually_gt_atTop 0)))).exists
    dsimp only [p] at hx_le; obtain ⟨hdr, hphi⟩ := hdrift0 x (by linarith); have h0 := h4_half hx4
    have hphi_low : unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ) ≤ phiDrift 0 kernel4 (1 / 2) x := by
      rw [hphi]
      nlinarith [unitSphereArea_pos (by norm_num : 0 < 2),
        Real.rpow_pos_of_pos (by linarith : 0 < ‖x‖) (1 / 4 : ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left hphi_low (by positivity : 0 ≤ (1 / 2 : ℝ) * ζ)]
  · obtain ⟨x, hx4, hx_le, hx_gt⟩ :=
      (h4f.and (hev.and ((htop_fn ζ hζ).eventually (eventually_gt_atTop 1)))).exists
    dsimp only [p] at hx_le
    have hpow_le : ‖x‖ ^ (-(1 / 4 : ℝ)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by linarith : 1 ≤ ‖x‖) (by norm_num)
    have hmul : (1 / 2 : ℝ) * ζ * (unitSphereArea 2 * ‖x‖ ^ (1 / 4 : ℝ)) ≤
        (1 / 2 : ℝ) * ζ * phiDrift drift4 kernel4 (1 / 2) x :=
      mul_le_mul_of_nonneg_left (hphi4_low x hx4) (by positivity)
    linarith [hgen4_eq x hx4]

/-! ### 3. State-Variable Oscillatory Factor in $q(x, \xi)$ -/

private lemma not_integrableOn_ball_alphaStable_zero {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα : 0 < α) :
    ¬ IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (-(d : ℝ) - α))
      (Metric.ball 0 1) volume := by
  intro hint
  rw [integrableOn_ball_comp_norm_iff hd (fun r : ℝ ↦ r ^ (-(d : ℝ) - α)) zero_le_one,
    intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hint
  have hIoc_mul : IntegrableOn (fun r : ℝ ↦ unitSphereArea d * r ^ (-α - 1))
      (Set.Ioc 0 1) volume := by
    refine hint.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    simp only [smul_eq_mul]
    rw [← Real.rpow_natCast r (d - 1), hd1, mul_assoc, ← Real.rpow_add hr.1]
    congr 2; ring
  have hIoc_inv : IntegrableOn
      (fun r : ℝ ↦ (unitSphereArea d)⁻¹ * (unitSphereArea d * r ^ (-α - 1)))
      (Set.Ioc 0 1) volume := hIoc_mul.const_mul (unitSphereArea d)⁻¹
  have hIoc : IntegrableOn (fun r : ℝ ↦ r ^ (-α - 1)) (Set.Ioc 0 1) volume :=
    hIoc_inv.congr_fun (fun r _ ↦ by
      simp [← mul_assoc, inv_mul_cancel₀ (unitSphereArea_pos hd).ne']) measurableSet_Ioc
  set I : ℝ := ∫ r in Set.Ioc (0 : ℝ) 1, r ^ (-α - 1) ∂volume
  set M : ℝ := max 1 I + 1
  set ε : ℝ := Real.exp (-M)
  have hε_pos : 0 < ε := Real.exp_pos (-M)
  have hε_lt : ε < 1 := Real.exp_lt_one_iff.mpr (by linarith [show (0 : ℝ) < M by positivity])
  have hsub : Set.Ioc ε 1 ⊆ Set.Ioc (0 : ℝ) 1 := Set.Ioc_subset_Ioc_left hε_pos.le
  have hinv_int : IntegrableOn (fun r : ℝ ↦ r⁻¹) (Set.Ioc ε 1) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le hε_lt.le]
    exact intervalIntegral.intervalIntegrable_inv (fun r hr ↦ by
      rw [Set.uIcc_of_le hε_lt.le] at hr; exact (hε_pos.trans_le hr.1).ne') continuousOn_id
  have hmono1 : ∫ r in Set.Ioc ε 1, r⁻¹ ∂volume ≤ ∫ r in Set.Ioc ε 1, r ^ (-α - 1) ∂volume := by
    refine setIntegral_mono_on hinv_int (hIoc.mono_set hsub) measurableSet_Ioc fun r hr ↦ ?_
    rw [← Real.rpow_neg_one r]
    exact Real.rpow_le_rpow_of_exponent_ge (hε_pos.trans hr.1) hr.2 (by linarith)
  have hmono2 : ∫ r in Set.Ioc ε 1, r ^ (-α - 1) ∂volume ≤ I :=
    setIntegral_mono_set hIoc (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦
      Real.rpow_nonneg hr.1.le _) (Eventually.of_forall hsub)
  have hlog_eq : ∫ r in Set.Ioc ε 1, r⁻¹ ∂volume = M := by
    rw [← intervalIntegral.integral_of_le hε_lt.le, integral_inv_of_pos hε_pos zero_lt_one,
      div_eq_mul_inv, one_mul, Real.log_inv, Real.log_exp, neg_neg]
  linarith [lt_of_le_of_lt (le_max_right 1 I) (lt_add_one _)]

/-- **State-variable oscillatory factor in $q(x, \xi)$ counterexample**:
For any dimension $d > 0$, stability index $\alpha \in (0, 1)$, and $\xi, x \in \mathbb{R}^d$
with $e^{i \langle \xi, x \rangle} \neq 1$, replacing the jump variable $u$ by the state
variable $x$ inside $1 - e^{i \langle \xi, x \rangle}$ produces a function that is not
integrable against the $\alpha$-stable jump measure $\nu(x, \mathrm{d}u) =
\|u\|^{-d - \alpha}\,\mathrm{d}u$ (near $u = 0$, the linear compensator $\|u\| \cdot
\|u\|^{-d - \alpha}$ is integrable for $\alpha < 1$, whereas $(1 - e^{i \langle \xi, x \rangle})
\|u\|^{-d - \alpha}$ is not). -/
theorem erratum_symbol_state_variable_nonintegrable {d : ℕ} (hd : 0 < d)
    {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (ξ x : EuclideanSpace ℝ (Fin d))
    (hexp : Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I) ≠ 1) :
    ¬ Integrable (fun u : EuclideanSpace ℝ (Fin d) ↦
        (1 - Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I)) +
          if ‖u‖ < 1 then ((⟪ξ, u⟫ : ℂ) * Complex.I) else 0)
      (alphaStableKernel (fun _ ↦ 1) α (fun _ ↦ Set.univ) x) := by
  intro hf
  set c : ℂ := 1 - Complex.exp ((⟪ξ, x⟫ : ℂ) * Complex.I)
  have hc0 : c ≠ 0 := sub_ne_zero.mpr hexp.symm
  have hball := hf.integrableOn (s := Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
  rw [IntegrableOn, alphaStableKernel, Measure.restrict_univ,
    restrict_withDensity measurableSet_ball,
    integrable_withDensity_iff_integrable_smul₀' (by fun_prop)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hball
  have hball' : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      (ENNReal.ofReal (1 * ‖u‖ ^ (-(d : ℝ) - α))).toReal •
        (c + if ‖u‖ < 1 then ((⟪ξ, u⟫ : ℂ) * Complex.I) else 0))
      (Metric.ball 0 1) volume := hball
  have hf_vol : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ (-(d : ℝ) - α) • (c + ((⟪ξ, u⟫ : ℂ) * Complex.I)))
      (Metric.ball 0 1) volume := by
    refine hball'.congr_fun (fun u hu ↦ ?_) measurableSet_ball
    rw [Metric.mem_ball, dist_zero_right] at hu; dsimp only
    rw [one_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg u) _),
      ite_eq_left_iff.mpr (fun h ↦ (h hu).elim)]
  have hnorm_lin : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ * ‖u‖ ^ (-(d : ℝ) - α)) (Metric.ball 0 1) volume := by
    rw [integrableOn_ball_comp_norm_iff hd (fun r : ℝ ↦ r * r ^ (-(d : ℝ) - α)) zero_le_one,
      intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hint_rpow : IntegrableOn (fun r : ℝ ↦ unitSphereArea d * r ^ (-α))
        (Set.Ioc 0 1) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      exact (intervalIntegral.intervalIntegrable_rpow' (by linarith [hα.2] : -1 < -α)).const_mul
        (unitSphereArea d)
    refine hint_rpow.congr_fun (fun r hr ↦ ?_) measurableSet_Ioc
    have hd1 : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by rw [Nat.cast_sub hd, Nat.cast_one]
    simp only [smul_eq_mul]; rw [← Real.rpow_natCast r (d - 1), hd1, mul_assoc]
    congr 1
    calc r ^ (-α) = r ^ (((d : ℝ) - 1) + (1 + (-(d : ℝ) - α))) := by congr 1; ring
      _ = r ^ ((d : ℝ) - 1) * (r ^ (1 : ℝ) * r ^ (-(d : ℝ) - α)) := by
          rw [Real.rpow_add hr.1, Real.rpow_add hr.1]
      _ = r ^ ((d : ℝ) - 1) * (r * r ^ (-(d : ℝ) - α)) := by rw [Real.rpow_one]
  have hlin_meas : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ (-(d : ℝ) - α) • ((⟪ξ, u⟫ : ℂ) * Complex.I)) :=
    (continuous_norm.measurable.pow_const _).smul
      ((Complex.continuous_ofReal.comp (continuous_const.inner continuous_id)).mul
        continuous_const).measurable
  have hlin_vol : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ (-(d : ℝ) - α) • ((⟪ξ, u⟫ : ℂ) * Complex.I)) (Metric.ball 0 1) volume := by
    refine (hnorm_lin.const_mul ‖ξ‖).mono' hlin_meas.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    calc ‖u‖ ^ (-(d : ℝ) - α) * |⟪ξ, u⟫|
        ≤ ‖u‖ ^ (-(d : ℝ) - α) * (‖ξ‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm ξ u)
            (Real.rpow_nonneg (norm_nonneg u) _)
      _ = ‖ξ‖ * (‖u‖ * ‖u‖ ^ (-(d : ℝ) - α)) := by ring
  have hc_vol : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ (-(d : ℝ) - α) • c)
      (Metric.ball 0 1) volume :=
    (hf_vol.sub hlin_vol).congr_fun (fun u _ ↦ by simp [smul_add]) measurableSet_ball
  have hmul : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖c‖⁻¹ * ‖‖u‖ ^ (-(d : ℝ) - α) • c‖) (Metric.ball 0 1) volume :=
    hc_vol.norm.const_mul ‖c‖⁻¹
  exact not_integrableOn_ball_alphaStable_zero hd hα.1 (hmul.congr_fun (fun u _ ↦ by
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
      mul_left_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0), mul_one]) measurableSet_ball)

/-! ### 4. Domain Non-Integrability for $\alpha \le p < 1$ -/

/-- **Non-integrability counterexample for $\alpha \le p < 1$**:
For any dimension $d > 0$, exponents $0 < \alpha \le p < 1$, and radial cutoff $\varphi$
satisfying `IsRadialCutoff p φ`, the radial Lyapunov function $V(x) = 1 + \varphi(x)^p$ does not
belong to `levyTypeDomain` for the $\alpha$-stable jump kernel $\nu(x, \mathrm{d}u) =
\|u\|^{-d - \alpha}\,\mathrm{d}u$. -/
theorem erratum_alphaStable_integrability_counterexample {d : ℕ} (hd : 0 < d)
    {α p : ℝ} (hα : 0 < α) (hαp : α ≤ p) (hp1 : p < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ) :
    radialPowerLyapunov p φ ∉
      levyTypeDomain (alphaStableKernel (fun _ ↦ 1) α (fun _ ↦ Set.univ)) := by
  intro hmem
  have hν := isLevyMeasure_alphaStableKernel hd (fun _ ↦ zero_le_one) hα
    (hαp.trans_lt (hp1.trans one_lt_two)) (fun _ ↦ Set.univ)
  have hint := (mem_levyTypeDomain_radialPowerLyapunov_iff (hα.trans_le hαp) hν hφ).mp hmem 0
  rw [complBall0_def, alphaStableKernel, Measure.restrict_univ, IntegrableOn,
    restrict_withDensity measurableSet_ball.compl,
    integrable_withDensity_iff (by fun_prop) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hint
  have hint0 : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      ‖u‖ ^ p * (ENNReal.ofReal (1 * ‖u‖ ^ (-(d : ℝ) - α))).toReal)
      (Metric.ball 0 1)ᶜ volume := hint
  exact not_integrableOn_complBall_alphaStable_rpow hd hαp zero_lt_one (hint0.congr_fun
    (fun u _ ↦ by
      dsimp only
      rw [ENNReal.toReal_ofReal (mul_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg u) _)),
        one_mul]) measurableSet_ball.compl)

end AlphaStableCounterexamples

end Papers.arxiv_2509_19177
