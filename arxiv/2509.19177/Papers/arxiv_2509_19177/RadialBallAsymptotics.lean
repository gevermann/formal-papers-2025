module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yana Mokanu, "On ergodic property of some
   Lévy-type processes in $\mathbb{R}^d$", arXiv:2509.19177v1, https://arxiv.org/abs/2509.19177.
   Source paper dedicated to the public domain under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4 under Apache-2.0 (see formalization.yaml); no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2509_19177.GeneratorDecomposition
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Radial Small-Jump Ball Asymptotics

Second-order radial Taylor integral remainder and asymptotic small-jump ball bounds for radial
power Lyapunov functions $V(x) = 1 + \varphi(x)^p$ ($0 < p < 1$).

## Main declarations

- `taylor_integral_remainder_unit`: 1D second-order Taylor integral remainder on $[0, 1]$.
- `norm_add_smul_mem_Icc`: uniform norm bounds along $x + \theta u$ for
  $u \in \mathcal{B}(\|x\|^\lambda)$.
- `radialPowerLyapunov_taylor_remainder`: exact second-order Taylor representation of
  $V(x + u) - V(x) - \langle \nabla V(x), u \rangle$.
- `angleCos_add_smul_sq_ge`: directional cosine lower bound along $x + \theta u$.
- `integral_one_sub_mul_norm_rpow_bounds`: two-sided weighted radial moment bounds.
- `ballPrefactorPos`, `ballPrefactorNeg`, `tendsto_ballPrefactorPos`, `tendsto_ballPrefactorNeg`:
  small-jump asymptotic prefactors and their convergence to $1$ as $\|x\| \to \infty$.
- `ballGen_le`, `eventually_ballGen_le_add_eps`, `ballGen_sub_le_isLittleO_phiBallPos`,
  `eventually_ballGen_le_mul_isLittleO`: non-asymptotic and asymptotic small-jump ball estimates.

## Source correspondence

- `GeneralArxiv.tex` (`arXiv:2509.19177v1`), Sections 2–3,
  Lemma 2.1.

## Formalization notes

- In Lemma 2.1 of the source manuscript, the second-order Taylor integral remainder
  $g(1) - g(0) - g'(0) = \int_0^1 (1 - \theta) g''(\theta)\,\mathrm{d}\theta$ was
  written with an extraneous factor $\frac{1}{2}$ in front of the integral, leading to a
  $\frac{p}{4}$ factor instead of the true $\frac{p}{2}$ factor on the small-jump
  ball term.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set Bornology Metric Asymptotics
open scoped ENNReal RealInnerProductSpace Interval

namespace Papers.arxiv_2509_19177

/-! ### 1. 1D Second-Order Taylor Integral Remainder and Radial Ball Hessian Estimates -/

section RadialBallEstimates

variable {d : ℕ}

/-- One-dimensional second-order Taylor formula with integral remainder on $[0, 1]$:
$g(1) - g(0) - g'(0) = \int_0^1 (1 - \theta) g''(\theta)\,\mathrm{d}\theta$. -/
theorem taylor_integral_remainder_unit {g g' g'' : ℝ → ℝ}
    (hg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' θ) θ)
    (hg' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' θ) θ)
    (hg'' : IntervalIntegrable g'' volume 0 1) :
    g 1 - g 0 - g' 0 = ∫ θ in (0 : ℝ)..1, (1 - θ) * g'' θ := by
  have hu : ∀ θ ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := fun θ _ ↦ by
    have hd := (hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id θ)
    have hval : (0 : ℝ) - 1 = -1 := by ring
    exact hval ▸ hd
  have hv : ∀ θ ∈ [[(0 : ℝ), 1]], HasDerivAt g' (g'' θ) θ := fun θ hθ ↦ by
    rw [uIcc_of_le zero_le_one] at hθ
    exact hg' θ hθ
  have hu' : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℝ)) volume 0 1 :=
    intervalIntegrable_const
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hg''
  have hg'_cont : ContinuousOn g' (Set.Icc (0 : ℝ) 1) := fun θ hθ ↦
    (hg' θ hθ).continuousAt.continuousWithinAt
  have hg'_int : IntervalIntegrable g' volume 0 1 :=
    hg'_cont.intervalIntegrable_of_Icc zero_le_one
  have hftc : ∫ θ in (0 : ℝ)..1, g' θ = g 1 - g 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ hθ ↦ hg θ (uIcc_of_le (zero_le_one (α := ℝ)) ▸ hθ)) hg'_int
  have hneg : ∫ θ in (0 : ℝ)..1, (-1 : ℝ) * g' θ = -(g 1 - g 0) := by
    simp_rw [neg_one_mul, intervalIntegral.integral_neg, hftc]
  rw [hibp, hneg]
  ring

private lemma integral_one_sub_unit : ∫ θ in (0 : ℝ)..1, (1 - θ : ℝ) = 1 / 2 := by
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ : ℝ)) volume 0 1 :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id
  have hderiv : ∀ θ ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ ↦ t - t ^ 2 / 2) (1 - θ) θ := fun θ _ ↦ by
    have hd := (hasDerivAt_id θ).sub ((hasDerivAt_pow 2 θ).div_const 2)
    have hval : (1 : ℝ) - 2 * θ ^ (2 - 1) / 2 = 1 - θ := by ring
    exact hval ▸ hd
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  norm_num

private lemma norm_sub_rpow_pos_of_one_lt {x : EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} (hx : 1 < ‖x‖ - ‖x‖ ^ lam) :
    1 < ‖x‖ ∧ 0 < ‖x‖ ∧ 0 < 1 - ‖x‖ ^ (lam - 1) ∧
      ‖x‖ - ‖x‖ ^ lam = ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) := by
  have hx_gt : 1 < ‖x‖ := by linarith [Real.rpow_nonneg (norm_nonneg x) lam]
  have hx_pos : 0 < ‖x‖ := zero_lt_one.trans hx_gt
  have hpow_eq : ‖x‖ ^ lam = ‖x‖ * ‖x‖ ^ (lam - 1) := by
    conv_lhs => rw [show lam = 1 + (lam - 1) by ring]
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  have hfactor : ‖x‖ - ‖x‖ ^ lam = ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) := by
    rw [hpow_eq]; ring
  have hsub_pos : 0 < 1 - ‖x‖ ^ (lam - 1) := by
    have hmul_pos : 0 < ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) := by linarith
    exact pos_of_mul_pos_right hmul_pos hx_pos.le
  exact ⟨hx_gt, hx_pos, hsub_pos, hfactor⟩

/-- Uniform norm bounds along the line segment $x + \theta u$ ($\theta \in [0, 1]$) for small
jumps $u \in \mathcal{B}(\|x\|^\lambda)$ when $1 < \|x\| - \|x\|^\lambda$. -/
theorem norm_add_smul_mem_Icc {x u : EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} (hx : 1 < ‖x‖ - ‖x‖ ^ lam)
    (hu : u ∈ openBall0 (‖x‖ ^ lam)) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    1 < ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) ∧
      ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) ≤ ‖x + θ • u‖ ∧
      ‖x + θ • u‖ ≤ ‖x‖ * (1 + ‖x‖ ^ (lam - 1)) := by
  obtain ⟨_, hx_pos, _, hfactor⟩ := norm_sub_rpow_pos_of_one_lt hx
  rw [mem_openBall0_iff] at hu
  have hpow_eq : ‖x‖ ^ lam = ‖x‖ * ‖x‖ ^ (lam - 1) := by
    conv_lhs => rw [show lam = 1 + (lam - 1) by ring]
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  have hθu : θ * ‖u‖ ≤ ‖x‖ ^ lam :=
    (mul_le_of_le_one_left (norm_nonneg u) hθ.2).trans hu.le
  have hnorm_smul : ‖θ • u‖ = θ * ‖u‖ := by
    rw [norm_smul, Real.norm_of_nonneg hθ.1]
  have hlower : ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) ≤ ‖x + θ • u‖ := by
    have htri : ‖x‖ - ‖θ • u‖ ≤ ‖x + θ • u‖ := by
      have h1 : ‖x‖ ≤ ‖x + θ • u‖ + ‖-(θ • u)‖ := by
        simpa only [add_neg_cancel_right] using norm_add_le (x + θ • u) (-(θ • u))
      rw [norm_neg] at h1
      linarith
    linarith [hfactor, hnorm_smul, hθu]
  have hupper : ‖x + θ • u‖ ≤ ‖x‖ * (1 + ‖x‖ ^ (lam - 1)) := by
    have htri : ‖x + θ • u‖ ≤ ‖x‖ + ‖θ • u‖ := norm_add_le x (θ • u)
    have hrhs : ‖x‖ + ‖x‖ ^ lam = ‖x‖ * (1 + ‖x‖ ^ (lam - 1)) := by
      rw [hpow_eq]; ring
    linarith [htri, hnorm_smul, hθu, hrhs]
  exact ⟨hfactor ▸ hx, hlower, hupper⟩

/-- Exact second-order Taylor integral representation of the small-jump remainder
$V(x + u) - V(x) - \langle \nabla V(x), u \rangle$ for $V(x) = 1 + \varphi(x)^p$ when
$u \in \mathcal{B}(\|x\|^\lambda)$ and $1 < \|x\| - \|x\|^\lambda$. -/
theorem radialPowerLyapunov_taylor_remainder
    {p lam : ℝ}
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x u : EuclideanSpace ℝ (Fin d)} (hx : 1 < ‖x‖ - ‖x‖ ^ lam)
    (hu : u ∈ openBall0 (‖x‖ ^ lam)) :
    radialPowerLyapunov p φ (x + u) - radialPowerLyapunov p φ x -
        ⟪eucGrad (radialPowerLyapunov p φ) x, u⟫ =
      ∫ θ in (0 : ℝ)..1, (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
        (1 + (p - 2) * angleCos u (x + θ • u) ^ 2)) := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  by_cases hu0 : u = 0
  · subst hu0
    simp [V]
  · have hseg_gt : ∀ θ ∈ Set.Icc (0 : ℝ) 1, 1 < ‖x + θ • u‖ := fun θ hθ ↦ by
      obtain ⟨h1, h2, _⟩ := norm_add_smul_mem_Icc hx hu hθ
      exact h1.trans_le h2
    have hseg_ne : ∀ θ ∈ Set.Icc (0 : ℝ) 1, x + θ • u ≠ 0 := fun θ hθ ↦
      norm_ne_zero_iff.mp (zero_lt_one.trans (hseg_gt θ hθ)).ne'
    let g : ℝ → ℝ := fun θ ↦ V (x + θ • u)
    let g' : ℝ → ℝ := fun θ ↦ p * ‖x + θ • u‖ ^ (p - 2) * ⟪x + θ • u, u⟫
    let g'' : ℝ → ℝ := fun θ ↦ p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
      (1 + (p - 2) * angleCos u (x + θ • u) ^ 2)
    have hline : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ x + t • u) u θ := fun θ ↦ by
      simpa using (hasDerivAt_id θ).smul_const u |>.const_add x
    have hq : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ ‖x + t • u‖ ^ 2)
        (2 * ⟪x + θ • u, u⟫) θ := fun θ ↦ by
      have heq_q : (fun t : ℝ ↦ ‖x + t • u‖ ^ 2) =
          fun t : ℝ ↦ ‖x‖ ^ 2 + 2 * ⟪x, u⟫ * t + ‖u‖ ^ 2 * t ^ 2 := by
        ext t
        rw [← real_inner_self_eq_norm_sq (x + t • u), inner_add_left, inner_add_right,
          inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
          real_inner_self_eq_norm_sq, real_inner_comm u x]
        ring
      rw [heq_q]
      have hd1 : HasDerivAt (fun t : ℝ ↦ ‖x‖ ^ 2 + 2 * ⟪x, u⟫ * t + ‖u‖ ^ 2 * t ^ 2)
          (0 + 2 * ⟪x, u⟫ * 1 + ‖u‖ ^ 2 * (2 * θ ^ (2 - 1))) θ :=
        ((hasDerivAt_const θ (‖x‖ ^ 2)).add
          ((hasDerivAt_id θ).const_mul (2 * ⟪x, u⟫))).add
          ((hasDerivAt_pow 2 θ).const_mul (‖u‖ ^ 2))
      have hval : 0 + 2 * ⟪x, u⟫ * 1 + ‖u‖ ^ 2 * (2 * θ ^ (2 - 1)) = 2 * ⟪x + θ • u, u⟫ := by
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
        ring
      exact hval ▸ hd1
    have hpow_deriv : ∀ (q_exp r1 r2 : ℝ) (θ : ℝ), x + θ • u ≠ 0 →
        r1 = 2 * q_exp → r2 = 2 * q_exp - 2 →
        HasDerivAt (fun t : ℝ ↦ ‖x + t • u‖ ^ r1)
          (r1 * ‖x + θ • u‖ ^ r2 * ⟪x + θ • u, u⟫) θ :=
      fun q_exp r1 r2 θ hy hr1 hr2 ↦ by
        subst hr1 hr2
        have hne : ‖x + θ • u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hy)
        have hd1 := (hq θ).rpow_const (p := q_exp) (Or.inl hne)
        have heq_fn : (fun t : ℝ ↦ (‖x + t • u‖ ^ 2) ^ q_exp) =
            fun t : ℝ ↦ ‖x + t • u‖ ^ (2 * q_exp) := by
          ext t
          rw [← Real.rpow_natCast ‖x + t • u‖ 2, ← Real.rpow_mul (norm_nonneg _),
            Nat.cast_ofNat]
        rw [heq_fn] at hd1
        have hpos : 0 < ‖x + θ • u‖ := norm_pos_iff.mpr hy
        have hval : 2 * ⟪x + θ • u, u⟫ * q_exp * (‖x + θ • u‖ ^ 2) ^ (q_exp - 1) =
            2 * q_exp * ‖x + θ • u‖ ^ (2 * q_exp - 2) * ⟪x + θ • u, u⟫ := by
          have hbase : (‖x + θ • u‖ ^ 2) ^ (q_exp - 1) = ‖x + θ • u‖ ^ (2 * q_exp - 2) := by
            rw [← Real.rpow_natCast ‖x + θ • u‖ 2, ← Real.rpow_mul hpos.le, Nat.cast_ofNat]
            ring_nf
          rw [hbase]
          ring
        exact hval ▸ hd1
    have hg_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' θ) θ := fun θ hθ ↦ by
      have hy := hseg_ne θ hθ
      have hd_raw := (hpow_deriv (p / 2) p (p - 2) θ hy (by ring) (by ring)).const_add 1
      have hopen : IsOpen {t : ℝ | (1 : ℝ) < ‖x + t • u‖} :=
        isOpen_lt continuous_const (continuous_const.add (continuous_id.smul continuous_const)).norm
      have hev : (fun t : ℝ ↦ 1 + ‖x + t • u‖ ^ p) =ᶠ[𝓝 θ] g := by
        filter_upwards [hopen.mem_nhds (hseg_gt θ hθ)] with t ht
        exact (radialPowerLyapunov_eq_of_one_lt_norm hφ.2.2.1 ht).symm
      exact hd_raw.congr_of_eventuallyEq hev.symm
    have heq_g'' : ∀ θ ∈ Set.Icc (0 : ℝ) 1, g'' θ =
        p * (p - 2) * ‖x + θ • u‖ ^ (p - 4) * ⟪x + θ • u, u⟫ ^ 2 +
          p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 := fun θ hθ ↦ by
      have hy := hseg_ne θ hθ
      have hpos : 0 < ‖x + θ • u‖ := norm_pos_iff.mpr hy
      have hin : ⟪x + θ • u, u⟫ = ‖u‖ * ‖x + θ • u‖ * angleCos u (x + θ • u) := by
        rw [real_inner_comm]
        exact inner_eq_norm_mul_norm_mul_angleCos u (x + θ • u)
      have hpow_split : ‖x + θ • u‖ ^ (p - 4) * ‖x + θ • u‖ ^ 2 = ‖x + θ • u‖ ^ (p - 2) := by
        rw [← Real.rpow_natCast ‖x + θ • u‖ 2, ← Real.rpow_add hpos, Nat.cast_ofNat]
        ring_nf
      rw [hin]
      symm
      calc
        p * (p - 2) * ‖x + θ • u‖ ^ (p - 4) *
              (‖u‖ * ‖x + θ • u‖ * angleCos u (x + θ • u)) ^ 2 +
            p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2
            = p * (p - 2) * (‖x + θ • u‖ ^ (p - 4) * ‖x + θ • u‖ ^ 2) * ‖u‖ ^ 2 *
                angleCos u (x + θ • u) ^ 2 + p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 := by ring
        _ = p * (p - 2) * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 * angleCos u (x + θ • u) ^ 2 +
              p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 := by rw [hpow_split]
        _ = g'' θ := by dsimp only [g'']; ring
    have hg'_deriv : ∀ θ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (g'' θ) θ := fun θ hθ ↦ by
      have hy := hseg_ne θ hθ
      have h1 : HasDerivAt (fun t : ℝ ↦ p * ‖x + t • u‖ ^ (p - 2))
          (p * ((p - 2) * ‖x + θ • u‖ ^ (p - 4) * ⟪x + θ • u, u⟫)) θ :=
        (hpow_deriv ((p - 2) / 2) (p - 2) (p - 4) θ hy (by ring) (by ring)).const_mul p
      have h2 : HasDerivAt (fun t : ℝ ↦ ⟪x + t • u, u⟫) (‖u‖ ^ 2) θ := by
        have heq_in : (fun t : ℝ ↦ ⟪x + t • u, u⟫) = fun t : ℝ ↦ ⟪x, u⟫ + t * ‖u‖ ^ 2 := by
          ext t
          rw [inner_add_left, inner_smul_left, RCLike.conj_to_real,
            real_inner_self_eq_norm_sq]
        rw [heq_in]
        have hd := (hasDerivAt_const θ ⟪x, u⟫).add ((hasDerivAt_id θ).mul_const (‖u‖ ^ 2))
        exact hd.congr_deriv (by ring)
      exact (h1.mul h2).congr_deriv (by rw [heq_g'' θ hθ]; ring)
    have hg''_cont : ContinuousOn g'' (Set.Icc (0 : ℝ) 1) := by
      refine ContinuousOn.congr ?_ heq_g''
      intro θ hθ
      have hy := hseg_ne θ hθ
      have hnorm_cont : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖) θ :=
        (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
      have h1 : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖ ^ (p - 4)) θ :=
        hnorm_cont.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))
      have h2 : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖ ^ (p - 2)) θ :=
        hnorm_cont.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy))
      have h3 : ContinuousAt (fun t : ℝ ↦ ⟪x + t • u, u⟫) θ :=
        ((continuous_const.add (continuous_id.smul continuous_const)).inner
          continuous_const).continuousAt
      exact (((continuousAt_const.mul h1).mul (h3.pow 2)).add
        ((continuousAt_const.mul h2).mul continuousAt_const)).continuousWithinAt
    have hg''_int : IntervalIntegrable g'' volume 0 1 :=
      hg''_cont.intervalIntegrable_of_Icc zero_le_one
    have htaylor := taylor_integral_remainder_unit hg_deriv hg'_deriv hg''_int
    have hg1 : g 1 = V (x + u) := by simp [g]
    have hg0 : g 0 = V x := by simp [g]
    have hg'0 : g' 0 = ⟪eucGrad V x, u⟫ := by
      have hx1 : 1 < ‖x‖ := (norm_sub_rpow_pos_of_one_lt hx).1
      rw [eucGrad_radialPowerLyapunov hx1 hφ.2.2.1, inner_smul_left, RCLike.conj_to_real]
      simp [g']
    rwa [hg1, hg0, hg'0] at htaylor

/-- Directional angle-cosine lower bound along $x + \theta u$ ($\theta \in [0, 1]$) for nonzero
small jumps $u \in \mathcal{B}(\|x\|^\lambda) \setminus \{0\}$. -/
theorem angleCos_add_smul_sq_ge {x u : EuclideanSpace ℝ (Fin d)}
    {lam : ℝ} (hx : 1 < ‖x‖ - ‖x‖ ^ lam)
    (hu : u ∈ openBall0 (‖x‖ ^ lam)) (hu0 : u ≠ 0) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 -
        2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 ≤
      angleCos u (x + θ • u) ^ 2 := by
  obtain ⟨_, hx_pos, hsub_pos, _⟩ := norm_sub_rpow_pos_of_one_lt hx
  obtain ⟨hy_gt, hy_lower, hy_upper⟩ := norm_add_smul_mem_Icc hx hu hθ
  have hy_pos : 0 < ‖x + θ • u‖ := zero_lt_one.trans (hy_gt.trans_le hy_lower)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
  have hplus_pos : 0 < 1 + ‖x‖ ^ (lam - 1) := by
    linarith [Real.rpow_nonneg hx_pos.le (lam - 1)]
  have hcos_eq : angleCos u (x + θ • u) =
      angleCos x u * (‖x‖ / ‖x + θ • u‖) + θ * ‖u‖ / ‖x + θ • u‖ := by
    have hin : ⟪u, x + θ • u⟫ = ‖u‖ * ‖x‖ * angleCos x u + θ * ‖u‖ ^ 2 := by
      have hcomm : angleCos u x = angleCos x u := by
        rw [angleCos_apply, angleCos_apply, real_inner_comm]
      rw [inner_add_right, real_inner_smul_right, inner_eq_norm_mul_norm_mul_angleCos u x,
        hcomm, real_inner_self_eq_norm_sq]
    have hmul : ‖u‖ * ‖x + θ • u‖ * angleCos u (x + θ • u) =
        ‖u‖ * ‖x‖ * angleCos x u + θ * ‖u‖ ^ 2 :=
      (inner_eq_norm_mul_norm_mul_angleCos u (x + θ • u)).symm.trans hin
    have hden : ‖u‖ * ‖x + θ • u‖ ≠ 0 := mul_ne_zero hu_pos.ne' hy_pos.ne'
    calc
      angleCos u (x + θ • u)
          = (‖u‖ * ‖x + θ • u‖ * angleCos u (x + θ • u)) / (‖u‖ * ‖x + θ • u‖) := by
            field_simp [hden]
      _ = (‖u‖ * ‖x‖ * angleCos x u + θ * ‖u‖ ^ 2) / (‖u‖ * ‖x + θ • u‖) := by rw [hmul]
      _ = angleCos x u * (‖x‖ / ‖x + θ • u‖) + θ * ‖u‖ / ‖x + θ • u‖ := by
            field_simp [hu_pos.ne', hy_pos.ne']
  set a : ℝ := angleCos x u * (‖x‖ / ‖x + θ • u‖)
  set b : ℝ := θ * ‖u‖ / ‖x + θ • u‖
  have hb_nn : 0 ≤ b := div_nonneg (mul_nonneg hθ.1 hu_pos.le) hy_pos.le
  have hab_sq : a ^ 2 - 2 * |a| * b ≤ (a + b) ^ 2 := by
    have h1 : -|a| ≤ a := neg_abs_le a
    have h2 : -2 * |a| * b ≤ 2 * a * b := by nlinarith
    nlinarith [sq_nonneg b]
  have ha_sq : angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 ≤ a ^ 2 := by
    have hratio : 1 / (1 + ‖x‖ ^ (lam - 1)) ≤ ‖x‖ / ‖x + θ • u‖ := by
      rw [div_le_div_iff₀ hplus_pos hy_pos]
      simpa [one_mul] using hy_upper
    have hratio_sq : (1 / (1 + ‖x‖ ^ (lam - 1))) ^ 2 ≤ (‖x‖ / ‖x + θ • u‖) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hratio 2
    have hdiv_eq : angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 =
        angleCos x u ^ 2 * (1 / (1 + ‖x‖ ^ (lam - 1))) ^ 2 := by
      rw [div_eq_mul_inv, one_div, inv_pow]
    calc
      angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2
          = angleCos x u ^ 2 * (1 / (1 + ‖x‖ ^ (lam - 1))) ^ 2 := hdiv_eq
      _ ≤ angleCos x u ^ 2 * (‖x‖ / ‖x + θ • u‖) ^ 2 :=
          mul_le_mul_of_nonneg_left hratio_sq (sq_nonneg _)
      _ = a ^ 2 := by dsimp only [a]; rw [mul_pow]
  have hab_cross : 2 * |a| * b ≤ 2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 := by
    have ha_abs : |a| ≤ ‖x‖ / ‖x + θ • u‖ := by
      rw [abs_mul, abs_of_nonneg (div_nonneg hx_pos.le hy_pos.le)]
      exact mul_le_of_le_one_left (div_nonneg hx_pos.le hy_pos.le) (abs_angleCos_le_one x u)
    rw [mem_openBall0_iff] at hu
    have hpow_eq : ‖x‖ ^ lam = ‖x‖ * ‖x‖ ^ (lam - 1) := by
      conv_lhs => rw [show lam = 1 + (lam - 1) by ring]
      rw [Real.rpow_add hx_pos, Real.rpow_one]
    have hθu : θ * ‖u‖ ≤ ‖x‖ * ‖x‖ ^ (lam - 1) :=
      (mul_le_of_le_one_left hu_pos.le hθ.2).trans (hu.le.trans_eq hpow_eq)
    have hnum : 2 * (‖x‖ * (θ * ‖u‖)) ≤ 2 * (‖x‖ ^ 2 * ‖x‖ ^ (lam - 1)) := by
      have h1 : ‖x‖ * (θ * ‖u‖) ≤ ‖x‖ * (‖x‖ * ‖x‖ ^ (lam - 1)) :=
        mul_le_mul_of_nonneg_left hθu hx_pos.le
      linarith
    have hden_le : ‖x‖ ^ 2 * (1 - ‖x‖ ^ (lam - 1)) ^ 2 ≤ ‖x + θ • u‖ ^ 2 := by
      have h1 : (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ 2 ≤ ‖x + θ • u‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hx_pos.le hsub_pos.le) hy_lower 2
      linarith
    have hden_pos : 0 < ‖x‖ ^ 2 * (1 - ‖x‖ ^ (lam - 1)) ^ 2 :=
      mul_pos (sq_pos_of_pos hx_pos) (sq_pos_of_pos hsub_pos)
    calc
      2 * |a| * b ≤ 2 * (‖x‖ / ‖x + θ • u‖) * (θ * ‖u‖ / ‖x + θ • u‖) := by
          gcongr
      _ = (2 * (‖x‖ * (θ * ‖u‖))) / ‖x + θ • u‖ ^ 2 := by ring
      _ ≤ (2 * (‖x‖ ^ 2 * ‖x‖ ^ (lam - 1))) / (‖x‖ ^ 2 * (1 - ‖x‖ ^ (lam - 1)) ^ 2) :=
          div_le_div₀ (by positivity) hnum hden_pos hden_le
      _ = 2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 := by
          field_simp [hx_pos.ne']
  rw [hcos_eq]
  change angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 -
      2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 ≤ (a + b) ^ 2
  linarith

private lemma intervalIntegrable_one_sub_mul_norm_rpow {x u : EuclideanSpace ℝ (Fin d)}
    {lam q : ℝ} (hx : 1 < ‖x‖ - ‖x‖ ^ lam)
    (hu : u ∈ openBall0 (‖x‖ ^ lam)) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * ‖x + θ • u‖ ^ q) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun θ hθ ↦ ?_
  obtain ⟨hy_gt, hy_lower, _⟩ := norm_add_smul_mem_Icc hx hu hθ
  have hy_pos : 0 < ‖x + θ • u‖ := zero_lt_one.trans (hy_gt.trans_le hy_lower)
  have hnorm_cont : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖) θ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
  have hrpow_cont : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖ ^ q) θ :=
    hnorm_cont.rpow_const (Or.inl hy_pos.ne')
  exact ((continuousAt_const.sub continuousAt_id).mul hrpow_cont).continuousWithinAt

/-- Two-sided weighted radial moment estimate for
$\int_0^1 (1 - \theta) \|x + \theta u\|^{p - 2}\,\mathrm{d}\theta$ when $p < 1$,
$u \in \mathcal{B}(\|x\|^\lambda)$, and $1 < \|x\| - \|x\|^\lambda$. -/
theorem integral_one_sub_mul_norm_rpow_bounds {x u : EuclideanSpace ℝ (Fin d)}
    {p lam : ℝ} (hp1 : p < 1)
    (hx : 1 < ‖x‖ - ‖x‖ ^ lam) (hu : u ∈ openBall0 (‖x‖ ^ lam)) :
    (1 / 2 : ℝ) * (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) ≤
        ∫ θ in (0 : ℝ)..1, (1 - θ) * ‖x + θ • u‖ ^ (p - 2) ∧
      ∫ θ in (0 : ℝ)..1, (1 - θ) * ‖x + θ • u‖ ^ (p - 2) ≤
        (1 / 2 : ℝ) * (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) := by
  obtain ⟨_, hx_pos, hsub_pos, _⟩ := norm_sub_rpow_pos_of_one_lt hx
  have hp2_neg : p - 2 ≤ 0 := by linarith
  have hint_mid : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * ‖x + θ • u‖ ^ (p - 2)) volume 0 1 :=
    intervalIntegrable_one_sub_mul_norm_rpow hx hu
  have hint_wt : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ : ℝ)) volume 0 1 :=
    intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id
  have hlower_mono :
      ∫ θ in (0 : ℝ)..1, (1 - θ) * (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) ≤
        ∫ θ in (0 : ℝ)..1, (1 - θ) * ‖x + θ • u‖ ^ (p - 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (hint_wt.mul_const _) hint_mid fun θ hθ ↦ ?_
    obtain ⟨hy_gt, hy_lower, hy_upper⟩ := norm_add_smul_mem_Icc hx hu hθ
    have hpow : (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) ≤ ‖x + θ • u‖ ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans (hy_gt.trans_le hy_lower)) hy_upper hp2_neg
    exact mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hθ.2)
  have hupper_mono :
      ∫ θ in (0 : ℝ)..1, (1 - θ) * ‖x + θ • u‖ ^ (p - 2) ≤
        ∫ θ in (0 : ℝ)..1, (1 - θ) * (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      hint_mid (hint_wt.mul_const _) fun θ hθ ↦ ?_
    obtain ⟨_, hy_lower, _⟩ := norm_add_smul_mem_Icc hx hu hθ
    have hpow : ‖x + θ • u‖ ^ (p - 2) ≤ (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hx_pos hsub_pos) hy_lower hp2_neg
    exact mul_le_mul_of_nonneg_left hpow (sub_nonneg.mpr hθ.2)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at hlower_mono hupper_mono
  exact ⟨by linarith, by linarith⟩

/-- Positive-part asymptotic prefactor
$C_1(x) = (1 - \|x\|^{\lambda - 1})^{p - 2} +
\frac{2(2 - p)\|x\|^{\lambda - 1}}{(1 - \|x\|^{\lambda - 1})^{4 - p}}$
in the small-jump ball estimate. -/
def ballPrefactorPos (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
    2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p)

/-- Definitional unfolding of `ballPrefactorPos`. -/
theorem ballPrefactorPos_def (p lam : ℝ) :
    (ballPrefactorPos p lam : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦
      (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
        2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p) := rfl

/-- Pointwise evaluation of `ballPrefactorPos`. -/
@[simp, grind =]
theorem ballPrefactorPos_apply (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballPrefactorPos p lam x =
      (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
        2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p) := rfl

/-- Negative-part asymptotic prefactor
$C_2(x) = (1 + \|x\|^{\lambda - 1})^{p - 4}$
in the small-jump ball estimate. -/
def ballPrefactorNeg (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 + ‖x‖ ^ (lam - 1)) ^ (p - 4)

/-- Definitional unfolding of `ballPrefactorNeg`. -/
theorem ballPrefactorNeg_def (p lam : ℝ) :
    (ballPrefactorNeg p lam : EuclideanSpace ℝ (Fin d) → ℝ) = fun x ↦
      (1 + ‖x‖ ^ (lam - 1)) ^ (p - 4) := rfl

/-- Pointwise evaluation of `ballPrefactorNeg`. -/
@[simp, grind =]
theorem ballPrefactorNeg_apply (p lam : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ballPrefactorNeg p lam x = (1 + ‖x‖ ^ (lam - 1)) ^ (p - 4) := rfl

private lemma tendsto_norm_rpow_sub_one_zero {lam : ℝ} (hlam1 : lam < 1) :
    Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ (lam - 1))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
  have hpos : 0 < 1 - lam := sub_pos.mpr hlam1
  have hinv : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (‖x‖ ^ (1 - lam))⁻¹)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) :=
    ((tendsto_rpow_atTop hpos).comp tendsto_norm_cobounded_atTop).inv_tendsto_atTop
  refine hinv.congr' ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
  rw [← Real.rpow_neg hx.le (1 - lam), neg_sub 1 lam]

/-- Asymptotic convergence $\lim_{\|x\| \to \infty} C_1(x) = 1$ for $\lambda < 1$. -/
theorem tendsto_ballPrefactorPos (p : ℝ) {lam : ℝ} (hlam1 : lam < 1) :
    Tendsto (ballPrefactorPos (d := d) p lam)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
  have hrpow := tendsto_norm_rpow_sub_one_zero (d := d) hlam1
  have hbase : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 - ‖x‖ ^ (lam - 1))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrpow
  have h1 : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [Real.one_rpow] using hbase.rpow_const (Or.inl one_ne_zero)
  have hnum : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 2 * (2 - p) * ‖x‖ ^ (lam - 1))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    simpa only [mul_zero] using hrpow.const_mul (2 * (2 - p))
  have hden : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [Real.one_rpow] using hbase.rpow_const (Or.inl one_ne_zero)
  have hdiv : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦
      (2 * (2 - p) * ‖x‖ ^ (lam - 1)) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    have h := hnum.div hden one_ne_zero
    rw [zero_div] at h
    exact h
  simpa only [ballPrefactorPos_def, add_zero] using h1.add hdiv

/-- Asymptotic convergence $\lim_{\|x\| \to \infty} C_2(x) = 1$ for $\lambda < 1$. -/
theorem tendsto_ballPrefactorNeg (p : ℝ) {lam : ℝ} (hlam1 : lam < 1) :
    Tendsto (ballPrefactorNeg (d := d) p lam)
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
  have hrpow := tendsto_norm_rpow_sub_one_zero (d := d) hlam1
  have hbase : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ 1 + ‖x‖ ^ (lam - 1))
      (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrpow
  simpa only [ballPrefactorNeg_def, Real.one_rpow] using hbase.rpow_const (Or.inl one_ne_zero)

private lemma intervalIntegrable_taylor_integrand {x u : EuclideanSpace ℝ (Fin d)}
    {p lam : ℝ} (hx : 1 < ‖x‖ - ‖x‖ ^ lam)
    (hu : u ∈ openBall0 (‖x‖ ^ lam)) :
    IntervalIntegrable (fun θ : ℝ ↦ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
      (1 + (p - 2) * angleCos u (x + θ • u) ^ 2))) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable_of_Icc zero_le_one fun θ hθ ↦ ?_
  obtain ⟨hy_gt, hy_lower, _⟩ := norm_add_smul_mem_Icc hx hu hθ
  have hy_ne : x + θ • u ≠ 0 :=
    norm_ne_zero_iff.mp (zero_lt_one.trans (hy_gt.trans_le hy_lower)).ne'
  have hnorm_cont : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖) θ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm.continuousAt
  have hrpow_cont : ContinuousAt (fun t : ℝ ↦ ‖x + t • u‖ ^ (p - 2)) θ :=
    hnorm_cont.rpow_const (Or.inl (norm_ne_zero_iff.mpr hy_ne))
  have hcos_cont : ContinuousAt (fun t : ℝ ↦ angleCos u (x + t • u)) θ := by
    have heq : (fun t : ℝ ↦ angleCos u (x + t • u)) =
        fun t ↦ ⟪unitVec u, x + t • u⟫ / ‖x + t • u‖ := by
      ext t
      rw [angleCos_apply, unitVec_apply (x + t • u), inner_smul_right, mul_comm,
        div_eq_mul_inv]
    rw [heq]
    exact ((continuous_const.inner (continuous_const.add
      (continuous_id.smul continuous_const))).continuousAt).div
      hnorm_cont (norm_ne_zero_iff.mpr hy_ne)
  exact ((continuousAt_const.sub continuousAt_id).mul (((continuousAt_const.mul hrpow_cont).mul
    continuousAt_const).mul (continuousAt_const.add (continuousAt_const.mul
    (hcos_cont.pow 2))))).continuousWithinAt

/-- Non-asymptotic small-jump ball estimate
$\mathcal{L}^{\mathrm{ball}} V(x) \le
\frac{p}{2}\bigl(C_1(x)\phi^{\mathrm{ball}}_+(x) + (p - 2)C_2(x)\phi^{\mathrm{ball}}_-(x)\bigr)$
for $V(x) = 1 + \varphi(x)^p$ when $1 < \|x\| - \|x\|^\lambda$. -/
theorem ballGen_le
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    {x : EuclideanSpace ℝ (Fin d)} (hν : IsLevyMeasure (ν x)) (hx : 1 < ‖x‖ - ‖x‖ ^ lam) :
    ballGen ν lam (radialPowerLyapunov p φ) x ≤
      (p / 2) * (ballPrefactorPos p lam x * phiBallPos ν p lam x +
        (p - 2) * ballPrefactorNeg p lam x * phiBallNeg ν p lam x) := by
  set V : EuclideanSpace ℝ (Fin d) → ℝ := radialPowerLyapunov p φ
  obtain ⟨_, hx_pos, hsub_pos, _⟩ := norm_sub_rpow_pos_of_one_lt hx
  have hplus_pos : 0 < 1 + ‖x‖ ^ (lam - 1) := by
    linarith [Real.rpow_nonneg hx_pos.le (lam - 1)]
  let A : ℝ := 1 + 2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2
  have hA_pos : 0 < A := by
    have h2 : 0 ≤ 2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 :=
      div_nonneg (mul_nonneg (mul_nonneg zero_le_two (by linarith))
        (Real.rpow_nonneg hx_pos.le _)) (sq_nonneg _)
    linarith
  have hpt : ∀ u ∈ openBall0 (‖x‖ ^ lam),
      V (x + u) - V x - ⟪eucGrad V x, u⟫ ≤
        (p / 2) * ‖x‖ ^ (p - 2) * (ballPrefactorPos p lam x * ‖u‖ ^ 2 +
          (p - 2) * ballPrefactorNeg p lam x * (‖u‖ ^ 2 * angleCos x u ^ 2)) := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      simp [V]
    · rw [radialPowerLyapunov_taylor_remainder hφ hx hu]
      let B : ℝ := (p - 2) * (angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2)
      have hB_nonpos : B ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hint_wt : IntervalIntegrable
          (fun θ : ℝ ↦ (1 - θ) * ‖x + θ • u‖ ^ (p - 2)) volume 0 1 :=
        intervalIntegrable_one_sub_mul_norm_rpow hx hu
      have hint_lhs : IntervalIntegrable
          (fun θ : ℝ ↦ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
            (1 + (p - 2) * angleCos u (x + θ • u) ^ 2))) volume 0 1 :=
        intervalIntegrable_taylor_integrand hx hu
      have hint_rhs : IntervalIntegrable
          (fun θ : ℝ ↦ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 * (A + B))) volume 0 1 := by
        have heq_r : (fun θ : ℝ ↦ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 * (A + B))) =
            fun θ : ℝ ↦ ((1 - θ) * ‖x + θ • u‖ ^ (p - 2)) * (p * ‖u‖ ^ 2 * (A + B)) := by
          ext θ; ring
        rw [heq_r]
        exact hint_wt.mul_const _
      have hmono :
          ∫ θ in (0 : ℝ)..1, (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
              (1 + (p - 2) * angleCos u (x + θ • u) ^ 2)) ≤
            ∫ θ in (0 : ℝ)..1, (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 * (A + B)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          hint_lhs hint_rhs fun θ hθ ↦ ?_
        have hcos := angleCos_add_smul_sq_ge hx hu hu0 hθ
        have hp2 : p - 2 ≤ 0 := by linarith
        have hinner_le : 1 + (p - 2) * angleCos u (x + θ • u) ^ 2 ≤ A + B := by
          have hmul : (p - 2) * angleCos u (x + θ • u) ^ 2 ≤
              (p - 2) * (angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2 -
                2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2) :=
            mul_le_mul_of_nonpos_left hcos hp2
          have hsub_eq : -((p - 2) * (2 * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2)) =
              2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 := by ring
          dsimp only [A, B]
          linarith
        have hfac_nn : 0 ≤ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2) :=
          mul_nonneg (sub_nonneg.mpr hθ.2)
            (mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
        have h1 : (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
              (1 + (p - 2) * angleCos u (x + θ • u) ^ 2)) =
            ((1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2)) *
              (1 + (p - 2) * angleCos u (x + θ • u) ^ 2) := by ring
        have h2 : (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 * (A + B)) =
            ((1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2)) * (A + B) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hinner_le hfac_nn
      have heq_const :
          (fun θ : ℝ ↦ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 * (A + B))) =
            fun θ : ℝ ↦ ((1 - θ) * ‖x + θ • u‖ ^ (p - 2)) * (p * ‖u‖ ^ 2 * (A + B)) := by
        ext θ; ring
      rw [heq_const, intervalIntegral.integral_mul_const] at hmono
      obtain ⟨hlow_int, hup_int⟩ :=
        integral_one_sub_mul_norm_rpow_bounds hp1 hx hu
      set I : ℝ := ∫ θ in (0 : ℝ)..1, (1 - θ) * ‖x + θ • u‖ ^ (p - 2)
      have hAI : I * A ≤ (1 / 2 : ℝ) * (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) * A :=
        mul_le_mul_of_nonneg_right hup_int hA_pos.le
      have hBI : I * B ≤ (1 / 2 : ℝ) * (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) * B :=
        mul_le_mul_of_nonpos_right hlow_int hB_nonpos
      have hmul_sub : (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) =
          ‖x‖ ^ (p - 2) * (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) :=
        Real.mul_rpow hx_pos.le hsub_pos.le
      have hmul_plus : (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) =
          ‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2) :=
        Real.mul_rpow hx_pos.le hplus_pos.le
      have hsub_div : (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 - ‖x‖ ^ (lam - 1)) ^ 2 =
          1 / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p) := by
        rw [← Real.rpow_natCast (1 - ‖x‖ ^ (lam - 1)) 2, ← Real.rpow_sub hsub_pos, Nat.cast_ofNat,
          one_div, ← Real.rpow_neg hsub_pos.le]
        congr 1; ring
      have hplus_div : (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 + ‖x‖ ^ (lam - 1)) ^ 2 =
          ballPrefactorNeg p lam x := by
        rw [ballPrefactorNeg_apply, ← Real.rpow_natCast (1 + ‖x‖ ^ (lam - 1)) 2,
          ← Real.rpow_sub hplus_pos, Nat.cast_ofNat]
        congr 1; ring
      have htermA : (1 / 2 : ℝ) * (‖x‖ * (1 - ‖x‖ ^ (lam - 1))) ^ (p - 2) * A =
          (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) * ballPrefactorPos p lam x := by
        rw [hmul_sub]
        dsimp only [A]
        calc
          (1 / 2 : ℝ) * (‖x‖ ^ (p - 2) * (1 - ‖x‖ ^ (lam - 1)) ^ (p - 2)) *
              (1 + 2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ 2)
              = (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) * ((1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
                  2 * (2 - p) * ‖x‖ ^ (lam - 1) *
                    ((1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 - ‖x‖ ^ (lam - 1)) ^ 2)) := by ring
          _ = (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) * ((1 - ‖x‖ ^ (lam - 1)) ^ (p - 2) +
                  2 * (2 - p) * ‖x‖ ^ (lam - 1) / (1 - ‖x‖ ^ (lam - 1)) ^ (4 - p)) := by
                rw [hsub_div]; ring
          _ = (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) * ballPrefactorPos p lam x := by
                rw [ballPrefactorPos_apply]
      have htermB : (1 / 2 : ℝ) * (‖x‖ * (1 + ‖x‖ ^ (lam - 1))) ^ (p - 2) * B =
          (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) *
            ((p - 2) * ballPrefactorNeg p lam x * angleCos x u ^ 2) := by
        rw [hmul_plus]
        dsimp only [B]
        calc
          (1 / 2 : ℝ) * (‖x‖ ^ (p - 2) * (1 + ‖x‖ ^ (lam - 1)) ^ (p - 2)) *
              ((p - 2) * (angleCos x u ^ 2 / (1 + ‖x‖ ^ (lam - 1)) ^ 2))
              = (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) * ((p - 2) *
                  ((1 + ‖x‖ ^ (lam - 1)) ^ (p - 2) / (1 + ‖x‖ ^ (lam - 1)) ^ 2) *
                  angleCos x u ^ 2) := by ring
          _ = (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) *
                ((p - 2) * ballPrefactorNeg p lam x * angleCos x u ^ 2) := by rw [hplus_div]
      have hpu_nn : 0 ≤ p * ‖u‖ ^ 2 := mul_nonneg hp0.le (sq_nonneg _)
      calc
        ∫ θ in (0 : ℝ)..1, (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
            (1 + (p - 2) * angleCos u (x + θ • u) ^ 2))
            ≤ I * (p * ‖u‖ ^ 2 * (A + B)) := hmono
        _ = (p * ‖u‖ ^ 2) * (I * A + I * B) := by ring
        _ ≤ (p * ‖u‖ ^ 2) * ((1 / 2 : ℝ) * ‖x‖ ^ (p - 2) * ballPrefactorPos p lam x +
              (1 / 2 : ℝ) * ‖x‖ ^ (p - 2) *
                ((p - 2) * ballPrefactorNeg p lam x * angleCos x u ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ hpu_nn
            linarith [hAI, hBI, htermA, htermB]
        _ = (p / 2) * ‖x‖ ^ (p - 2) * (ballPrefactorPos p lam x * ‖u‖ ^ 2 +
              (p - 2) * ballPrefactorNeg p lam x * (‖u‖ ^ 2 * angleCos x u ^ 2)) := by ring
  have hint_sq : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2)
      (openBall0 (‖x‖ ^ lam)) (ν x) :=
    integrableOn_openBall_norm_sq hν (‖x‖ ^ lam)
  have hint_cos : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦ ‖u‖ ^ 2 * angleCos x u ^ 2)
      (openBall0 (‖x‖ ^ lam)) (ν x) :=
    integrableOn_openBall_norm_sq_mul_angleCos_sq hν (‖x‖ ^ lam)
  have hint_lhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      V (x + u) - V x - ⟪eucGrad V x, u⟫) (openBall0 (‖x‖ ^ lam)) (ν x) := by
    have hV2 : ContDiff ℝ 2 V := contDiff_radialPowerLyapunov hφ
    have hcont : Continuous fun u : EuclideanSpace ℝ (Fin d) ↦
        V (x + u) - V x - ⟪eucGrad V x, u⟫ :=
      ((hV2.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).sub
        (continuous_const.inner continuous_id)
    set M_bd : ℝ := (p / 2) * (‖x‖ - ‖x‖ ^ lam) ^ (p - 2)
    refine (hint_sq.const_mul M_bd).mono' hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_openBall0 (‖x‖ ^ lam))] with u hu
    by_cases hu0 : u = 0
    · subst hu0; simp [V]
    · rw [radialPowerLyapunov_taylor_remainder hφ hx hu]
      have hwt_id : IntervalIntegrable (fun θ : ℝ ↦ (1 - θ : ℝ)) volume 0 1 :=
        intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_id
      have hpt_abs : ∀ᵐ θ ∂volume, θ ∈ Set.Ioc (0 : ℝ) 1 →
          ‖(1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
            (1 + (p - 2) * angleCos u (x + θ • u) ^ 2))‖ ≤
          (1 - θ) * (p * (‖x‖ - ‖x‖ ^ lam) ^ (p - 2) * ‖u‖ ^ 2) :=
        ae_of_all _ fun θ hθ ↦ by
          have hθ' : θ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hθ
          obtain ⟨hy_gt, hy_lower, _⟩ := norm_add_smul_mem_Icc hx hu hθ'
          have hpow_le : ‖x + θ • u‖ ^ (p - 2) ≤ (‖x‖ - ‖x‖ ^ lam) ^ (p - 2) := by
            have hfac : ‖x‖ - ‖x‖ ^ lam = ‖x‖ * (1 - ‖x‖ ^ (lam - 1)) :=
              (norm_sub_rpow_pos_of_one_lt hx).2.2.2
            rw [hfac]
            exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans hy_gt) hy_lower (by linarith)
          have hcos1 : angleCos u (x + θ • u) ^ 2 ≤ 1 := angleCos_sq_le_one u (x + θ • u)
          have habs_ang : |1 + (p - 2) * angleCos u (x + θ • u) ^ 2| ≤ 1 := by
            have h1 : p - 1 ≤ 1 + (p - 2) * angleCos u (x + θ • u) ^ 2 := by nlinarith
            have h2 : 1 + (p - 2) * angleCos u (x + θ • u) ^ 2 ≤ 1 := by
              nlinarith [sq_nonneg (angleCos u (x + θ • u))]
            exact abs_le.mpr ⟨by linarith, h2⟩
          have hpre_nn : 0 ≤ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2) :=
            mul_nonneg (sub_nonneg.mpr hθ'.2)
              (mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (norm_nonneg _) _)) (sq_nonneg _))
          have heq_m :
              (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2 *
                (1 + (p - 2) * angleCos u (x + θ • u) ^ 2)) =
              ((1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2)) *
                (1 + (p - 2) * angleCos u (x + θ • u) ^ 2) := by ring
          rw [Real.norm_eq_abs, heq_m, abs_mul, abs_of_nonneg hpre_nn]
          calc
            (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2) *
                |1 + (p - 2) * angleCos u (x + θ • u) ^ 2|
                ≤ (1 - θ) * (p * ‖x + θ • u‖ ^ (p - 2) * ‖u‖ ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left habs_ang hpre_nn
            _ ≤ (1 - θ) * (p * (‖x‖ - ‖x‖ ^ lam) ^ (p - 2) * ‖u‖ ^ 2) := by
                  rw [mul_one]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hp0.le)
                      (sq_nonneg _)) (sub_nonneg.mpr hθ'.2)
      have hint_abs := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        hpt_abs (hwt_id.mul_const _)
      rw [intervalIntegral.integral_mul_const, integral_one_sub_unit] at hint_abs
      exact hint_abs.trans_eq (by dsimp only [M_bd]; ring)
  set c₁ : ℝ := (p / 2) * ‖x‖ ^ (p - 2) * ballPrefactorPos p lam x
  set c₂ : ℝ := (p / 2) * ‖x‖ ^ (p - 2) * ((p - 2) * ballPrefactorNeg p lam x)
  have hint_rhs : IntegrableOn (fun u : EuclideanSpace ℝ (Fin d) ↦
      c₁ * ‖u‖ ^ 2 + c₂ * (‖u‖ ^ 2 * angleCos x u ^ 2)) (openBall0 (‖x‖ ^ lam)) (ν x) :=
    (hint_sq.const_mul c₁).add (hint_cos.const_mul c₂)
  have hmono_int : ballGen ν lam V x ≤
      ∫ u in openBall0 (‖x‖ ^ lam), (c₁ * ‖u‖ ^ 2 + c₂ * (‖u‖ ^ 2 * angleCos x u ^ 2)) ∂(ν x) := by
    rw [ballGen_apply]
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_openBall0 _) fun u hu ↦ ?_
    exact (hpt u hu).trans_eq (by dsimp only [c₁, c₂]; ring)
  rw [integral_add (hint_sq.const_mul c₁) (hint_cos.const_mul c₂),
    integral_const_mul, integral_const_mul] at hmono_int
  have hrhs_eq :
      c₁ * (∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 ∂(ν x)) +
          c₂ * (∫ u in openBall0 (‖x‖ ^ lam), ‖u‖ ^ 2 * angleCos x u ^ 2 ∂(ν x)) =
        (p / 2) * (ballPrefactorPos p lam x * phiBallPos ν p lam x +
          (p - 2) * ballPrefactorNeg p lam x * phiBallNeg ν p lam x) := by
    rw [phiBallPos_apply, phiBallNeg_apply]
    dsimp only [c₁, c₂]
    ring
  exact hmono_int.trans_eq hrhs_eq

private lemma eventually_one_lt_norm_sub_rpow {lam : ℝ} (hlam1 : lam < 1) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      1 < ‖x‖ - ‖x‖ ^ lam := by
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      ‖x‖ ^ (lam - 1) < 1 / 2 :=
    (tendsto_norm_rpow_sub_one_zero (d := d) hlam1).eventually (eventually_lt_nhds (by norm_num))
  have h2 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      2 < ‖x‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop (2 : ℝ))
  filter_upwards [h1, h2] with x hx1 hx2
  have hx_pos : 0 < ‖x‖ := by linarith
  have hpow_eq : ‖x‖ ^ lam = ‖x‖ * ‖x‖ ^ (lam - 1) := by
    conv_lhs => rw [show lam = 1 + (lam - 1) by ring]
    rw [Real.rpow_add hx_pos, Real.rpow_one]
  have hmul : ‖x‖ * ‖x‖ ^ (lam - 1) < ‖x‖ * (1 / 2) :=
    mul_lt_mul_of_pos_left hx1 hx_pos
  linarith

/-- Asymptotic $\varepsilon$-form of the small-jump ball estimate: for every $\varepsilon > 0$,
eventually as $\|x\| \to \infty$,
$\mathcal{L}^{\mathrm{ball}} V(x) \le
\frac{p}{2}\bigl((1 + \varepsilon)\phi^{\mathrm{ball}}_+(x) +
(p - 2)(1 - \varepsilon)\phi^{\mathrm{ball}}_-(x)\bigr)$. -/
theorem eventually_ballGen_le_add_eps
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      ballGen ν lam (radialPowerLyapunov p φ) x ≤
        (p / 2) * ((1 + ε) * phiBallPos ν p lam x +
          (p - 2) * (1 - ε) * phiBallNeg ν p lam x) := by
  have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      ballPrefactorPos p lam x < 1 + ε :=
    (tendsto_ballPrefactorPos p hlam1).eventually
      (eventually_lt_nhds (by linarith))
  have h2 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
      1 - ε < ballPrefactorNeg p lam x :=
    (tendsto_ballPrefactorNeg p hlam1).eventually
      (eventually_gt_nhds (by linarith))
  filter_upwards [eventually_one_lt_norm_sub_rpow (d := d) hlam1, h1, h2] with x hx hc1 hc2
  have hball := ballGen_le ν hp0 hp1 hφ (hν x) hx
  have hpos_nn : 0 ≤ phiBallPos ν p lam x := phiBallPos_nonneg ν p lam x
  have hneg_nn : 0 ≤ phiBallNeg ν p lam x := phiBallNeg_nonneg ν p lam x
  have hp2_np : p - 2 ≤ 0 := by linarith
  have hterm1 : ballPrefactorPos p lam x * phiBallPos ν p lam x ≤
      (1 + ε) * phiBallPos ν p lam x :=
    mul_le_mul_of_nonneg_right hc1.le hpos_nn
  have hterm2 : (p - 2) * ballPrefactorNeg p lam x * phiBallNeg ν p lam x ≤
      (p - 2) * (1 - ε) * phiBallNeg ν p lam x := by
    have hmul : (p - 2) * ballPrefactorNeg p lam x ≤ (p - 2) * (1 - ε) :=
      mul_le_mul_of_nonpos_left hc2.le hp2_np
    exact mul_le_mul_of_nonneg_right hmul hneg_nn
  have hp2_nn : 0 ≤ p / 2 := div_nonneg hp0.le zero_le_two
  exact hball.trans (mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hp2_nn)

/-- Additive $o(\phi^{\mathrm{ball}}_+(x))$ error bound for the small-jump ball component:
there exists $\mathrm{err}(x) = o(\phi^{\mathrm{ball}}_+(x))$ as $\|x\| \to \infty$ such that
eventually $\mathcal{L}^{\mathrm{ball}} V(x) \le
\frac{p}{2}\bigl(\phi^{\mathrm{ball}}_+(x) + (p - 2)\phi^{\mathrm{ball}}_-(x)\bigr) +
\mathrm{err}(x)$. -/
theorem ballGen_sub_le_isLittleO_phiBallPos
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x)) :
    ∃ err : EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
        ballGen ν lam (radialPowerLyapunov p φ) x ≤
          (p / 2) * (phiBallPos ν p lam x + (p - 2) * phiBallNeg ν p lam x) + err x) ∧
      err =o[cobounded (EuclideanSpace ℝ (Fin d))] (phiBallPos ν p lam) := by
  let err : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦
    (p / 2) * ((ballPrefactorPos p lam x - 1) * phiBallPos ν p lam x +
      (2 - p) * (1 - ballPrefactorNeg p lam x) * phiBallNeg ν p lam x)
  refine ⟨err, ?_, ?_⟩
  · filter_upwards [eventually_one_lt_norm_sub_rpow (d := d) hlam1] with x hx
    have hball := ballGen_le ν hp0 hp1 hφ (hν x) hx
    refine hball.trans_eq ?_
    dsimp only [err]
    ring
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    have h2p_pos : 0 < 2 - p := by linarith
    have hp2_pos : 0 < p / 2 := div_pos hp0 zero_lt_two
    have h3p_pos : 0 < 3 - p := by linarith
    have hε : 0 < c / ((p / 2) * (3 - p)) :=
      div_pos hc (mul_pos hp2_pos h3p_pos)
    have h1 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        |ballPrefactorPos p lam x - 1| ≤ c / ((p / 2) * (3 - p)) := by
      have ht := (tendsto_ballPrefactorPos (d := d) p hlam1).sub_const 1
      rw [sub_self] at ht
      exact (Metric.tendsto_nhds.mp ht _ hε).mono fun x hx ↦
        (by simpa [Real.dist_eq] using hx.le)
    have h2 : ∀ᶠ x : EuclideanSpace ℝ (Fin d) in cobounded (EuclideanSpace ℝ (Fin d)),
        |1 - ballPrefactorNeg p lam x| ≤ c / ((p / 2) * (3 - p)) := by
      have hc1 : Tendsto (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
          (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 1) := tendsto_const_nhds
      have ht : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ) - ballPrefactorNeg p lam x)
          (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
        have h := hc1.sub (tendsto_ballPrefactorNeg p hlam1)
        rw [sub_self] at h
        exact h
      exact (Metric.tendsto_nhds.mp ht _ hε).mono fun x hx ↦
        (by simpa [Real.dist_eq] using hx.le)
    filter_upwards [h1, h2] with x hx1 hx2
    have hpos_nn : 0 ≤ phiBallPos ν p lam x := phiBallPos_nonneg ν p lam x
    have hneg_nn : 0 ≤ phiBallNeg ν p lam x := phiBallNeg_nonneg ν p lam x
    have hneg_le : phiBallNeg ν p lam x ≤ phiBallPos ν p lam x :=
      phiBallNeg_le_phiBallPos ν p lam (hν x)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg hpos_nn]
    dsimp only [err]
    calc
      |(p / 2) * ((ballPrefactorPos p lam x - 1) * phiBallPos ν p lam x +
          (2 - p) * (1 - ballPrefactorNeg p lam x) * phiBallNeg ν p lam x)|
          = (p / 2) * |(ballPrefactorPos p lam x - 1) * phiBallPos ν p lam x +
              (2 - p) * (1 - ballPrefactorNeg p lam x) * phiBallNeg ν p lam x| := by
            rw [abs_mul, abs_of_pos hp2_pos]
      _ ≤ (p / 2) * (|ballPrefactorPos p lam x - 1| * phiBallPos ν p lam x +
            (2 - p) * |1 - ballPrefactorNeg p lam x| * phiBallNeg ν p lam x) := by
          refine mul_le_mul_of_nonneg_left ?_ hp2_pos.le
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg hpos_nn]
          · rw [abs_mul, abs_mul, abs_of_pos h2p_pos, abs_of_nonneg hneg_nn]
      _ ≤ (p / 2) * ((c / ((p / 2) * (3 - p))) * phiBallPos ν p lam x +
            (2 - p) * (c / ((p / 2) * (3 - p))) * phiBallPos ν p lam x) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hp2_pos.le
          · exact mul_le_mul_of_nonneg_right hx1 hpos_nn
          · exact mul_le_mul (mul_le_mul_of_nonneg_left hx2 h2p_pos.le) hneg_le hneg_nn
              (mul_nonneg h2p_pos.le hε.le)
      _ = c * phiBallPos ν p lam x := by
          field_simp [hp0.ne', h3p_pos.ne']; ring

/-- Multiplicative $(1 + o(1))$ small-jump ball estimate when
$\phi^{\mathrm{ball}}_+(x) + (p - 2)\phi^{\mathrm{ball}}_-(x) \neq 0$ and
$\phi^{\mathrm{ball}}_+(x) =
O\bigl(\phi^{\mathrm{ball}}_+(x) + (p - 2)\phi^{\mathrm{ball}}_-(x)\bigr)$
as $\|x\| \to \infty$. -/
theorem eventually_ballGen_le_mul_isLittleO
    (ν : EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin d)))
    {p lam : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (hlam1 : lam < 1)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφ : IsRadialCutoff p φ)
    (hν : ∀ x, IsLevyMeasure (ν x))
    (hdom : (phiBallPos ν p lam) =O[cobounded (EuclideanSpace ℝ (Fin d))]
      (fun x ↦ phiBallPos ν p lam x + (p - 2) * phiBallNeg ν p lam x))
    (hne : ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
      phiBallPos ν p lam x + (p - 2) * phiBallNeg ν p lam x ≠ 0) :
    ∃ δ : EuclideanSpace ℝ (Fin d) → ℝ,
      (δ =o[cobounded (EuclideanSpace ℝ (Fin d))] fun _ ↦ (1 : ℝ)) ∧
      ∀ᶠ x in cobounded (EuclideanSpace ℝ (Fin d)),
        ballGen ν lam (radialPowerLyapunov p φ) x ≤
          (p / 2) * (1 + δ x) * (phiBallPos ν p lam x + (p - 2) * phiBallNeg ν p lam x) := by
  obtain ⟨err, herr_le, herr_o⟩ :=
    ballGen_sub_le_isLittleO_phiBallPos ν hp0 hp1 hlam1 hφ hν
  let A : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ phiBallPos ν p lam x + (p - 2) * phiBallNeg ν p lam x
  have herr_oA : err =o[cobounded (EuclideanSpace ℝ (Fin d))] A := herr_o.trans_isBigO hdom
  let δ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ err x / ((p / 2) * A x)
  have hδ_tend : Tendsto δ (cobounded (EuclideanSpace ℝ (Fin d))) (𝓝 0) := by
    have hconst : err =o[cobounded (EuclideanSpace ℝ (Fin d))] (fun x ↦ (p / 2) * A x) :=
      herr_oA.const_mul_right (by positivity)
    exact hconst.tendsto_div_nhds_zero
  have hδ_o : δ =o[cobounded (EuclideanSpace ℝ (Fin d))] fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff]
    exact hδ_tend
  refine ⟨δ, hδ_o, ?_⟩
  filter_upwards [herr_le, hne] with x hx_le hx_ne
  have hp2_ne : (p / 2 : ℝ) ≠ 0 := by positivity
  have hmul : (p / 2) * (1 + δ x) * A x = (p / 2) * A x + err x := by
    dsimp only [δ]
    calc
      (p / 2) * (1 + err x / ((p / 2) * A x)) * A x
          = (p / 2) * A x + ((p / 2) * A x) * (err x / ((p / 2) * A x)) := by ring
      _ = (p / 2) * A x + err x := by rw [mul_div_cancel₀ _ (mul_ne_zero hp2_ne hx_ne)]
  exact hx_le.trans_eq hmul.symm

end RadialBallEstimates

end Papers.arxiv_2509_19177
