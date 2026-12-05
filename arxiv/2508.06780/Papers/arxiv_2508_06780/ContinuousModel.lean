module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nizamudheen V, Riyasudheen TK, Noufal
   Asharaf, Shefeeq T, "Modified Cubic B-spline Based Differential Quadrature Methods for
   Time-fractional Black-Scholes Equation", arXiv:2508.06780, https://arxiv.org/abs/2508.06780.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff

/-!
# Continuous Time-Fractional Black–Scholes Model and Coordinate Transformation

Formalizes Section 1 and Section 2.1 (continuum level) of Nizamudheen, Riyasudheen, Asharaf, and
Shefeeq (`arXiv:2508.06780`):

- The right-sided modified Riemann–Liouville fractional derivative (1.2) in calendar time $\tau$
  and the forward left-sided modified Riemann–Liouville fractional derivative (1.4) in remaining
  time $\eta = T - \tau$.
- The log-price and reverse-time coordinate transformations $s = \ln S$, $\eta = T - \tau$,
  $u(s, \eta) = Q(e^s, T - \eta)$ and $Q(S, \tau) = u(\ln S, T - \tau)$, their mutual inverse
  identities, and the first-order, second-order spatial, and fractional temporal derivative
  transformation rules.
- Equivalence of the forward left-sided modified Riemann–Liouville derivative with the Caputo
  fractional derivative `MeasureTheory.caputoDeriv` for $C^1$ profiles via the Caputo–Riemann–
  Liouville boundary defect formula `MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add`.
- Equivalence between the backward time-fractional Black–Scholes equation (1.1) and the forward
  constant-coefficient time-fractional advection–diffusion–reaction PDE (1.3)–(1.5).

All declarations are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2508_06780

/-! ### Modified Riemann–Liouville Fractional Derivatives -/

/-- Right-sided modified Riemann–Liouville fractional derivative of order $\alpha$ with expiry
time $T$ (equation (1.2)):
$$\frac{\partial^\alpha Q(S, \tau)}{\partial \tau^\alpha} =
\frac{1}{\Gamma(1 - \alpha)} \frac{\mathrm{d}}{\mathrm{d}\tau}
\int_\tau^T \frac{Q(S, \xi) - Q(S, T)}{(\xi - \tau)^\alpha}\,\mathrm{d}\xi.$$ -/
@[expose] noncomputable def rightModifiedRLDeriv (α T : ℝ) (Q : ℝ → ℝ → ℝ) (S τ : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ *
    deriv (fun t ↦ ∫ ξ in Ioo t T, (Q S ξ - Q S T) / (ξ - t) ^ α) τ

/-- Definitional unfolding of `rightModifiedRLDeriv`. -/
theorem rightModifiedRLDeriv_def (α T : ℝ) (Q : ℝ → ℝ → ℝ) (S τ : ℝ) :
    rightModifiedRLDeriv α T Q S τ =
      (Real.Gamma (1 - α))⁻¹ *
        deriv (fun t ↦ ∫ ξ in Ioo t T, (Q S ξ - Q S T) / (ξ - t) ^ α) τ := rfl

/-- Forward left-sided modified Riemann–Liouville fractional derivative of order $\alpha$
anchored at $\eta = 0$ (equation (1.4)):
$${}_0 D_\eta^\alpha u(s, \eta) =
\frac{1}{\Gamma(1 - \alpha)} \frac{\mathrm{d}}{\mathrm{d}\eta}
\int_0^\eta \frac{u(s, \zeta) - u(s, 0)}{(\eta - \zeta)^\alpha}\,\mathrm{d}\zeta.$$ -/
@[expose] noncomputable def leftModifiedRLDeriv (α : ℝ) (u : ℝ → ℝ → ℝ) (s η : ℝ) : ℝ :=
  (Real.Gamma (1 - α))⁻¹ *
    deriv (fun y ↦ ∫ ζ in Ioo 0 y, (u s ζ - u s 0) / (y - ζ) ^ α) η

/-- Definitional unfolding of `leftModifiedRLDeriv`. -/
theorem leftModifiedRLDeriv_def (α : ℝ) (u : ℝ → ℝ → ℝ) (s η : ℝ) :
    leftModifiedRLDeriv α u s η =
      (Real.Gamma (1 - α))⁻¹ *
        deriv (fun y ↦ ∫ ζ in Ioo 0 y, (u s ζ - u s 0) / (y - ζ) ^ α) η := rfl

/-- The right-sided modified Riemann–Liouville derivative vanishes on functions constant in
calendar time. -/
theorem rightModifiedRLDeriv_const_time (α T S τ c : ℝ) :
    rightModifiedRLDeriv α T (fun _ _ ↦ c) S τ = 0 := by
  rw [rightModifiedRLDeriv_def]
  have hzero : (fun t ↦ ∫ ξ in Ioo t T, (c - c) / (ξ - t) ^ α) = fun _ ↦ (0 : ℝ) := by
    ext t
    simp
  rw [hzero, deriv_const, mul_zero]

/-- The forward left-sided modified Riemann–Liouville derivative vanishes on functions constant in
remaining time. -/
theorem leftModifiedRLDeriv_const_time (α s η c : ℝ) :
    leftModifiedRLDeriv α (fun _ _ ↦ c) s η = 0 := by
  rw [leftModifiedRLDeriv_def]
  have hzero : (fun y ↦ ∫ ζ in Ioo 0 y, (c - c) / (y - ζ) ^ α) = fun _ ↦ (0 : ℝ) := by
    ext y
    simp
  rw [hzero, deriv_const, mul_zero]

/-! ### Log-Price and Reverse-Time Coordinate Transformation -/

/-- Log-price and reverse-time coordinate transformation $u(s, \eta) = Q(e^s, T - \eta)$ mapping
functions of asset price and calendar time $(S, \tau)$ to log-price and remaining time
$(s, \eta)$. -/
@[expose] noncomputable def toLogTime (Q : ℝ → ℝ → ℝ) (T s η : ℝ) : ℝ :=
  Q (Real.exp s) (T - η)

/-- Definitional unfolding of `toLogTime`. -/
theorem toLogTime_def (Q : ℝ → ℝ → ℝ) (T : ℝ) :
    toLogTime Q T = fun s η ↦ Q (Real.exp s) (T - η) := rfl

/-- Evaluation formula for `toLogTime`. -/
@[simp, grind =] theorem toLogTime_apply (Q : ℝ → ℝ → ℝ) (T s η : ℝ) :
    toLogTime Q T s η = Q (Real.exp s) (T - η) := rfl

/-- Inverse coordinate transformation $Q(S, \tau) = u(\ln S, T - \tau)$ mapping functions of
log-price and remaining time $(s, \eta)$ back to asset price and calendar time $(S, \tau)$. -/
@[expose] noncomputable def fromLogTime (u : ℝ → ℝ → ℝ) (T S τ : ℝ) : ℝ :=
  u (Real.log S) (T - τ)

/-- Definitional unfolding of `fromLogTime`. -/
theorem fromLogTime_def (u : ℝ → ℝ → ℝ) (T : ℝ) :
    fromLogTime u T = fun S τ ↦ u (Real.log S) (T - τ) := rfl

/-- Evaluation formula for `fromLogTime`. -/
@[simp, grind =] theorem fromLogTime_apply (u : ℝ → ℝ → ℝ) (T S τ : ℝ) :
    fromLogTime u T S τ = u (Real.log S) (T - τ) := rfl

/-- `fromLogTime` is a left inverse to `toLogTime` on the positive price half-line $S > 0$. -/
theorem fromLogTime_toLogTime (Q : ℝ → ℝ → ℝ) (T : ℝ) {S : ℝ} (hS : 0 < S) (τ : ℝ) :
    fromLogTime (toLogTime Q T) T S τ = Q S τ := by
  simp [Real.exp_log hS]

/-- `toLogTime` is a left inverse to `fromLogTime` on all of $\mathbb{R}^2$. -/
theorem toLogTime_fromLogTime (u : ℝ → ℝ → ℝ) (T s η : ℝ) :
    toLogTime (fromLogTime u T) T s η = u s η := by
  simp [Real.log_exp]

/-! ### Spatial Derivative Transformations under $s = \ln S$ -/

private lemma deriv_comp_exp {g : ℝ → ℝ} {s : ℝ} (hg : DifferentiableAt ℝ g (Real.exp s)) :
    deriv (fun s' ↦ g (Real.exp s')) s = Real.exp s * deriv g (Real.exp s) := by
  have hd : HasDerivAt (fun s' ↦ g (Real.exp s')) (deriv g (Real.exp s) * Real.exp s) s :=
    hg.hasDerivAt.comp s (Real.hasDerivAt_exp s)
  simpa [mul_comm] using hd.deriv

private lemma deriv_deriv_comp_exp {g : ℝ → ℝ} {s : ℝ}
    (hg : ContDiffOn ℝ 2 g (Ioi 0)) :
    deriv (fun s' ↦ deriv (fun s'' ↦ g (Real.exp s'')) s') s =
      Real.exp s * deriv g (Real.exp s) +
        (Real.exp s) ^ 2 * deriv (deriv g) (Real.exp s) := by
  have hg1 : ∀ s' : ℝ, DifferentiableAt ℝ g (Real.exp s') := fun s' ↦
    (hg.differentiableOn two_ne_zero).differentiableAt (Ioi_mem_nhds (Real.exp_pos s'))
  have hfun : (fun s' ↦ deriv (fun s'' ↦ g (Real.exp s'')) s') =
      fun s' ↦ Real.exp s' * deriv g (Real.exp s') := by
    ext s'
    exact deriv_comp_exp (hg1 s')
  have hd_g' : DifferentiableAt ℝ (deriv g) (Real.exp s) := by
    have hcont : ContDiffOn ℝ 1 (deriv g) (Ioi 0) :=
      hg.deriv_of_isOpen isOpen_Ioi (by norm_num)
    exact (hcont.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds (Real.exp_pos s))
  have hcomp : HasDerivAt (fun s' ↦ deriv g (Real.exp s'))
      (deriv (deriv g) (Real.exp s) * Real.exp s) s :=
    hd_g'.hasDerivAt.comp s (Real.hasDerivAt_exp s)
  have hmul : HasDerivAt (fun s' ↦ Real.exp s' * deriv g (Real.exp s'))
      (Real.exp s * deriv g (Real.exp s) +
        Real.exp s * (deriv (deriv g) (Real.exp s) * Real.exp s)) s :=
    (Real.hasDerivAt_exp s).mul hcomp
  rw [hfun, hmul.deriv]
  ring

/-- First-order spatial derivative transformation under $s = \ln S$, $\eta = T - \tau$:
$$S \frac{\partial Q}{\partial S}(S, \tau) = \frac{\partial u}{\partial s}(s, \eta).$$ -/
theorem spatial_first_deriv_toLogTime {Q : ℝ → ℝ → ℝ} {T S τ : ℝ} (hS : 0 < S)
    (hQ : DifferentiableAt ℝ (fun S' ↦ Q S' τ) S) :
    S * deriv (fun S' ↦ Q S' τ) S =
      deriv (fun s' ↦ toLogTime Q T s' (T - τ)) (Real.log S) := by
  have hQ_exp : DifferentiableAt ℝ (fun S' ↦ Q S' τ) (Real.exp (Real.log S)) := by
    simpa [Real.exp_log hS] using hQ
  have h1 := deriv_comp_exp hQ_exp
  simp only [toLogTime_apply, sub_sub_cancel, Real.exp_log hS] at h1 ⊢
  exact h1.symm

/-- Second-order spatial derivative transformation under $s = \ln S$, $\eta = T - \tau$:
$$S^2 \frac{\partial^2 Q}{\partial S^2}(S, \tau) =
\frac{\partial^2 u}{\partial s^2}(s, \eta) - \frac{\partial u}{\partial s}(s, \eta).$$ -/
theorem spatial_second_deriv_toLogTime {Q : ℝ → ℝ → ℝ} {T S τ : ℝ} (hS : 0 < S)
    (hQ : ContDiffOn ℝ 2 (fun S' ↦ Q S' τ) (Ioi 0)) :
    S ^ 2 * deriv (fun S' ↦ deriv (fun S'' ↦ Q S'' τ) S') S =
      deriv (fun s' ↦ deriv (fun s'' ↦ toLogTime Q T s'' (T - τ)) s') (Real.log S) -
        deriv (fun s' ↦ toLogTime Q T s' (T - τ)) (Real.log S) := by
  have hQ_diff : DifferentiableAt ℝ (fun S' ↦ Q S' τ) S :=
    (hQ.differentiableOn two_ne_zero).differentiableAt (Ioi_mem_nhds hS)
  have h1 := spatial_first_deriv_toLogTime (T := T) hS hQ_diff
  have h2 := deriv_deriv_comp_exp (s := Real.log S) hQ
  simp only [toLogTime_apply, sub_sub_cancel, Real.exp_log hS] at h1 h2 ⊢
  linarith

/-! ### Fractional Time Derivative Transformation and Caputo Equivalence -/

private lemma integral_backward_eq_integral_forward (Q : ℝ → ℝ → ℝ) (α T S t : ℝ) (hS : 0 < S) :
    (∫ ξ in Ioo t T, (Q S ξ - Q S T) / (ξ - t) ^ α) =
      ∫ ζ in Ioo 0 (T - t),
        (toLogTime Q T (Real.log S) ζ - toLogTime Q T (Real.log S) 0) / ((T - t) - ζ) ^ α := by
  rcases le_or_gt T t with hle | hlt
  · rw [Ioo_eq_empty_of_le hle, Ioo_eq_empty_of_le (sub_nonpos.mpr hle),
      setIntegral_empty, setIntegral_empty]
  · let φ : ℝ → ℝ := fun ζ ↦ T - ζ
    have hφ_deriv : ∀ ζ ∈ Ioo 0 (T - t), HasDerivWithinAt φ (-1) (Ioo 0 (T - t)) ζ := by
      intro ζ _
      have hd : HasDerivAt φ (0 - 1) ζ := (hasDerivAt_const ζ T).sub (hasDerivAt_id' ζ)
      simpa using hd.hasDerivWithinAt
    have hφ_anti : AntitoneOn φ (Ioo 0 (T - t)) := fun _ _ _ _ h12 ↦ sub_le_sub_left h12 T
    have hφ_img : φ '' Ioo 0 (T - t) = Ioo t T := by
      ext ξ
      constructor
      · rintro ⟨ζ, hζ, rfl⟩
        exact ⟨by linarith [hζ.2], by linarith [hζ.1]⟩
      · intro hξ
        refine ⟨T - ξ, ⟨sub_pos.mpr hξ.2, by linarith [hξ.1]⟩, ?_⟩
        dsimp only [φ]
        ring
    have hcov := integral_image_eq_integral_deriv_smul_of_antitoneOn measurableSet_Ioo
      hφ_deriv hφ_anti (fun ξ : ℝ ↦ (Q S ξ - Q S T) / (ξ - t) ^ α)
    rw [hφ_img] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioo fun ζ _ ↦ ?_
    dsimp only [φ]
    rw [neg_neg, one_smul, toLogTime_apply, toLogTime_apply, Real.exp_log hS, sub_zero]
    congr 2
    ring

private lemma deriv_comp_const_sub (G : ℝ → ℝ) (T τ : ℝ) :
    deriv (fun t ↦ G (T - t)) τ = -deriv G (T - τ) := by
  by_cases hG : DifferentiableAt ℝ G (T - τ)
  · have hd : HasDerivAt (fun t ↦ G (T - t)) (deriv G (T - τ) * (0 - 1)) τ :=
      hG.hasDerivAt.comp τ ((hasDerivAt_const τ T).sub (hasDerivAt_id' τ))
    simpa using hd.deriv
  · have hF : ¬ DifferentiableAt ℝ (fun t ↦ G (T - t)) τ := by
      intro hF
      have hF' : DifferentiableAt ℝ (fun t ↦ G (T - t)) (T - (T - τ)) := by
        simpa only [sub_sub_cancel] using hF
      have hd_sub : DifferentiableAt ℝ (fun y ↦ T - y) (T - τ) :=
        ((hasDerivAt_const (T - τ) T).sub (hasDerivAt_id' (T - τ))).differentiableAt
      have hG' : DifferentiableAt ℝ (fun y ↦ G (T - (T - y))) (T - τ) :=
        hF'.comp (T - τ) hd_sub
      simp only [sub_sub_cancel] at hG'
      exact hG hG'
    rw [deriv_zero_of_not_differentiableAt hF, deriv_zero_of_not_differentiableAt hG, neg_zero]

/-- Reversal of the modified Riemann–Liouville fractional derivative under $\eta = T - \tau$ and
$u(s, \eta) = Q(e^s, T - \eta)$ (equations (1.2)–(1.4)):
$$\frac{\partial^\alpha Q(S, \tau)}{\partial \tau^\alpha} =
-{}_0 D_\eta^\alpha u(\ln S, T - \tau).$$ -/
theorem rightModifiedRLDeriv_eq_neg_leftModifiedRLDeriv (α T : ℝ) (Q : ℝ → ℝ → ℝ)
    {S : ℝ} (hS : 0 < S) (τ : ℝ) :
    rightModifiedRLDeriv α T Q S τ =
      -leftModifiedRLDeriv α (toLogTime Q T) (Real.log S) (T - τ) := by
  rw [rightModifiedRLDeriv_def, leftModifiedRLDeriv_def]
  have hfun : (fun t ↦ ∫ ξ in Ioo t T, (Q S ξ - Q S T) / (ξ - t) ^ α) =
      fun t ↦ ∫ ζ in Ioo 0 (T - t),
        (toLogTime Q T (Real.log S) ζ - toLogTime Q T (Real.log S) 0) / ((T - t) - ζ) ^ α := by
    ext t
    exact integral_backward_eq_integral_forward Q α T S t hS
  rw [hfun, deriv_comp_const_sub
    (fun y ↦ ∫ ζ in Ioo 0 y,
      (toLogTime Q T (Real.log S) ζ - toLogTime Q T (Real.log S) 0) / (y - ζ) ^ α) T τ]
  ring

/-- Identification of `leftModifiedRLDeriv α u s η` with `MeasureTheory.riemannLiouvilleDeriv`
applied to the initial-value-subtracted profile $\zeta \mapsto u(s, \zeta) - u(s, 0)$. -/
theorem leftModifiedRLDeriv_eq_riemannLiouvilleDeriv (α : ℝ) (u : ℝ → ℝ → ℝ) (s η : ℝ) :
    leftModifiedRLDeriv α u s η =
      riemannLiouvilleDeriv α 0 (fun ζ ↦ u s ζ - u s 0) η := by
  rw [leftModifiedRLDeriv_def, riemannLiouvilleDeriv_def]
  have hfun : riemannLiouvilleIntegral (1 - α) 0 (fun ζ ↦ u s ζ - u s 0) =
      fun y ↦ (Real.Gamma (1 - α))⁻¹ * ∫ ζ in Ioo 0 y, (u s ζ - u s 0) / (y - ζ) ^ α := by
    ext y
    rw [riemannLiouvilleIntegral_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun ζ hζ ↦ ?_
    have hyζ : 0 < y - ζ := sub_pos.mpr hζ.2
    rw [smul_eq_mul, show (1 - α) - 1 = -α by ring, Real.rpow_neg hyζ.le]
    ring
  rw [hfun, deriv_const_mul_field]

/-- Equivalence of the forward left-sided modified Riemann–Liouville fractional derivative with
the Caputo fractional derivative for $C^1$ profiles (Section 2.1, equations (1.4) and (2.1)):
for $\alpha < 1$, $u(s, \cdot) \in C^1([0, T])$, and $\eta \in (0, T)$,
$${}_0 D_\eta^\alpha u(s, \eta) = {}_0^C D_\eta^\alpha u(s, \eta).$$ -/
theorem leftModifiedRLDeriv_eq_caputoDeriv {α T : ℝ} {u : ℝ → ℝ → ℝ} {s η : ℝ}
    (hα1 : α < 1) (hu : ContDiffOn ℝ 1 (u s) (Icc 0 T)) (hη : η ∈ Ioo 0 T) :
    leftModifiedRLDeriv α u s η = caputoDeriv α 0 (u s) η := by
  rw [leftModifiedRLDeriv_eq_riemannLiouvilleDeriv,
    riemannLiouvilleDeriv_eq_caputoDeriv_add hα1 (hu.sub contDiffOn_const) hη,
    sub_self, smul_zero, add_zero, caputoDeriv_def]
  congr 1
  ext ζ
  exact deriv_sub_const (u s 0)

/-- Direct Caputo representation of the backward right-sided modified Riemann–Liouville
derivative under $s = \ln S$, $\eta = T - \tau$: for $\alpha < 1$, $S > 0$, $\tau \in (0, T)$,
and $Q(S, \cdot) \in C^1([0, T])$,
$$\frac{\partial^\alpha Q(S, \tau)}{\partial \tau^\alpha} =
-{}_0^C D_\eta^\alpha u(\ln S, T - \tau).$$ -/
theorem rightModifiedRLDeriv_eq_neg_caputoDeriv {α T : ℝ} {Q : ℝ → ℝ → ℝ} {S τ : ℝ}
    (hα1 : α < 1) (hS : 0 < S) (hτ : τ ∈ Ioo 0 T)
    (hQ : ContDiffOn ℝ 1 (Q S) (Icc 0 T)) :
    rightModifiedRLDeriv α T Q S τ =
      -caputoDeriv α 0 (toLogTime Q T (Real.log S)) (T - τ) := by
  have hη : T - τ ∈ Ioo 0 T := ⟨sub_pos.mpr hτ.2, by linarith [hτ.1]⟩
  have hu_eq : toLogTime Q T (Real.log S) = fun η ↦ Q S (T - η) := by
    ext η
    simp [Real.exp_log hS]
  have hu_c1 : ContDiffOn ℝ 1 (toLogTime Q T (Real.log S)) (Icc 0 T) := by
    rw [hu_eq]
    refine hQ.comp (contDiff_const.sub contDiff_id).contDiffOn fun η hη' ↦ ?_
    exact ⟨sub_nonneg.mpr hη'.2, by linarith [hη'.1]⟩
  rw [rightModifiedRLDeriv_eq_neg_leftModifiedRLDeriv α T Q hS τ,
    leftModifiedRLDeriv_eq_caputoDeriv hα1 hu_c1 hη]

/-! ### Backward and Forward Time-Fractional Black–Scholes Equations -/

/-- Backward time-fractional Black–Scholes equation (1.1) in asset price $S$ and calendar time
$\tau$:
$$\frac{\partial^\alpha Q(S, \tau)}{\partial \tau^\alpha} +
\frac{1}{2}\sigma^2 S^2 \frac{\partial^2 Q(S, \tau)}{\partial S^2} +
r S \frac{\partial Q(S, \tau)}{\partial S} - r Q(S, \tau) = 0.$$ -/
noncomputable def SatisfiesBackwardTFBSE (α σ r T : ℝ) (Q : ℝ → ℝ → ℝ) (S τ : ℝ) : Prop :=
  rightModifiedRLDeriv α T Q S τ +
    (1 / 2) * σ ^ 2 * S ^ 2 * deriv (fun S' ↦ deriv (fun S'' ↦ Q S'' τ) S') S +
    r * S * deriv (fun S' ↦ Q S' τ) S - r * Q S τ = 0

/-- Unfolding equivalence for `SatisfiesBackwardTFBSE`. -/
@[simp, grind =] theorem satisfiesBackwardTFBSE_iff (α σ r T : ℝ) (Q : ℝ → ℝ → ℝ) (S τ : ℝ) :
    SatisfiesBackwardTFBSE α σ r T Q S τ ↔
      rightModifiedRLDeriv α T Q S τ +
        (1 / 2) * σ ^ 2 * S ^ 2 * deriv (fun S' ↦ deriv (fun S'' ↦ Q S'' τ) S') S +
        r * S * deriv (fun S' ↦ Q S' τ) S - r * Q S τ = 0 := Iff.rfl

/-- Forward time-fractional advection–diffusion–reaction PDE (1.5) in log-price $s$ and remaining
time $\eta$:
$${}_0^C D_\eta^\alpha u(s, \eta) =
a \frac{\partial^2 u(s, \eta)}{\partial s^2} +
b \frac{\partial u(s, \eta)}{\partial s} - c u(s, \eta) + f(s, \eta).$$ -/
noncomputable def SatisfiesForwardTFBSE (α a b c : ℝ) (f u : ℝ → ℝ → ℝ) (s η : ℝ) : Prop :=
  caputoDeriv α 0 (u s) η =
    a * deriv (fun s' ↦ deriv (fun s'' ↦ u s'' η) s') s +
      b * deriv (fun s' ↦ u s' η) s - c * u s η + f s η

/-- Unfolding equivalence for `SatisfiesForwardTFBSE`. -/
@[simp, grind =] theorem satisfiesForwardTFBSE_iff (α a b c : ℝ) (f u : ℝ → ℝ → ℝ) (s η : ℝ) :
    SatisfiesForwardTFBSE α a b c f u s η ↔
      caputoDeriv α 0 (u s) η =
        a * deriv (fun s' ↦ deriv (fun s'' ↦ u s'' η) s') s +
          b * deriv (fun s' ↦ u s' η) s - c * u s η + f s η := Iff.rfl

/-- **Equivalence of the backward and forward time-fractional Black–Scholes equations**
(equations (1.1), (1.3), and (1.5)): for $\alpha < 1$, $S > 0$, $\tau \in (0, T)$,
$Q(\cdot, \tau) \in C^2((0, \infty))$, and $Q(S, \cdot) \in C^1([0, T])$, under
$s = \ln S$, $\eta = T - \tau$, $u = \mathrm{toLogTime}\,Q\,T$, $a = \frac{1}{2}\sigma^2$,
$b = r - a$, $c = r$, and zero source term $f = 0$, $Q$ solves the backward TFBSE at $(S, \tau)$
if and only if $u$ solves the forward TFBSE at $(s, \eta)$. -/
theorem tfbse_backward_iff_forward {α σ r T S τ : ℝ} {Q : ℝ → ℝ → ℝ}
    (hα1 : α < 1) (hS : 0 < S) (hτ : τ ∈ Ioo 0 T)
    (hQ_space : ContDiffOn ℝ 2 (fun S' ↦ Q S' τ) (Ioi 0))
    (hQ_time : ContDiffOn ℝ 1 (Q S) (Icc 0 T)) :
    SatisfiesBackwardTFBSE α σ r T Q S τ ↔
      SatisfiesForwardTFBSE α ((1 / 2) * σ ^ 2) (r - (1 / 2) * σ ^ 2) r 0
        (toLogTime Q T) (Real.log S) (T - τ) := by
  have hQ_diff : DifferentiableAt ℝ (fun S' ↦ Q S' τ) S :=
    (hQ_space.differentiableOn two_ne_zero).differentiableAt (Ioi_mem_nhds hS)
  have ht := rightModifiedRLDeriv_eq_neg_caputoDeriv hα1 hS hτ hQ_time
  have hs1 := spatial_first_deriv_toLogTime (T := T) hS hQ_diff
  have hs2 := spatial_second_deriv_toLogTime (T := T) hS hQ_space
  have hu_val : toLogTime Q T (Real.log S) (T - τ) = Q S τ := by
    simp [Real.exp_log hS]
  rw [satisfiesBackwardTFBSE_iff, satisfiesForwardTFBSE_iff, ht, hu_val]
  set a : ℝ := (1 / 2) * σ ^ 2
  set d1Q : ℝ := deriv (fun S' ↦ Q S' τ) S
  set d2Q : ℝ := deriv (fun S' ↦ deriv (fun S'' ↦ Q S'' τ) S') S
  set d1u : ℝ := deriv (fun s' ↦ toLogTime Q T s' (T - τ)) (Real.log S)
  set d2u : ℝ := deriv (fun s' ↦ deriv (fun s'' ↦ toLogTime Q T s'' (T - τ)) s') (Real.log S)
  have hS1 : S * d1Q = d1u := hs1
  have hS2 : S ^ 2 * d2Q = d2u - d1u := hs2
  have hlin : -caputoDeriv α 0 (toLogTime Q T (Real.log S)) (T - τ) +
      a * (S ^ 2 * d2Q) + r * (S * d1Q) - r * Q S τ =
      (a * d2u + (r - a) * d1u - r * Q S τ + (0 : ℝ → ℝ → ℝ) (Real.log S) (T - τ)) -
        caputoDeriv α 0 (toLogTime Q T (Real.log S)) (T - τ) := by
    rw [hS1, hS2]
    simp only [Pi.zero_apply]
    ring
  have hassoc : -caputoDeriv α 0 (toLogTime Q T (Real.log S)) (T - τ) +
      a * S ^ 2 * d2Q + r * S * d1Q - r * Q S τ =
      -caputoDeriv α 0 (toLogTime Q T (Real.log S)) (T - τ) +
        a * (S ^ 2 * d2Q) + r * (S * d1Q) - r * Q S τ := by
    ring
  rw [hassoc, hlin, sub_eq_zero, eq_comm]

/-- Positivity of the diffusion and reaction parameters $a = \frac{1}{2}\sigma^2 > 0$ and
$c = r > 0$ in equation (1.5) whenever volatility $\sigma > 0$ and risk-free rate $r > 0$. -/
theorem forward_diffusion_reaction_pos {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) :
    0 < (1 / 2) * σ ^ 2 ∧ 0 < r :=
  ⟨by positivity, hr⟩

/-- Non-vacuity witness: the identically zero price surface $Q = 0$ solves the backward TFBSE
for all parameters $(\alpha, \sigma, r, T, S, \tau)$. -/
theorem satisfiesBackwardTFBSE_zero (α σ r T S τ : ℝ) :
    SatisfiesBackwardTFBSE α σ r T 0 S τ := by
  rw [satisfiesBackwardTFBSE_iff]
  have hrl : rightModifiedRLDeriv α T (0 : ℝ → ℝ → ℝ) S τ = 0 :=
    rightModifiedRLDeriv_const_time α T S τ 0
  simp [hrl]

/-- Non-vacuity witness: the identically zero transformed surface $u = 0$ with zero source $f = 0$
solves the forward TFBSE for all parameters $(\alpha, a, b, c, s, \eta)$. -/
theorem satisfiesForwardTFBSE_zero (α a b c s η : ℝ) :
    SatisfiesForwardTFBSE α a b c 0 0 s η := by
  rw [satisfiesForwardTFBSE_iff]
  change caputoDeriv α 0 (fun _ ↦ (0 : ℝ)) η = _
  simp

/-- Non-vacuity witness: the nonzero time-independent asset payoff $Q(S, \tau) = S$ solves the
backward TFBSE for all $(\alpha, \sigma, r, T, S, \tau)$. -/
theorem satisfiesBackwardTFBSE_linear_asset (α σ r T S τ : ℝ) :
    SatisfiesBackwardTFBSE α σ r T (fun S' _ ↦ S') S τ := by
  rw [satisfiesBackwardTFBSE_iff]
  have hrl : rightModifiedRLDeriv α T (fun S' _ ↦ S') S τ = 0 := by
    rw [rightModifiedRLDeriv_def]
    have hzero : (fun t ↦ ∫ ξ in Ioo t T, (S - S) / (ξ - t) ^ α) = fun _ ↦ (0 : ℝ) := by
      ext t
      simp
    rw [hzero, deriv_const, mul_zero]
  have hd1 : (deriv fun S' ↦ S') = fun _ ↦ (1 : ℝ) := by
    ext S'
    exact (hasDerivAt_id' S').deriv
  have hd2 : deriv (fun S' ↦ deriv (fun S'' ↦ S'') S') S = 0 := by
    rw [hd1, deriv_const]
  rw [hrl, hd2, hd1]
  ring

/-- Non-vacuity witness: the nonzero transformed surface $u(s, \eta) = e^s$ solves the forward
TFBSE with $a = \frac{1}{2}\sigma^2$, $b = r - \frac{1}{2}\sigma^2$, $c = r$, and zero source
$f = 0$ for all $(\alpha, \sigma, r, s, \eta)$. -/
theorem satisfiesForwardTFBSE_exp_log (α σ r s η : ℝ) :
    SatisfiesForwardTFBSE α ((1 / 2) * σ ^ 2) (r - (1 / 2) * σ ^ 2) r 0
      (fun s' _ ↦ Real.exp s') s η := by
  rw [satisfiesForwardTFBSE_iff]
  have ht : caputoDeriv α 0 (fun _ ↦ Real.exp s) η = 0 := caputoDeriv_const α 0 (Real.exp s) η
  have hd1 : (deriv fun s' ↦ Real.exp s') = fun s' ↦ Real.exp s' := by
    ext s'
    exact (Real.hasDerivAt_exp s').deriv
  have hd2 : deriv (fun s' ↦ deriv (fun s'' ↦ Real.exp s'') s') s = Real.exp s := by
    rw [hd1]
    exact (Real.hasDerivAt_exp s).deriv
  rw [ht, hd2, hd1]
  simp only [Pi.zero_apply]
  ring

end Papers.arxiv_2508_06780
