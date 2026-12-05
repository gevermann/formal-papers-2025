module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Choon-Lin Ho, "Multi-parameter isospectral
   Fokker-Planck equations", arXiv:2506.12939 (v1), https://arxiv.org/abs/2506.12939. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import PaperLib.Analysis.SpecialFunctions.RiemannLiouville
public import Papers.arxiv_2506_12939.FokkerPlanckSchrodinger

import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum

/-!
# Time-Fractional Fokker–Planck Equations and Mittag–Leffler Relaxation Dynamics

Formalizes the core fractional Fokker–Planck and Mittag–Leffler results of Section V of
Choon-Lin Ho, "Multi-parameter isospectral Fokker-Planck equations" (`arXiv:2506.12939v1`,
lines 338–392; see `FractionalFPEPartner` for the Darboux–Crum and multi-parameter isospectral
partner fractional FPE expansions):

- the spatial Fokker–Planck operator $L_{\mathrm{FP}} P = -(D P)' + P''$ with unit diffusion
  (`fractionalFpeSpatial`, identified with `fpeOp` via `fractionalFpeSpatial_eq_fpeOp`) and the
  Mittag–Leffler temporal relaxation factor $T(t) = E_\alpha(-\mu t^\alpha)$;
- the Riemann–Liouville fractional integral $(I_{0^+}^\alpha (s \mapsto E_\alpha(w s^\alpha)))(t)
  = t^\alpha E_{\alpha, \alpha + 1}(w t^\alpha)$ and the temporal fractional relaxation equation
  $\frac{\mathrm{d}}{\mathrm{d}t} T(t) = -\mu \, {}_0 D_t^{1-\alpha} T(t)$;
- scalar homogeneity and finite-sum linearity of the Riemann–Liouville fractional derivative,
  together with separated-variable eigenmode and finite-superposition solutions of the
  time-fractional Fokker–Planck equation;
- strict super-multiplicativity $E_\alpha(x + y) > E_\alpha(x) E_\alpha(y)$ and non-factorization
  $E_\alpha(x + y) \neq E_\alpha(x) E_\alpha(y)$ for $0 < \alpha < 1$ and $x, y > 0$ via Euler's
  Beta–Gamma integral and Cauchy products;
- general disproof of the unscaled temporal factor $t \mapsto E_\alpha(-\mu t)$ for all
  $0 < \alpha < 1$ and $\mu \neq 0$.

## Main declarations

- `Papers.arxiv_2506_12939.fractionalFpeSpatial`,
  `Papers.arxiv_2506_12939.fractionalFpeSpatial_eq_fpeOp`,
  `Papers.arxiv_2506_12939.fractionalRelaxation`: spatial Fokker–Planck differential operator and
  Mittag–Leffler relaxation factor.
- `Papers.arxiv_2506_12939.riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow`,
  `Papers.arxiv_2506_12939.hasDerivAt_fractionalRelaxation_eq_riemannLiouvilleDeriv`: fractional
  integral and relaxation ODE for $T(t) = E_\alpha(-\mu t^\alpha)$.
- `Papers.arxiv_2506_12939.riemannLiouvilleDeriv_const_mul`,
  `Papers.arxiv_2506_12939.riemannLiouvilleDeriv_finset_sum_on`,
  `Papers.arxiv_2506_12939.riemannLiouvilleDeriv_finset_sum_of_exists`,
  `Papers.arxiv_2506_12939.riemannLiouvilleDeriv_finset_sum`,
  `Papers.arxiv_2506_12939.fractionalFpeSpatial_mul_const`,
  `Papers.arxiv_2506_12939.fractionalFpe_mode_solves`,
  `Papers.arxiv_2506_12939.fractionalFpe_superposition_solves`: separation of variables and
  finite-superposition solutions.
- `Papers.arxiv_2506_12939.mittagLefflerOne_add_gt_mul`,
  `Papers.arxiv_2506_12939.mittagLefflerOne_add_ne_mul`,
  `Papers.arxiv_2506_12939.exists_mittagLefflerOne_add_ne_mul`: strict non-factorization of
  $E_\alpha$ for $0 < \alpha < 1$.
- `Papers.arxiv_2506_12939.unscaled_mittagLefflerOne_fails_fractionalRelaxation`: general
  failure of the unscaled temporal factor $E_\alpha(-\mu t)$ on $(0, 1)$ for all $0 < \alpha < 1$
  and $\mu \neq 0$.

## Source correspondence

- Section V of `IsoFPE_v2.tex` (`arXiv:2506.12939v1`, lines 338–392):
  - Time-fractional Fokker–Planck equation and Riemann–Liouville derivative:
    `fractionalFpeSpatial`, `fractionalFpeSpatial_eq_fpeOp`, `riemannLiouvilleDeriv_const_mul`,
    `riemannLiouvilleDeriv_finset_sum`.
  - Temporal relaxation factor $T(t) = E_\alpha(-\epsilon t^\alpha)$: `fractionalRelaxation`,
    `riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow`,
    `hasDerivAt_fractionalRelaxation_eq_riemannLiouvilleDeriv`.
  - Eigenmode and eigenfunction-expansion solutions: `fractionalFpeSpatial_mul_const`,
    `fractionalFpe_mode_solves`, `fractionalFpe_superposition_solves`.
  - Non-factorization of $E_\alpha$: `mittagLefflerOne_add_gt_mul`, `mittagLefflerOne_add_ne_mul`,
    `exists_mittagLefflerOne_add_ne_mul`.

## Formalization Notes

- In Section V of `IsoFPE_v2.tex` (`arXiv:2506.12939v1`), the Darboux–Crum and multi-parameter
  isospectral fractional FPE solutions are written with unscaled temporal arguments
  $E_\alpha(-(\epsilon_k - \epsilon_n) t)$ and $E_\alpha(-\epsilon_s t)$ instead of
  $E_\alpha(-(\epsilon_k - \epsilon_n) t^\alpha)$ and $E_\alpha(-\epsilon_s t^\alpha)$.
  `unscaled_mittagLefflerOne_fails_fractionalRelaxation` establishes under standard Lean axioms
  that $t \mapsto E_\alpha(-\mu t)$ fails the fractional relaxation equation at some
  $t \in (0, 1)$ for every $0 < \alpha < 1$ and $\mu \neq 0$, whereas
  `fractionalFpe_superposition_solves` establishes the general finite expansion with the scaled
  temporal factors $E_\alpha(-\mu_k t^\alpha)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Papers.arxiv_2506_12939

/-! ### Spatial Operator and Mittag–Leffler Relaxation Factor -/

/-- Spatial Fokker–Planck differential operator
$L_{\mathrm{FP}} P(x) = -\frac{\mathrm{d}}{\mathrm{d}x}(D(x) P(x)) +
\frac{\mathrm{d}^2}{\mathrm{d}x^2} P(x)$ with unit diffusion coefficient. -/
noncomputable def fractionalFpeSpatial (D P : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv (fun y ↦ D y * P y) x + deriv (deriv P) x

/-- Definitional unfolding of `fractionalFpeSpatial`. -/
lemma fractionalFpeSpatial_def (D P : ℝ → ℝ) (x : ℝ) :
    fractionalFpeSpatial D P x = -deriv (fun y ↦ D y * P y) x + deriv (deriv P) x := rfl

/-- Pointwise evaluation of `fractionalFpeSpatial`. -/
@[simp, grind =]
theorem fractionalFpeSpatial_apply (D P : ℝ → ℝ) (x : ℝ) :
    fractionalFpeSpatial D P x = -deriv (fun y ↦ D y * P y) x + deriv (deriv P) x := rfl

/-- Identification of `fractionalFpeSpatial` with `fpeOp`. -/
theorem fractionalFpeSpatial_eq_fpeOp : fractionalFpeSpatial = fpeOp := rfl

/-- Temporal relaxation factor $T(t) = E_\alpha(-\mu t^\alpha)$ for the time-fractional
Fokker–Planck equation. -/
noncomputable def fractionalRelaxation (α μ t : ℝ) : ℝ :=
  Real.mittagLefflerOne α (-μ * t ^ α)

/-- Definitional unfolding of `fractionalRelaxation`. -/
lemma fractionalRelaxation_def (α μ t : ℝ) :
    fractionalRelaxation α μ t = Real.mittagLefflerOne α (-μ * t ^ α) := rfl

/-- Pointwise evaluation of `fractionalRelaxation`. -/
@[simp, grind =]
theorem fractionalRelaxation_apply (α μ t : ℝ) :
    fractionalRelaxation α μ t = Real.mittagLefflerOne α (-μ * t ^ α) := rfl

private lemma integrableOn_rlKernel_mul_rpow {α t : ℝ} (hα : 0 < α) (n : ℕ) :
    IntegrableOn (fun s ↦ ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * (n : ℝ)))
      (Set.Ioo 0 t) := by
  have hcont : ContinuousOn (fun s : ℝ ↦ (s - 0) ^ (α * (n : ℝ))) (Set.Icc 0 t) :=
    ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun _ _ ↦
      Or.inr (mul_nonneg hα.le (Nat.cast_nonneg n))
  have hint := hcont.riemannLiouvilleIntegrable hα
  rw [MeasureTheory.riemannLiouvilleIntegrable_iff] at hint
  simpa only [sub_zero, smul_eq_mul] using hint

private lemma integral_rlKernel_mul_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 < t) (n : ℕ) :
    (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * (n : ℝ))) =
      Real.Gamma (α * (n : ℝ) + 1) / Real.Gamma (α * (n : ℝ) + (α + 1)) *
        (t ^ α * (t ^ α) ^ n) := by
  have hαn : 0 ≤ α * (n : ℝ) := mul_nonneg hα.le (Nat.cast_nonneg n)
  have hrl := MeasureTheory.riemannLiouvilleIntegral_sub_rpow
    (β := α * (n : ℝ)) (x := t) hα (by linarith) ht
  rw [MeasureTheory.riemannLiouvilleIntegral_def] at hrl
  simp only [sub_zero, smul_eq_mul] at hrl
  rw [hrl]
  have hpow : t ^ (α + α * (n : ℝ)) = t ^ α * (t ^ α) ^ n := by
    rw [Real.rpow_add ht, ← Real.rpow_natCast (t ^ α), ← Real.rpow_mul ht.le]
  rw [hpow, show α + α * (n : ℝ) + 1 = α * (n : ℝ) + (α + 1) by ring]

/-- Left-sided Riemann–Liouville fractional integral of $s \mapsto E_\alpha(w s^\alpha)$ anchored at
$0$: for $\alpha > 0$, $t \ge 0$, and $w \in \mathbb{R}$,
$(I_{0^+}^\alpha (s \mapsto E_\alpha(w s^\alpha)))(t) =
t^\alpha E_{\alpha, \alpha + 1}(w t^\alpha)$. -/
theorem riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t)
    (w : ℝ) :
    MeasureTheory.riemannLiouvilleIntegral α 0
        (fun s ↦ Real.mittagLefflerOne α (w * s ^ α)) t =
      t ^ α * Real.mittagLeffler α (α + 1) (w * t ^ α) := by
  rcases eq_or_lt_of_le ht with rfl | ht0
  · rw [MeasureTheory.riemannLiouvilleIntegral_same, Real.zero_rpow hα.ne', zero_mul]
  · let μ : Measure ℝ := volume.restrict (Set.Ioo 0 t)
    let F : ℕ → ℝ → ℝ := fun n s ↦
      ((t - s) ^ (α - 1) / Real.Gamma α) * ((w * s ^ α) ^ n / Real.Gamma (α * (n : ℝ) + 1))
    have hF_eq : ∀ n : ℕ, ∀ s ∈ Set.Ioo 0 t, F n s =
        (w ^ n / Real.Gamma (α * (n : ℝ) + 1)) *
          (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * (n : ℝ))) := by
      intro n s hs
      dsimp only [F]
      rw [mul_pow, ← Real.rpow_natCast (s ^ α), ← Real.rpow_mul hs.1.le]
      ring
    have hF_int : ∀ n : ℕ, Integrable (F n) μ := fun n ↦
      IntegrableOn.congr_fun ((integrableOn_rlKernel_mul_rpow hα n).const_mul _)
        (fun s hs ↦ (hF_eq n s hs).symm) measurableSet_Ioo
    have hF_val : ∀ n : ℕ, (∫ s, F n s ∂μ) =
        t ^ α * ((w * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1))) := by
      intro n
      have hG_ne : Real.Gamma (α * (n : ℝ) + 1) ≠ 0 :=
        (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos
          (mul_nonneg hα.le (Nat.cast_nonneg n)) zero_lt_one)).ne'
      rw [setIntegral_congr_fun measurableSet_Ioo (hF_eq n), integral_const_mul,
        integral_rlKernel_mul_rpow hα ht0 n, mul_pow]
      field_simp [hG_ne]
    have hF_norm : ∀ n : ℕ, (∫ s, ‖F n s‖ ∂μ) =
        t ^ α * ((|w| * t ^ α) ^ n / Real.Gamma (α * (n : ℝ) + (α + 1))) := by
      intro n
      have hGn : 0 < Real.Gamma (α * (n : ℝ) + 1) :=
        Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos
          (mul_nonneg hα.le (Nat.cast_nonneg n)) zero_lt_one)
      have hcongr : (∫ s, ‖F n s‖ ∂μ) =
          ∫ s in Set.Ioo 0 t, (|w| ^ n / Real.Gamma (α * (n : ℝ) + 1)) *
            (((t - s) ^ (α - 1) / Real.Gamma α) * s ^ (α * (n : ℝ))) := by
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        have hts : 0 < t - s := sub_pos.mpr hs.2
        have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
        rw [hF_eq n s hs, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
          abs_of_pos hGn, abs_of_nonneg (mul_nonneg
            (div_nonneg (Real.rpow_nonneg hts.le _) hG.le) (Real.rpow_nonneg hs.1.le _))]
      rw [hcongr, integral_const_mul, integral_rlKernel_mul_rpow hα ht0 n, mul_pow]
      field_simp [hGn.ne']
    have hF_sum : Summable fun n : ℕ ↦ ∫ s, ‖F n s‖ ∂μ := by
      simp_rw [hF_norm]
      exact (Real.hasSum_mittagLeffler hα (α + 1) (|w| * t ^ α)).summable.mul_left (t ^ α)
    have htsum := MeasureTheory.hasSum_integral_of_summable_integral_norm hF_int hF_sum
    simp_rw [hF_val] at htsum
    have htarget := (Real.hasSum_mittagLeffler hα (α + 1) (w * t ^ α)).mul_left (t ^ α)
    rw [MeasureTheory.riemannLiouvilleIntegral_def]
    have hint_eq : (∫ s in Set.Ioo 0 t, ((t - s) ^ (α - 1) / Real.Gamma α) •
        Real.mittagLefflerOne α (w * s ^ α)) = ∫ s, (∑' n : ℕ, F n s) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
      dsimp only [F]
      rw [smul_eq_mul, Real.mittagLefflerOne_def,
        ← ((Real.hasSum_mittagLeffler hα 1 (w * s ^ α)).mul_left
          ((t - s) ^ (α - 1) / Real.Gamma α)).tsum_eq]
    exact hint_eq.trans (htsum.unique htarget)

/-- Temporal relaxation ODE for $T(t) = E_\alpha(-\mu t^\alpha)$: for $\alpha > 0$ (and in
particular $0 < \alpha < 1$), $\mu \in \mathbb{R}$, and $t > 0$,
$\frac{\mathrm{d}}{\mathrm{d}t} T(t) = -\mu \, ({}_0 D_t^{1-\alpha} T)(t)$. -/
theorem hasDerivAt_fractionalRelaxation_eq_riemannLiouvilleDeriv {α t : ℝ}
    (hα0 : 0 < α) (μ : ℝ) (ht : 0 < t) :
    deriv (fractionalRelaxation α μ) t =
      -μ * MeasureTheory.riemannLiouvilleDeriv (1 - α) 0 (fractionalRelaxation α μ) t := by
  have hL : HasDerivAt (fractionalRelaxation α μ)
      (-μ * t ^ (α - 1) * Real.mittagLeffler α α (-μ * t ^ α)) t :=
    Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-μ) ht
  have hR_ev : MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
      (fractionalRelaxation α μ) =ᶠ[𝓝 t]
      fun s ↦ s ^ α * Real.mittagLeffler α (α + 1) (-μ * s ^ α) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    rw [sub_sub_cancel]
    exact riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow hα0 (mem_Ioi.mp hs).le (-μ)
  have hR_base : HasDerivAt (fun s : ℝ ↦ s ^ α * Real.mittagLeffler α (α + 1) (-μ * s ^ α))
      (t ^ (α - 1) * Real.mittagLeffler α α (-μ * t ^ α)) t := by
    have hp := Real.hasDerivAt_rpow_mul_prabhakar hα0 (α + 1) 1 (-μ) ht
    simpa only [add_sub_cancel_right, show α + 1 - 2 = α - 1 by ring,
      Real.prabhakar_one_gamma] using hp
  have hR : HasDerivAt (MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
      (fractionalRelaxation α μ)) (t ^ (α - 1) * Real.mittagLeffler α α (-μ * t ^ α)) t :=
    hR_base.congr_of_eventuallyEq hR_ev
  rw [MeasureTheory.riemannLiouvilleDeriv_def, hL.deriv, hR.deriv]
  ring

/-- Scalar homogeneity of `MeasureTheory.riemannLiouvilleDeriv`. -/
theorem riemannLiouvilleDeriv_const_mul {α : ℝ} (c : ℝ) (f : ℝ → ℝ) (a t : ℝ) :
    MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ c * f s) t =
      c * MeasureTheory.riemannLiouvilleDeriv α a f t := by
  rw [MeasureTheory.riemannLiouvilleDeriv_def, MeasureTheory.riemannLiouvilleDeriv_def]
  have hfun : MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ c * f s) =
      fun x ↦ c * MeasureTheory.riemannLiouvilleIntegral (1 - α) a f x := by
    ext x
    rw [show (fun s ↦ c * f s) = c • f from rfl,
      MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
  rw [hfun, deriv_const_mul_field]

/-- Finite-sum linearity of `MeasureTheory.riemannLiouvilleDeriv` when each summand is continuous
on $[a, b]$ with $t < b$ and has a differentiable Riemann–Liouville integral at $t$. -/
theorem riemannLiouvilleDeriv_finset_sum_on {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {α a b t : ℝ} (hα : α < 1) (htb : t < b)
    (hf : ∀ i ∈ S, ContinuousOn (f i) (Set.Icc a b))
    (hd : ∀ i ∈ S,
      DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i)) t) :
    MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ ∑ i ∈ S, f i s) t =
      ∑ i ∈ S, MeasureTheory.riemannLiouvilleDeriv α a (f i) t := by
  classical
  have h1α : 0 < 1 - α := sub_pos.mpr hα
  have hev : MeasureTheory.riemannLiouvilleIntegral (1 - α) a (fun s ↦ ∑ i ∈ S, f i s) =ᶠ[𝓝 t]
      fun y ↦ ∑ i ∈ S, MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i) y := by
    filter_upwards [Iio_mem_nhds htb] with y hy
    rcases le_or_gt y a with hya | hay
    · simp [MeasureTheory.riemannLiouvilleIntegral_of_le hya]
    · have hsub : Set.Icc a y ⊆ Set.Icc a b := Icc_subset_Icc_right (mem_Iio.mp hy).le
      clear hd
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty]
        change MeasureTheory.riemannLiouvilleIntegral (1 - α) a (0 : ℝ → ℝ) y = 0
        rw [MeasureTheory.riemannLiouvilleIntegral_zero]
      | insert i S hi ih =>
        have hcont_S : ∀ T : Finset ι, (∀ j ∈ T, ContinuousOn (f j) (Set.Icc a y)) →
            ContinuousOn (fun s ↦ ∑ j ∈ T, f j s) (Set.Icc a y) := by
          intro T hT
          induction T using Finset.induction_on with
          | empty => simpa using continuousOn_const
          | insert k T hk ihT =>
            have hsp : (fun s ↦ ∑ j ∈ insert k T, f j s) = f k + fun s ↦ ∑ j ∈ T, f j s := by
              ext s; simp [Finset.sum_insert hk]
            rw [hsp]
            exact (hT k (Finset.mem_insert_self k T)).add
              (ihT fun j hj ↦ hT j (Finset.mem_insert_of_mem hj))
        have hi_int : MeasureTheory.RiemannLiouvilleIntegrable (1 - α) a (f i) y :=
          ((hf i (Finset.mem_insert_self i S)).mono hsub).riemannLiouvilleIntegrable h1α
        have hS_int : MeasureTheory.RiemannLiouvilleIntegrable (1 - α) a
            (fun s ↦ ∑ j ∈ S, f j s) y :=
          (hcont_S S fun j hj ↦
            (hf j (Finset.mem_insert_of_mem hj)).mono hsub).riemannLiouvilleIntegrable h1α
        have hsplit : (fun s ↦ ∑ j ∈ insert i S, f j s) = f i + fun s ↦ ∑ j ∈ S, f j s := by
          ext s; simp [Finset.sum_insert hi]
        rw [hsplit, MeasureTheory.riemannLiouvilleIntegral_add hi_int hS_int,
          ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)), Finset.sum_insert hi]
  have hsum_deriv : HasDerivAt
      (fun y ↦ ∑ i ∈ S, MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i) y)
      (∑ i ∈ S, MeasureTheory.riemannLiouvilleDeriv α a (f i) t) t := by
    have hpi : (fun y ↦ ∑ i ∈ S, MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i) y) =
        ∑ i ∈ S, MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i) :=
      funext fun y ↦ (Finset.sum_apply y S _).symm
    rw [hpi]
    simpa only [MeasureTheory.riemannLiouvilleDeriv_def] using
      HasDerivAt.sum fun i hi ↦ (hd i hi).hasDerivAt
  rw [MeasureTheory.riemannLiouvilleDeriv_def]
  exact (hsum_deriv.congr_of_eventuallyEq hev).deriv

/-- Finite-sum linearity of `MeasureTheory.riemannLiouvilleDeriv` when each summand is continuous
on $[a, b_i]$ for some $b_i > t$ and has a differentiable Riemann–Liouville integral at $t$. -/
theorem riemannLiouvilleDeriv_finset_sum_of_exists {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {α a t : ℝ} (hα : α < 1)
    (hf : ∀ i ∈ S, ∃ b, t < b ∧ ContinuousOn (f i) (Set.Icc a b))
    (hd : ∀ i ∈ S,
      DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i)) t) :
    MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ ∑ i ∈ S, f i s) t =
      ∑ i ∈ S, MeasureTheory.riemannLiouvilleDeriv α a (f i) t := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact riemannLiouvilleDeriv_finset_sum_on ∅ f hα (lt_add_one t)
      (fun _ h ↦ False.elim (Finset.notMem_empty _ h)) hd
  · choose b hbt hb using hf
    let B : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS) fun i ↦ b i.1 i.2
    have hBt : t < B := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hbt i.1 i.2
    refine riemannLiouvilleDeriv_finset_sum_on S f hα hBt (fun i hi ↦ ?_) hd
    exact (hb i hi).mono (Icc_subset_Icc_right
      (Finset.inf'_le (fun j : {x // x ∈ S} ↦ b j.1 j.2) (Finset.mem_attach S ⟨i, hi⟩)))

/-- Finite-sum linearity of `MeasureTheory.riemannLiouvilleDeriv` when each summand is continuous
on $[a, \infty)$ and has a differentiable Riemann–Liouville integral at $t$. -/
theorem riemannLiouvilleDeriv_finset_sum {ι : Type*} (S : Finset ι) (f : ι → ℝ → ℝ)
    {α a t : ℝ} (hα : α < 1)
    (hf : ∀ i ∈ S, ContinuousOn (f i) (Set.Ici a))
    (hd : ∀ i ∈ S,
      DifferentiableAt ℝ (MeasureTheory.riemannLiouvilleIntegral (1 - α) a (f i)) t) :
    MeasureTheory.riemannLiouvilleDeriv α a (fun s ↦ ∑ i ∈ S, f i s) t =
      ∑ i ∈ S, MeasureTheory.riemannLiouvilleDeriv α a (f i) t :=
  riemannLiouvilleDeriv_finset_sum_on S f hα (lt_add_one t)
    (fun i hi ↦ (hf i hi).mono Icc_subset_Ici_self) hd

/-! ### Separation of Variables and Finite-Superposition Solutions -/

/-- Scalar homogeneity of `fractionalFpeSpatial` in its second argument. -/
theorem fractionalFpeSpatial_mul_const {D P : ℝ → ℝ} {x c : ℝ}
    (hD : DifferentiableAt ℝ D x) (hP : ContDiffAt ℝ 2 P x) :
    fractionalFpeSpatial D (fun y ↦ P y * c) x = c * fractionalFpeSpatial D P x := by
  rw [fractionalFpeSpatial_def, fractionalFpeSpatial_def]
  have hP1 : DifferentiableAt ℝ P x := hP.differentiableAt (by decide)
  have h1 : deriv (fun y ↦ D y * (P y * c)) x =
      deriv D x * (P x * c) + D x * deriv (fun y ↦ P y * c) x :=
    deriv_mul hD (hP1.mul (differentiableAt_const c))
  have h2 : deriv (fun y ↦ D y * P y) x = deriv D x * P x + D x * deriv P x :=
    deriv_mul hD hP1
  have h3 : deriv (fun y ↦ P y * c) = fun y ↦ c * deriv P y := by
    ext y
    rw [show (fun z ↦ P z * c) = fun z ↦ c * P z by ext z; ring, deriv_const_mul_field]
  rw [h1, h2, h3, deriv_const_mul_field]
  ring

/-- Separated-variable eigenmode solution of the time-fractional Fokker–Planck equation: for
$\alpha > 0$ (and in particular $0 < \alpha < 1$), if $L_{\mathrm{FP}} \psi(x) = -\mu \psi(x)$ and
$P(y, s) = \psi(y) E_\alpha(-\mu s^\alpha)$, then
$\partial_s P(x, t) = {}_0 D_t^{1-\alpha} L_{\mathrm{FP}} P(\cdot, s)(x)\big|_{s=t}$. -/
theorem fractionalFpe_mode_solves {α t : ℝ} {D ψ : ℝ → ℝ} {x μ : ℝ}
    (hα0 : 0 < α) (ht : 0 < t)
    (hD : DifferentiableAt ℝ D x) (hψ : ContDiffAt ℝ 2 ψ x)
    (hEig : fractionalFpeSpatial D ψ x = -μ * ψ x) :
    let P : ℝ → ℝ → ℝ := fun y s ↦ ψ y * fractionalRelaxation α μ s
    deriv (fun s ↦ P x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial D (fun y ↦ P y s) x) t := by
  intro P
  have hL : deriv (fun s ↦ P x s) t =
      ψ x * (-μ * MeasureTheory.riemannLiouvilleDeriv (1 - α) 0 (fractionalRelaxation α μ) t) := by
    dsimp only [P]
    rw [deriv_const_mul_field,
      hasDerivAt_fractionalRelaxation_eq_riemannLiouvilleDeriv hα0 μ ht]
  have hR_fun : (fun s ↦ fractionalFpeSpatial D (fun y ↦ P y s) x) =
      fun s ↦ (-μ * ψ x) * fractionalRelaxation α μ s := by
    ext s
    dsimp only [P]
    rw [fractionalFpeSpatial_mul_const hD hψ, hEig]
    ring
  rw [hL, hR_fun, riemannLiouvilleDeriv_const_mul]
  ring

private lemma fractionalFpeSpatial_sum {ι : Type*} (S : Finset ι) (D : ℝ → ℝ)
    (g : ι → ℝ → ℝ) (x : ℝ) (hD : DifferentiableAt ℝ D x)
    (hg : ∀ k ∈ S, ContDiffAt ℝ 2 (g k) x) :
    fractionalFpeSpatial D (fun y ↦ ∑ k ∈ S, g k y) x =
      ∑ k ∈ S, fractionalFpeSpatial D (g k) x := by
  classical
  have hg_diff : ∀ k ∈ S, DifferentiableAt ℝ (g k) x :=
    fun k hk ↦ (hg k hk).differentiableAt (by decide)
  have hg_step : ∀ k ∈ S, ∃ f' : ℝ → ℝ →L[ℝ] ℝ,
      (∃ u ∈ 𝓝 x, ∀ y ∈ u, HasFDerivAt (g k) (f' y) y) ∧ ContDiffAt ℝ 1 f' x :=
    fun k hk ↦ (contDiffAt_succ_iff_hasFDerivAt (n := 1)).mp (hg k hk)
  choose f' hf'_has hf'_cd using hg_step
  have hg_deriv_diff : ∀ k ∈ S, DifferentiableAt ℝ (deriv (g k)) x := by
    intro k hk
    obtain ⟨u, hu, hfu⟩ := hf'_has k hk
    have hev : deriv (g k) =ᶠ[𝓝 x] fun y ↦ f' k hk y 1 := by
      filter_upwards [hu] with y hy
      exact (hfu y hy).hasDerivAt.deriv
    have hfd : DifferentiableAt ℝ (fun y ↦ f' k hk y 1) x :=
      ((hf'_cd k hk).differentiableAt one_ne_zero).clm_apply (differentiableAt_const 1)
    exact hfd.congr_of_eventuallyEq hev
  have hg_nhd : ∀ k ∈ S, ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (g k) y := by
    intro k hk
    obtain ⟨u, hu, hfu⟩ := hf'_has k hk
    filter_upwards [hu] with y hy
    exact (hfu y hy).differentiableAt
  have hderiv_ev :
      deriv (fun z ↦ ∑ k ∈ S, g k z) =ᶠ[𝓝 x] fun y ↦ ∑ k ∈ S, deriv (g k) y := by
    filter_upwards [(Filter.eventually_all_finset S).mpr hg_nhd] with y hy
    rw [show (fun z ↦ ∑ k ∈ S, g k z) = ∑ k ∈ S, g k from
      funext fun z ↦ (Finset.sum_apply z S g).symm]
    exact deriv_sum hy
  have hderiv2 : deriv (deriv (fun z ↦ ∑ k ∈ S, g k z)) x =
      ∑ k ∈ S, deriv (deriv (g k)) x := by
    rw [hderiv_ev.deriv_eq,
      show (fun y ↦ ∑ k ∈ S, deriv (g k) y) = ∑ k ∈ S, fun y ↦ deriv (g k) y from
        funext fun y ↦ (Finset.sum_apply y S (fun k y ↦ deriv (g k) y)).symm]
    exact deriv_sum hg_deriv_diff
  have hdrift : deriv (fun y ↦ D y * ∑ k ∈ S, g k y) x =
      ∑ k ∈ S, deriv (fun y ↦ D y * g k y) x := by
    rw [show (fun y ↦ D y * ∑ k ∈ S, g k y) = ∑ k ∈ S, fun y ↦ D y * g k y from
      funext fun y ↦ by rw [Finset.mul_sum, Finset.sum_apply]]
    exact deriv_sum fun k hk ↦ hD.mul (hg_diff k hk)
  simp only [fractionalFpeSpatial_def, hdrift, hderiv2, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]

/-- Finite-superposition solution of the time-fractional Fokker–Planck equation (covering the
eigenfunction expansion and partner fractional FPE expansions): for $\alpha > 0$ (and in particular
$0 < \alpha < 1$) and
$P(y, s) = \sum_{k \in S} c_k \psi_k(y) E_\alpha(-\mu_k s^\alpha)$ with
$L_{\mathrm{FP}} \psi_k(x) = -\mu_k \psi_k(x)$,
$\partial_s P(x, t) = {}_0 D_t^{1-\alpha} L_{\mathrm{FP}} P(\cdot, s)(x)\big|_{s=t}$. -/
theorem fractionalFpe_superposition_solves {α t : ℝ} {D : ℝ → ℝ} {x : ℝ} (S : Finset ℕ)
    {ψ : ℕ → ℝ → ℝ} {μ c : ℕ → ℝ}
    (hα0 : 0 < α) (ht : 0 < t)
    (hD : DifferentiableAt ℝ D x) (hψ : ∀ k ∈ S, ContDiffAt ℝ 2 (ψ k) x)
    (hEig : ∀ k ∈ S, fractionalFpeSpatial D (ψ k) x = -μ k * ψ k x) :
    let P : ℝ → ℝ → ℝ := fun y s ↦ ∑ k ∈ S, c k * ψ k y * fractionalRelaxation α (μ k) s
    deriv (fun s ↦ P x s) t =
      MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
        (fun s ↦ fractionalFpeSpatial D (fun y ↦ P y s) x) t := by
  intro P
  have hrelax_diff : ∀ k : ℕ, DifferentiableAt ℝ (fractionalRelaxation α (μ k)) t :=
    fun k ↦ (Real.hasDerivAt_mittagLefflerOne_mul_rpow hα0 (-μ k) ht).differentiableAt
  have hL : deriv (fun s ↦ P x s) t =
      ∑ k ∈ S, (c k * ψ k x) *
        (-μ k *
          MeasureTheory.riemannLiouvilleDeriv (1 - α) 0 (fractionalRelaxation α (μ k)) t) := by
    have hPx : (fun s ↦ P x s) =
        ∑ k ∈ S, fun s ↦ (c k * ψ k x) * fractionalRelaxation α (μ k) s := by
      ext s; dsimp only [P]; rw [Finset.sum_apply]
    rw [hPx, deriv_sum fun k _ ↦ (hrelax_diff k).const_mul (c k * ψ k x)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [deriv_const_mul_field,
      hasDerivAt_fractionalRelaxation_eq_riemannLiouvilleDeriv hα0 (μ k) ht]
  have hR_fun : (fun s ↦ fractionalFpeSpatial D (fun y ↦ P y s) x) =
      fun s ↦ ∑ k ∈ S, (c k * (-μ k) * ψ k x) * fractionalRelaxation α (μ k) s := by
    ext s
    have hPy : (fun y ↦ P y s) =
        fun y ↦ ∑ k ∈ S, ψ k y * (c k * fractionalRelaxation α (μ k) s) := by
      ext y; dsimp only [P]; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hg_cd : ∀ k ∈ S,
        ContDiffAt ℝ 2 (fun y ↦ ψ k y * (c k * fractionalRelaxation α (μ k) s)) x :=
      fun k hk ↦ (hψ k hk).mul contDiffAt_const
    rw [hPy, fractionalFpeSpatial_sum S D _ x hD hg_cd]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [fractionalFpeSpatial_mul_const hD (hψ k hk), hEig k hk]
    ring
  have hcont : ∀ k ∈ S, ContinuousOn
      (fun s ↦ (c k * (-μ k) * ψ k x) * fractionalRelaxation α (μ k) s) (Set.Ici 0) := by
    intro k _
    refine ContinuousOn.mul continuousOn_const ?_
    change ContinuousOn (fun s ↦ Real.mittagLefflerOne α (-μ k * s ^ α)) (Set.Ici 0)
    exact (Real.contDiff_mittagLefflerOne hα0).continuous.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hα0.le))
  have hrl_diff : ∀ k ∈ S, DifferentiableAt ℝ
      (MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
        (fun s ↦ (c k * (-μ k) * ψ k x) * fractionalRelaxation α (μ k) s)) t := by
    intro k _
    have hfun : MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
        (fun s ↦ (c k * (-μ k) * ψ k x) * fractionalRelaxation α (μ k) s) =
        fun y ↦ (c k * (-μ k) * ψ k x) *
          MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
            (fractionalRelaxation α (μ k)) y := by
      ext y
      rw [show (fun s ↦ (c k * (-μ k) * ψ k x) * fractionalRelaxation α (μ k) s) =
        (c k * (-μ k) * ψ k x) • fractionalRelaxation α (μ k) from rfl,
        MeasureTheory.riemannLiouvilleIntegral_const_smul, smul_eq_mul]
    have hbase : DifferentiableAt ℝ
        (MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
          (fractionalRelaxation α (μ k))) t := by
      have hev : MeasureTheory.riemannLiouvilleIntegral (1 - (1 - α)) 0
          (fractionalRelaxation α (μ k)) =ᶠ[𝓝 t]
          fun s ↦ s ^ α * Real.mittagLeffler α (α + 1) (-μ k * s ^ α) := by
        filter_upwards [Ioi_mem_nhds ht] with s hs
        rw [sub_sub_cancel]
        exact riemannLiouvilleIntegral_mittagLefflerOne_mul_rpow hα0 (mem_Ioi.mp hs).le (-μ k)
      have hp := (Real.hasDerivAt_rpow_mul_prabhakar hα0 (α + 1) 1 (-μ k) ht).differentiableAt
      simp_rw [add_sub_cancel_right, Real.prabhakar_one_gamma] at hp
      exact hp.congr_of_eventuallyEq hev
    rw [hfun]
    exact hbase.const_mul _
  rw [hL, hR_fun, riemannLiouvilleDeriv_finset_sum S _ (sub_lt_self 1 hα0) hcont hrl_diff]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [riemannLiouvilleDeriv_const_mul]
  ring

/-! ### Strict Non-Factorization of $E_\alpha$ for $0 < \alpha < 1$ -/

private lemma beta_nat_eq_mul_integral_rpow {α : ℝ} (hα : 0 < α) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ProbabilityTheory.beta j k =
      α * ∫ w in Set.Ioo (0 : ℝ) 1, w ^ (α * (j : ℝ) - 1) * (1 - w ^ α) ^ ((k : ℝ) - 1) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  rw [← TauCeti.integral_rpow_mul_one_sub_rpow hj_pos hk_pos,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have himg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun w hw ↦ (Real.hasDerivAt_rpow_const (Or.inl hw.1.ne')).hasDerivWithinAt
      (s := Set.Ioo (0 : ℝ) 1))
    ((Real.rpow_left_injOn hα.ne').mono fun _ hw ↦ hw.1.le)
    (fun u : ℝ ↦ u ^ ((j : ℝ) - 1) * (1 - u) ^ ((k : ℝ) - 1))
  have himg_eq : (fun w : ℝ ↦ w ^ α) '' Set.Ioo 0 1 = Set.Ioo 0 1 := by
    ext u
    refine ⟨?_, fun hu ↦ ⟨u ^ α⁻¹, ⟨Real.rpow_pos_of_pos hu.1 _,
      Real.rpow_lt_one hu.1.le hu.2 (inv_pos.mpr hα)⟩,
      Real.rpow_inv_rpow hu.1.le hα.ne'⟩⟩
    rintro ⟨w, hw, rfl⟩
    exact ⟨Real.rpow_pos_of_pos hw.1 _, Real.rpow_lt_one hw.1.le hw.2 hα⟩
  rw [himg_eq] at himg
  trans ∫ w in Set.Ioo (0 : ℝ) 1,
      |α * w ^ (α - 1)| • ((w ^ α) ^ ((j : ℝ) - 1) * (1 - w ^ α) ^ ((k : ℝ) - 1))
  · exact himg
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun w hw ↦ ?_
    have hw0 : 0 < w := hw.1
    rw [smul_eq_mul, abs_of_pos (mul_pos hα (Real.rpow_pos_of_pos hw0 _)),
      ← Real.rpow_mul hw0.le]
    have hpow : w ^ (α - 1) * w ^ (α * ((j : ℝ) - 1)) = w ^ (α * (j : ℝ) - 1) := by
      rw [← Real.rpow_add hw0]
      congr 1
      ring
    linear_combination α * (1 - w ^ α) ^ ((k : ℝ) - 1) * hpow

private lemma beta_nat_lt_mul_beta_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    ProbabilityTheory.beta j k < α * ProbabilityTheory.beta (α * j) (α * k) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hαj : 0 < α * (j : ℝ) := mul_pos hα0 hj_pos
  have hαk : 0 < α * (k : ℝ) := mul_pos hα0 hk_pos
  let f₁ : ℝ → ℝ := fun w ↦ w ^ (α * (j : ℝ) - 1) * (1 - w ^ α) ^ ((k : ℝ) - 1)
  let f₂ : ℝ → ℝ := fun w ↦ w ^ (α * (j : ℝ) - 1) * (1 - w) ^ (α * (k : ℝ) - 1)
  have hf₂_int : IntegrableOn f₂ (Set.Ioo 0 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨hαj, hαk⟩
  have hf_lt : ∀ w ∈ Set.Ioo (0 : ℝ) 1, f₁ w < f₂ w := by
    intro w hw
    have hwα_lt : w ^ α < 1 := Real.rpow_lt_one hw.1.le hw.2 hα0
    have hw_lt : w < w ^ α := by
      simpa using Real.rpow_lt_rpow_of_exponent_gt hw.1 hw.2 hα1
    have hk1 : (0 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h1 : (1 - w ^ α) ^ ((k : ℝ) - 1) ≤ (1 - w) ^ ((k : ℝ) - 1) :=
      Real.rpow_le_rpow (sub_pos.mpr hwα_lt).le (by linarith) hk1
    have hexp : α * (k : ℝ) - 1 < (k : ℝ) - 1 := by
      have : α * (k : ℝ) < 1 * (k : ℝ) := mul_lt_mul_of_pos_right hα1 hk_pos
      linarith
    have h2 : (1 - w) ^ ((k : ℝ) - 1) < (1 - w) ^ (α * (k : ℝ) - 1) :=
      Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hw.2) (sub_lt_self 1 hw.1) hexp
    exact mul_lt_mul_of_pos_left (h1.trans_lt h2) (Real.rpow_pos_of_pos hw.1 _)
  have hf₁_nn : ∀ w ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ f₁ w := by
    intro w hw
    exact mul_nonneg (Real.rpow_nonneg hw.1.le _)
      (Real.rpow_nonneg (sub_pos.mpr (Real.rpow_lt_one hw.1.le hw.2 hα0)).le _)
  have hf₁_int : IntegrableOn f₁ (Set.Ioo 0 1) := by
    refine hf₂_int.mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with w hw
    rw [Real.norm_eq_abs, abs_of_nonneg (hf₁_nn w hw)]
    exact (hf_lt w hw).le
  have hsub_pos : 0 < ∫ w in Set.Ioo (0 : ℝ) 1, (f₂ w - f₁ w) := by
    rw [MeasureTheory.integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun w hw ↦ sub_nonneg.mpr (hf_lt w hw).le)
      (hf₂_int.sub hf₁_int)]
    have hsup : Set.Ioo (0 : ℝ) 1 ⊆ Function.support (fun w ↦ f₂ w - f₁ w) :=
      fun w hw ↦ sub_ne_zero.mpr (hf_lt w hw).ne'
    have hvol : (0 : ENNReal) < volume (Set.Ioo (0 : ℝ) 1) := by simp
    rw [Measure.restrict_apply' measurableSet_Ioo]
    exact hvol.trans_le (measure_mono (Set.subset_inter hsup Subset.rfl))
  have hint_lt : (∫ w in Set.Ioo (0 : ℝ) 1, f₁ w) < ∫ w in Set.Ioo (0 : ℝ) 1, f₂ w := by
    rw [integral_sub hf₂_int hf₁_int] at hsub_pos
    linarith
  have hB2 : ProbabilityTheory.beta (α * j) (α * k) = ∫ w in Set.Ioo (0 : ℝ) 1, f₂ w := by
    rw [← TauCeti.integral_rpow_mul_one_sub_rpow hαj hαk,
      intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  rw [beta_nat_eq_mul_integral_rpow hα0 hj hk, hB2]
  exact mul_lt_mul_of_pos_left hint_lt hα0

private lemma factorial_div_lt_gamma_div {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {j k : ℕ}
    (hj : 1 ≤ j) (hk : 1 ≤ k) :
    (j.factorial * k.factorial : ℝ) / ((j + k).factorial : ℝ) <
      Real.Gamma (α * j + 1) * Real.Gamma (α * k + 1) / Real.Gamma (α * (j + k) + 1) := by
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hjk_pos : (0 : ℝ) < (j : ℝ) + k := by positivity
  have hαj : 0 < α * (j : ℝ) := mul_pos hα0 hj_pos
  have hαk : 0 < α * (k : ℝ) := mul_pos hα0 hk_pos
  have hαjk : 0 < α * ((j : ℝ) + k) := mul_pos hα0 hjk_pos
  have hB := beta_nat_lt_mul_beta_mul hα0 hα1 hj hk
  rw [ProbabilityTheory.beta, ProbabilityTheory.beta] at hB
  have hL_eq : (j.factorial * k.factorial : ℝ) / ((j + k).factorial : ℝ) =
      ((j : ℝ) * k / ((j : ℝ) + k)) *
        (Real.Gamma j * Real.Gamma k / Real.Gamma ((j : ℝ) + k)) := by
    rw [← Real.Gamma_nat_eq_factorial j, ← Real.Gamma_nat_eq_factorial k,
      ← Real.Gamma_nat_eq_factorial (j + k), Nat.cast_add,
      Real.Gamma_add_one hj_pos.ne', Real.Gamma_add_one hk_pos.ne',
      Real.Gamma_add_one hjk_pos.ne']
    have hGj : Real.Gamma j ≠ 0 := (Real.Gamma_pos_of_pos hj_pos).ne'
    have hGk : Real.Gamma k ≠ 0 := (Real.Gamma_pos_of_pos hk_pos).ne'
    have hGjk : Real.Gamma ((j : ℝ) + k) ≠ 0 := (Real.Gamma_pos_of_pos hjk_pos).ne'
    field_simp [hj_pos.ne', hk_pos.ne', hjk_pos.ne', hGj, hGk, hGjk]
  have hR_eq : Real.Gamma (α * j + 1) * Real.Gamma (α * k + 1) / Real.Gamma (α * (j + k) + 1) =
      ((j : ℝ) * k / ((j : ℝ) + k)) *
        (α * (Real.Gamma (α * j) * Real.Gamma (α * k) / Real.Gamma (α * j + α * k))) := by
    rw [Real.Gamma_add_one hαj.ne', Real.Gamma_add_one hαk.ne',
      Real.Gamma_add_one hαjk.ne', show α * (j : ℝ) + α * (k : ℝ) = α * ((j : ℝ) + k) by ring]
    have hGαj : Real.Gamma (α * j) ≠ 0 := (Real.Gamma_pos_of_pos hαj).ne'
    have hGαk : Real.Gamma (α * k) ≠ 0 := (Real.Gamma_pos_of_pos hαk).ne'
    have hGαjk : Real.Gamma (α * ((j : ℝ) + k)) ≠ 0 := (Real.Gamma_pos_of_pos hαjk).ne'
    field_simp [hα0.ne', hj_pos.ne', hk_pos.ne', hjk_pos.ne', hGαj, hGαk, hGαjk]
  rw [hL_eq, hR_eq]
  exact mul_lt_mul_of_pos_left hB (by positivity)

/-- Strict super-multiplicativity of the one-parameter Mittag–Leffler function for $0 < \alpha < 1$
and $x, y > 0$: $E_\alpha(x) E_\alpha(y) < E_\alpha(x + y)$. -/
theorem mittagLefflerOne_add_gt_mul {α x y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y) :
    Real.mittagLefflerOne α x * Real.mittagLefflerOne α y < Real.mittagLefflerOne α (x + y) := by
  let a : ℕ → ℝ := fun n ↦ x ^ n / Real.Gamma (α * n + 1)
  let b : ℕ → ℝ := fun n ↦ y ^ n / Real.Gamma (α * n + 1)
  let c : ℕ → ℝ := fun n ↦ (x + y) ^ n / Real.Gamma (α * n + 1)
  have ha_sum : HasSum a (Real.mittagLefflerOne α x) := by
    rw [Real.mittagLefflerOne_def]; exact Real.hasSum_mittagLeffler hα0 1 x
  have hb_sum : HasSum b (Real.mittagLefflerOne α y) := by
    rw [Real.mittagLefflerOne_def]; exact Real.hasSum_mittagLeffler hα0 1 y
  have hc_sum : HasSum c (Real.mittagLefflerOne α (x + y)) := by
    rw [Real.mittagLefflerOne_def]; exact Real.hasSum_mittagLeffler hα0 1 (x + y)
  have ha_norm : Summable fun n ↦ ‖a n‖ := by
    refine (Real.summable_norm_prabhakar_term hα0 1 1 x).congr fun n ↦ ?_
    dsimp only [a]
    rw [ascPochhammer_eval_one]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have hb_norm : Summable fun n ↦ ‖b n‖ := by
    refine (Real.summable_norm_prabhakar_term hα0 1 1 y).congr fun n ↦ ?_
    dsimp only [b]
    rw [ascPochhammer_eval_one]
    field_simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  have hmul_eq : Real.mittagLefflerOne α x * Real.mittagLefflerOne α y =
      ∑' n : ℕ, ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 := by
    rw [← ha_sum.tsum_eq, ← hb_sum.tsum_eq]
    exact tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  have hprod_sum : Summable fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2 :=
    (summable_norm_sum_mul_antidiagonal_of_summable_norm ha_norm hb_norm).of_norm
  have hc_eq : ∀ n : ℕ, c n = ∑ p ∈ Finset.antidiagonal n,
      ((n.choose p.1 : ℝ) / Real.Gamma (α * n + 1)) * (x ^ p.1 * y ^ p.2) := by
    intro n
    dsimp only [c]
    rw [(Commute.all x y).add_pow' n, Finset.sum_div]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [nsmul_eq_mul]
    ring
  have hterm_lt : ∀ p : ℕ × ℕ, 1 ≤ p.1 → 1 ≤ p.2 →
      a p.1 * b p.2 <
        (((p.1 + p.2).choose p.1 : ℝ) / Real.Gamma (α * ((p.1 : ℝ) + p.2) + 1)) *
          (x ^ p.1 * y ^ p.2) := by
    intro p hp1 hp2
    have hgam := factorial_div_lt_gamma_div hα0 hα1 hp1 hp2
    have hG1 : 0 < Real.Gamma (α * p.1 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG2 : 0 < Real.Gamma (α * p.2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    have hG12 : 0 < Real.Gamma (α * ((p.1 : ℝ) + p.2) + 1) :=
      Real.Gamma_pos_of_pos (by positivity)
    have hfac1 : (0 : ℝ) < p.1.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac2 : (0 : ℝ) < p.2.factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hfac12 : (0 : ℝ) < (p.1 + p.2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hchoose : ((p.1 + p.2).choose p.1 : ℝ) =
        ((p.1 + p.2).factorial : ℝ) / (p.1.factorial * p.2.factorial : ℝ) := by
      have hc := Nat.choose_eq_factorial_div_factorial (Nat.le_add_right p.1 p.2)
      rw [Nat.add_sub_cancel_left] at hc
      have hdvd : p.1.factorial * p.2.factorial ∣ (p.1 + p.2).factorial := by
        simpa [Nat.add_sub_cancel_left] using
          Nat.factorial_mul_factorial_dvd_factorial (Nat.le_add_right p.1 p.2)
      rw [hc, Nat.cast_div hdvd (by positivity), Nat.cast_mul]
    have hcoeff : 1 / (Real.Gamma (α * p.1 + 1) * Real.Gamma (α * p.2 + 1)) <
        ((p.1 + p.2).choose p.1 : ℝ) / Real.Gamma (α * ((p.1 : ℝ) + p.2) + 1) := by
      rw [hchoose, div_lt_div_iff₀ (mul_pos hG1 hG2) hG12, one_mul,
        div_mul_eq_mul_div, lt_div_iff₀ (mul_pos hfac1 hfac2)]
      rw [div_lt_div_iff₀ hfac12 hG12] at hgam
      nlinarith
    have hxy : 0 < x ^ p.1 * y ^ p.2 := mul_pos (pow_pos hx _) (pow_pos hy _)
    calc a p.1 * b p.2
        = (1 / (Real.Gamma (α * p.1 + 1) * Real.Gamma (α * p.2 + 1))) * (x ^ p.1 * y ^ p.2) := by
          dsimp only [a, b]; ring
      _ < (((p.1 + p.2).choose p.1 : ℝ) / Real.Gamma (α * ((p.1 : ℝ) + p.2) + 1)) *
            (x ^ p.1 * y ^ p.2) := mul_lt_mul_of_pos_right hcoeff hxy
  have hterm_le : ∀ n : ℕ, ∀ p ∈ Finset.antidiagonal n,
      a p.1 * b p.2 ≤ ((n.choose p.1 : ℝ) / Real.Gamma (α * n + 1)) * (x ^ p.1 * y ^ p.2) := by
    intro n p hp
    have hp_sum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    subst hp_sum
    rcases Nat.eq_zero_or_pos p.1 with h1 | h1
    · simp [a, b, h1]; ring_nf; rfl
    · rcases Nat.eq_zero_or_pos p.2 with h2 | h2
      · simp [a, b, h2]; ring_nf; rfl
      · simpa only [Nat.cast_add] using (hterm_lt p h1 h2).le
  have hsum_le : ∀ n : ℕ, (∑ p ∈ Finset.antidiagonal n, a p.1 * b p.2) ≤ c n := by
    intro n
    rw [hc_eq n]
    exact Finset.sum_le_sum (hterm_le n)
  have hsum_2 : (∑ p ∈ Finset.antidiagonal 2, a p.1 * b p.2) < c 2 := by
    rw [hc_eq 2]
    refine Finset.sum_lt_sum (hterm_le 2) ⟨(1, 1), Finset.mem_antidiagonal.mpr rfl, ?_⟩
    convert hterm_lt (1, 1) le_rfl le_rfl using 2; norm_num
  rw [hmul_eq, ← hc_sum.tsum_eq]
  exact hprod_sum.tsum_lt_tsum hsum_le hsum_2 hc_sum.summable

/-- Strict non-factorization of the one-parameter Mittag–Leffler function for $0 < \alpha < 1$
and $x, y > 0$: $E_\alpha(x + y) \neq E_\alpha(x) E_\alpha(y)$. -/
theorem mittagLefflerOne_add_ne_mul {α x y : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hx : 0 < x) (hy : 0 < y) :
    Real.mittagLefflerOne α (x + y) ≠
      Real.mittagLefflerOne α x * Real.mittagLefflerOne α y :=
  (mittagLefflerOne_add_gt_mul hα0 hα1 hx hy).ne'

/-- Witness of non-factorization of the one-parameter Mittag–Leffler function for
$0 < \alpha < 1$. -/
theorem exists_mittagLefflerOne_add_ne_mul {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ x y : ℝ, Real.mittagLefflerOne α (x + y) ≠
      Real.mittagLefflerOne α x * Real.mittagLefflerOne α y :=
  ⟨1, 1, mittagLefflerOne_add_ne_mul hα0 hα1 zero_lt_one zero_lt_one⟩

/-! ### General Failure of Unscaled Mittag–Leffler Temporal Factors -/

/-- General failure of the unscaled temporal factor $t \mapsto E_\alpha(-\mu t)$ for the
time-fractional relaxation equation: for every $0 < \alpha < 1$ and $\mu \neq 0$, there exists
$t \in (0, 1)$ such that
$\frac{\mathrm{d}}{\mathrm{d}t} E_\alpha(-\mu t) \neq
-\mu \, {}_0 D_t^{1-\alpha} (s \mapsto E_\alpha(-\mu s))(t)$. -/
theorem unscaled_mittagLefflerOne_fails_fractionalRelaxation {α μ : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hμ : μ ≠ 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      deriv (fun s ↦ Real.mittagLefflerOne α (-μ * s)) t ≠
        -μ * MeasureTheory.riemannLiouvilleDeriv (1 - α) 0
          (fun s ↦ Real.mittagLefflerOne α (-μ * s)) t := by
  let f : ℝ → ℝ := fun s ↦ Real.mittagLefflerOne α (-μ * s)
  have hf_cd : ContDiff ℝ ∞ f :=
    (Real.contDiff_mittagLefflerOne hα0).comp (contDiff_const.mul contDiff_id)
  have hf_cd1 : ContDiffOn ℝ 1 f (Set.Icc 0 1) :=
    (hf_cd.of_le (by decide : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  have hderiv_cont : Continuous (deriv f) :=
    hf_cd.continuous_deriv (by decide : (1 : WithTop ℕ∞) ≤ ∞)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hderiv_cont.continuousOn
  have hM_nn : 0 ≤ M := (norm_nonneg (deriv f 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  let B : ℝ := M + |μ| * (M / Real.Gamma (α + 1))
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hG_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα0
  have hG1_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by positivity)
  have htend0 : Tendsto (fun t : ℝ ↦ t ^ (1 - α)) (𝓝[>] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun t : ℝ ↦ t ^ (1 - α)) 0 :=
      (Real.continuous_rpow_const h1α.le).continuousAt
    simpa [Real.zero_rpow h1α.ne'] using hc.continuousWithinAt.tendsto
  have htend_pos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ^ (1 - α) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact Real.rpow_pos_of_pos (mem_Ioi.mp ht) _
  have hinv_tend : Tendsto (fun t : ℝ ↦ (t ^ (1 - α))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨htend0, htend_pos⟩)
  have hmul_tend : Tendsto (fun t : ℝ ↦ (|μ| / Real.Gamma α) * (t ^ (1 - α))⁻¹)
      (𝓝[>] 0) atTop :=
    hinv_tend.const_mul_atTop (div_pos (abs_pos.mpr hμ) hG_pos)
  obtain ⟨t, ht_gt, ht_Ioo⟩ :=
    ((hmul_tend.eventually_gt_atTop B).and (Ioo_mem_nhdsGT zero_lt_one)).exists
  have ht0 : 0 < t := ht_Ioo.1
  have ht1 : t < 1 := ht_Ioo.2
  have ht_rpow_gt : B < (|μ| / Real.Gamma α) * t ^ (α - 1) := by
    simpa only [← Real.rpow_neg ht0.le, neg_sub] using ht_gt
  refine ⟨t, ht_Ioo, fun heq ↦ ?_⟩
  have hrl := MeasureTheory.riemannLiouvilleDeriv_eq_caputoDeriv_add
    (sub_lt_self 1 hα0) hf_cd1 ht_Ioo
  have hf0 : f 0 = 1 := by simp [f]
  rw [hf0, sub_zero, sub_sub_cancel, neg_sub, smul_eq_mul, mul_one] at hrl
  have hbal : (-μ / Real.Gamma α) * t ^ (α - 1) =
      deriv f t + μ * MeasureTheory.caputoDeriv (1 - α) 0 f t := by
    rw [heq, hrl]
    ring
  have hcap_le : |MeasureTheory.caputoDeriv (1 - α) 0 f t| ≤ M / Real.Gamma (α + 1) := by
    rw [MeasureTheory.caputoDeriv_def, sub_sub_cancel]
    have hbound := MeasureTheory.norm_riemannLiouvilleIntegral_le (a := 0) (x := t) (f := deriv f)
      hα0 ht0.le fun s hs ↦ hM s (Set.Ioo_subset_Icc_self (Set.Ioo_subset_Ioo_right ht1.le hs))
    rw [Real.norm_eq_abs, sub_zero] at hbound
    have htα : t ^ α ≤ 1 := Real.rpow_le_one ht0.le ht1.le hα0.le
    calc |MeasureTheory.riemannLiouvilleIntegral α 0 (deriv f) t|
        ≤ M * t ^ α / Real.Gamma (α + 1) := hbound
      _ ≤ M * 1 / Real.Gamma (α + 1) := by gcongr
      _ = M / Real.Gamma (α + 1) := by rw [mul_one]
  have hderiv_le : |deriv f t| ≤ M := hM t (Set.Ioo_subset_Icc_self ht_Ioo)
  have hnorm_eq : (|μ| / Real.Gamma α) * t ^ (α - 1) =
      |deriv f t + μ * MeasureTheory.caputoDeriv (1 - α) 0 f t| := by
    rw [← hbal, abs_mul, abs_div, abs_neg, abs_of_pos hG_pos,
      abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
  have hnorm_le : |deriv f t + μ * MeasureTheory.caputoDeriv (1 - α) 0 f t| ≤ B := by
    calc |deriv f t + μ * MeasureTheory.caputoDeriv (1 - α) 0 f t|
        ≤ |deriv f t| + |μ * MeasureTheory.caputoDeriv (1 - α) 0 f t| := abs_add_le _ _
      _ = |deriv f t| + |μ| * |MeasureTheory.caputoDeriv (1 - α) 0 f t| := by rw [abs_mul]
      _ ≤ M + |μ| * (M / Real.Gamma (α + 1)) := by gcongr
      _ = B := rfl
  linarith

end Papers.arxiv_2506_12939
