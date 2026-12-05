module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Liu, "Viscous pressureless flows with
   free boundary in one space dimension: The constant viscosity case", arXiv:2504.05130,
   https://arxiv.org/abs/2504.05130. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_05130.AlmostPressurelessEstimates

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lagrangian Almost-Pressureless Navier–Stokes–Fourier System: Acceleration Estimates

Formalization of the velocity gradient $L^\infty$ bound and the acceleration
$v_t$ $L^2$ differential inequality (`\label{nsf:009}`–`\label{nsf:011}`) and Grönwall estimate
from Section 3.2 of Xin Liu, *Viscous pressureless flows with free boundary in
one space dimension: The constant viscosity case*, `arXiv:2504.05130`.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccAcc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceAcc {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_acc_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceAcc hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma contOn_space_integral_acc {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn (fun p : ℝ × ℝ ↦ g p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ))) :
    ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, g x s) (Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro t₀ ht₀ ε hε
  have hcomp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1)) :=
    isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (t₀ + 1) ⊆
      Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ) := fun _ hp ↦ ⟨hp.1, hp.2.1⟩
  obtain ⟨δ₀, hδ₀_pos, hmod⟩ := Metric.uniformContinuousOn_iff.mp
    (hcomp.uniformContinuousOn_of_continuous (hg.mono hsub)) (ε / 4) (by linarith)
  refine ⟨min δ₀ 1, lt_min hδ₀_pos zero_lt_one, fun s hs hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  rw [← intervalIntegral.integral_sub (intIccAcc (by norm_num) (sliceAcc hg hs))
    (intIccAcc (by norm_num) (sliceAcc hg ht₀))]
  calc
    |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
        ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccAcc (by norm_num) ((sliceAcc hg hs).sub (sliceAcc hg ht₀)).abs)
            intervalIntegrable_const
          intro x hx
          have hd : dist (x, s) (x, t₀) < δ₀ := by
            rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
            exact lt_of_lt_of_le hdist (min_le_left _ _)
          have habs := abs_le.mp (hdist.le.trans (min_le_right _ _))
          exact (hmod (x, s) ⟨hx, hs, by linarith⟩
            (x, t₀) ⟨hx, ht₀, by linarith⟩ hd).le
    _ = ε / 2 := by simp only [intervalIntegral.integral_const, smul_eq_mul]; ring
    _ < ε := by linarith

private lemma young_two_mul_le {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 1) :
    2 * X * Y ≤ a * X ^ 2 + b * Y ^ 2 := by
  have hs := sq_nonneg (Real.sqrt a * X - Real.sqrt b * Y)
  have hsa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha
  have hsb : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb
  have hsab : Real.sqrt a * Real.sqrt b = 1 := by
    rw [← Real.sqrt_mul ha, hab, Real.sqrt_one]
  have hcross : 2 * (Real.sqrt a * X) * (Real.sqrt b * Y) = 2 * X * Y := by
    calc
      2 * (Real.sqrt a * X) * (Real.sqrt b * Y) =
          2 * (Real.sqrt a * Real.sqrt b) * (X * Y) := by ring
      _ = 2 * X * Y := by rw [hsab]; ring
  nlinarith [sq_nonneg X, sq_nonneg Y]

private lemma antitone_gronwall_acc {E E' r W D F : ℝ → ℝ} {T : ℝ}
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (r s * W s) (Set.Ici 0) s)
    (hW_nonneg : ∀ s ≥ 0, 0 ≤ W s)
    (hD_cont : ContinuousOn D (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0))
    (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, E' s + r s * E s + D s ≤ F s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    W t * E t + ∫ τ in (0 : ℝ)..t, W τ * D τ ≤
      W 0 * E 0 + ∫ τ in (0 : ℝ)..t, W τ * F τ := by
  let G : ℝ → ℝ := fun s ↦ W s * E s + ∫ τ in (0 : ℝ)..s, W τ * (D τ - F τ)
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  have hDF_cont : ContinuousOn (fun τ ↦ W τ * (D τ - F τ)) (Set.Ici 0) :=
    hW_cont.mul (hD_cont.sub hF_cont)
  have hG_deriv : ∀ s ∈ Set.Icc (0 : ℝ) T,
      HasDerivWithinAt G (W s * (E' s + r s * E s + D s - F s)) (Set.Icc 0 T) s := by
    intro s hs
    have hint_ici : HasDerivWithinAt (fun r' ↦ ∫ τ in (0 : ℝ)..r', W τ * (D τ - F τ))
        (W s * (D s - F s)) (Set.Ici 0) s := by
      have hint0 : IntervalIntegrable (fun τ ↦ W τ * (D τ - F τ)) volume 0 s :=
        intIccAcc hs.1 (hDF_cont.mono fun _ h ↦ h.1)
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ W τ * (D τ - F τ)) (𝓝[>] 0) volume :=
          ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
            (hDF_cont.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
              measurableSet_Ioo⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas
          ((hDF_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
      · have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ W τ * (D τ - F τ)) (𝓝 s) volume :=
          (hDF_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
        exact (intervalIntegral.integral_hasDerivAt_right hint0 hmeas
          (hDF_cont.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt
    have hint_d := hint_ici.mono (fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1)
    convert (((hW_deriv s hs.1).mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1).mul
      ((hE_deriv s hs.1).mono fun _ (h : _ ∈ Set.Icc (0 : ℝ) T) ↦ h.1) |>.add hint_d) using 1
    ring
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    fun s hs ↦ (hG_deriv s hs).continuousWithinAt
  have hanti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hG_cont
      (fun s hs ↦ (hG_deriv s (interior_subset hs)).mono interior_subset)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (hW_nonneg s (interior_subset hs).1)
        (by linarith [hineq s (interior_subset hs)]))
  have hle : G t ≤ G 0 := hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hWD_int : IntervalIntegrable (fun τ ↦ W τ * D τ) volume 0 t :=
    intIccAcc ht.1 ((hW_cont.mul hD_cont).mono fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
  have hWF_int : IntervalIntegrable (fun τ ↦ W τ * F τ) volume 0 t :=
    intIccAcc ht.1 ((hW_cont.mul hF_cont).mono fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
  have heq_sub : (fun τ ↦ W τ * (D τ - F τ)) = fun τ ↦ W τ * D τ - W τ * F τ := by ext τ; ring
  dsimp only [G] at hle
  rw [intervalIntegral.integral_same, add_zero, heq_sub,
    intervalIntegral.integral_sub hWD_int hWF_int] at hle
  linarith

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

/-! ### 1. Initial Higher-Order Energies and Pointwise $v_x^2$ Bound -/

/-- Initial $L^2(\rho_0)$ acceleration energy $\int_{-1}^1 \rho_0(x)\,v_t(x, 0)^2\,dx$. -/
@[expose] def initialAccelEnergy : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x 0 ^ 2

theorem initialAccelEnergy_def :
    sol.initialAccelEnergy = ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x 0 ^ 2 :=
  rfl

theorem initialAccelEnergy_nonneg : 0 ≤ sol.initialAccelEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)

/-- Initial $L^2(\rho_0)$ temperature-rate energy $\int_{-1}^1 \rho_0(x)\,\Theta_t(x, 0)^2\,dx$. -/
@[expose] def initialTempDerivEnergy : ℝ :=
  ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x 0 ^ 2

theorem initialTempDerivEnergy_def :
    sol.initialTempDerivEnergy = ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x 0 ^ 2 :=
  rfl

theorem initialTempDerivEnergy_nonneg : 0 ≤ sol.initialTempDerivEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)

/-- Coefficient $C_{vx} > 0$ (independent of $M$) in the pointwise bound on $v_x(x, t)^2$. -/
@[expose] def vxSupCoeff (μ : ℝ) : ℝ :=
  4 * sol.nsfJacobianBound μ ^ 2 *
    max (2 * sol.totalMass / μ ^ 2)
        (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2)

theorem vxSupCoeff_pos (hμ : 0 < μ) : 0 < sol.vxSupCoeff μ := by
  dsimp only [vxSupCoeff]
  have hc₃ := sol.nsfJacobianBound_pos hμ
  have hm := sol.totalMass_pos
  have hmax_pos : 0 < max (2 * sol.totalMass / μ ^ 2)
      (4 * sol.nsfJacobianBound μ ^ 2 * sol.maxDensity ^ 2 / μ ^ 2) :=
    lt_of_lt_of_le (by positivity) (le_max_left _ _)
  positivity

/-- Time-dependent $L^\infty$ upper bound on $v_x(\cdot, t)^2$:
$$\text{vxSupBound}(t) := C_{vx}\left(\int_{-1}^1 \rho_0(y)\,v_t(y, t)^2\,dy +
\frac{1}{M^4}\int_{-1}^1 \Theta_x(y, t)^2\,dy\right).$$ -/
@[expose] def vxSupBound (μ M t : ℝ) : ℝ :=
  sol.vxSupCoeff μ *
    ((∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
      (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2)

theorem vxSupBound_def (μ M t : ℝ) :
    sol.vxSupBound μ M t = sol.vxSupCoeff μ *
      ((∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2) +
        (1 / M ^ 4) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) :=
  rfl

theorem vxSupBound_nonneg (hμ : 0 < μ) (t : ℝ) : 0 ≤ sol.vxSupBound μ M t := by
  dsimp only [vxSupBound]
  have h1 : 0 ≤ ∫ y in (-1 : ℝ)..1, ρ₀ y * sol.vt y t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ hy ↦
      mul_nonneg (sol.ρ₀_pos hy).le (sq_nonneg _)
  have h2 : 0 ≤ ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2 :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  exact mul_nonneg (sol.vxSupCoeff_pos hμ).le (by positivity)

/-- Pointwise bound $v_x(x, t)^2 \le \text{vxSupBound}(\mu, M, t)$ under `AprioriTempBound T`. -/
theorem vx_sq_le_vxSupBound (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    sol.vx x t ^ 2 ≤ sol.vxSupBound μ M t := by
  obtain ⟨_, hη_hi, _, _⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
  have hη_pos := sol.ηx_pos hx ht.1
  have hratio := sol.vx_over_etax_sup_sq_bound hμ hκ hap hx ht
  have heq : sol.vx x t ^ 2 = sol.ηx x t ^ 2 * (sol.vx x t / sol.ηx x t) ^ 2 := by
    have := hη_pos.ne'; field_simp
  have hη_sq : sol.ηx x t ^ 2 ≤ (2 * sol.nsfJacobianBound μ) ^ 2 :=
    pow_le_pow_left₀ hη_pos.le hη_hi 2
  rw [heq]
  have hmul := mul_le_mul hη_sq hratio (sq_nonneg _) (sq_nonneg _)
  dsimp only [vxSupBound, vxSupCoeff]
  linarith

/-- Spatial $L^2$ bound $\int_{-1}^1 v_x(x, t)^2\,dx \le 2\,\text{vxSupBound}(\mu, M, t)$. -/
theorem vx_l2_le_two_vxSupBound (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 ≤ 2 * sol.vxSupBound μ M t := by
  have hmono := intervalIntegral.integral_mono_on (by norm_num)
    (intIccAcc (by norm_num) ((sliceAcc sol.vx_cont ht.1).pow 2))
    (intervalIntegrable_const (c := sol.vxSupBound μ M t))
    (fun _ hx ↦ sol.vx_sq_le_vxSupBound hμ hκ hap hx ht)
  dsimp only [Pi.pow_apply] at hmono
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

/-! ### 2. Acceleration $v_t$ $L^2$ Estimates (`\label{nsf:009}`–`\label{nsf:012}`) -/

/-- Raw pointwise Young constant before multiplying by `vxSupCoeff`. -/
@[expose] def vtRawConst (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ : ℝ) : ℝ :=
  max (4 * sol.nsfJacobianBound μ ^ 5 * μ)
    (max (8 * sol.nsfJacobianBound μ ^ 3 * sol.maxDensity / μ)
      (16 * sol.nsfJacobianBound μ ^ 5 * sol.maxDensity ^ 2 / μ))

theorem vtRawConst_pos (hμ : 0 < μ) : 0 < sol.vtRawConst μ := by
  dsimp only [vtRawConst]
  have hc₃ := sol.nsfJacobianBound_pos hμ
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- Acceleration source constant $c_6 > 0$, independent of $M$. -/
@[expose] def vtSourceConst (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ : ℝ) : ℝ :=
  max (sol.vtRawConst μ * sol.vxSupCoeff μ) (sol.vtRawConst μ)

theorem vtSourceConst_pos (hμ : 0 < μ) : 0 < sol.vtSourceConst μ :=
  lt_of_lt_of_le (sol.vtRawConst_pos hμ) (le_max_right _ _)

/-- **Acceleration $v_t$ $L^2$ differential inequality (`\label{nsf:009}`–`\label{nsf:011}`)**:
under `AprioriTempBound T` and zero initial momentum, for all $t \in [0, T]$,
$$\frac{d}{dt}\int_{-1}^1 \rho_0 v_t^2\,dx + c_4 \int_{-1}^1 \rho_0 v_t^2\,dx +
c_4 \int_{-1}^1 v_{xt}^2\,dx \le
$$c_6 \|v_x\|_{L^2}^2\left(\int_{-1}^1 \rho_0 v_t^2\,dx +
\frac{1}{M^4}\int_{-1}^1 \Theta_x^2\,dx\right)
+ \frac{c_6}{M^4}\left(\int_{-1}^1 \rho_0 \Theta_t^2\,dx +
\|v_x\|_{L^2}^2 \int_{-1}^1 \Theta_x^2\,dx\right).$$ -/
theorem vt_l2_diff_ineq (hμ : 0 < μ) (hκ : 0 < κ)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2)
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t)) (Set.Ici 0) t ∧
    (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t)) +
      sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
      sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) ≤
      sol.vtSourceConst μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
        ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
          (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
      (sol.vtSourceConst μ / M ^ 4) *
        ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
            (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2)) := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine ⟨?_, ?_⟩
  · convert hasDerivWithinAt_acc_Icc
      (G := fun x s ↦ ρ₀ x * sol.vt x s ^ 2)
      (Gt := fun x s ↦ 2 * (ρ₀ x * (sol.vt x s * sol.vtt x s)))
      (hρ_prod.mul (sol.vt_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.vt_cont.mul sol.vtt_cont)))
      (fun x hx s hs ↦ by
        convert ((sol.hasDerivWithinAt_vt_t hx hs).pow 2).const_mul (ρ₀ x) using 1
        ring) ht.1 using 1
    rw [intervalIntegral.integral_const_mul]
  · let c₃ : ℝ := sol.nsfJacobianBound μ
    let c₆ : ℝ := sol.vtRawConst μ
    have hc₃_pos : 0 < c₃ := sol.nsfJacobianBound_pos hμ
    have hc₆_pos : 0 < c₆ := sol.vtRawConst_pos hμ
    let F_vt : ℝ → ℝ := fun x ↦
      μ * (sol.vxt x t / sol.ηx x t) - μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2) -
      (1 / M ^ 2) * (ρ₀ x * sol.Θt x t / sol.ηx x t -
        ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2)
    have hF_cont : ContinuousOn F_vt (Set.Icc (-1) 1) := by
      have hη_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.ηx x t ≠ 0 :=
        fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'
      have hη2_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.ηx x t ^ 2 ≠ 0 :=
        fun _ hx ↦ pow_ne_zero 2 (hη_ne _ hx)
      exact ((continuousOn_const.mul ((sliceAcc sol.vxt_cont ht.1).div
        (sliceAcc sol.ηx_cont ht.1) hη_ne)).sub
        (continuousOn_const.mul (((sliceAcc sol.vx_cont ht.1).pow 2).div
          ((sliceAcc sol.ηx_cont ht.1).pow 2) hη2_ne))).sub
        (continuousOn_const.mul (((sol.ρ₀_cont.mul (sliceAcc sol.Θt_cont ht.1)).div
          (sliceAcc sol.ηx_cont ht.1) hη_ne).sub
          (((sol.ρ₀_cont.mul (sliceAcc sol.Θ_cont ht.1)).mul (sliceAcc sol.vx_cont ht.1)).div
            ((sliceAcc sol.ηx_cont ht.1).pow 2) hη2_ne)))
    have hibp : 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t) =
        ∫ x in (-1 : ℝ)..1, (-2 * (sol.vxt x t * F_vt x)) := by
      have h1 : ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t) =
          ∫ x in (-1 : ℝ)..1, sol.vt x t * (ρ₀ x * sol.vtt x t) := by
        apply intervalIntegral.integral_congr; intro x _; ring
      have hpde_vt : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F_vt (ρ₀ x * sol.vtt x t) x := by
        intro x hx
        refine hasDerivAt_comm_of_hasDerivWithinAt_Ioo
          (F := fun ξ s ↦ μ * (sol.vx ξ s / sol.ηx ξ s) -
            (1 / M ^ 2) * (ρ₀ ξ * sol.Θ ξ s / sol.ηx ξ s))
          (Fx := fun ξ s ↦ ρ₀ ξ * sol.vt ξ s)
          (Ft := fun ξ s ↦ μ * (sol.vxt ξ s / sol.ηx ξ s) -
            μ * (sol.vx ξ s ^ 2 / sol.ηx ξ s ^ 2) -
            (1 / M ^ 2) * (ρ₀ ξ * sol.Θt ξ s / sol.ηx ξ s -
              ρ₀ ξ * sol.Θ ξ s * sol.vx ξ s / sol.ηx ξ s ^ 2))
          (Fxt := fun ξ s ↦ ρ₀ ξ * sol.vtt ξ s)
          (fun s hs ↦ sol.ρ₀_cont.mul (sliceAcc sol.vt_cont hs))
          (hρ_prod.mul sol.vtt_cont)
          (fun s hs ξ hξ ↦ sol.pde_v hξ hs)
          (fun ξ hξ s hs ↦ ?_)
          (fun ξ hξ s hs ↦ (sol.hasDerivWithinAt_vt_t hξ hs).const_mul (ρ₀ ξ)) ht.1 hx
        have hη_ne : sol.ηx ξ s ≠ 0 := (sol.ηx_pos hξ hs).ne'
        have hd1 := (hasDerivWithinAt_div_Ici (sol.hasDerivWithinAt_vx_t hξ hs)
          (sol.hasDerivWithinAt_ηx_t hξ hs) hη_ne).const_mul μ
        have hd2 := (hasDerivWithinAt_div_Ici
          ((sol.hasDerivWithinAt_Θ_t hξ hs).const_mul (ρ₀ ξ))
          (sol.hasDerivWithinAt_ηx_t hξ hs) hη_ne).const_mul (1 / M ^ 2)
        convert hd1.sub hd2 using 1
        field_simp
      have h2 : ∫ x in (-1 : ℝ)..1, sol.vt x t * (ρ₀ x * sol.vtt x t) =
          -∫ x in (-1 : ℝ)..1, sol.vxt x t * F_vt x := by
        apply integral_mul_deriv_eq_zero_of_Ioo
          (sliceAcc sol.vt_cont ht.1) hF_cont
          (fun _ hx ↦ sol.hasDerivAt_vt_x ht.1 ⟨hx.1.le, hx.2.le⟩) hpde_vt
          (sliceAcc sol.vxt_cont ht.1) (sol.ρ₀_cont.mul (sliceAcc sol.vtt_cont ht.1))
        · dsimp only [F_vt]; rw [sol.vxt_bc_left ht.1, sol.v_bc_left ht.1, sol.Θt_bc_left ht.1]
          ring
        · dsimp only [F_vt]; rw [sol.vxt_bc_right ht.1, sol.v_bc_right ht.1, sol.Θt_bc_right ht.1]
          ring
      rw [h1, h2, mul_neg, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr; intro x _; ring
    let R_vt : ℝ → ℝ := fun x ↦
      c₆ * sol.vxSupBound μ M t * sol.vx x t ^ 2 +
      (c₆ / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2 +
        (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2)
    have hpt_x : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        -2 * (sol.vxt x t * F_vt x) + (μ / (2 * c₃)) * sol.vxt x t ^ 2 ≤ R_vt x := by
      intro x hx
      obtain ⟨_, _, hinv_lo, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
      have hη_pos := sol.ηx_pos hx ht.1
      have hdiss : (μ / c₃) * sol.vxt x t ^ 2 ≤ 2 * μ * (sol.vxt x t ^ 2 / sol.ηx x t) := by
        have h1 : (1 / (2 * c₃)) * sol.vxt x t ^ 2 ≤ (sol.ηx x t)⁻¹ * sol.vxt x t ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_lo (sq_nonneg (sol.vxt x t))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * μ)
        have hl : 2 * μ * ((1 / (2 * c₃)) * sol.vxt x t ^ 2) = (μ / c₃) * sol.vxt x t ^ 2 := by
          have := hc₃_pos.ne'; field_simp
        have hr : 2 * μ * ((sol.ηx x t)⁻¹ * sol.vxt x t ^ 2) =
            2 * μ * (sol.vxt x t ^ 2 / sol.ηx x t) := by rw [div_eq_mul_inv]; ring
        linarith
      have hy1 : 2 * μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2) * sol.vxt x t ≤
          (μ / (4 * c₃)) * sol.vxt x t ^ 2 +
          c₆ * sol.vxSupBound μ M t * sol.vx x t ^ 2 := by
        have hq : 2 * (μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2)) * sol.vxt x t ≤
            (4 * c₃ / μ) * (μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2)) ^ 2 +
            (μ / (4 * c₃)) * sol.vxt x t ^ 2 :=
          young_two_mul_le (by positivity) (by positivity)
            (by have := hμ.ne'; have := hc₃_pos.ne'; field_simp)
        have hinv4 : ((sol.ηx x t)⁻¹) ^ 4 ≤ c₃ ^ 4 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_hi 4
        have hvx_bd := sol.vx_sq_le_vxSupBound hμ hκ hap hx ht
        have hvx_nonneg := sol.vxSupBound_nonneg hμ t
        have hterm : (4 * c₃ / μ) * (μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2)) ^ 2 ≤
            c₆ * sol.vxSupBound μ M t * sol.vx x t ^ 2 := by
          have heq : (4 * c₃ / μ) * (μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2)) ^ 2 =
              ((4 * c₃ * μ) * ((sol.ηx x t)⁻¹) ^ 4 * sol.vx x t ^ 2) * sol.vx x t ^ 2 := by
            have := hμ.ne'; rw [div_eq_mul_inv]; field_simp
          rw [heq]
          have h1 : (4 * c₃ * μ) * ((sol.ηx x t)⁻¹) ^ 4 ≤ 4 * c₃ ^ 5 * μ := by
            have := mul_le_mul_of_nonneg_left hinv4 (by positivity : 0 ≤ 4 * c₃ * μ)
            linarith [show (4 * c₃ * μ) * c₃ ^ 4 = 4 * c₃ ^ 5 * μ by ring]
          have h2 : (4 * c₃ * μ) * ((sol.ηx x t)⁻¹) ^ 4 * sol.vx x t ^ 2 ≤
              (4 * c₃ ^ 5 * μ) * sol.vxSupBound μ M t :=
            mul_le_mul h1 hvx_bd (sq_nonneg _) (by positivity)
          have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (sol.vx x t))
          have h4 : 4 * c₃ ^ 5 * μ ≤ c₆ := le_max_left _ _
          have h5 := mul_le_mul_of_nonneg_right h4
            (mul_nonneg hvx_nonneg (sq_nonneg (sol.vx x t)))
          linarith [show (4 * c₃ ^ 5 * μ) * sol.vxSupBound μ M t * sol.vx x t ^ 2 =
              (4 * c₃ ^ 5 * μ) * (sol.vxSupBound μ M t * sol.vx x t ^ 2) by ring,
            show c₆ * sol.vxSupBound μ M t * sol.vx x t ^ 2 =
              c₆ * (sol.vxSupBound μ M t * sol.vx x t ^ 2) by ring]
        linarith [show 2 * (μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2)) * sol.vxt x t =
            2 * μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2) * sol.vxt x t by ring]
      let S_pt : ℝ := ρ₀ x * sol.Θt x t / sol.ηx x t -
        ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2
      have hM4_nn : 0 ≤ 1 / M ^ 4 := div_nonneg zero_le_one (by positivity)
      have hy2 : (2 / M ^ 2) * S_pt * sol.vxt x t ≤
          (μ / (4 * c₃)) * sol.vxt x t ^ 2 +
          (c₆ / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2 +
            (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2) := by
        have hq : 2 * ((1 / M ^ 2) * S_pt) * sol.vxt x t ≤
            (4 * c₃ / μ) * ((1 / M ^ 2) * S_pt) ^ 2 +
            (μ / (4 * c₃)) * sol.vxt x t ^ 2 :=
          young_two_mul_le (by positivity) (by positivity)
            (by have := hμ.ne'; have := hc₃_pos.ne'; field_simp)
        have hS_sq : S_pt ^ 2 ≤
            2 * (ρ₀ x * sol.Θt x t / sol.ηx x t) ^ 2 +
            2 * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2) ^ 2 := by
          dsimp only [S_pt]
          nlinarith [sq_nonneg (ρ₀ x * sol.Θt x t / sol.ηx x t +
            ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2)]
        have hinv2 : ((sol.ηx x t)⁻¹) ^ 2 ≤ c₃ ^ 2 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_hi 2
        have hinv4 : ((sol.ηx x t)⁻¹) ^ 4 ≤ c₃ ^ 4 :=
          pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_hi 4
        have hρ_le := sol.le_maxDensity hx
        have hρ_nonneg := (sol.ρ₀_pos hx).le
        have hΘ_sup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
          (fun _ hy ↦ sol.hasDerivAt_Θ_x ht.1 hy) (sliceAcc sol.Θx_cont ht.1)
          (sol.Θ_bc_left ht.1) hx
        have htA : (8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t / sol.ηx x t) ^ 2 ≤
            (c₆ / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2) := by
          have heq : (8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t / sol.ηx x t) ^ 2 =
              ((8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t ^ 2)) *
                (ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2) := by rw [div_eq_mul_inv]; ring
          rw [heq]
          have h1 : ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2 ≤ sol.maxDensity * c₃ ^ 2 :=
            mul_le_mul hρ_le hinv2 (sq_nonneg _) sol.maxDensity_pos.le
          have h2 := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ (8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t ^ 2))
          have h3 : 8 * c₃ ^ 3 * sol.maxDensity / μ ≤ c₆ :=
            (le_max_left _ _).trans (le_max_right _ _)
          have h4 := mul_le_mul_of_nonneg_right h3
            (mul_nonneg hM4_nn (mul_nonneg hρ_nonneg (sq_nonneg (sol.Θt x t))))
          linarith [show ((8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t ^ 2)) *
              (sol.maxDensity * c₃ ^ 2) =
              (8 * c₃ ^ 3 * sol.maxDensity / μ) * ((1 / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2)) by ring,
            show (c₆ / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2) =
              c₆ * ((1 / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2)) by ring]
        have htB : (8 * c₃ / (μ * M ^ 4)) *
            (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2) ^ 2 ≤
            (c₆ / M ^ 4) * ((∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2) := by
          have heq : (8 * c₃ / (μ * M ^ 4)) *
              (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2) ^ 2 =
              ((8 * c₃ / (μ * M ^ 4)) * sol.vx x t ^ 2) *
                (ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 4 * sol.Θ x t ^ 2) := by
            rw [div_eq_mul_inv]; ring
          rw [heq]
          have hρ2 : ρ₀ x ^ 2 ≤ sol.maxDensity ^ 2 :=
            pow_le_pow_left₀ hρ_nonneg hρ_le 2
          have h1 : ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 4 * sol.Θ x t ^ 2 ≤
              (sol.maxDensity ^ 2 * c₃ ^ 4) * (2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) :=
            mul_le_mul
              (mul_le_mul hρ2 hinv4 (pow_nonneg (inv_nonneg.mpr hη_pos.le) 4) (sq_nonneg _))
              hΘ_sup (sq_nonneg _) (by positivity)
          have h2 := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ (8 * c₃ / (μ * M ^ 4)) * sol.vx x t ^ 2)
          have h3 : 16 * c₃ ^ 5 * sol.maxDensity ^ 2 / μ ≤ c₆ :=
            (le_max_right _ _).trans (le_max_right _ _)
          have hΘx_nn : 0 ≤ ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2 :=
            intervalIntegral.integral_nonneg (by norm_num) fun y _ ↦ sq_nonneg (sol.Θx y t)
          have h4 := mul_le_mul_of_nonneg_right h3
            (mul_nonneg hM4_nn (mul_nonneg hΘx_nn (sq_nonneg (sol.vx x t))))
          have h_lhs_eq : ((8 * c₃ / (μ * M ^ 4)) * sol.vx x t ^ 2) *
              ((sol.maxDensity ^ 2 * c₃ ^ 4) * (2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2)) =
              (16 * c₃ ^ 5 * sol.maxDensity ^ 2 / μ) *
                ((1 / M ^ 4) * ((∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2)) := by
            ring
          have h_rhs_eq : (c₆ / M ^ 4) * ((∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2) =
              c₆ * ((1 / M ^ 4) * ((∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2)) := by
            ring
          linarith
        have hsplit_S : (4 * c₃ / μ) * ((1 / M ^ 2) * S_pt) ^ 2 ≤
            (8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t / sol.ηx x t) ^ 2 +
            (8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hS_sq (by positivity : 0 ≤ 4 * c₃ / (μ * M ^ 4))
          linarith [show (4 * c₃ / μ) * ((1 / M ^ 2) * S_pt) ^ 2 =
              (4 * c₃ / (μ * M ^ 4)) * S_pt ^ 2 by ring,
            show (4 * c₃ / (μ * M ^ 4)) *
              (2 * (ρ₀ x * sol.Θt x t / sol.ηx x t) ^ 2 +
                2 * (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2) ^ 2) =
              (8 * c₃ / (μ * M ^ 4)) * (ρ₀ x * sol.Θt x t / sol.ηx x t) ^ 2 +
              (8 * c₃ / (μ * M ^ 4)) *
                (ρ₀ x * sol.Θ x t * sol.vx x t / sol.ηx x t ^ 2) ^ 2 by ring]
        linarith [show 2 * ((1 / M ^ 2) * S_pt) * sol.vxt x t =
            (2 / M ^ 2) * S_pt * sol.vxt x t by ring]
      have hdecomp : -2 * (sol.vxt x t * F_vt x) =
          -2 * μ * (sol.vxt x t ^ 2 / sol.ηx x t) +
          2 * μ * (sol.vx x t ^ 2 / sol.ηx x t ^ 2) * sol.vxt x t +
          (2 / M ^ 2) * S_pt * sol.vxt x t := by
        dsimp only [F_vt, S_pt]; ring
      have hhalf : (μ / (2 * c₃)) * sol.vxt x t ^ 2 =
          (μ / c₃) * sol.vxt x t ^ 2 -
          ((μ / (4 * c₃)) * sol.vxt x t ^ 2 + (μ / (4 * c₃)) * sol.vxt x t ^ 2) := by
        have := hc₃_pos.ne'; field_simp; ring
      dsimp only [R_vt]
      linarith
    have hint_R : ∫ x in (-1 : ℝ)..1, R_vt x =
        c₆ * sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) +
        (c₆ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) *
            (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) := by
      have hvx_i : IntervalIntegrable (fun x ↦ sol.vx x t ^ 2) volume (-1) 1 :=
        intIccAcc (by norm_num) ((sliceAcc sol.vx_cont ht.1).pow 2)
      have hΘt_i : IntervalIntegrable (fun x ↦ ρ₀ x * sol.Θt x t ^ 2) volume (-1) 1 :=
        intIccAcc (by norm_num) (sol.ρ₀_cont.mul ((sliceAcc sol.Θt_cont ht.1).pow 2))
      have heq_fn : R_vt = fun x ↦
          (c₆ * sol.vxSupBound μ M t + (c₆ / M ^ 4) * (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2)) *
            sol.vx x t ^ 2 + (c₆ / M ^ 4) * (ρ₀ x * sol.Θt x t ^ 2) := by
        ext x; dsimp only [R_vt]; ring
      rw [heq_fn, intervalIntegral.integral_add (hvx_i.const_mul _) (hΘt_i.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    have hint_mono := intervalIntegral.integral_mono_on (by norm_num)
      (intIccAcc (by norm_num) ((continuousOn_const.mul
        ((sliceAcc sol.vxt_cont ht.1).mul hF_cont)).add
        (continuousOn_const.mul ((sliceAcc sol.vxt_cont ht.1).pow 2))))
      (intIccAcc (by norm_num) ((continuousOn_const.mul
        ((sliceAcc sol.vx_cont ht.1).pow 2)).add
        (continuousOn_const.mul ((sol.ρ₀_cont.mul ((sliceAcc sol.Θt_cont ht.1).pow 2)).add
          (continuousOn_const.mul ((sliceAcc sol.vx_cont ht.1).pow 2)))))) hpt_x
    dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hint_mono
    have hint_lhs : ∫ x in (-1 : ℝ)..1,
        (-2 * (sol.vxt x t * F_vt x) + (μ / (2 * c₃)) * sol.vxt x t ^ 2) =
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t)) +
        (μ / (2 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by
      rw [hibp, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_add
        (intIccAcc (by norm_num) (continuousOn_const.mul
          ((sliceAcc sol.vxt_cont ht.1).mul hF_cont)))
        (intIccAcc (by norm_num) (continuousOn_const.mul ((sliceAcc sol.vxt_cont ht.1).pow 2)))
    rw [hint_lhs, hint_R] at hint_mono
    have hpoinc : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 ≤
        sol.velPoincareConst * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by
      have hp0 := weighted_poincare_Icc sol.ρ₀_cont (fun _ hx ↦ (sol.ρ₀_pos hx).le)
        sol.totalMass_pos (fun _ hx ↦ sol.hasDerivAt_vt_x ht.1 hx) (sliceAcc sol.vxt_cont ht.1)
        (sol.momentum_conserved hmom ht.1).2
      have htot : sol.totalMass = ∫ x in (-1 : ℝ)..1, ρ₀ x := rfl
      rwa [← htot] at hp0
    have h_vt : sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) ≤
        (μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by
      have hvt_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
      have hmin_l : sol.velDecayRate μ ≤ μ / (4 * c₃ * sol.velPoincareConst) := min_le_left _ _
      have h2 := mul_le_mul_of_nonneg_right hmin_l hvt_nonneg
      have hrate_nonneg : 0 ≤ μ / (4 * c₃ * sol.velPoincareConst) :=
        div_nonneg hμ.le (mul_nonneg (mul_nonneg (by norm_num) hc₃_pos.le)
          sol.velPoincareConst_pos.le)
      have h3 := mul_le_mul_of_nonneg_left hpoinc hrate_nonneg
      have h4 : (μ / (4 * c₃ * sol.velPoincareConst)) *
          (sol.velPoincareConst * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) =
          (μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by
        have := sol.velPoincareConst_pos.ne'; field_simp
      linarith
    have h_vxt : sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) ≤
        (μ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 := by
      have hvxt_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      have hmin_r : sol.velDecayRate μ ≤ μ / (4 * c₃) := min_le_right _ _
      exact mul_le_mul_of_nonneg_right hmin_r hvxt_nonneg
    have hq_mul : (μ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
        (μ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) =
        (μ / (2 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) := by
      rw [← add_mul]
      congr 1
      have := hc₃_pos.ne'; field_simp; ring
    have hM4_nn : 0 ≤ 1 / M ^ 4 := div_nonneg zero_le_one (by positivity)
    have hvx_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvt_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hΘx_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘt_int_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hrhs_le1 : c₆ * sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ≤
        sol.vtSourceConst μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
            (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) := by
      have h1 : c₆ * sol.vxSupCoeff μ ≤ sol.vtSourceConst μ := le_max_left _ _
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hvx_int_nn (add_nonneg hvt_int_nn (mul_nonneg hM4_nn hΘx_int_nn)))
      linarith [show c₆ * sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) =
          (c₆ * sol.vxSupCoeff μ) * ((∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
            ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
              (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2)) by
        dsimp only [vxSupBound]; ring,
        show sol.vtSourceConst μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
            (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) =
          sol.vtSourceConst μ * ((∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
            ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
              (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2)) by ring]
    have hrhs_le2 : (c₆ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) ≤
        (sol.vtSourceConst μ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2)) := by
      have h1 : c₆ ≤ sol.vtSourceConst μ := le_max_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1
        (mul_nonneg hM4_nn (add_nonneg hΘt_int_nn (mul_nonneg hΘx_int_nn hvx_int_nn)))
      linarith [show (c₆ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) =
          c₆ * ((1 / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2))) by ring,
        show (sol.vtSourceConst μ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2)) =
          sol.vtSourceConst μ * ((1 / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2))) by ring]
    calc
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t)) +
          sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
          sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2)
        ≤ (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t)) +
            ((μ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
              (μ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2)) := by
            have := add_le_add h_vt h_vxt
            linarith
      _ = (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x t * sol.vtt x t)) +
            (μ / (2 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) := by
            rw [hq_mul]
      _ ≤ c₆ * sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) +
            (c₆ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
              (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) :=
            hint_mono
      _ ≤ sol.vtSourceConst μ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
            ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
              (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
          (sol.vtSourceConst μ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2)) :=
            add_le_add hrhs_le1 hrhs_le2

/-- **Acceleration $v_t$ $L^2$ Grönwall estimate**: under `AprioriTempBound T`
and zero initial momentum, with integrating factor
$$W(s) = \exp\!\left(c_4 s - c_6 \int_0^s \|v_x(\tau)\|_{L^2}^2\,d\tau\right),$$
for all $t \in [0, T]$,
$$W(t)\int_{-1}^1 \rho_0 v_t(t)^2\,dx + c_4 \int_0^t W(s)\int_{-1}^1 v_{xt}(s)^2\,dx\,ds \le
\int_{-1}^1 \rho_0 v_t(0)^2\,dx +
\frac{2 c_6}{M^4}\int_0^t W(s)\left(\|v_x(s)\|_{L^2}^2 \|\Theta_x(s)\|_{L^2}^2 +
\int_{-1}^1 \rho_0 \Theta_t(s)^2\,dx\right)ds.$$ -/
theorem vt_l2_gronwall (hμ : 0 < μ) (hκ : 0 < κ)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₄ := sol.velDecayRate μ
    let c₆ := sol.vtSourceConst μ
    let W := fun s ↦ Real.exp (c₄ * s - c₆ * ∫ τ in (0 : ℝ)..s, ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2)
    W t * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
      c₄ * ∫ s in (0 : ℝ)..t, W s * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 ≤
    sol.initialAccelEnergy +
      (2 * c₆ / M ^ 4) * ∫ s in (0 : ℝ)..t, W s *
        ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
          ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) := by
  intro c₄ c₆ W
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_acc (sol.vx_cont.pow 2)
  let r : ℝ → ℝ := fun s ↦ c₄ - c₆ * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (r s * W s) (Set.Ici 0) s := by
    intro s hs
    have hint_d : HasDerivWithinAt
        (fun r' ↦ ∫ τ in (0 : ℝ)..r', ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2)
        (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) s := by
      have hint0 := intIccAcc hs (hvx2_cont.mono fun _ h ↦ h.1)
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) (𝓝[>] 0) volume :=
          ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
            (hvx2_cont.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
              measurableSet_Ioo⟩
        exact intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas
          ((hvx2_cont 0 le_rfl).mono Set.Ioi_subset_Ici_self)
      · have hmeas : StronglyMeasurableAtFilter
            (fun τ ↦ ∫ x in (-1 : ℝ)..1, sol.vx x τ ^ 2) (𝓝 s) volume :=
          (hvx2_cont.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
        exact (intervalIntegral.integral_hasDerivAt_right hint0 hmeas
          (hvx2_cont.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt
    have hlin : HasDerivWithinAt (fun r' : ℝ ↦ c₄ * r') c₄ (Set.Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_mul c₄).hasDerivWithinAt
    convert ((hlin.sub (hint_d.const_mul c₆)).exp) using 1
    dsimp only [W, r, Pi.sub_apply]; ring
  have hE_deriv : ∀ s ≥ 0,
      HasDerivWithinAt (fun r' ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x r' ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x s * sol.vtt x s)) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_acc_Icc
      (G := fun x r' ↦ ρ₀ x * sol.vt x r' ^ 2)
      (Gt := fun x r' ↦ 2 * (ρ₀ x * (sol.vt x r' * sol.vtt x r')))
      (hρ_prod.mul (sol.vt_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.vt_cont.mul sol.vtt_cont)))
      (fun x hx r' hr' ↦ by
        convert ((sol.hasDerivWithinAt_vt_t hx hr').pow 2).const_mul (ρ₀ x) using 1
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  let D : ℝ → ℝ := fun s ↦ c₄ * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2
  let F : ℝ → ℝ := fun s ↦ (2 * c₆ / M ^ 4) *
    ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
      ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2)
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    continuousOn_const.mul (contOn_space_integral_acc (sol.vxt_cont.pow 2))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    continuousOn_const.mul ((hvx2_cont.mul (contOn_space_integral_acc (sol.Θx_cont.pow 2))).add
      (contOn_space_integral_acc (hρ_prod.mul (sol.Θt_cont.pow 2))))
  have hgron := antitone_gronwall_acc
    (E := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2)
    (E' := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.vt x s * sol.vtt x s))
    (r := r) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ht
  · have hW0 : W 0 = 1 := by simp [W]
    have hE0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x 0 ^ 2) = sol.initialAccelEnergy := rfl
    rw [hW0, one_mul, hE0] at hgron
    have hD_int : ∫ s in (0 : ℝ)..t, W s * D s =
        c₄ * ∫ s in (0 : ℝ)..t, W s * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro s _; dsimp only [D]; ring
    have hF_int : ∫ s in (0 : ℝ)..t, W s * F s =
        (2 * c₆ / M ^ 4) * ∫ s in (0 : ℝ)..t, W s *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro s _; dsimp only [F]; ring
    rw [hD_int, hF_int] at hgron
    exact hgron
  · intro s hs
    have hdiff := (sol.vt_l2_diff_ineq hμ hκ hmom hap hs).2
    dsimp only [r, D, F, c₄, c₆]
    have hsub_mul :
        (sol.velDecayRate μ - sol.vtSourceConst μ * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
        (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) =
        sol.velDecayRate μ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) -
        (sol.vtSourceConst μ * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
          (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) := by
      ring
    have hΘt_nn : 0 ≤ (sol.vtSourceConst μ / M ^ 4) *
        ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2 :=
      mul_nonneg (div_nonneg (sol.vtSourceConst_pos hμ).le (by positivity))
        (intervalIntegral.integral_nonneg (by norm_num) fun x hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have h2_le : (sol.vtSourceConst μ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
            (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) +
        (sol.vtSourceConst μ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) ≤
        (2 * sol.vtSourceConst μ / M ^ 4) *
          (((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) +
            ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) := by
      linarith [show (2 * sol.vtSourceConst μ / M ^ 4) *
            (((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) +
              ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) =
          (sol.vtSourceConst μ / M ^ 4) *
            ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
              (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) +
          (sol.vtSourceConst μ / M ^ 4) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) +
          (sol.vtSourceConst μ / M ^ 4) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) by ring]
    have hlin : (sol.vtSourceConst μ * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
        ((∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) +
          (1 / M ^ 4) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) =
        (sol.vtSourceConst μ * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
          (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) +
        (sol.vtSourceConst μ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) := by
      ring
    linarith

end LagrangianNSFSol

end
end

end Papers.arxiv_2504_05130
