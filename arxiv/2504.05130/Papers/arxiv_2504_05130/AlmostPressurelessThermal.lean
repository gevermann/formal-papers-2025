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
public import Papers.arxiv_2504_05130.AlmostPressurelessAccel

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Lagrangian Almost-Pressureless Navier–Stokes–Fourier System: Thermal Regularity Estimates

Formalization of the temperature $\Theta$ and $\Theta_t$ $L^2$ differential inequalities and
Grönwall estimates (`\label{nsf:013}`–`\label{nsf:019}`) from Section 3.2 of Xin Liu, *Viscous
pressureless flows with free boundary in one space dimension: The constant viscosity case*,
`arXiv:2504.05130`.
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccTh {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceTh {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_th_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceTh hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma contOn_space_integral_th {g : ℝ → ℝ → ℝ}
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
  rw [← intervalIntegral.integral_sub (intIccTh (by norm_num) (sliceTh hg hs))
    (intIccTh (by norm_num) (sliceTh hg ht₀))]
  calc
    |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
        ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccTh (by norm_num) ((sliceTh hg hs).sub (sliceTh hg ht₀)).abs)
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

private lemma young_two_mul_le_th {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a * b = 1) :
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

private lemma antitone_gronwall_th {E E' r W D F : ℝ → ℝ} {T : ℝ}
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
        intIccTh hs.1 (hDF_cont.mono fun _ h ↦ h.1)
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
    intIccTh ht.1 ((hW_cont.mul hD_cont).mono fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
  have hWF_int : IntervalIntegrable (fun τ ↦ W τ * F τ) volume 0 t :=
    intIccTh ht.1 ((hW_cont.mul hF_cont).mono fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
  have heq_sub : (fun τ ↦ W τ * (D τ - F τ)) = fun τ ↦ W τ * D τ - W τ * F τ := by ext τ; ring
  dsimp only [G] at hle
  rw [intervalIntegral.integral_same, add_zero, heq_sub,
    intervalIntegral.integral_sub hWD_int hWF_int] at hle
  linarith

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

/-! ### 1. Temperature $\Theta$ $L^2$ Estimates (`\label{nsf:013}`–`\label{nsf:015}`) -/

/-- Initial $L^2(\rho_0)$ squared thermal energy $\int_{-1}^1 \rho_0(x)\,\Theta_0(x)^2\,dx$. -/
@[expose] def initialThermalSqEnergy : ℝ :=
  let _ := sol
  ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x ^ 2

theorem initialThermalSqEnergy_def :
    sol.initialThermalSqEnergy = ∫ x in (-1 : ℝ)..1, ρ₀ x * Θ₀ x ^ 2 :=
  rfl

theorem initialThermalSqEnergy_nonneg : 0 ≤ sol.initialThermalSqEnergy :=
  intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
    mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)

/-- Temperature damping rate $c_7 > 0$, independent of $M$. -/
@[expose] def tempDecayRate (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ κ : ℝ) : ℝ :=
  min (κ / (16 * sol.nsfJacobianBound μ * sol.maxDensity))
    (κ / (4 * sol.nsfJacobianBound μ))

theorem tempDecayRate_pos (hμ : 0 < μ) (hκ : 0 < κ) : 0 < sol.tempDecayRate μ κ := by
  dsimp only [tempDecayRate]
  have hc₃ := sol.nsfJacobianBound_pos hμ
  have hρ := sol.maxDensity_pos
  exact lt_min (by positivity) (by positivity)

/-- Temperature source constant $c_8 > 0$, independent of $M$. -/
@[expose] def tempSourceConst (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ κ : ℝ) : ℝ :=
  max (16 * sol.nsfJacobianBound μ ^ 3 * μ ^ 2 / κ)
    (64 * sol.nsfJacobianBound μ ^ 3 * sol.maxDensity ^ 2 / κ)

theorem tempSourceConst_pos (hμ : 0 < μ) (hκ : 0 < κ) : 0 < sol.tempSourceConst μ κ := by
  dsimp only [tempSourceConst]
  have hc₃ := sol.nsfJacobianBound_pos hμ
  exact lt_of_lt_of_le (by positivity) (le_max_left _ _)

/-- **Temperature $\Theta$ $L^2$ differential inequality (`\label{nsf:013}`–`\label{nsf:014}`)**:
under `AprioriTempBound T`, for all $t \in [0, T]$,
$$\frac{d}{dt}\int_{-1}^1 \rho_0 \Theta^2\,dx + c_7 \int_{-1}^1 \rho_0 \Theta^2\,dx +
c_7 \int_{-1}^1 \Theta_x^2\,dx \le
c_8 \|v_x\|_{L^2}^4 + \frac{c_8}{M^4} \|v_x\|_{L^2}^2 \|\Theta_x\|_{L^2}^2.$$ -/
theorem theta_l2_diff_ineq (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2)
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x t * sol.Θt x t)) (Set.Ici 0) t ∧
    (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x t * sol.Θt x t)) +
      sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
      sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) ≤
      sol.tempSourceConst μ κ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ^ 2 +
      (sol.tempSourceConst μ κ / M ^ 4) *
        (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
        (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine ⟨?_, ?_⟩
  · convert hasDerivWithinAt_th_Icc
      (G := fun x s ↦ ρ₀ x * sol.Θ x s ^ 2)
      (Gt := fun x s ↦ 2 * (ρ₀ x * (sol.Θ x s * sol.Θt x s)))
      (hρ_prod.mul (sol.Θ_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.Θ_cont.mul sol.Θt_cont)))
      (fun x hx s hs ↦ by
        convert ((sol.hasDerivWithinAt_Θ_t hx hs).pow 2).const_mul (ρ₀ x) using 1
        ring) ht.1 using 1
    rw [intervalIntegral.integral_const_mul]
  · let c₃ : ℝ := sol.nsfJacobianBound μ
    let c₈ : ℝ := sol.tempSourceConst μ κ
    have hc₃_pos : 0 < c₃ := sol.nsfJacobianBound_pos hμ
    have hc₈_pos : 0 < c₈ := sol.tempSourceConst_pos hμ hκ
    have hibp : ∫ x in (-1 : ℝ)..1, sol.Θ x t *
        (ρ₀ x * sol.Θt x t + (1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
          μ * (sol.vx x t ^ 2 / sol.ηx x t)) =
        -∫ x in (-1 : ℝ)..1, sol.Θx x t * (κ * (sol.Θx x t / sol.ηx x t)) := by
      apply integral_mul_deriv_eq_zero_of_boundary_zero
        (fun _ hx ↦ sol.hasDerivAt_Θ_x ht.1 hx) (fun _ hx ↦ sol.pde_Θ hx ht.1)
        (sliceTh sol.Θx_cont ht.1)
        (by
          convert ((sol.ρ₀_cont.mul (sliceTh sol.Θt_cont ht.1)).add
            (((((continuousOn_const (c := 1 / M ^ 2)).mul sol.ρ₀_cont).mul
              (sliceTh sol.Θ_cont ht.1)).mul
              ((sliceTh sol.vx_cont ht.1).div (sliceTh sol.ηx_cont ht.1)
                fun _ hx ↦ (sol.ηx_pos hx ht.1).ne')).sub
            ((continuousOn_const (c := μ)).mul (((sliceTh sol.vx_cont ht.1).pow 2).div
              (sliceTh sol.ηx_cont ht.1) fun _ hx ↦ (sol.ηx_pos hx ht.1).ne')))) using 2
          simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; ring)
      · rw [sol.Θ_bc_left ht.1]; ring
      · rw [sol.Θ_bc_right ht.1]; ring
    have hdecomp : 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x t * sol.Θt x t) =
        (-2 * κ * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 / sol.ηx x t) +
        (2 * μ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 * sol.Θ x t / sol.ηx x t) +
        (-2 / M ^ 2) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t) := by
      have hη_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.ηx x t ≠ 0 :=
        fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'
      have i1 : IntervalIntegrable (fun x ↦ sol.Θ x t * (ρ₀ x * sol.Θt x t)) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.Θ_cont ht.1).mul
          (sol.ρ₀_cont.mul (sliceTh sol.Θt_cont ht.1)))
      have i2 : IntervalIntegrable
          (fun x ↦ sol.Θ x t * ((1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t)))
          volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.Θ_cont ht.1).mul
          ((((continuousOn_const (c := 1 / M ^ 2)).mul sol.ρ₀_cont).mul
            (sliceTh sol.Θ_cont ht.1)).mul
            ((sliceTh sol.vx_cont ht.1).div (sliceTh sol.ηx_cont ht.1) hη_ne)))
      have i3 : IntervalIntegrable
          (fun x ↦ sol.Θ x t * (μ * (sol.vx x t ^ 2 / sol.ηx x t))) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.Θ_cont ht.1).mul
          ((continuousOn_const (c := μ)).mul
            (((sliceTh sol.vx_cont ht.1).pow 2).div (sliceTh sol.ηx_cont ht.1) hη_ne)))
      have hsplit : ∫ x in (-1 : ℝ)..1, sol.Θ x t *
          (ρ₀ x * sol.Θt x t + (1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t) -
            μ * (sol.vx x t ^ 2 / sol.ηx x t)) =
          (∫ x in (-1 : ℝ)..1, sol.Θ x t * (ρ₀ x * sol.Θt x t)) +
          (∫ x in (-1 : ℝ)..1, sol.Θ x t *
            ((1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t))) -
          (∫ x in (-1 : ℝ)..1, sol.Θ x t * (μ * (sol.vx x t ^ 2 / sol.ηx x t))) := by
        rw [← intervalIntegral.integral_add i1 i2, ← intervalIntegral.integral_sub (i1.add i2) i3]
        apply intervalIntegral.integral_congr; intro x _; dsimp only; ring
      have ha : (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x t * sol.Θt x t)) =
          ∫ x in (-1 : ℝ)..1, sol.Θ x t * (ρ₀ x * sol.Θt x t) := by
        apply intervalIntegral.integral_congr; intro x _; ring
      have hb : -2 * ∫ x in (-1 : ℝ)..1, sol.Θx x t * (κ * (sol.Θx x t / sol.ηx x t)) =
          -2 * κ * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 / sol.ηx x t := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro x _; ring
      have hc : 2 * ∫ x in (-1 : ℝ)..1, sol.Θ x t * (μ * (sol.vx x t ^ 2 / sol.ηx x t)) =
          2 * μ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 * sol.Θ x t / sol.ηx x t := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro x _; ring
      have hd : -2 * ∫ x in (-1 : ℝ)..1, sol.Θ x t *
          ((1 / M ^ 2) * ρ₀ x * sol.Θ x t * (sol.vx x t / sol.ηx x t)) =
          (-2 / M ^ 2) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t) := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro x _; ring
      linarith [hibp, hsplit, ha, hb, hc, hd]
    have hdiss : (κ / c₃) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 ≤
        2 * κ * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 / sol.ηx x t := by
      rw [← intervalIntegral.integral_const_mul (r := κ / c₃),
        ← intervalIntegral.integral_const_mul (r := 2 * κ)]
      have hint := intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) ((continuousOn_const (c := κ / c₃)).mul
          ((sliceTh sol.Θx_cont ht.1).pow 2)))
        (intIccTh (by norm_num) ((continuousOn_const (c := 2 * κ)).mul
          (((sliceTh sol.Θx_cont ht.1).pow 2).div
            (sliceTh sol.ηx_cont ht.1) fun _ hx ↦ (sol.ηx_pos hx ht.1).ne')))
        (fun x hx ↦ by
          obtain ⟨_, _, hinv_lo, _⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
          have h1 := mul_le_mul_of_nonneg_right hinv_lo (sq_nonneg (sol.Θx x t))
          have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
          have hl : 2 * κ * ((1 / (2 * c₃)) * sol.Θx x t ^ 2) =
              (κ / c₃) * sol.Θx x t ^ 2 := by
            have := hc₃_pos.ne'; field_simp
          have hr : 2 * κ * ((sol.ηx x t)⁻¹ * sol.Θx x t ^ 2) =
              2 * κ * (sol.Θx x t ^ 2 / sol.ηx x t) := by rw [div_eq_mul_inv]; ring
          dsimp only [c₃, Pi.mul_apply, Pi.div_apply, Pi.pow_apply] at hl ⊢
          linarith)
      dsimp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply] at hint
      exact hint
    have hΘx_int_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvx_int_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hterm1 : 2 * μ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2 * sol.Θ x t / sol.ηx x t ≤
        (κ / (8 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
        c₈ * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ^ 2 := by
      let S_Θ : ℝ := Real.sqrt (2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2)
      have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          sol.vx x t ^ 2 * sol.Θ x t / sol.ηx x t ≤ (c₃ * S_Θ) * sol.vx x t ^ 2 := by
        intro x hx
        obtain ⟨_, _, _, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
        have hΘ_sup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
          (fun _ hy ↦ sol.hasDerivAt_Θ_x ht.1 hy) (sliceTh sol.Θx_cont ht.1)
          (sol.Θ_bc_left ht.1) hx
        have hΘ_abs : |sol.Θ x t| ≤ S_Θ := by
          rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hΘ_sup
        have hη_pos := sol.ηx_pos hx ht.1
        have h1 : sol.vx x t ^ 2 * sol.Θ x t / sol.ηx x t ≤
            sol.vx x t ^ 2 * |sol.Θ x t| * (sol.ηx x t)⁻¹ := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _))
            (inv_nonneg.mpr hη_pos.le)
        have h2 : sol.vx x t ^ 2 * |sol.Θ x t| * (sol.ηx x t)⁻¹ ≤
            sol.vx x t ^ 2 * S_Θ * c₃ :=
          mul_le_mul (mul_le_mul_of_nonneg_left hΘ_abs (sq_nonneg _))
            hinv_hi (inv_nonneg.mpr hη_pos.le) (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))
        linarith [show sol.vx x t ^ 2 * S_Θ * c₃ = (c₃ * S_Θ) * sol.vx x t ^ 2 by ring]
      have hint := intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) (((sliceTh sol.vx_cont ht.1).pow 2).mul (sliceTh sol.Θ_cont ht.1)
          |>.div (sliceTh sol.ηx_cont ht.1) fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'))
        (intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh sol.vx_cont ht.1).pow 2))) hpt
      dsimp only [Pi.mul_apply, Pi.pow_apply, Pi.div_apply] at hint
      rw [intervalIntegral.integral_const_mul] at hint
      have hmul := mul_le_mul_of_nonneg_left hint (by positivity : 0 ≤ 2 * μ)
      have hq : 2 * S_Θ * (μ * c₃ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ≤
          (κ / (16 * c₃)) * S_Θ ^ 2 +
          (16 * c₃ / κ) * (μ * c₃ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ^ 2 :=
        young_two_mul_le_th (a := κ / (16 * c₃)) (b := 16 * c₃ / κ) (by positivity) (by positivity)
          (by have := hκ.ne'; have := hc₃_pos.ne'; field_simp)
      have hS_sq : S_Θ ^ 2 = 2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2 :=
        Real.sq_sqrt (by positivity)
      have h16_le : 16 * c₃ ^ 3 * μ ^ 2 / κ ≤ c₈ :=
        show 16 * c₃ ^ 3 * μ ^ 2 / κ ≤ _ from le_max_left _ _
      have h16_mul := mul_le_mul_of_nonneg_right h16_le
        (sq_nonneg (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2))
      linarith [show 2 * μ * (c₃ * S_Θ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) =
          2 * S_Θ * (μ * c₃ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) by ring,
        show (κ / (16 * c₃)) * S_Θ ^ 2 =
          (κ / (8 * c₃)) * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2 by
          rw [hS_sq]; have := hc₃_pos.ne'; field_simp; ring,
        show (16 * c₃ / κ) * (μ * c₃ * ∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ^ 2 =
          (16 * c₃ ^ 3 * μ ^ 2 / κ) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) ^ 2 by ring]
    have hterm2 : (-2 / M ^ 2) *
        ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t) ≤
        (κ / (8 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
        (c₈ / M ^ 4) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
          (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) := by
      have hpt2 : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
          (-2 / M ^ 2) * (ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t)) ≤
          (κ / (32 * c₃)) * sol.Θ x t ^ 2 +
          (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
            (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2 := by
        intro x hx
        obtain ⟨_, _, _, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
        have hη_pos := sol.ηx_pos hx ht.1
        have hρ_le := sol.le_maxDensity hx
        have hρ_nonneg := (sol.ρ₀_pos hx).le
        have hΘ_sup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
          (fun _ hy ↦ sol.hasDerivAt_Θ_x ht.1 hy) (sliceTh sol.Θx_cont ht.1)
          (sol.Θ_bc_left ht.1) hx
        have hM2_nonneg : 0 ≤ M ^ 2 := sq_nonneg M
        have hM4_nonneg : 0 ≤ M ^ 4 := by
          have : M ^ 4 = (M ^ 2) ^ 2 := by ring
          rw [this]; exact sq_nonneg _
        have habs_le : (-2 / M ^ 2) * (ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t)) ≤
            2 * |sol.Θ x t| * ((c₃ * sol.maxDensity / M ^ 2) * |sol.Θ x t| * |sol.vx x t|) := by
          have h1 : (-2 / M ^ 2) * (ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t)) ≤
              |(-2 / M ^ 2) * (ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t))| := le_abs_self _
          have h2 : |(-2 / M ^ 2) * (ρ₀ x * sol.Θ x t ^ 2 * (sol.vx x t / sol.ηx x t))| =
              (2 / M ^ 2) * ρ₀ x * sol.Θ x t ^ 2 * |sol.vx x t| * (sol.ηx x t)⁻¹ := by
            simp only [div_eq_mul_inv, abs_mul, abs_neg, abs_inv, abs_of_nonneg hM2_nonneg,
              abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonneg hρ_nonneg, abs_sq, abs_of_pos hη_pos]
            ring
          have h3 : (2 / M ^ 2) * ρ₀ x * sol.Θ x t ^ 2 * |sol.vx x t| * (sol.ηx x t)⁻¹ ≤
              (2 / M ^ 2) * sol.maxDensity * sol.Θ x t ^ 2 * |sol.vx x t| * c₃ :=
            mul_le_mul (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hρ_le (div_nonneg zero_le_two hM2_nonneg))
                (sq_nonneg _))
              (abs_nonneg _)) hinv_hi (inv_nonneg.mpr hη_pos.le)
              (mul_nonneg (mul_nonneg
                (mul_nonneg (div_nonneg zero_le_two hM2_nonneg) sol.maxDensity_pos.le)
                (sq_nonneg _)) (abs_nonneg _))
          have h4 : sol.Θ x t ^ 2 = |sol.Θ x t| * |sol.Θ x t| := by rw [← sq, sq_abs]
          linarith [show (2 / M ^ 2) * sol.maxDensity * sol.Θ x t ^ 2 * |sol.vx x t| * c₃ =
              2 * |sol.Θ x t| * ((c₃ * sol.maxDensity / M ^ 2) * |sol.Θ x t| * |sol.vx x t|) by
            rw [h4]; ring]
        have hy : 2 * |sol.Θ x t| * ((c₃ * sol.maxDensity / M ^ 2) * |sol.Θ x t| * |sol.vx x t|) ≤
            (κ / (32 * c₃)) * |sol.Θ x t| ^ 2 +
            (32 * c₃ / κ) * ((c₃ * sol.maxDensity / M ^ 2) * |sol.Θ x t| * |sol.vx x t|) ^ 2 :=
          young_two_mul_le_th (a := κ / (32 * c₃)) (b := 32 * c₃ / κ)
            (by positivity) (by positivity)
            (by have := hκ.ne'; have := hc₃_pos.ne'; field_simp)
        have hsq_b : (32 * c₃ / κ) *
            ((c₃ * sol.maxDensity / M ^ 2) * |sol.Θ x t| * |sol.vx x t|) ^ 2 ≤
            (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
              (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2 := by
          have heq : (32 * c₃ / κ) *
              ((c₃ * sol.maxDensity / M ^ 2) * |sol.Θ x t| * |sol.vx x t|) ^ 2 =
              ((32 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * sol.vx x t ^ 2) *
                sol.Θ x t ^ 2 := by
            rw [mul_pow, mul_pow, sq_abs, sq_abs]; ring
          rw [heq]
          have hcoeff_nonneg :
              0 ≤ (32 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * sol.vx x t ^ 2 :=
            mul_nonneg (div_nonneg
              (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hc₃_pos.le 3))
                (sq_nonneg _))
              (mul_nonneg hκ.le hM4_nonneg)) (sq_nonneg _)
          have h1 := mul_le_mul_of_nonneg_left hΘ_sup hcoeff_nonneg
          linarith [show ((32 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * sol.vx x t ^ 2) *
              (2 * ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) =
              (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
                (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2 by ring]
        rw [sq_abs] at hy
        linarith
      have hη_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.ηx x t ≠ 0 :=
        fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'
      have hint2 := intervalIntegral.integral_mono_on (by norm_num)
        (intIccTh (by norm_num) ((continuousOn_const (c := -2 / M ^ 2)).mul
          (((sol.ρ₀_cont.mul ((sliceTh sol.Θ_cont ht.1).pow 2))).mul
            ((sliceTh sol.vx_cont ht.1).div (sliceTh sol.ηx_cont ht.1) hη_ne))))
        (intIccTh (by norm_num)
          (((continuousOn_const (c := κ / (32 * c₃))).mul ((sliceTh sol.Θ_cont ht.1).pow 2)).add
            ((continuousOn_const (c := (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
              (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2))).mul
              ((sliceTh sol.vx_cont ht.1).pow 2)))) hpt2
      dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply] at hint2
      rw [intervalIntegral.integral_const_mul] at hint2
      have hsplit2 : ∫ x in (-1 : ℝ)..1,
          ((κ / (32 * c₃)) * sol.Θ x t ^ 2 +
            (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
              (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * sol.vx x t ^ 2) =
          (κ / (32 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.Θ x t ^ 2) +
          (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
            (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) := by
        have hadd := intervalIntegral.integral_add
          (intIccTh (by norm_num) ((continuousOn_const (c := κ / (32 * c₃))).mul
            ((sliceTh sol.Θ_cont ht.1).pow 2)))
          (intIccTh (by norm_num) ((continuousOn_const (c := (64 * c₃ ^ 3 * sol.maxDensity ^ 2 /
            (κ * M ^ 4)) * (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2))).mul
            ((sliceTh sol.vx_cont ht.1).pow 2)))
        dsimp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply] at hadd
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hdp := dirichlet_poincare_Icc (fun _ hx ↦ sol.hasDerivAt_Θ_x ht.1 hx)
        (sliceTh sol.Θx_cont ht.1) (sol.Θ_bc_left ht.1)
      have hdp_mul := mul_le_mul_of_nonneg_left hdp (by positivity : 0 ≤ κ / (32 * c₃))
      have hq32 : (κ / (32 * c₃)) * (4 * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) =
          (κ / (8 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 := by
        have := hc₃_pos.ne'; field_simp; ring
      have hM4_nonneg : 0 ≤ M ^ 4 := by
        have : M ^ 4 = (M ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      have h64_le : 64 * c₃ ^ 3 * sol.maxDensity ^ 2 / κ ≤ c₈ :=
        show 64 * c₃ ^ 3 * sol.maxDensity ^ 2 / κ ≤ _ from le_max_right _ _
      have h64_mul := mul_le_mul_of_nonneg_right h64_le
        (mul_nonneg (div_nonneg zero_le_one hM4_nonneg)
          (mul_nonneg hvx_int_nonneg hΘx_int_nonneg))
      dsimp only [c₈] at h64_mul ⊢
      linarith [show (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) *
          (∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) =
          (64 * c₃ ^ 3 * sol.maxDensity ^ 2 / κ) *
            ((1 / M ^ 4) * ((∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
              (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2))) by ring,
        show (sol.tempSourceConst μ κ / M ^ 4) * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
          (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) =
          sol.tempSourceConst μ κ * ((1 / M ^ 4) * ((∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2) *
            (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2))) by ring]
    have hdp_ρ : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 ≤
        (4 * sol.maxDensity) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 := by
      have h1 : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 ≤
          sol.maxDensity * ∫ x in (-1 : ℝ)..1, sol.Θ x t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by norm_num)
          (intIccTh (by norm_num) (sol.ρ₀_cont.mul ((sliceTh sol.Θ_cont ht.1).pow 2)))
          (intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh sol.Θ_cont ht.1).pow 2)))
          (fun _ hx ↦ mul_le_mul_of_nonneg_right (sol.le_maxDensity hx) (sq_nonneg _))
      have hdp := dirichlet_poincare_Icc (fun _ hx ↦ sol.hasDerivAt_Θ_x ht.1 hx)
        (sliceTh sol.Θx_cont ht.1) (sol.Θ_bc_left ht.1)
      have h2 := mul_le_mul_of_nonneg_left hdp sol.maxDensity_pos.le
      linarith
    have h_Θ : sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) ≤
        (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 := by
      have hΘ_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_left _ _ :
          sol.tempDecayRate μ κ ≤ κ / (16 * sol.nsfJacobianBound μ * sol.maxDensity))
        hΘ_nonneg
      have hrate : 0 ≤ κ / (16 * c₃ * sol.maxDensity) :=
        div_nonneg hκ.le (mul_nonneg (mul_nonneg (by norm_num) hc₃_pos.le) sol.maxDensity_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hdp_ρ hrate
      have h3 : (κ / (16 * c₃ * sol.maxDensity)) *
          ((4 * sol.maxDensity) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) =
          (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 := by
        have := hc₃_pos.ne'; have := sol.maxDensity_pos.ne'; field_simp; ring
      dsimp only [c₃] at h2 h3
      dsimp only [tempDecayRate]
      linarith
    have h_Θx : sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) ≤
        (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hΘx_int_nonneg
    set I_x := ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2
    have hdiss_neg : -2 * κ * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 / sol.ηx x t ≤
        -(κ / c₃ * I_x) := by
      linarith [hdiss, show -2 * κ * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 / sol.ηx x t =
        -(2 * κ * ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2 / sol.ηx x t) by ring]
    have hq_κ_int : (κ / (8 * c₃)) * I_x + (κ / (8 * c₃)) * I_x +
        (κ / (4 * c₃)) * I_x + (κ / (4 * c₃)) * I_x + (κ / (4 * c₃)) * I_x =
        (κ / c₃) * I_x := by
      have := hc₃_pos.ne'; field_simp; ring
    dsimp only [c₈] at hterm1 hterm2
    linarith [show 0 ≤ (κ / (4 * c₃)) * I_x by positivity]

/-- **Temperature $\Theta$ $L^2$ Grönwall estimate**: under
`AprioriTempBound T`, for all $t \in [0, T]$,
$$e^{c_7 t}\int_{-1}^1 \rho_0 \Theta(t)^2\,dx
  + c_7 \int_0^t e^{c_7 s}\int_{-1}^1 \Theta_x(s)^2\,dx\,ds$$
$$\le \int_{-1}^1 \rho_0 \Theta_0^2\,dx + c_8 \int_0^t e^{c_7 s}\|v_x(s)\|_{L^2}^4\,ds +
\frac{c_8}{M^4}\int_0^t e^{c_7 s}\|v_x(s)\|_{L^2}^2 \|\Theta_x(s)\|_{L^2}^2\,ds.$$ -/
theorem theta_l2_gronwall (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₇ := sol.tempDecayRate μ κ
    let c₈ := sol.tempSourceConst μ κ
    Real.exp (c₇ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
      c₇ * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 ≤
    sol.initialThermalSqEnergy +
      c₈ * (∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) +
      (c₈ / M ^ 4) * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) := by
  intro c₇ c₈
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (sol.vx_cont.pow 2)
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (sol.Θx_cont.pow 2)
  let W : ℝ → ℝ := fun s ↦ Real.exp (c₇ * s)
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (c₇ * W s) (Set.Ici 0) s := by
    intro s _
    simpa [W, mul_comm] using (((hasDerivAt_id s).const_mul c₇).exp).hasDerivWithinAt
  have hE_deriv : ∀ s ≥ 0,
      HasDerivWithinAt (fun r' ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x r' ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x s * sol.Θt x s)) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_th_Icc
      (G := fun x r' ↦ ρ₀ x * sol.Θ x r' ^ 2)
      (Gt := fun x r' ↦ 2 * (ρ₀ x * (sol.Θ x r' * sol.Θt x r')))
      (hρ_prod.mul (sol.Θ_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.Θ_cont.mul sol.Θt_cont)))
      (fun x hx r' hr' ↦ by
        convert ((sol.hasDerivWithinAt_Θ_t hx hr').pow 2).const_mul (ρ₀ x) using 1
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  let D : ℝ → ℝ := fun s ↦ c₇ * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2
  let F : ℝ → ℝ := fun s ↦ c₈ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2 +
    (c₈ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))
  have hD_cont : ContinuousOn D (Set.Ici 0) := continuousOn_const.mul hΘx2_cont
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    (continuousOn_const.mul (hvx2_cont.pow 2)).add
      (continuousOn_const.mul (hvx2_cont.mul hΘx2_cont))
  have hgron := antitone_gronwall_th
    (E := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2)
    (E' := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x s * sol.Θt x s))
    (r := fun _ ↦ c₇) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ht
  · have hW0 : W 0 = 1 := by simp [W]
    have hE0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x 0 ^ 2) = sol.initialThermalSqEnergy := by
      dsimp only [initialThermalSqEnergy]
      apply intervalIntegral.integral_congr; intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only; rw [sol.Θ_init hx]
    rw [hW0, one_mul, hE0] at hgron
    have hD_int : ∫ s in (0 : ℝ)..t, W s * D s =
        c₇ * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro s _; dsimp only [W, D]; ring
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hF1_int : IntervalIntegrable
        (fun s ↦ W s * (c₈ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2)) volume 0 t :=
      intIccTh ht.1 ((hW_cont.mul (continuousOn_const.mul (hvx2_cont.pow 2))).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hF2_int : IntervalIntegrable
        (fun s ↦ W s * ((c₈ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))))
        volume 0 t :=
      intIccTh ht.1 ((hW_cont.mul (continuousOn_const.mul (hvx2_cont.mul hΘx2_cont))).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hF_split : ∫ s in (0 : ℝ)..t, W s * F s =
        c₈ * (∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) +
        (c₈ / M ^ 4) * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) := by
      have heq : (fun s ↦ W s * F s) = fun s ↦
          W s * (c₈ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) +
          W s * ((c₈ / M ^ 4) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))) := by
        ext s; dsimp only [F]; ring
      rw [heq, intervalIntegral.integral_add hF1_int hF2_int,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
    rw [hD_int, hF_split] at hgron
    dsimp only [W] at hgron
    linarith
  · intro s hs
    have hdiff := (sol.theta_l2_diff_ineq hμ hκ hap hs).2
    dsimp only [D, F, c₇, c₈]
    linarith

/-! ### 2. Temperature Rate $\Theta_t$ $L^2$ Estimates (`\label{nsf:016}`–`\label{nsf:019}`) -/

/-- Temperature-rate source constant $c_9 > 0$, independent of $M$. -/
@[expose] def thetatSourceConst (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀) (μ κ : ℝ) : ℝ :=
  max (max (4 * sol.nsfJacobianBound μ ^ 5 * κ)
        (max (320 * sol.nsfJacobianBound μ ^ 3 * μ ^ 2 / κ)
          (80 * sol.nsfJacobianBound μ ^ 5 * μ ^ 2 / κ)))
    (max (80 * sol.nsfJacobianBound μ ^ 3 * sol.maxDensity / κ)
      (max (160 * sol.nsfJacobianBound μ ^ 3 * sol.maxDensity ^ 2 / κ)
        (160 * sol.nsfJacobianBound μ ^ 5 * sol.maxDensity ^ 2 / κ)))

theorem thetatSourceConst_pos (hμ : 0 < μ) (hκ : 0 < κ) :
    0 < sol.thetatSourceConst μ κ := by
  dsimp only [thetatSourceConst]
  have hc₃ := sol.nsfJacobianBound_pos hμ
  exact lt_of_lt_of_le (by positivity) ((le_max_left _ _).trans (le_max_left _ _))

private lemma thetat_l2_pointwise_bound (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    let c₃ : ℝ := sol.nsfJacobianBound μ
    let c₉ : ℝ := sol.thetatSourceConst μ κ
    let V : ℝ := sol.vxSupBound μ M t
    let X : ℝ := ∫ y in (-1 : ℝ)..1, sol.Θx y t ^ 2
    let F_Θt : ℝ :=
      κ * (sol.Θxt x t / sol.ηx x t) - κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2)
    let G_Θt : ℝ :=
      ρ₀ x * sol.Θtt x t -
      μ * (2 * sol.vx x t * sol.vxt x t / sol.ηx x t - sol.vx x t ^ 3 / sol.ηx x t ^ 2) +
      (1 / M ^ 2) * (ρ₀ x * sol.Θt x t * sol.vx x t / sol.ηx x t +
        ρ₀ x * sol.Θ x t * sol.vxt x t / sol.ηx x t -
        ρ₀ x * sol.Θ x t * sol.vx x t ^ 2 / sol.ηx x t ^ 2)
    let R_Θt : ℝ :=
      c₉ * (V * sol.Θx x t ^ 2 + V * sol.vxt x t ^ 2 + V ^ 2 * sol.vx x t ^ 2) +
      (c₉ / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2) +
        X * (sol.vxt x t ^ 2 + V * sol.vx x t ^ 2))
    2 * (ρ₀ x * (sol.Θt x t * sol.Θtt x t)) + (κ / c₃) * sol.Θxt x t ^ 2 -
      (2 * (sol.Θt x t * G_Θt) + 2 * (sol.Θxt x t * F_Θt)) ≤
    (5 * (κ / (80 * c₃))) * sol.Θt x t ^ 2 + (κ / (4 * c₃)) * sol.Θxt x t ^ 2 + R_Θt := by
  intro c₃ c₉ V X F_Θt G_Θt R_Θt
  have hc₃_pos : 0 < c₃ := sol.nsfJacobianBound_pos hμ
  have hc₉_pos : 0 < c₉ := sol.thetatSourceConst_pos hμ hκ
  have hV_nonneg : 0 ≤ V := sol.vxSupBound_nonneg hμ t
  have hX_nonneg : 0 ≤ X := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
  obtain ⟨_, _, hinv_lo, hinv_hi⟩ := sol.jacobian_bounds_of_apriori hμ hκ hap hx ht
  have hη_pos := sol.ηx_pos hx ht.1
  have hvx_bd := sol.vx_sq_le_vxSupBound hμ hκ hap hx ht
  have hρ_le := sol.le_maxDensity hx
  have hρ_nonneg := (sol.ρ₀_pos hx).le
  have hΘ_sup := dirichlet_sup_sq_le_two_mul_integral_deriv_sq
    (fun _ hy ↦ sol.hasDerivAt_Θ_x ht.1 hy) (sliceTh sol.Θx_cont ht.1)
    (sol.Θ_bc_left ht.1) hx
  have hM4_nonneg : 0 ≤ M ^ 4 := by
    have : M ^ 4 = (M ^ 2) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have h80_M4_nn : 0 ≤ 80 * c₃ / (κ * M ^ 4) :=
    div_nonneg (by positivity) (mul_nonneg hκ.le hM4_nonneg)
  have hinv2 : ((sol.ηx x t)⁻¹) ^ 2 ≤ c₃ ^ 2 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_hi 2
  have hinv4 : ((sol.ηx x t)⁻¹) ^ 4 ≤ c₃ ^ 4 :=
    pow_le_pow_left₀ (inv_nonneg.mpr hη_pos.le) hinv_hi 4
  have hdiss : (κ / c₃) * sol.Θxt x t ^ 2 ≤ 2 * κ * (sol.Θxt x t ^ 2 / sol.ηx x t) := by
    have h1 := mul_le_mul_of_nonneg_right hinv_lo (sq_nonneg (sol.Θxt x t))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * κ)
    have hl : 2 * κ * ((1 / (2 * c₃)) * sol.Θxt x t ^ 2) = (κ / c₃) * sol.Θxt x t ^ 2 := by
      have := hc₃_pos.ne'; field_simp
    have hr : 2 * κ * ((sol.ηx x t)⁻¹ * sol.Θxt x t ^ 2) =
        2 * κ * (sol.Θxt x t ^ 2 / sol.ηx x t) := by rw [div_eq_mul_inv]; ring
    dsimp only [c₃] at hl
    linarith
  have hy_Θt : ∀ B : ℝ, 2 * B * sol.Θt x t ≤
      (κ / (80 * c₃)) * sol.Θt x t ^ 2 + (80 * c₃ / κ) * B ^ 2 := fun B ↦
    young_two_mul_le_th (a := κ / (80 * c₃)) (b := 80 * c₃ / κ)
      (X := sol.Θt x t) (Y := B)
      (by positivity) (by positivity)
      (by have := hκ.ne'; have := hc₃_pos.ne'; field_simp)
      |>.trans_eq' (by ring)
  have ht1' : 2 * κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2) * sol.Θxt x t ≤
      (κ / (4 * c₃)) * sol.Θxt x t ^ 2 + (4 * c₃ ^ 5 * κ) * V * sol.Θx x t ^ 2 := by
    have hq : 2 * (κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2)) * sol.Θxt x t ≤
        (4 * c₃ / κ) * (κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2)) ^ 2 +
        (κ / (4 * c₃)) * sol.Θxt x t ^ 2 :=
      young_two_mul_le_th (a := 4 * c₃ / κ) (b := κ / (4 * c₃))
        (by positivity) (by positivity)
        (by have := hκ.ne'; have := hc₃_pos.ne'; field_simp)
    have heq : (4 * c₃ / κ) * (κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2)) ^ 2 =
        (4 * c₃ * κ) * (((sol.ηx x t)⁻¹) ^ 4 * sol.vx x t ^ 2) * sol.Θx x t ^ 2 := by
      have := hκ.ne'; rw [div_eq_mul_inv]; field_simp
    rw [heq] at hq
    have h1 : ((sol.ηx x t)⁻¹) ^ 4 * sol.vx x t ^ 2 ≤ c₃ ^ 4 * V :=
      mul_le_mul hinv4 hvx_bd (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 4 * c₃ * κ)
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (sol.Θx x t))
    linarith [show 2 * (κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2)) * sol.Θxt x t =
        2 * κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2) * sol.Θxt x t by ring,
      show (4 * c₃ * κ) * (c₃ ^ 4 * V) * sol.Θx x t ^ 2 =
        (4 * c₃ ^ 5 * κ) * V * sol.Θx x t ^ 2 by ring]
  have ht2' : 2 * (2 * μ * sol.vx x t * sol.vxt x t / sol.ηx x t) * sol.Θt x t ≤
      (κ / (80 * c₃)) * sol.Θt x t ^ 2 + (320 * c₃ ^ 3 * μ ^ 2 / κ) * V * sol.vxt x t ^ 2 := by
    have hq := hy_Θt (2 * μ * sol.vx x t * sol.vxt x t / sol.ηx x t)
    have heq : (80 * c₃ / κ) * (2 * μ * sol.vx x t * sol.vxt x t / sol.ηx x t) ^ 2 =
        (320 * c₃ * μ ^ 2 / κ) * (((sol.ηx x t)⁻¹) ^ 2 * sol.vx x t ^ 2) * sol.vxt x t ^ 2 := by
      rw [div_eq_mul_inv]; ring
    rw [heq] at hq
    have h1 : ((sol.ηx x t)⁻¹) ^ 2 * sol.vx x t ^ 2 ≤ c₃ ^ 2 * V :=
      mul_le_mul hinv2 hvx_bd (sq_nonneg _) (sq_nonneg _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 320 * c₃ * μ ^ 2 / κ)
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (sol.vxt x t))
    linarith [show (320 * c₃ * μ ^ 2 / κ) * (c₃ ^ 2 * V) * sol.vxt x t ^ 2 =
        (320 * c₃ ^ 3 * μ ^ 2 / κ) * V * sol.vxt x t ^ 2 by ring]
  have ht3' : 2 * (-μ * (sol.vx x t ^ 3 / sol.ηx x t ^ 2)) * sol.Θt x t ≤
      (κ / (80 * c₃)) * sol.Θt x t ^ 2 +
        (80 * c₃ ^ 5 * μ ^ 2 / κ) * V ^ 2 * sol.vx x t ^ 2 := by
    have hq := hy_Θt (-μ * (sol.vx x t ^ 3 / sol.ηx x t ^ 2))
    have heq : (80 * c₃ / κ) * (-μ * (sol.vx x t ^ 3 / sol.ηx x t ^ 2)) ^ 2 =
        (80 * c₃ * μ ^ 2 / κ) * (((sol.ηx x t)⁻¹) ^ 4 * (sol.vx x t ^ 2) ^ 2) *
          sol.vx x t ^ 2 := by
      rw [div_eq_mul_inv]; ring
    rw [heq] at hq
    have hvx4 : (sol.vx x t ^ 2) ^ 2 ≤ V ^ 2 := pow_le_pow_left₀ (sq_nonneg _) hvx_bd 2
    have h1 : ((sol.ηx x t)⁻¹) ^ 4 * (sol.vx x t ^ 2) ^ 2 ≤ c₃ ^ 4 * V ^ 2 :=
      mul_le_mul hinv4 hvx4 (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 80 * c₃ * μ ^ 2 / κ)
    have h3 := mul_le_mul_of_nonneg_right h2 (sq_nonneg (sol.vx x t))
    linarith [show (80 * c₃ * μ ^ 2 / κ) * (c₃ ^ 4 * V ^ 2) * sol.vx x t ^ 2 =
        (80 * c₃ ^ 5 * μ ^ 2 / κ) * V ^ 2 * sol.vx x t ^ 2 by ring]
  have ht4 : 2 * (-(1 / M ^ 2) * (ρ₀ x * sol.Θt x t * sol.vx x t / sol.ηx x t)) * sol.Θt x t ≤
      (κ / (80 * c₃)) * sol.Θt x t ^ 2 +
      (80 * c₃ ^ 3 * sol.maxDensity / (κ * M ^ 4)) * V * (ρ₀ x * sol.Θt x t ^ 2) := by
    have hq := hy_Θt (-(1 / M ^ 2) * (ρ₀ x * sol.Θt x t * sol.vx x t / sol.ηx x t))
    have heq : (80 * c₃ / κ) *
        (-(1 / M ^ 2) * (ρ₀ x * sol.Θt x t * sol.vx x t / sol.ηx x t)) ^ 2 =
        ((80 * c₃ / (κ * M ^ 4)) * (ρ₀ x * sol.Θt x t ^ 2)) *
          (ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2 * sol.vx x t ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [heq] at hq
    have h1 : ρ₀ x * ((sol.ηx x t)⁻¹) ^ 2 * sol.vx x t ^ 2 ≤
        sol.maxDensity * c₃ ^ 2 * V :=
      mul_le_mul (mul_le_mul hρ_le hinv2 (sq_nonneg _) sol.maxDensity_pos.le)
        hvx_bd (sq_nonneg _) (by have := sol.maxDensity_pos; positivity)
    have h2 := mul_le_mul_of_nonneg_left h1
      (mul_nonneg h80_M4_nn (mul_nonneg hρ_nonneg (sq_nonneg (sol.Θt x t))))
    linarith [show ((80 * c₃ / (κ * M ^ 4)) * (ρ₀ x * sol.Θt x t ^ 2)) *
        (sol.maxDensity * c₃ ^ 2 * V) =
        (80 * c₃ ^ 3 * sol.maxDensity / (κ * M ^ 4)) * V * (ρ₀ x * sol.Θt x t ^ 2) by ring]
  have ht5 : 2 * (-(1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vxt x t / sol.ηx x t)) * sol.Θt x t ≤
      (κ / (80 * c₃)) * sol.Θt x t ^ 2 +
      (160 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * sol.vxt x t ^ 2 := by
    have hq := hy_Θt (-(1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vxt x t / sol.ηx x t))
    have heq : (80 * c₃ / κ) *
        (-(1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vxt x t / sol.ηx x t)) ^ 2 =
        ((80 * c₃ / (κ * M ^ 4)) * sol.vxt x t ^ 2) *
          (ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 2 * sol.Θ x t ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [heq] at hq
    have hρ2 : ρ₀ x ^ 2 ≤ sol.maxDensity ^ 2 := pow_le_pow_left₀ hρ_nonneg hρ_le 2
    have h1 : ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 2 * sol.Θ x t ^ 2 ≤
        (sol.maxDensity ^ 2 * c₃ ^ 2) * (2 * X) :=
      mul_le_mul (mul_le_mul hρ2 hinv2 (sq_nonneg _) (sq_nonneg _))
        hΘ_sup (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h80_M4_nn (sq_nonneg (sol.vxt x t)))
    linarith [show ((80 * c₃ / (κ * M ^ 4)) * sol.vxt x t ^ 2) *
        ((sol.maxDensity ^ 2 * c₃ ^ 2) * (2 * X)) =
        (160 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * sol.vxt x t ^ 2 by ring]
  have ht6 : 2 * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t ^ 2 / sol.ηx x t ^ 2)) *
      sol.Θt x t ≤
      (κ / (80 * c₃)) * sol.Θt x t ^ 2 +
      (160 * c₃ ^ 5 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * V * sol.vx x t ^ 2 := by
    have hq := hy_Θt ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t ^ 2 / sol.ηx x t ^ 2))
    have heq : (80 * c₃ / κ) *
        ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t ^ 2 / sol.ηx x t ^ 2)) ^ 2 =
        ((80 * c₃ / (κ * M ^ 4)) * sol.vx x t ^ 2) *
          (ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 4 * sol.Θ x t ^ 2 * sol.vx x t ^ 2) := by
      rw [div_eq_mul_inv]; ring
    rw [heq] at hq
    have hρ2 : ρ₀ x ^ 2 ≤ sol.maxDensity ^ 2 := pow_le_pow_left₀ hρ_nonneg hρ_le 2
    have h1 : ρ₀ x ^ 2 * ((sol.ηx x t)⁻¹) ^ 4 * sol.Θ x t ^ 2 * sol.vx x t ^ 2 ≤
        (sol.maxDensity ^ 2 * c₃ ^ 4) * (2 * X) * V :=
      mul_le_mul (mul_le_mul
        (mul_le_mul hρ2 hinv4 (pow_nonneg (inv_nonneg.mpr hη_pos.le) 4) (sq_nonneg _))
        hΘ_sup (sq_nonneg _) (by positivity)) hvx_bd (sq_nonneg _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg h80_M4_nn (sq_nonneg (sol.vx x t)))
    linarith [show ((80 * c₃ / (κ * M ^ 4)) * sol.vx x t ^ 2) *
        ((sol.maxDensity ^ 2 * c₃ ^ 4) * (2 * X) * V) =
        (160 * c₃ ^ 5 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * V * sol.vx x t ^ 2 by ring]
  have hc_1 : (4 * c₃ ^ 5 * κ) * V * sol.Θx x t ^ 2 ≤ c₉ * (V * sol.Θx x t ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _) : 4 * c₃ ^ 5 * κ ≤ c₉)
      (mul_nonneg hV_nonneg (sq_nonneg (sol.Θx x t)))
    linarith [show (4 * c₃ ^ 5 * κ) * V * sol.Θx x t ^ 2 =
        (4 * c₃ ^ 5 * κ) * (V * sol.Θx x t ^ 2) by ring]
  have hc_2 : (320 * c₃ ^ 3 * μ ^ 2 / κ) * V * sol.vxt x t ^ 2 ≤
      c₉ * (V * sol.vxt x t ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_left _ _) :
        320 * c₃ ^ 3 * μ ^ 2 / κ ≤ c₉)
      (mul_nonneg hV_nonneg (sq_nonneg (sol.vxt x t)))
    linarith [show (320 * c₃ ^ 3 * μ ^ 2 / κ) * V * sol.vxt x t ^ 2 =
        (320 * c₃ ^ 3 * μ ^ 2 / κ) * (V * sol.vxt x t ^ 2) by ring]
  have hc_3 : (80 * c₃ ^ 5 * μ ^ 2 / κ) * V ^ 2 * sol.vx x t ^ 2 ≤
      c₉ * (V ^ 2 * sol.vx x t ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _) :
        80 * c₃ ^ 5 * μ ^ 2 / κ ≤ c₉)
      (mul_nonneg (sq_nonneg V) (sq_nonneg (sol.vx x t)))
    linarith [show (80 * c₃ ^ 5 * μ ^ 2 / κ) * V ^ 2 * sol.vx x t ^ 2 =
        (80 * c₃ ^ 5 * μ ^ 2 / κ) * (V ^ 2 * sol.vx x t ^ 2) by ring]
  have hc_4 : (80 * c₃ ^ 3 * sol.maxDensity / (κ * M ^ 4)) * V * (ρ₀ x * sol.Θt x t ^ 2) ≤
      (c₉ / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_right _ _) :
        80 * c₃ ^ 3 * sol.maxDensity / κ ≤ c₉)
      (mul_nonneg (by positivity : 0 ≤ 1 / M ^ 4)
        (mul_nonneg hV_nonneg (mul_nonneg hρ_nonneg (sq_nonneg (sol.Θt x t)))))
    linarith [show (80 * c₃ ^ 3 * sol.maxDensity / (κ * M ^ 4)) * V * (ρ₀ x * sol.Θt x t ^ 2) =
        (80 * c₃ ^ 3 * sol.maxDensity / κ) *
          ((1 / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2))) by ring,
      show (c₉ / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2)) =
        c₉ * ((1 / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2))) by ring]
  have hc_5 : (160 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * sol.vxt x t ^ 2 ≤
      (c₉ / M ^ 4) * (X * sol.vxt x t ^ 2) := by
    have h := mul_le_mul_of_nonneg_right
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
        160 * c₃ ^ 3 * sol.maxDensity ^ 2 / κ ≤ c₉)
      (mul_nonneg (by positivity : 0 ≤ 1 / M ^ 4)
        (mul_nonneg hX_nonneg (sq_nonneg (sol.vxt x t))))
    linarith [show (160 * c₃ ^ 3 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * sol.vxt x t ^ 2 =
        (160 * c₃ ^ 3 * sol.maxDensity ^ 2 / κ) * ((1 / M ^ 4) * (X * sol.vxt x t ^ 2)) by ring,
      show (c₉ / M ^ 4) * (X * sol.vxt x t ^ 2) =
        c₉ * ((1 / M ^ 4) * (X * sol.vxt x t ^ 2)) by ring]
  have hc_6 : (160 * c₃ ^ 5 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * V * sol.vx x t ^ 2 ≤
      (c₉ / M ^ 4) * (X * (V * sol.vx x t ^ 2)) := by
    have h := mul_le_mul_of_nonneg_right
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _) :
        160 * c₃ ^ 5 * sol.maxDensity ^ 2 / κ ≤ c₉)
      (mul_nonneg (by positivity : 0 ≤ 1 / M ^ 4)
        (mul_nonneg hX_nonneg (mul_nonneg hV_nonneg (sq_nonneg (sol.vx x t)))))
    linarith [show (160 * c₃ ^ 5 * sol.maxDensity ^ 2 / (κ * M ^ 4)) * X * V * sol.vx x t ^ 2 =
        (160 * c₃ ^ 5 * sol.maxDensity ^ 2 / κ) *
          ((1 / M ^ 4) * (X * (V * sol.vx x t ^ 2))) by ring,
      show (c₉ / M ^ 4) * (X * (V * sol.vx x t ^ 2)) =
        c₉ * ((1 / M ^ 4) * (X * (V * sol.vx x t ^ 2))) by ring]
  have halg : 2 * (ρ₀ x * (sol.Θt x t * sol.Θtt x t)) + (κ / c₃) * sol.Θxt x t ^ 2 -
      (2 * (sol.Θt x t * G_Θt) + 2 * (sol.Θxt x t * F_Θt)) =
      -(2 * κ * (sol.Θxt x t ^ 2 / sol.ηx x t) - (κ / c₃) * sol.Θxt x t ^ 2) +
      2 * (2 * μ * sol.vx x t * sol.vxt x t / sol.ηx x t) * sol.Θt x t +
      2 * (-μ * (sol.vx x t ^ 3 / sol.ηx x t ^ 2)) * sol.Θt x t +
      2 * (-(1 / M ^ 2) * (ρ₀ x * sol.Θt x t * sol.vx x t / sol.ηx x t)) * sol.Θt x t +
      2 * (-(1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vxt x t / sol.ηx x t)) * sol.Θt x t +
      2 * ((1 / M ^ 2) * (ρ₀ x * sol.Θ x t * sol.vx x t ^ 2 / sol.ηx x t ^ 2)) * sol.Θt x t +
      2 * κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2) * sol.Θxt x t := by
    dsimp only [G_Θt, F_Θt]; ring
  have hR_exp : R_Θt =
      c₉ * (V * sol.Θx x t ^ 2) + c₉ * (V * sol.vxt x t ^ 2) + c₉ * (V ^ 2 * sol.vx x t ^ 2) +
      (c₉ / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2)) +
      (c₉ / M ^ 4) * (X * sol.vxt x t ^ 2) +
      (c₉ / M ^ 4) * (X * (V * sol.vx x t ^ 2)) := by
    dsimp only [R_Θt]; ring
  have hdiss_neg : -(2 * κ * (sol.Θxt x t ^ 2 / sol.ηx x t) - (κ / c₃) * sol.Θxt x t ^ 2) ≤ 0 := by
    linarith
  linarith [show 5 * (κ / (80 * c₃)) * sol.Θt x t ^ 2 =
      5 * ((κ / (80 * c₃)) * sol.Θt x t ^ 2) by ring]

/-- **Temperature time derivative $\Theta_t$ $L^2$ differential inequality
(`\label{nsf:016}`–`\label{nsf:018}`)**: under `AprioriTempBound T`, for all $t \in [0, T]$,
$$\frac{d}{dt}\int_{-1}^1 \rho_0 \Theta_t^2\,dx + c_7 \int_{-1}^1 \rho_0 \Theta_t^2\,dx +
c_7 \int_{-1}^1 \Theta_{xt}^2\,dx \le
c_9 \bigl(\text{vxSupBound}(t)\|\Theta_x\|_{L^2}^2 + \text{vxSupBound}(t)\|v_{xt}\|_{L^2}^2 +
\text{vxSupBound}(t)^2\|v_x\|_{L^2}^2\bigr)$$
$$+ \frac{c_9}{M^4}\Bigl(\text{vxSupBound}(t)\int_{-1}^1 \rho_0 \Theta_t^2\,dx +
\|\Theta_x\|_{L^2}^2 \bigl(\|v_{xt}\|_{L^2}^2 +
\mathrm{vxSupBound}(t)\|v_x\|_{L^2}^2\bigr)\Bigr).$$ -/
theorem thetat_l2_diff_ineq (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2)
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x t * sol.Θtt x t)) (Set.Ici 0) t ∧
    (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x t * sol.Θtt x t)) +
      sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
      sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2) ≤
    sol.thetatSourceConst μ κ *
        (sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
          sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
          sol.vxSupBound μ M t ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) +
      (sol.thetatSourceConst μ κ / M ^ 4) *
        (sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) *
            ((∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
              sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2))) := by
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  refine ⟨?_, ?_⟩
  · convert hasDerivWithinAt_th_Icc
      (G := fun x s ↦ ρ₀ x * sol.Θt x s ^ 2)
      (Gt := fun x s ↦ 2 * (ρ₀ x * (sol.Θt x s * sol.Θtt x s)))
      (hρ_prod.mul (sol.Θt_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.Θt_cont.mul sol.Θtt_cont)))
      (fun x hx s hs ↦ by
        convert ((sol.hasDerivWithinAt_Θt_t hx hs).pow 2).const_mul (ρ₀ x) using 1
        ring) ht.1 using 1
    rw [intervalIntegral.integral_const_mul]
  · let c₃ : ℝ := sol.nsfJacobianBound μ
    let c₉ : ℝ := sol.thetatSourceConst μ κ
    let V : ℝ := sol.vxSupBound μ M t
    let X : ℝ := ∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2
    have hc₃_pos : 0 < c₃ := sol.nsfJacobianBound_pos hμ
    have hc₉_pos : 0 < c₉ := sol.thetatSourceConst_pos hμ hκ
    have hV_nonneg : 0 ≤ V := sol.vxSupBound_nonneg hμ t
    have hX_nonneg : 0 ≤ X := intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    let F_Θt : ℝ → ℝ := fun x ↦
      κ * (sol.Θxt x t / sol.ηx x t) - κ * (sol.Θx x t * sol.vx x t / sol.ηx x t ^ 2)
    let G_Θt : ℝ → ℝ := fun x ↦
      ρ₀ x * sol.Θtt x t -
      μ * (2 * sol.vx x t * sol.vxt x t / sol.ηx x t - sol.vx x t ^ 3 / sol.ηx x t ^ 2) +
      (1 / M ^ 2) * (ρ₀ x * sol.Θt x t * sol.vx x t / sol.ηx x t +
        ρ₀ x * sol.Θ x t * sol.vxt x t / sol.ηx x t -
        ρ₀ x * sol.Θ x t * sol.vx x t ^ 2 / sol.ηx x t ^ 2)
    have hη_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.ηx x t ≠ 0 :=
      fun _ hx ↦ (sol.ηx_pos hx ht.1).ne'
    have hη2_ne : ∀ x ∈ Set.Icc (-1 : ℝ) 1, sol.ηx x t ^ 2 ≠ 0 :=
      fun _ hx ↦ pow_ne_zero 2 (hη_ne _ hx)
    have hF_cont : ContinuousOn F_Θt (Set.Icc (-1) 1) :=
      (continuousOn_const.mul ((sliceTh sol.Θxt_cont ht.1).div
        (sliceTh sol.ηx_cont ht.1) hη_ne)).sub
        (continuousOn_const.mul (((sliceTh sol.Θx_cont ht.1).mul (sliceTh sol.vx_cont ht.1)).div
          ((sliceTh sol.ηx_cont ht.1).pow 2) hη2_ne))
    have hG_cont : ContinuousOn G_Θt (Set.Icc (-1) 1) := by
      dsimp only [G_Θt]
      convert ((sol.ρ₀_cont.mul (sliceTh sol.Θtt_cont ht.1)).sub
        ((continuousOn_const (c := μ)).mul (((continuousOn_const (c := (2 : ℝ))).mul
          ((sliceTh sol.vx_cont ht.1).mul (sliceTh sol.vxt_cont ht.1))).div
            (sliceTh sol.ηx_cont ht.1) hη_ne |>.sub
          (((sliceTh sol.vx_cont ht.1).pow 3).div
            ((sliceTh sol.ηx_cont ht.1).pow 2) hη2_ne)))).add
        ((continuousOn_const (c := 1 / M ^ 2)).mul
          ((((sol.ρ₀_cont.mul (sliceTh sol.Θt_cont ht.1)).mul
          (sliceTh sol.vx_cont ht.1)).div (sliceTh sol.ηx_cont ht.1) hη_ne).add
          ((((sol.ρ₀_cont.mul (sliceTh sol.Θ_cont ht.1)).mul (sliceTh sol.vxt_cont ht.1)).div
            (sliceTh sol.ηx_cont ht.1) hη_ne).sub
            (((sol.ρ₀_cont.mul (sliceTh sol.Θ_cont ht.1)).mul
              ((sliceTh sol.vx_cont ht.1).pow 2)).div
              ((sliceTh sol.ηx_cont ht.1).pow 2) hη2_ne)))) using 2
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]; ring
    have hibp : ∫ x in (-1 : ℝ)..1, sol.Θt x t * G_Θt x =
        -∫ x in (-1 : ℝ)..1, sol.Θxt x t * F_Θt x := by
      have hpde_Θt : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt F_Θt (G_Θt x) x := by
        intro x hx
        have hη_prod_ne : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ), sol.ηx p.1 p.2 ≠ 0 :=
          fun p hp ↦ (sol.ηx_pos hp.1 hp.2).ne'
        have hη2_prod_ne : ∀ p ∈ Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ),
            sol.ηx p.1 p.2 ^ 2 ≠ 0 :=
          fun p hp ↦ pow_ne_zero 2 (hη_prod_ne p hp)
        have hFx_c : ∀ s ≥ 0, ContinuousOn
            (fun ξ ↦ ρ₀ ξ * sol.Θt ξ s +
              (1 / M ^ 2) * ρ₀ ξ * sol.Θ ξ s * (sol.vx ξ s / sol.ηx ξ s) -
              μ * (sol.vx ξ s ^ 2 / sol.ηx ξ s)) (Set.Icc (-1) 1) := fun s hs ↦
          ((sol.ρ₀_cont.mul (sliceTh sol.Θt_cont hs)).add
            (((continuousOn_const.mul sol.ρ₀_cont).mul (sliceTh sol.Θ_cont hs)).mul
              ((sliceTh sol.vx_cont hs).div (sliceTh sol.ηx_cont hs)
                fun _ hξ ↦ (sol.ηx_pos hξ hs).ne'))).sub
            (continuousOn_const.mul (((sliceTh sol.vx_cont hs).pow 2).div
              (sliceTh sol.ηx_cont hs) fun _ hξ ↦ (sol.ηx_pos hξ hs).ne'))
        have hFxt_c : ContinuousOn (fun ξ s ↦ ρ₀ ξ * sol.Θtt ξ s -
            μ * (2 * sol.vx ξ s * sol.vxt ξ s / sol.ηx ξ s -
              sol.vx ξ s ^ 3 / sol.ηx ξ s ^ 2) +
            (1 / M ^ 2) * (ρ₀ ξ * sol.Θt ξ s * sol.vx ξ s / sol.ηx ξ s +
              ρ₀ ξ * sol.Θ ξ s * sol.vxt ξ s / sol.ηx ξ s -
              ρ₀ ξ * sol.Θ ξ s * sol.vx ξ s ^ 2 / sol.ηx ξ s ^ 2)).uncurry
            (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) := by
          convert ((hρ_prod.mul sol.Θtt_cont).sub
            ((continuousOn_const (c := μ)).mul
              ((((continuousOn_const (c := (2 : ℝ))).mul sol.vx_cont).mul sol.vxt_cont).div
                sol.ηx_cont hη_prod_ne |>.sub
              ((sol.vx_cont.pow 3).div (sol.ηx_cont.pow 2) hη2_prod_ne)))).add
            ((continuousOn_const (c := 1 / M ^ 2)).mul
              ((((hρ_prod.mul sol.Θt_cont).mul sol.vx_cont).div sol.ηx_cont hη_prod_ne).add
                ((((hρ_prod.mul sol.Θ_cont).mul sol.vxt_cont).div sol.ηx_cont hη_prod_ne).sub
                  (((hρ_prod.mul sol.Θ_cont).mul (sol.vx_cont.pow 2)).div
                    (sol.ηx_cont.pow 2) hη2_prod_ne)))) using 2
          ext ⟨ξ, s⟩
          simp only [Function.uncurry_apply_pair, Pi.add_apply, Pi.sub_apply, Pi.mul_apply,
            Pi.div_apply, Pi.pow_apply]
          ring
        refine hasDerivAt_comm_of_hasDerivWithinAt_Ioo
          (F := fun ξ s ↦ κ * (sol.Θx ξ s / sol.ηx ξ s))
          (Fx := fun ξ s ↦ ρ₀ ξ * sol.Θt ξ s +
            (1 / M ^ 2) * ρ₀ ξ * sol.Θ ξ s * (sol.vx ξ s / sol.ηx ξ s) -
            μ * (sol.vx ξ s ^ 2 / sol.ηx ξ s))
          (Ft := fun ξ s ↦ κ * (sol.Θxt ξ s / sol.ηx ξ s) -
            κ * (sol.Θx ξ s * sol.vx ξ s / sol.ηx ξ s ^ 2))
          (Fxt := fun ξ s ↦ ρ₀ ξ * sol.Θtt ξ s -
            μ * (2 * sol.vx ξ s * sol.vxt ξ s / sol.ηx ξ s -
              sol.vx ξ s ^ 3 / sol.ηx ξ s ^ 2) +
            (1 / M ^ 2) * (ρ₀ ξ * sol.Θt ξ s * sol.vx ξ s / sol.ηx ξ s +
              ρ₀ ξ * sol.Θ ξ s * sol.vxt ξ s / sol.ηx ξ s -
              ρ₀ ξ * sol.Θ ξ s * sol.vx ξ s ^ 2 / sol.ηx ξ s ^ 2))
          hFx_c hFxt_c
          (fun s hs ξ hξ ↦ sol.pde_Θ hξ hs)
          (fun ξ hξ s hs ↦ ?_)
          (fun ξ hξ s hs ↦ ?_) ht.1 hx
        · have hη_s_ne : sol.ηx ξ s ≠ 0 := (sol.ηx_pos hξ hs).ne'
          convert (hasDerivWithinAt_div_Ici (sol.hasDerivWithinAt_Θx_t hξ hs)
            (sol.hasDerivWithinAt_ηx_t hξ hs) hη_s_ne).const_mul κ using 1
          field_simp
        · have hη_s_ne : sol.ηx ξ s ≠ 0 := (sol.ηx_pos hξ hs).ne'
          have hd1 := (sol.hasDerivWithinAt_Θt_t hξ hs).const_mul (ρ₀ ξ)
          have hd_q1 := hasDerivWithinAt_div_Ici (sol.hasDerivWithinAt_vx_t hξ hs)
            (sol.hasDerivWithinAt_ηx_t hξ hs) hη_s_ne
          have hd2 := ((sol.hasDerivWithinAt_Θ_t hξ hs).const_mul ((1 / M ^ 2) * ρ₀ ξ)).mul hd_q1
          have hd3 := (hasDerivWithinAt_div_Ici ((sol.hasDerivWithinAt_vx_t hξ hs).pow 2)
            (sol.hasDerivWithinAt_ηx_t hξ hs) hη_s_ne).const_mul μ
          convert (hd1.add hd2).sub hd3 using 1
          dsimp only [Pi.pow_apply]
          field_simp; ring
      apply integral_mul_deriv_eq_zero_of_Ioo
        (sliceTh sol.Θt_cont ht.1) hF_cont
        (fun _ hx ↦ sol.hasDerivAt_Θt_x ht.1 ⟨hx.1.le, hx.2.le⟩) hpde_Θt
        (sliceTh sol.Θxt_cont ht.1) hG_cont
      · rw [sol.Θt_bc_left ht.1]; ring
      · rw [sol.Θt_bc_right ht.1]; ring
    let R_Θt : ℝ → ℝ := fun x ↦
      c₉ * (V * sol.Θx x t ^ 2 + V * sol.vxt x t ^ 2 + V ^ 2 * sol.vx x t ^ 2) +
      (c₉ / M ^ 4) * (V * (ρ₀ x * sol.Θt x t ^ 2) +
        X * (sol.vxt x t ^ 2 + V * sol.vx x t ^ 2))
    have hpt : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
        2 * (ρ₀ x * (sol.Θt x t * sol.Θtt x t)) + (κ / c₃) * sol.Θxt x t ^ 2 -
          (2 * (sol.Θt x t * G_Θt x) + 2 * (sol.Θxt x t * F_Θt x)) ≤
        (5 * (κ / (80 * c₃))) * sol.Θt x t ^ 2 + (κ / (4 * c₃)) * sol.Θxt x t ^ 2 + R_Θt x :=
      fun _ hx ↦ sol.thetat_l2_pointwise_bound hμ hκ hap ht hx
    have hLHS_cont : ContinuousOn (fun x ↦
        2 * (ρ₀ x * (sol.Θt x t * sol.Θtt x t)) + (κ / c₃) * sol.Θxt x t ^ 2 -
          (2 * (sol.Θt x t * G_Θt x) + 2 * (sol.Θxt x t * F_Θt x))) (Set.Icc (-1) 1) := by
      convert (((continuousOn_const (c := (2 : ℝ))).mul
            (sol.ρ₀_cont.mul ((sliceTh sol.Θt_cont ht.1).mul (sliceTh sol.Θtt_cont ht.1)))).add
          ((continuousOn_const (c := κ / c₃)).mul ((sliceTh sol.Θxt_cont ht.1).pow 2))).sub
          (((continuousOn_const (c := (2 : ℝ))).mul ((sliceTh sol.Θt_cont ht.1).mul hG_cont)).add
            ((continuousOn_const (c := (2 : ℝ))).mul ((sliceTh sol.Θxt_cont ht.1).mul hF_cont)))
        using 2
    have hRHS_cont : ContinuousOn (fun x ↦
        (5 * (κ / (80 * c₃))) * sol.Θt x t ^ 2 +
          (κ / (4 * c₃)) * sol.Θxt x t ^ 2 + R_Θt x) (Set.Icc (-1) 1) := by
      dsimp only [R_Θt]
      convert (((continuousOn_const (c := 5 * (κ / (80 * c₃)))).mul
            ((sliceTh sol.Θt_cont ht.1).pow 2)).add
          ((continuousOn_const (c := κ / (4 * c₃))).mul ((sliceTh sol.Θxt_cont ht.1).pow 2))).add
          (((continuousOn_const (c := c₉)).mul
            (((continuousOn_const (c := V)).mul ((sliceTh sol.Θx_cont ht.1).pow 2)).add
              (((continuousOn_const (c := V)).mul ((sliceTh sol.vxt_cont ht.1).pow 2)).add
                ((continuousOn_const (c := V ^ 2)).mul ((sliceTh sol.vx_cont ht.1).pow 2))))).add
            ((continuousOn_const (c := c₉ / M ^ 4)).mul
              (((continuousOn_const (c := V)).mul
                (sol.ρ₀_cont.mul ((sliceTh sol.Θt_cont ht.1).pow 2))).add
                ((continuousOn_const (c := X)).mul (((sliceTh sol.vxt_cont ht.1).pow 2).add
                  ((continuousOn_const (c := V)).mul ((sliceTh sol.vx_cont ht.1).pow 2)))))))
        using 2
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply]
      ring
    have hint_mono := intervalIntegral.integral_mono_on (by norm_num)
      (intIccTh (by norm_num) hLHS_cont)
      (intIccTh (by norm_num) hRHS_cont) hpt
    have hint_lhs : ∫ x in (-1 : ℝ)..1,
        (2 * (ρ₀ x * (sol.Θt x t * sol.Θtt x t)) + (κ / c₃) * sol.Θxt x t ^ 2 -
          (2 * (sol.Θt x t * G_Θt x) + 2 * (sol.Θxt x t * F_Θt x))) =
        2 * (∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x t * sol.Θtt x t)) +
        (κ / c₃) * (∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2) := by
      have i0 : IntervalIntegrable
          (fun x ↦ 2 * (ρ₀ x * (sol.Θt x t * sol.Θtt x t))) volume (-1) 1 :=
        intIccTh (by norm_num) ((continuousOn_const (c := (2 : ℝ))).mul
          (sol.ρ₀_cont.mul ((sliceTh sol.Θt_cont ht.1).mul (sliceTh sol.Θtt_cont ht.1))))
      have iA : IntervalIntegrable (fun x ↦ 2 * (sol.Θt x t * G_Θt x)) volume (-1) 1 :=
        intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh sol.Θt_cont ht.1).mul hG_cont))
      have iB : IntervalIntegrable (fun x ↦ 2 * (sol.Θxt x t * F_Θt x)) volume (-1) 1 :=
        intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh sol.Θxt_cont ht.1).mul hF_cont))
      have iC : IntervalIntegrable (fun x ↦ (κ / c₃) * sol.Θxt x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh sol.Θxt_cont ht.1).pow 2))
      rw [intervalIntegral.integral_sub (i0.add iC) (iA.add iB),
        intervalIntegral.integral_add i0 iC, intervalIntegral.integral_add iA iB,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hibp]
      ring
    have hint_rhs : ∫ x in (-1 : ℝ)..1,
        ((5 * (κ / (80 * c₃))) * sol.Θt x t ^ 2 +
          (κ / (4 * c₃)) * sol.Θxt x t ^ 2 + R_Θt x) =
        (5 * (κ / (80 * c₃))) * (∫ x in (-1 : ℝ)..1, sol.Θt x t ^ 2) +
        (κ / (4 * c₃)) * (∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2) +
        c₉ * (V * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
          V * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
          V ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) +
        (c₉ / M ^ 4) * (V * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          X * ((∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
            V * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2))) := by
      have i1 : IntervalIntegrable (fun x ↦ sol.Θt x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.Θt_cont ht.1).pow 2)
      have i1b : IntervalIntegrable (fun x ↦ sol.Θxt x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.Θxt_cont ht.1).pow 2)
      have i2 : IntervalIntegrable (fun x ↦ sol.Θx x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.Θx_cont ht.1).pow 2)
      have i3 : IntervalIntegrable (fun x ↦ sol.vxt x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.vxt_cont ht.1).pow 2)
      have i4 : IntervalIntegrable (fun x ↦ sol.vx x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) ((sliceTh sol.vx_cont ht.1).pow 2)
      have i5 : IntervalIntegrable (fun x ↦ ρ₀ x * sol.Θt x t ^ 2) volume (-1) 1 :=
        intIccTh (by norm_num) (sol.ρ₀_cont.mul ((sliceTh sol.Θt_cont ht.1).pow 2))
      have heq : (fun x ↦ (5 * (κ / (80 * c₃))) * sol.Θt x t ^ 2 +
          (κ / (4 * c₃)) * sol.Θxt x t ^ 2 + R_Θt x) = fun x ↦
          (5 * (κ / (80 * c₃))) * sol.Θt x t ^ 2 +
          (κ / (4 * c₃)) * sol.Θxt x t ^ 2 +
          (c₉ * V) * sol.Θx x t ^ 2 +
          (c₉ * V + (c₉ / M ^ 4) * X) * sol.vxt x t ^ 2 +
          (c₉ * V ^ 2 + (c₉ / M ^ 4) * X * V) * sol.vx x t ^ 2 +
          ((c₉ / M ^ 4) * V) * (ρ₀ x * sol.Θt x t ^ 2) := by
        ext x; dsimp only [R_Θt]; ring
      rw [heq,
        intervalIntegral.integral_add
          ((((i1.const_mul _).add (i1b.const_mul _)).add (i2.const_mul _)).add
            (i3.const_mul _) |>.add (i4.const_mul _))
          (i5.const_mul _),
        intervalIntegral.integral_add
          ((((i1.const_mul _).add (i1b.const_mul _)).add (i2.const_mul _)).add (i3.const_mul _))
          (i4.const_mul _),
        intervalIntegral.integral_add
          (((i1.const_mul _).add (i1b.const_mul _)).add (i2.const_mul _)) (i3.const_mul _),
        intervalIntegral.integral_add ((i1.const_mul _).add (i1b.const_mul _)) (i2.const_mul _),
        intervalIntegral.integral_add (i1.const_mul _) (i1b.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      ring
    rw [hint_lhs, hint_rhs] at hint_mono
    have hdp_Θt := dirichlet_poincare_Icc (fun _ hx ↦ sol.hasDerivAt_Θt_x ht.1 hx)
      (sliceTh sol.Θxt_cont ht.1) (sol.Θt_bc_left ht.1)
    have hdp_5 : (5 * (κ / (80 * c₃))) * (∫ x in (-1 : ℝ)..1, sol.Θt x t ^ 2) ≤
        (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hdp_Θt (by positivity : 0 ≤ 5 * (κ / (80 * c₃)))
      have h2 : (5 * (κ / (80 * c₃))) * (4 * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2) =
          (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2 := by
        have := hc₃_pos.ne'; field_simp; ring
      linarith
    have hdp_ρ : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 ≤
        (4 * sol.maxDensity) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2 := by
      have h1 : ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 ≤
          sol.maxDensity * ∫ x in (-1 : ℝ)..1, sol.Θt x t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_mono_on (by norm_num)
          (intIccTh (by norm_num) (sol.ρ₀_cont.mul ((sliceTh sol.Θt_cont ht.1).pow 2)))
          (intIccTh (by norm_num) (continuousOn_const.mul ((sliceTh sol.Θt_cont ht.1).pow 2)))
          (fun _ hx ↦ mul_le_mul_of_nonneg_right (sol.le_maxDensity hx) (sq_nonneg _))
      have h2 := mul_le_mul_of_nonneg_left hdp_Θt sol.maxDensity_pos.le
      linarith
    have h_Θt : sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) ≤
        (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2 := by
      have hΘt_nonneg : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
      have h1 := mul_le_mul_of_nonneg_right
        (min_le_left _ _ :
          sol.tempDecayRate μ κ ≤ κ / (16 * sol.nsfJacobianBound μ * sol.maxDensity))
        hΘt_nonneg
      have hrate : 0 ≤ κ / (16 * c₃ * sol.maxDensity) :=
        div_nonneg hκ.le (mul_nonneg (mul_nonneg (by norm_num) hc₃_pos.le) sol.maxDensity_pos.le)
      have h2 := mul_le_mul_of_nonneg_left hdp_ρ hrate
      have h3 : (κ / (16 * c₃ * sol.maxDensity)) *
          ((4 * sol.maxDensity) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2) =
          (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2 := by
        have := hc₃_pos.ne'; have := sol.maxDensity_pos.ne'; field_simp; ring
      dsimp only [c₃] at h2 h3
      dsimp only [tempDecayRate]
      linarith
    have h_Θxt : sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2) ≤
        (κ / (4 * c₃)) * ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_right _ _)
        (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
    set I_xt := ∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2
    have hκ_tot : (κ / (4 * c₃)) * I_xt + (κ / (4 * c₃)) * I_xt +
        (κ / (4 * c₃)) * I_xt + (κ / (4 * c₃)) * I_xt =
        (κ / c₃) * I_xt := by
      have := hc₃_pos.ne'; field_simp; ring
    dsimp only [V, X, c₉] at hint_mono hint_rhs
    calc
      (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x t * sol.Θtt x t)) +
          sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
          sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θxt x t ^ 2)
          ≤ ((2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x t * sol.Θtt x t)) +
              (κ / c₃) * I_xt) -
              ((κ / (4 * c₃)) * I_xt + (κ / (4 * c₃)) * I_xt) := by
            linarith only [h_Θt, h_Θxt, hκ_tot]
      _ ≤ ((5 * (κ / (80 * c₃))) * (∫ x in (-1 : ℝ)..1, sol.Θt x t ^ 2) +
            (κ / (4 * c₃)) * I_xt +
            sol.thetatSourceConst μ κ *
              (sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
                sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
                sol.vxSupBound μ M t ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) +
            (sol.thetatSourceConst μ κ / M ^ 4) *
              (sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
                (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) *
                  ((∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
                    sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)))) -
              ((κ / (4 * c₃)) * I_xt + (κ / (4 * c₃)) * I_xt) := by
          linarith only [hint_mono]
      _ ≤ sol.thetatSourceConst μ κ *
            (sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) +
              sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
              sol.vxSupBound μ M t ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2)) +
          (sol.thetatSourceConst μ κ / M ^ 4) *
            (sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
              (∫ x in (-1 : ℝ)..1, sol.Θx x t ^ 2) *
                ((∫ x in (-1 : ℝ)..1, sol.vxt x t ^ 2) +
                  sol.vxSupBound μ M t * (∫ x in (-1 : ℝ)..1, sol.vx x t ^ 2))) := by
          linarith only [hdp_5]

/-- **Temperature time derivative $\Theta_t$ $L^2$ Grönwall estimate**: under
`AprioriTempBound T`, for all $t \in [0, T]$,
$$e^{c_7 t}\int_{-1}^1 \rho_0 \Theta_t(t)^2\,dx +
c_7 \int_0^t e^{c_7 s}\int_{-1}^1 \Theta_{xt}(s)^2\,dx\,ds \le
\int_{-1}^1 \rho_0 \Theta_t(0)^2\,dx$$
$$+ c_9 \int_0^t e^{c_7 s}\bigl(\text{vxSupBound}(s)\|\Theta_x(s)\|_{L^2}^2 +
\text{vxSupBound}(s)\|v_{xt}(s)\|_{L^2}^2 + \text{vxSupBound}(s)^2\|v_x(s)\|_{L^2}^2\bigr)\,ds$$
$$+ \frac{c_9}{M^4}\int_0^t e^{c_7 s}\Bigl(\mathrm{vxSupBound}(s)\int_{-1}^1
\rho_0 \Theta_t(s)^2\,dx$$
$$+ \|\Theta_x(s)\|_{L^2}^2\bigl(\|v_{xt}(s)\|_{L^2}^2 +
\text{vxSupBound}(s)\|v_x(s)\|_{L^2}^2\bigr)\Bigr)\,ds.$$ -/
theorem thetat_l2_gronwall (hμ : 0 < μ) (hκ : 0 < κ) {T : ℝ}
    (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₇ := sol.tempDecayRate μ κ
    let c₉ := sol.thetatSourceConst μ κ
    Real.exp (c₇ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
      c₇ * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2 ≤
    sol.initialTempDerivEnergy +
      c₉ * (∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) *
        (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
          sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
          sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) +
      (c₉ / M ^ 4) * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) *
        (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
          (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
            ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
              sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) := by
  intro c₇ c₉
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (sol.vx_cont.pow 2)
  have hvxt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (sol.vxt_cont.pow 2)
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (sol.Θx_cont.pow 2)
  have hΘt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (hρ_prod.mul (sol.Θt_cont.pow 2))
  have hvt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_th (hρ_prod.mul (sol.vt_cont.pow 2))
  have hV_cont : ContinuousOn (fun s ↦ sol.vxSupBound μ M s) (Set.Ici 0) :=
    continuousOn_const.mul (hvt2_cont.add (continuousOn_const.mul hΘx2_cont))
  let W : ℝ → ℝ := fun s ↦ Real.exp (c₇ * s)
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (c₇ * W s) (Set.Ici 0) s := by
    intro s _
    simpa [W, mul_comm] using (((hasDerivAt_id s).const_mul c₇).exp).hasDerivWithinAt
  have hE_deriv : ∀ s ≥ 0,
      HasDerivWithinAt (fun r' ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x r' ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x s * sol.Θtt x s)) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_th_Icc
      (G := fun x r' ↦ ρ₀ x * sol.Θt x r' ^ 2)
      (Gt := fun x r' ↦ 2 * (ρ₀ x * (sol.Θt x r' * sol.Θtt x r')))
      (hρ_prod.mul (sol.Θt_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.Θt_cont.mul sol.Θtt_cont)))
      (fun x hx r' hr' ↦ by
        convert ((sol.hasDerivWithinAt_Θt_t hx hr').pow 2).const_mul (ρ₀ x) using 1
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  let F1 : ℝ → ℝ := fun s ↦
    sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
    sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
    sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)
  let F2 : ℝ → ℝ := fun s ↦
    sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
    (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
      ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))
  let D : ℝ → ℝ := fun s ↦ c₇ * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2
  let F : ℝ → ℝ := fun s ↦ c₉ * F1 s + (c₉ / M ^ 4) * F2 s
  have hF1_cont : ContinuousOn F1 (Set.Ici 0) :=
    ((hV_cont.mul hΘx2_cont).add (hV_cont.mul hvxt2_cont)).add ((hV_cont.pow 2).mul hvx2_cont)
  have hF2_cont : ContinuousOn F2 (Set.Ici 0) :=
    (hV_cont.mul hΘt2_cont).add (hΘx2_cont.mul (hvxt2_cont.add (hV_cont.mul hvx2_cont)))
  have hD_cont : ContinuousOn D (Set.Ici 0) :=
    continuousOn_const.mul (contOn_space_integral_th (sol.Θxt_cont.pow 2))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    (continuousOn_const.mul hF1_cont).add (continuousOn_const.mul hF2_cont)
  have hgron := antitone_gronwall_th
    (E := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2)
    (E' := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θt x s * sol.Θtt x s))
    (r := fun _ ↦ c₇) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ht
  · have hW0 : W 0 = 1 := by simp [W]
    have hE0 : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x 0 ^ 2) = sol.initialTempDerivEnergy := rfl
    rw [hW0, one_mul, hE0] at hgron
    have hD_int : ∫ s in (0 : ℝ)..t, W s * D s =
        c₇ * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * ∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro s _; dsimp only [W, D]; ring
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hWF1_int : IntervalIntegrable (fun s ↦ W s * (c₉ * F1 s)) volume 0 t :=
      intIccTh ht.1 ((hW_cont.mul (continuousOn_const.mul hF1_cont)).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hWF2_int : IntervalIntegrable (fun s ↦ W s * ((c₉ / M ^ 4) * F2 s)) volume 0 t :=
      intIccTh ht.1 ((hW_cont.mul (continuousOn_const.mul hF2_cont)).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hF_split : ∫ s in (0 : ℝ)..t, W s * F s =
        c₉ * (∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * F1 s) +
        (c₉ / M ^ 4) * ∫ s in (0 : ℝ)..t, Real.exp (c₇ * s) * F2 s := by
      have heq : (fun s ↦ W s * F s) = fun s ↦ W s * (c₉ * F1 s) + W s * ((c₉ / M ^ 4) * F2 s) := by
        ext s; dsimp only [F]; ring
      rw [heq, intervalIntegral.integral_add hWF1_int hWF2_int,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
    rw [hD_int, hF_split] at hgron
    dsimp only [W, F1, F2] at hgron
    linarith
  · intro s hs
    have hdiff := (sol.thetat_l2_diff_ineq hμ hκ hap hs).2
    dsimp only [D, F, F1, F2, c₇, c₉]
    linarith

end LagrangianNSFSol

end
end

end Papers.arxiv_2504_05130
