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
public import Papers.arxiv_2504_05130.AlmostPressurelessCollecting
public import Papers.arxiv_2504_05130.PressurelessEulerian

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Almost-Pressureless Heat-Conductive Flow: Weighted Temperature Energy Bound

Formalization of Section 3.3 of Xin Liu, *Viscous pressureless flows with free
boundary in one space dimension: The constant viscosity case*, `arXiv:2504.05130`.

## Main Theorems

- `LagrangianNSFSol.nsf_theta_energy_bound`: Weighted thermal $L^2$ energy and gradient
  dissipation bound, controlling
  $e^{\mathfrak{c}_1 t}\int_{-1}^1 \rho_0 \Theta(t)^2\,dx +
  \mathfrak{c}_1 \int_0^t e^{\mathfrak{c}_1 s}\|\Theta_x(s)\|_{L^2}^2\,ds$ in terms of
  $\mathcal{E}_0 + C \mathcal{E}_0^2 + \frac{1}{M^4} \mathcal{E}(t)\,Q_\Theta(\mathcal{E}(t))$.
  (For the full master inequality closure, Eulerian–Lagrangian trajectory bridge, uniqueness, and
  Theorem 2, see `AlmostPressurelessClosure`, `AlmostPressurelessFlow`,
  `AlmostPressurelessUniqueness`, and `AlmostPressurelessTheorem`.)
-/

open Filter MeasureTheory Topology

namespace Papers.arxiv_2504_05130

public section

noncomputable section

private lemma intIccEulNsf {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  exact (hf.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self

private lemma sliceEulNsf {f : ℝ → ℝ → ℝ}
    (hf : ContinuousOn f.uncurry (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun x ↦ f x t) (Set.Icc (-1) 1) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx ↦ ⟨hx, ht⟩

private lemma hasDerivWithinAt_eulNsf_Icc {G Gt : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn (fun p : ℝ × ℝ ↦ G p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hGt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Gt p.1 p.2) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)))
    (hG_deriv : ∀ (x : ℝ), x ∈ Set.Icc (-1 : ℝ) 1 → ∀ (t : ℝ), 0 ≤ t →
      HasDerivWithinAt (fun r ↦ G x r) (Gt x t) (Set.Ici 0) t)
    {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    HasDerivWithinAt (fun t ↦ ∫ x in (-1 : ℝ)..1, G x t)
      (∫ x in (-1 : ℝ)..1, Gt x t₀) (Set.Ici 0) t₀ :=
  hasDerivWithinAt_integral_Icc
    (F := fun r x ↦ G x r) (Ft := fun r x ↦ Gt x r)
    (fun _ hr ↦ sliceEulNsf hG_cont hr)
    (hGt_cont.comp (continuous_snd.prodMk continuous_fst).continuousOn
      fun _ h ↦ ⟨h.2, h.1⟩)
    (fun t ht x hx ↦ hG_deriv x hx t ht) ht₀

private lemma contOn_space_integral_eulNsf {g : ℝ → ℝ → ℝ}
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
  rw [← intervalIntegral.integral_sub (intIccEulNsf (by norm_num) (sliceEulNsf hg hs))
    (intIccEulNsf (by norm_num) (sliceEulNsf hg ht₀))]
  calc
    |∫ x in (-1 : ℝ)..1, (g x s - g x t₀)|
        ≤ ∫ x in (-1 : ℝ)..1, |g x s - g x t₀| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ _ in (-1 : ℝ)..1, (ε / 4) := by
          apply intervalIntegral.integral_mono_on (by norm_num)
            (intIccEulNsf (by norm_num) ((sliceEulNsf hg hs).sub (sliceEulNsf hg ht₀)).abs)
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

private lemma hasDerivWithinAt_integral_right_Ici_eulNsf {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Ici 0)) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun r ↦ ∫ τ in (0 : ℝ)..r, f τ) (f s) (Set.Ici 0) s := by
  have hint0 : IntervalIntegrable f volume 0 s :=
    intIccEulNsf hs (hf.mono fun _ h ↦ h.1)
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · have hmeas : StronglyMeasurableAtFilter f (𝓝[>] 0) volume :=
      ⟨Set.Ioo (0 : ℝ) 1, Ioo_mem_nhdsGT zero_lt_one,
        (hf.mono fun _ (hx : _ ∈ Set.Ioo (0 : ℝ) 1) ↦ hx.1.le).aestronglyMeasurable
          measurableSet_Ioo⟩
    exact intervalIntegral.integral_hasDerivWithinAt_right hint0 hmeas
      ((hf 0 le_rfl).mono Set.Ioi_subset_Ici_self)
  · have hmeas : StronglyMeasurableAtFilter f (𝓝 s) volume :=
      (hf.mono Set.Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi s hs_pos
    exact (intervalIntegral.integral_hasDerivAt_right hint0 hmeas
      (hf.continuousAt (Ici_mem_nhds hs_pos))).hasDerivWithinAt

private lemma antitone_gronwall_eulNsf {E E' r W D F : ℝ → ℝ}
    (hE_deriv : ∀ s ≥ 0, HasDerivWithinAt E (E' s) (Set.Ici 0) s)
    (hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (r s * W s) (Set.Ici 0) s)
    (hW_nonneg : ∀ s ≥ 0, 0 ≤ W s)
    (hD_cont : ContinuousOn D (Set.Ici 0))
    (hF_cont : ContinuousOn F (Set.Ici 0))
    {T : ℝ} (hineq : ∀ s ∈ Set.Icc (0 : ℝ) T, E' s + r s * E s + D s ≤ F s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    W t * E t + ∫ s in (0 : ℝ)..t, W s * D s ≤ W 0 * E 0 + ∫ s in (0 : ℝ)..t, W s * F s := by
  have hE_cont : ContinuousOn E (Set.Ici 0) :=
    fun s hs ↦ (hE_deriv s hs).continuousWithinAt
  have hW_cont : ContinuousOn W (Set.Ici 0) :=
    fun s hs ↦ (hW_deriv s hs).continuousWithinAt
  let G : ℝ → ℝ := fun s ↦ W s * E s + ∫ τ in (0 : ℝ)..s, W τ * (D τ - F τ)
  have hG_deriv : ∀ s ≥ 0,
      HasDerivWithinAt G (W s * (E' s + r s * E s + D s - F s)) (Set.Ici 0) s := by
    intro s hs
    have hint : HasDerivWithinAt (fun u ↦ ∫ τ in (0 : ℝ)..u, W τ * (D τ - F τ))
        (W s * (D s - F s)) (Set.Ici 0) s :=
      hasDerivWithinAt_integral_right_Ici_eulNsf (hW_cont.mul (hD_cont.sub hF_cont)) hs
    convert ((hW_deriv s hs).mul (hE_deriv s hs)).add hint using 1
    ring
  have hG_anti : AntitoneOn G (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hG_deriv s hs.1).continuousWithinAt.mono fun _ h ↦ h.1)
      (fun s hs ↦ (hG_deriv s (interior_subset hs).1).mono fun _ h ↦ (interior_subset h).1)
      (fun s hs ↦ mul_nonpos_of_nonneg_of_nonpos (hW_nonneg s (interior_subset hs).1)
        (sub_nonpos.mpr (hineq s (interior_subset hs))))
  have hG_le : G t ≤ G 0 := hG_anti (Set.left_mem_Icc.mpr (ht.1.trans ht.2)) ht ht.1
  have hsplit : ∫ τ in (0 : ℝ)..t, W τ * (D τ - F τ) =
      (∫ τ in (0 : ℝ)..t, W τ * D τ) - ∫ τ in (0 : ℝ)..t, W τ * F τ := by
    have heq : (fun τ ↦ W τ * (D τ - F τ)) = fun τ ↦ W τ * D τ - W τ * F τ := by
      ext τ; ring
    have hsub := intervalIntegral.integral_sub
      (intIccEulNsf ht.1 ((hW_cont.mul hD_cont).mono fun _ h ↦ h.1))
      (intIccEulNsf ht.1 ((hW_cont.mul hF_cont).mono fun _ h ↦ h.1))
    dsimp only [Pi.sub_apply, Pi.mul_apply] at hsub
    rw [heq, hsub]
  dsimp only [G] at hG_le
  rw [intervalIntegral.integral_same, add_zero, hsplit] at hG_le
  linarith

private lemma sq_le_half_self_add_cube {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 ≤ (1 / 2) * (x + x ^ 3) := by
  nlinarith [sq_nonneg (x - 1)]

namespace LagrangianNSFSol

variable {μ κ M : ℝ} {ρ₀ v₀ Θ₀ : ℝ → ℝ} (sol : LagrangianNSFSol μ κ M ρ₀ v₀ Θ₀)

/-! ### 1. Weighted Thermal Bound -/

/-- Remainder factor $R_{vx}(\mu, \kappa, E) \ge 0$ in `exp_vxSupBound_le`, monotone in
$E \ge 0$. -/
@[expose] def vxSupRemainder (μ κ E : ℝ) : ℝ :=
  sol.vxSupCoeff μ * (E * sol.accelRemainderFactor μ κ E) +
    sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E)

theorem vxSupRemainder_def (μ κ E : ℝ) :
    sol.vxSupRemainder μ κ E =
      sol.vxSupCoeff μ * (E * sol.accelRemainderFactor μ κ E) +
        sol.vxSupCoeff μ * (sol.initialTempGradEnergy + (sol.nsfDecayRate μ κ + 1) * E) :=
  rfl

theorem vxSupRemainder_nonneg (hμ : 0 < μ) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ sol.vxSupRemainder μ κ E := by
  dsimp only [vxSupRemainder]
  have := sol.vxSupCoeff_pos hμ
  have := sol.accelRemainderFactor_nonneg hμ hκ hE
  have := sol.initialTempGradEnergy_nonneg
  have := sol.nsfDecayRate_pos hμ hκ
  positivity

/-- Remainder factor $Q_{27}(\mu, \kappa, E) \ge 0$ in `\eqref{nsf:027}`, independent of
$M, T, t$. -/
@[expose] def thetaRemainderFactor (μ κ E : ℝ) : ℝ :=
  let c₁ := sol.nsfDecayRate μ κ
  let c₂ := sol.nsfSourceConst μ κ
  let V₀ := sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy
  let R := sol.vxSupRemainder μ κ E
  c₂ * (2 * V₀ * (4 * c₂ * sol.maxDensity / c₁) + 2 * R +
    (sol.initialTempGradEnergy + (c₁ + 1) * E))

theorem thetaRemainderFactor_def (μ κ E : ℝ) :
    sol.thetaRemainderFactor μ κ E =
      let c₁ := sol.nsfDecayRate μ κ
      let c₂ := sol.nsfSourceConst μ κ
      let V₀ := sol.vxSupCoeff μ * sol.accelExpBase μ κ * sol.nsfInitialEnergy
      let R := sol.vxSupRemainder μ κ E
      c₂ * (2 * V₀ * (4 * c₂ * sol.maxDensity / c₁) + 2 * R +
        (sol.initialTempGradEnergy + (c₁ + 1) * E)) :=
  rfl

theorem thetaRemainderFactor_nonneg (hμ : 0 < μ) (hκ : 0 < κ) {E : ℝ} (hE : 0 ≤ E) :
    0 ≤ sol.thetaRemainderFactor μ κ E := by
  dsimp only [thetaRemainderFactor]
  have := sol.nsfDecayRate_pos hμ hκ
  have := sol.nsfSourceConst_pos hμ hκ
  have := sol.vxSupCoeff_pos hμ
  have := sol.accelExpBase_pos μ κ
  have := sol.nsfInitialEnergy_nonneg
  have := sol.maxDensity_pos
  have := sol.vxSupRemainder_nonneg hμ hκ hE
  have := sol.initialTempGradEnergy_nonneg
  positivity

/-- **Weighted temperature energy bound**: under `AprioriTempBound T`, zero
initial momentum, and $M \ge 1$, for all $t \in [0, T]$,
$$e^{\mathfrak{c}_1 t}\int_{-1}^1 \rho_0 \Theta(t)^2\,dx +
\mathfrak{c}_1 \int_0^t e^{\mathfrak{c}_1 s}\int_{-1}^1 \Theta_x(s)^2\,dx\,ds \le
\mathcal{E}_0 + \frac{2\,\mathfrak{c}_2\,C_{vx}\,A_0}{\mathfrak{c}_1}\,\mathcal{E}_0^2 +
\frac{1}{M^4}\,\mathcal{E}(t)\,Q_{27}(\mu, \kappa, \mathcal{E}(t)).$$ -/
theorem nsf_theta_energy_bound (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₁ := sol.nsfDecayRate μ κ
    let c₂ := sol.nsfSourceConst μ κ
    let E₀ := sol.nsfInitialEnergy
    let E := sol.nsfTotalEnergy μ κ t
    Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
      c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 ≤
    E₀ + (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2 +
      (1 / M ^ 4) * (E * sol.thetaRemainderFactor μ κ E) := by
  intro c₁ c₂ E₀ E
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hE_nn : 0 ≤ E := sol.nsfTotalEnergy_nonneg μ κ ht.1
  have hCvx := sol.vxSupCoeff_pos hμ
  have hA₀ := sol.accelExpBase_pos μ κ
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (sol.vx_cont.pow 2)
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (sol.Θx_cont.pow 2)
  let W : ℝ → ℝ := fun s ↦ Real.exp (c₁ * s)
  have hW_deriv : ∀ s ≥ 0, HasDerivWithinAt W (c₁ * W s) (Set.Ici 0) s := by
    intro s _; simpa [W, mul_comm] using (((hasDerivAt_id s).const_mul c₁).exp).hasDerivWithinAt
  have hE_deriv : ∀ s ≥ 0,
      HasDerivWithinAt (fun r ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x r ^ 2)
        (2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x s * sol.Θt x s)) (Set.Ici 0) s := by
    intro s hs
    convert hasDerivWithinAt_eulNsf_Icc
      (G := fun x r ↦ ρ₀ x * sol.Θ x r ^ 2)
      (Gt := fun x r ↦ 2 * (ρ₀ x * (sol.Θ x r * sol.Θt x r)))
      (hρ_prod.mul (sol.Θ_cont.pow 2))
      (continuousOn_const.mul (hρ_prod.mul (sol.Θ_cont.mul sol.Θt_cont)))
      (fun x hx r hr ↦ by
        convert ((sol.hasDerivWithinAt_Θ_t hx hr).pow 2).const_mul (ρ₀ x) using 1
        ring) hs using 1
    rw [intervalIntegral.integral_const_mul]
  let D : ℝ → ℝ := fun s ↦ c₁ * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2
  let F : ℝ → ℝ := fun s ↦ c₂ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2 +
    (c₂ / M ^ 4) * ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))
  have hD_cont : ContinuousOn D (Set.Ici 0) := continuousOn_const.mul hΘx2_cont
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    (continuousOn_const.mul (hvx2_cont.pow 2)).add
      (continuousOn_const.mul (hvx2_cont.mul hΘx2_cont))
  have hgron := antitone_gronwall_eulNsf
    (E := fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2)
    (E' := fun s ↦ 2 * ∫ x in (-1 : ℝ)..1, ρ₀ x * (sol.Θ x s * sol.Θt x s))
    (r := fun _ ↦ c₁) (W := W) (D := D) (F := F) hE_deriv hW_deriv
    (fun _ _ ↦ (Real.exp_pos _).le) hD_cont hF_cont ?_ ht
  · have hW0 : W 0 = 1 := by simp [W]
    have hE0_Θ : (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x 0 ^ 2) = sol.initialThermalSqEnergy := by
      rw [initialThermalSqEnergy_def]
      apply intervalIntegral.integral_congr; intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx; dsimp only; rw [sol.Θ_init hx]
    rw [hW0, one_mul, hE0_Θ] at hgron
    have hD_int : ∫ s in (0 : ℝ)..t, W s * D s =
        c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr; intro s _; dsimp only [W, D]; ring
    have hW_cont : ContinuousOn W (Set.Ici 0) :=
      Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
    have hF1_int : IntervalIntegrable
        (fun s ↦ W s * (c₂ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2)) volume 0 t :=
      intIccEulNsf ht.1 ((hW_cont.mul (continuousOn_const.mul (hvx2_cont.pow 2))).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hF2_int : IntervalIntegrable
        (fun s ↦ W s * ((c₂ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))))
        volume 0 t :=
      intIccEulNsf ht.1 ((hW_cont.mul (continuousOn_const.mul (hvx2_cont.mul hΘx2_cont))).mono
        fun _ (h : _ ∈ Set.Icc 0 t) ↦ h.1)
    have hF_split : ∫ s in (0 : ℝ)..t, W s * F s =
        c₂ * (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) +
        (c₂ / M ^ 4) * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) := by
      have heq : (fun s ↦ W s * F s) = fun s ↦
          W s * (c₂ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) +
          W s * ((c₂ / M ^ 4) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))) := by
        ext s; dsimp only [F]; ring
      rw [heq, intervalIntegral.integral_add hF1_int hF2_int,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      congr 1
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
      · apply intervalIntegral.integral_congr; intro s _; dsimp only [W]; ring
    rw [hD_int, hF_split] at hgron
    let V₀ := sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀
    let R := sol.vxSupRemainder μ κ E
    have hV₀_nn : 0 ≤ V₀ := by dsimp only [V₀]; positivity
    have hR_nn : 0 ≤ R := sol.vxSupRemainder_nonneg hμ hκ hE_nn
    have hvx4_bd :
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) ≤
        2 * V₀ * ((1 / c₁) * E₀ + (4 * c₂ * sol.maxDensity / (c₁ * M ^ 4)) * E) +
          (2 * R / M ^ 4) * E := by
      have h1 :
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2) ≤
          ∫ s in (0 : ℝ)..t,
            (2 * V₀ * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
              (2 * R / M ^ 4) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)) := by
        apply intervalIntegral.integral_mono_on ht.1
          (intIccEulNsf ht.1 (((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul (hvx2_cont.pow 2)).mono fun _ h ↦ h.1))
          (intIccEulNsf ht.1 (((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul hvx2_cont)).add
            (continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
              (continuousOn_const.mul continuousOn_id)).mul hvx2_cont))).mono fun _ h ↦ h.1))
        intro s hs
        dsimp only [Pi.mul_apply, Pi.add_apply, Pi.pow_apply, Function.comp_apply, id_eq]
        have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
        have hvx_sup := sol.vx_l2_le_two_vxSupBound hμ hκ hap hsT
        have hexp_sup := sol.exp_vxSupBound_le hμ hκ hM hmom hap hs.1 hs.2 ht.2
        have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hexp_pos := Real.exp_pos (c₁ * s)
        have hsup_bd : Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ≤
            2 * V₀ + (2 * R / M ^ 4) := by
          have hm := mul_le_mul_of_nonneg_left hvx_sup hexp_pos.le
          dsimp only [V₀, R, vxSupRemainder, E₀, E, c₁] at hexp_sup ⊢
          linarith [show 2 * (1 / M ^ 4 *
              (sol.vxSupCoeff μ * (sol.nsfTotalEnergy μ κ t *
                sol.accelRemainderFactor μ κ (sol.nsfTotalEnergy μ κ t)) +
              sol.vxSupCoeff μ * (sol.initialTempGradEnergy +
                (sol.nsfDecayRate μ κ + 1) * sol.nsfTotalEnergy μ κ t))) =
            2 * (sol.vxSupCoeff μ * (sol.nsfTotalEnergy μ κ t *
                sol.accelRemainderFactor μ κ (sol.nsfTotalEnergy μ κ t)) +
              sol.vxSupCoeff μ * (sol.initialTempGradEnergy +
                (sol.nsfDecayRate μ κ + 1) * sol.nsfTotalEnergy μ κ t)) / M ^ 4 by ring]
        have hmul := mul_le_mul_of_nonneg_right hsup_bd hvx_nn
        have heq1 : Real.exp (c₁ * s) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2 =
            (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
              (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by ring
        have heq2 : (2 * V₀ + 2 * R / M ^ 4) * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) =
            2 * V₀ * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
              (2 * R / M ^ 4) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) -
              (2 * V₀ + 2 * R / M ^ 4) * (Real.exp (c₁ * s) - 1) *
                (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by ring
        have hexp1 : 0 ≤ Real.exp (c₁ * s) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc₁.le hs.1))
        have hrem_nn : 0 ≤ (2 * V₀ + 2 * R / M ^ 4) * (Real.exp (c₁ * s) - 1) *
            (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by positivity
        linarith
      have hsplit2 :
          (∫ s in (0 : ℝ)..t,
            (2 * V₀ * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
              (2 * R / M ^ 4) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) =
          2 * V₀ * (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) +
          (2 * R / M ^ 4) *
            (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by
        have hadd := intervalIntegral.integral_add
          (intIccEulNsf ht.1 (((continuousOn_const (c := 2 * V₀)).mul
            ((Real.continuous_exp.comp_continuousOn
              ((continuousOn_const (c := c₁)).mul continuousOn_id)).mul hvx2_cont)).mono
            fun _ h ↦ h.1))
          (intIccEulNsf ht.1 (((continuousOn_const (c := 2 * R / M ^ 4)).mul
            ((Real.continuous_exp.comp_continuousOn
              ((continuousOn_const (c := c₁)).mul continuousOn_id)).mul hvx2_cont)).mono
            fun _ h ↦ h.1))
        dsimp only [Pi.add_apply, Pi.mul_apply, Function.comp_apply, id_eq] at hadd
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hv_bd := sol.nsf_velocity_energy_bound hμ hκ hmom hap ht.1 le_rfl ht.2
      have hv0_nn : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
        mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
          mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
      have hvx_int_bd :
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ≤
          (1 / c₁) * E₀ + (4 * c₂ * sol.maxDensity / (c₁ * M ^ 4)) * E := by
        have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
        have h2 := mul_le_mul_of_nonneg_left (by
          dsimp only [E₀, E, c₁, c₂] at hv_bd ⊢; linarith :
          c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 ≤
            E₀ + (4 * c₂ * sol.maxDensity / M ^ 4) * E) (by positivity : 0 ≤ 1 / c₁)
        have heq1 : (1 / c₁) * (c₁ * ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
            ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) =
            ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 := by
          field_simp
        have heq2 : (1 / c₁) * (E₀ + (4 * c₂ * sol.maxDensity / M ^ 4) * E) =
            (1 / c₁) * E₀ + (4 * c₂ * sol.maxDensity / (c₁ * M ^ 4)) * E := by
          field_simp
        linarith
      have hvx_E := (sol.dissipation_le_nsfTotalEnergy ht.1).1
      have hm1 := mul_le_mul_of_nonneg_left hvx_int_bd (by positivity : 0 ≤ 2 * V₀)
      have hm2 := mul_le_mul_of_nonneg_left hvx_E (by positivity : 0 ≤ 2 * R / M ^ 4)
      dsimp only [E, c₁] at hm2 ⊢
      linarith
    have hvxΘx_bd :
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))) ≤
        (sol.initialTempGradEnergy + (c₁ + 1) * E) * E := by
      have h1 :
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2))) ≤
          ∫ s in (0 : ℝ)..t,
            (sol.initialTempGradEnergy + (c₁ + 1) * E) *
              (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by
        apply intervalIntegral.integral_mono_on ht.1
          (intIccEulNsf ht.1 (((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul (hvx2_cont.mul hΘx2_cont)).mono
            fun _ h ↦ h.1))
          (intIccEulNsf ht.1 ((continuousOn_const.mul ((Real.continuous_exp.comp_continuousOn
            (continuousOn_const.mul continuousOn_id)).mul hvx2_cont)).mono fun _ h ↦ h.1))
        intro s hs
        dsimp only [Pi.mul_apply, Function.comp_apply, id_eq]
        have hΘx_s := sol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ hs.1 hs.2
        have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁.le hs.1)
        have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
          intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
        have hexp_pos := Real.exp_pos (c₁ * s)
        have hΘx_le : ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 ≤
            sol.initialTempGradEnergy + (c₁ + 1) * E := by
          dsimp only [E, c₁] at hΘx_s ⊢; nlinarith
        have hm := mul_le_mul_of_nonneg_left hΘx_le (mul_nonneg hexp_pos.le hvx_nn)
        linarith [show Real.exp (c₁ * s) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) =
            (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
              ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 by ring,
          show (sol.initialTempGradEnergy + (c₁ + 1) * E) *
            (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) =
            (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) *
              (sol.initialTempGradEnergy + (c₁ + 1) * E) by ring]
      rw [intervalIntegral.integral_const_mul] at h1
      have hvx_E := (sol.dissipation_le_nsfTotalEnergy ht.1).1
      have hG_nn : 0 ≤ sol.initialTempGradEnergy + (c₁ + 1) * E := by
        have := sol.initialTempGradEnergy_nonneg; positivity
      have hm := mul_le_mul_of_nonneg_left hvx_E hG_nn
      dsimp only [E, c₁] at hm ⊢
      linarith
    have hE0_le : sol.initialThermalSqEnergy ≤ E₀ := by
      dsimp only [E₀]
      rw [nsfInitialEnergy_def]
      have := sol.initialKineticEnergy_nonneg
      have := sol.initialAccelEnergy_nonneg
      have := sol.initialTempDerivEnergy_nonneg
      linarith
    have halg : c₂ * (2 * V₀ * ((1 / c₁) * E₀ + (4 * c₂ * sol.maxDensity / (c₁ * M ^ 4)) * E) +
          (2 * R / M ^ 4) * E) +
        (c₂ / M ^ 4) * ((sol.initialTempGradEnergy + (c₁ + 1) * E) * E) =
        (2 * c₂ * sol.vxSupCoeff μ * sol.accelExpBase μ κ / c₁) * E₀ ^ 2 +
        (1 / M ^ 4) * (E * sol.thetaRemainderFactor μ κ E) := by
      dsimp only [thetaRemainderFactor, V₀, R, c₁, c₂]
      field_simp; ring
    have hm1 := mul_le_mul_of_nonneg_left hvx4_bd hc₂.le
    have hm2 := mul_le_mul_of_nonneg_left hvxΘx_bd (by positivity : 0 ≤ c₂ / M ^ 4)
    dsimp only [W] at hgron
    linarith
  · intro s hs
    have hdiff := (sol.theta_l2_diff_ineq hμ hκ hap hs).2
    have hE_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hD_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have h1 : c₁ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2) ≤
        sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x s ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_tempDecayRate μ κ) hE_nn
    have h2 : c₁ * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
        sol.tempDecayRate μ κ * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) :=
      mul_le_mul_of_nonneg_right (sol.nsfDecayRate_le_tempDecayRate μ κ) hD_nn
    have h3 : sol.tempSourceConst μ κ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2 ≤
        c₂ * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right (sol.tempSourceConst_le_nsfSourceConst μ κ) (sq_nonneg _)
    have h4 : (sol.tempSourceConst μ κ / M ^ 4) *
          (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
        (c₂ / M ^ 4) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (sol.tempSourceConst_le_nsfSourceConst μ κ)
          (by positivity : 0 ≤ M ^ 4))
        (mul_nonneg hvx_nn hD_nn)
      dsimp only [c₂]
      linarith [show (sol.tempSourceConst μ κ / M ^ 4) *
          (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) =
          (sol.tempSourceConst μ κ / M ^ 4) *
            ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) by ring]
    dsimp only [D, F]
    linarith

private lemma inv_M_pow_four_le_one_eulNsf {M : ℝ} (hM : 1 ≤ M) :
    0 < 1 / M ^ 4 ∧ 1 / M ^ 4 ≤ 1 := by
  have hM_pos : 0 < M := by linarith
  have hM4 : 1 ≤ M ^ 4 := one_le_pow₀ hM
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by positivity)]
  exact hM4

theorem thetat_F1_integral_bound (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₁ := sol.nsfDecayRate μ κ
    let c₂ := sol.nsfSourceConst μ κ
    let E₀ := sol.nsfInitialEnergy
    let E := sol.nsfTotalEnergy μ κ t
    let A₀ := sol.accelExpBase μ κ
    let Cvx := sol.vxSupCoeff μ
    let V₀ := Cvx * A₀ * E₀
    let R := sol.vxSupRemainder μ κ E
    let Q₂₄ := sol.accelRemainderFactor μ κ E
    let Q₂₇ := sol.thetaRemainderFactor μ κ E
    let B₂₇ := E₀ + (2 * c₂ * Cvx * A₀ / c₁) * E₀ ^ 2
    let B₂₄ := A₀ * E₀
    (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
       sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
       sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) ≤
    (V₀ * B₂₇ / c₁ + V₀ * B₂₄ / c₁ + V₀ ^ 2 * E₀ / c₁) +
    (1 / M ^ 4) *
      ((V₀ * E * Q₂₇ + R * B₂₇ + R * E * Q₂₇) / c₁ +
       (V₀ * E * Q₂₄ + R * B₂₄ + R * E * Q₂₄) / c₁ +
       (V₀ ^ 2 * E * (4 * c₂ * sol.maxDensity) +
         (2 * V₀ * R + R ^ 2) * E₀ +
         (2 * V₀ * R + R ^ 2) * E * (4 * c₂ * sol.maxDensity)) / c₁) := by
  intro c₁ c₂ E₀ E A₀ Cvx V₀ R Q₂₄ Q₂₇ B₂₇ B₂₄
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hc₂ := sol.nsfSourceConst_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hE_nn : 0 ≤ E := sol.nsfTotalEnergy_nonneg μ κ ht.1
  have hCvx := sol.vxSupCoeff_pos hμ
  have hA₀ := sol.accelExpBase_pos μ κ
  have hρ := sol.maxDensity_pos
  obtain ⟨hM4_pos, hM4_le⟩ := inv_M_pow_four_le_one_eulNsf hM
  have hV₀_nn : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hR_nn : 0 ≤ R := sol.vxSupRemainder_nonneg hμ hκ hE_nn
  have hQ₂₄_nn : 0 ≤ Q₂₄ := sol.accelRemainderFactor_nonneg hμ hκ hE_nn
  have hQ₂₇_nn : 0 ≤ Q₂₇ := sol.thetaRemainderFactor_nonneg hμ hκ hE_nn
  have hB₂₇_nn : 0 ≤ B₂₇ := by dsimp only [B₂₇]; positivity
  have hB₂₄_nn : 0 ≤ B₂₄ := by dsimp only [B₂₄]; positivity
  have hV_pt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      sol.vxSupBound μ M s ≤ V₀ + (1 / M ^ 4) * R := by
    intro s hs
    have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁.le hs.1)
    have hV_nn := sol.vxSupBound_nonneg hμ s
    have hexp_sup := sol.exp_vxSupBound_le hμ hκ hM hmom hap hs.1 hs.2 ht.2
    dsimp only [V₀, R, A₀, Cvx, E₀, E, c₁] at hexp_sup ⊢
    rw [vxSupRemainder_def]
    linarith [le_mul_of_one_le_left hV_nn hexp1]
  have hVsq_pt : ∀ s ∈ Set.Icc (0 : ℝ) t,
      sol.vxSupBound μ M s ^ 2 ≤ V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R + R ^ 2) := by
    intro s hs
    have hV_nn := sol.vxSupBound_nonneg hμ s
    have hsq : sol.vxSupBound μ M s ^ 2 ≤ (V₀ + (1 / M ^ 4) * R) ^ 2 :=
      pow_le_pow_left₀ hV_nn (hV_pt s hs) 2
    have hpow : (1 / M ^ 4) ^ 2 ≤ 1 / M ^ 4 := by nlinarith
    have hR2 : (1 / M ^ 4) ^ 2 * R ^ 2 ≤ (1 / M ^ 4) * R ^ 2 :=
      mul_le_mul_of_nonneg_right hpow (sq_nonneg R)
    have hexp : (V₀ + (1 / M ^ 4) * R) ^ 2 =
        V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R) + (1 / M ^ 4) ^ 2 * R ^ 2 := by ring
    linarith
  have hΘx_int_bd :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) ≤
      (B₂₇ + (1 / M ^ 4) * (E * Q₂₇)) / c₁ := by
    have hbd := sol.nsf_theta_energy_bound hμ hκ hM hmom hap ht
    have h0_nn : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    rw [le_div_iff₀ hc₁]
    dsimp only [B₂₇, Q₂₇, A₀, Cvx, E₀, E, c₁, c₂] at hbd ⊢
    linarith
  have hvxt_int_bd :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) ≤
      (B₂₄ + (1 / M ^ 4) * (E * Q₂₄)) / c₁ := by
    have hbd := sol.nsf_accel_energy_bound hμ hκ hM hmom hap ht.1 le_rfl ht.2
    have h0_nn : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    rw [le_div_iff₀ hc₁]
    dsimp only [B₂₄, Q₂₄, A₀, Cvx, E₀, E, c₁] at hbd ⊢
    linarith
  have hvx_int_bd :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) ≤
      (E₀ + (1 / M ^ 4) * (E * (4 * c₂ * sol.maxDensity))) / c₁ := by
    have hbd := sol.nsf_velocity_energy_bound hμ hκ hmom hap ht.1 le_rfl ht.2
    have h0_nn : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    rw [le_div_iff₀ hc₁]
    dsimp only [E₀, E, c₁, c₂] at hbd ⊢
    have hbd' : (Real.exp (sol.nsfDecayRate μ κ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
        (∫ s in (0 : ℝ)..t, Real.exp (sol.nsfDecayRate μ κ * s) *
          ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) * sol.nsfDecayRate μ κ ≤
        sol.nsfInitialEnergy + 1 / M ^ 4 *
          (sol.nsfTotalEnergy μ κ t * (4 * sol.nsfSourceConst μ κ * sol.maxDensity)) := by
      have hring : 4 * sol.nsfSourceConst μ κ * sol.maxDensity / M ^ 4 * sol.nsfTotalEnergy μ κ t =
          1 / M ^ 4 * (sol.nsfTotalEnergy μ κ t *
            (4 * sol.nsfSourceConst μ κ * sol.maxDensity)) := by ring
      linarith
    exact le_trans (le_add_of_nonneg_left h0_nn) hbd'
  have hprod_split : ∀ A B C D_term : ℝ, 0 ≤ B → 0 ≤ D_term →
      (A + (1 / M ^ 4) * B) * ((C + (1 / M ^ 4) * (E * D_term)) / c₁) ≤
      A * C / c₁ + (1 / M ^ 4) * ((A * E * D_term + B * C + B * E * D_term) / c₁) := by
    intro A B C D_term hB hD_term
    have h1 : (A + (1 / M ^ 4) * B) * (C + (1 / M ^ 4) * (E * D_term)) =
        A * C + (1 / M ^ 4) * (A * E * D_term + B * C) +
          (1 / M ^ 4) * ((1 / M ^ 4) * (B * E * D_term)) := by ring
    have h2 : (1 / M ^ 4) * ((1 / M ^ 4) * (B * E * D_term)) ≤
        (1 / M ^ 4) * (1 * (B * E * D_term)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM4_le (by positivity)) hM4_pos.le
    have hc₁_ne : c₁ ≠ 0 := hc₁.ne'
    rw [mul_div_assoc', h1, div_le_iff₀ hc₁]
    have h4 : (A * C / c₁ +
        (1 / M ^ 4) * ((A * E * D_term + B * C + B * E * D_term) / c₁)) * c₁ =
        A * C + (1 / M ^ 4) * (A * E * D_term + B * C + B * E * D_term) := by
      field_simp
    linarith
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (g := fun x s ↦ sol.vx x s ^ 2) (sol.vx_cont.pow 2)
  have hvxt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (g := fun x s ↦ sol.vxt x s ^ 2) (sol.vxt_cont.pow 2)
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (g := fun x s ↦ sol.Θx x s ^ 2) (sol.Θx_cont.pow 2)
  have hvt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (hρ_prod.mul (sol.vt_cont.pow 2))
  have hV_cont : ContinuousOn (fun s ↦ sol.vxSupBound μ M s) (Set.Ici 0) :=
    continuousOn_const.mul (hvt2_cont.add (continuousOn_const.mul hΘx2_cont))
  have hW_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (c₁ * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hF1_cont : ContinuousOn
      (fun s ↦ sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
        sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)) (Set.Ici 0) :=
    ((hV_cont.mul hΘx2_cont).add (hV_cont.mul hvxt2_cont)).add ((hV_cont.pow 2).mul hvx2_cont)
  have h1 : (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
       sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
       sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) ≤
      (V₀ + (1 / M ^ 4) * R) *
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
      (V₀ + (1 / M ^ 4) * R) *
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
      (V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R + R ^ 2)) *
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by
    have i1 : IntervalIntegrable
        (fun s ↦ (V₀ + (1 / M ^ 4) * R) *
          (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2)) volume 0 t :=
      intIccEulNsf ht.1 ((continuousOn_const.mul (hW_cont.mul hΘx2_cont)).mono fun _ h ↦ h.1)
    have i2 : IntervalIntegrable
        (fun s ↦ (V₀ + (1 / M ^ 4) * R) *
          (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)) volume 0 t :=
      intIccEulNsf ht.1 ((continuousOn_const.mul (hW_cont.mul hvxt2_cont)).mono fun _ h ↦ h.1)
    have i3 : IntervalIntegrable
        (fun s ↦ (V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R + R ^ 2)) *
          (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)) volume 0 t :=
      intIccEulNsf ht.1 ((continuousOn_const.mul (hW_cont.mul hvx2_cont)).mono fun _ h ↦ h.1)
    have hsum :
        (V₀ + (1 / M ^ 4) * R) *
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
        (V₀ + (1 / M ^ 4) * R) *
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        (V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R + R ^ 2)) *
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) =
        ∫ s in (0 : ℝ)..t,
          ((V₀ + (1 / M ^ 4) * R) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
           (V₀ + (1 / M ^ 4) * R) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
           (V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R + R ^ 2)) *
             (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    rw [hsum]
    apply intervalIntegral.integral_mono_on ht.1
      (intIccEulNsf ht.1 ((hW_cont.mul hF1_cont).mono fun _ h ↦ h.1))
      ((i1.add i2).add i3)
    intro s hs
    have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvxt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hexp_pos := Real.exp_pos (c₁ * s)
    have m1 := mul_le_mul_of_nonneg_right (hV_pt s hs) (mul_nonneg hexp_pos.le hΘx_nn)
    have m2 := mul_le_mul_of_nonneg_right (hV_pt s hs) (mul_nonneg hexp_pos.le hvxt_nn)
    have m3 := mul_le_mul_of_nonneg_right (hVsq_pt s hs) (mul_nonneg hexp_pos.le hvx_nn)
    dsimp only [Pi.add_apply, Pi.mul_apply]
    linarith [show Real.exp (c₁ * s) *
        (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
         sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
         sol.vxSupBound μ M s ^ 2 * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)) =
        sol.vxSupBound μ M s * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) +
        sol.vxSupBound μ M s * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        sol.vxSupBound μ M s ^ 2 * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) by
        ring]
  have p1 := (mul_le_mul_of_nonneg_left hΘx_int_bd (by positivity : 0 ≤ V₀ + (1 / M ^ 4) * R)).trans
    (hprod_split V₀ R B₂₇ Q₂₇ hR_nn hQ₂₇_nn)
  have p2 :=
    (mul_le_mul_of_nonneg_left hvxt_int_bd (by positivity : 0 ≤ V₀ + (1 / M ^ 4) * R)).trans
      (hprod_split V₀ R B₂₄ Q₂₄ hR_nn hQ₂₄_nn)
  have p3 := (mul_le_mul_of_nonneg_left hvx_int_bd
    (by positivity : 0 ≤ V₀ ^ 2 + (1 / M ^ 4) * (2 * V₀ * R + R ^ 2))).trans
    (hprod_split (V₀ ^ 2) (2 * V₀ * R + R ^ 2) E₀ (4 * c₂ * sol.maxDensity)
      (by positivity) (by positivity))
  linarith

theorem thetat_F2_integral_bound (hμ : 0 < μ) (hκ : 0 < κ) (hM : 1 ≤ M)
    (hmom : ∫ x in (-1 : ℝ)..1, ρ₀ x * v₀ x = 0)
    {T : ℝ} (hap : sol.AprioriTempBound T) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) :
    let c₁ := sol.nsfDecayRate μ κ
    let E₀ := sol.nsfInitialEnergy
    let G₀ := sol.initialTempGradEnergy
    let E := sol.nsfTotalEnergy μ κ t
    let V₀ := sol.vxSupCoeff μ * sol.accelExpBase μ κ * E₀
    let R := sol.vxSupRemainder μ κ E
    let B_Θx := G₀ + (c₁ + 1) * E
    (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
       (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
         ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
           sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)))) ≤
    E * ((V₀ + R) * (2 * sol.maxDensity) + B_Θx * (1 + V₀ + R)) := by
  intro c₁ E₀ G₀ E V₀ R B_Θx
  have hc₁ := sol.nsfDecayRate_pos hμ hκ
  have hE₀ := sol.nsfInitialEnergy_nonneg
  have hG₀ := sol.initialTempGradEnergy_nonneg
  have hE_nn : 0 ≤ E := sol.nsfTotalEnergy_nonneg μ κ ht.1
  have hCvx := sol.vxSupCoeff_pos hμ
  have hA₀ := sol.accelExpBase_pos μ κ
  have hρ := sol.maxDensity_pos
  obtain ⟨_, hM4_le⟩ := inv_M_pow_four_le_one_eulNsf hM
  have hV₀_nn : 0 ≤ V₀ := by dsimp only [V₀]; positivity
  have hR_nn : 0 ≤ R := sol.vxSupRemainder_nonneg hμ hκ hE_nn
  have hBΘ_nn : 0 ≤ B_Θx := by dsimp only [B_Θx]; positivity
  have hV_pt : ∀ s ∈ Set.Icc (0 : ℝ) t, sol.vxSupBound μ M s ≤ V₀ + R := by
    intro s hs
    have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁.le hs.1)
    have hV_nn := sol.vxSupBound_nonneg hμ s
    have hexp_sup := sol.exp_vxSupBound_le hμ hκ hM hmom hap hs.1 hs.2 ht.2
    have hR_nn' : 0 ≤ R := hR_nn
    dsimp only [V₀, R, E₀, E, c₁] at hexp_sup hR_nn' ⊢
    rw [vxSupRemainder_def] at hR_nn' ⊢
    nlinarith [le_mul_of_one_le_left hV_nn hexp1]
  have hρ_prod : ContinuousOn (fun p : ℝ × ℝ ↦ ρ₀ p.1)
      (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) :=
    sol.ρ₀_cont.comp continuous_fst.continuousOn (fun _ hp ↦ hp.1)
  have hvx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (g := fun x s ↦ sol.vx x s ^ 2) (sol.vx_cont.pow 2)
  have hvxt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (g := fun x s ↦ sol.vxt x s ^ 2) (sol.vxt_cont.pow 2)
  have hΘx2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (g := fun x s ↦ sol.Θx x s ^ 2) (sol.Θx_cont.pow 2)
  have hΘt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (hρ_prod.mul (sol.Θt_cont.pow 2))
  have hvt2_cont : ContinuousOn (fun s ↦ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x s ^ 2) (Set.Ici 0) :=
    contOn_space_integral_eulNsf (hρ_prod.mul (sol.vt_cont.pow 2))
  have hV_cont : ContinuousOn (fun s ↦ sol.vxSupBound μ M s) (Set.Ici 0) :=
    continuousOn_const.mul (hvt2_cont.add (continuousOn_const.mul hΘx2_cont))
  have hW_cont : ContinuousOn (fun s : ℝ ↦ Real.exp (c₁ * s)) (Set.Ici 0) :=
    Real.continuous_exp.comp_continuousOn (continuousOn_const.mul continuousOn_id)
  have hF2_cont : ContinuousOn
      (fun s ↦ sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
        (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
          ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
            sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) (Set.Ici 0) :=
    (hV_cont.mul hΘt2_cont).add (hΘx2_cont.mul (hvxt2_cont.add (hV_cont.mul hvx2_cont)))
  have i1 : IntervalIntegrable
      (fun s ↦ (V₀ + R) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2))
      volume 0 t :=
    intIccEulNsf ht.1 ((continuousOn_const.mul (hW_cont.mul hΘt2_cont)).mono fun _ h ↦ h.1)
  have i2 : IntervalIntegrable
      (fun s ↦ B_Θx * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2))
      volume 0 t :=
    intIccEulNsf ht.1 ((continuousOn_const.mul (hW_cont.mul hvxt2_cont)).mono fun _ h ↦ h.1)
  have i3 : IntervalIntegrable
      (fun s ↦ (B_Θx * (V₀ + R)) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))
      volume 0 t :=
    intIccEulNsf ht.1 ((continuousOn_const.mul (hW_cont.mul hvx2_cont)).mono fun _ h ↦ h.1)
  have h1 : (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
      (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
       (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
         ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
           sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)))) ≤
      (V₀ + R) *
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
      B_Θx * (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
      (B_Θx * (V₀ + R)) *
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) := by
    have hsum :
        (V₀ + R) *
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
        B_Θx *
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        (B_Θx * (V₀ + R)) *
          (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) =
        ∫ s in (0 : ℝ)..t,
          ((V₀ + R) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
           B_Θx * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
           (B_Θx * (V₀ + R)) * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul,
        intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2]
    rw [hsum]
    apply intervalIntegral.integral_mono_on ht.1
      (intIccEulNsf ht.1 ((hW_cont.mul hF2_cont).mono fun _ h ↦ h.1))
      ((i1.add i2).add i3)
    intro s hs
    have hΘx_s := sol.exp_thetax_l2_le_nsfTotalEnergy_of_le hμ hκ hs.1 hs.2
    have hexp1 : 1 ≤ Real.exp (c₁ * s) := Real.one_le_exp (mul_nonneg hc₁.le hs.1)
    have hΘx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hΘt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _)
    have hvxt_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hvx_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
      intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
    have hexp_pos := Real.exp_pos (c₁ * s)
    have hΘx_le : ∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2 ≤ B_Θx :=
      (le_mul_of_one_le_left hΘx_nn hexp1).trans hΘx_s
    have hV_le := hV_pt s hs
    have hV_nn := sol.vxSupBound_nonneg hμ s
    have m1 := mul_le_mul_of_nonneg_right hV_le (mul_nonneg hexp_pos.le hΘt_nn)
    have m2 := mul_le_mul_of_nonneg_right hΘx_le (mul_nonneg hexp_pos.le hvxt_nn)
    have m3 := mul_le_mul_of_nonneg_right
      (mul_le_mul hΘx_le hV_le hV_nn hBΘ_nn) (mul_nonneg hexp_pos.le hvx_nn)
    dsimp only [Pi.add_apply, Pi.mul_apply]
    linarith [show Real.exp (c₁ * s) *
        (sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
         (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
           ((∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
             sol.vxSupBound μ M s * (∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2))) =
        sol.vxSupBound μ M s * (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x s ^ 2) +
        (∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) *
          (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) +
        ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) * sol.vxSupBound μ M s) *
          (Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) by ring]
  obtain ⟨hvx_E, _, hΘt_E⟩ := sol.dissipation_le_nsfTotalEnergy ht.1
  have hvxt_E :
      (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) ≤ E := by
    have hE_eq : E =
        Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2) +
        Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2) +
        Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2) +
        Real.exp (c₁ * t) * (∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2) +
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2))) +
        (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2))) :=
      nsfTotalEnergy_def sol μ κ t
    have p1 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.v x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p2 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.vt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p3 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θ x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p4 : 0 ≤ Real.exp (c₁ * t) * ∫ x in (-1 : ℝ)..1, ρ₀ x * sol.Θt x t ^ 2 :=
      mul_nonneg (Real.exp_pos _).le (intervalIntegral.integral_nonneg (by norm_num) fun _ hx ↦
        mul_nonneg (sol.ρ₀_pos hx).le (sq_nonneg _))
    have p5 : 0 ≤ ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
        ((∫ x in (-1 : ℝ)..1, sol.Θx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.Θxt x s ^ 2)) :=
      intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ mul_nonneg (Real.exp_pos _).le
        (add_nonneg (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _)
          (intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _))
    have p6 : (∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) * ∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2) ≤
        ∫ s in (0 : ℝ)..t, Real.exp (c₁ * s) *
          ((∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2) + (∫ x in (-1 : ℝ)..1, sol.vxt x s ^ 2)) := by
      apply intervalIntegral.integral_mono_on ht.1
        (intIccEulNsf ht.1 ((hW_cont.mul hvxt2_cont).mono fun _ h ↦ h.1))
        (intIccEulNsf ht.1 ((hW_cont.mul (hvx2_cont.add hvxt2_cont)).mono fun _ h ↦ h.1))
      intro s _
      have hsq_nn : 0 ≤ ∫ x in (-1 : ℝ)..1, sol.vx x s ^ 2 :=
        intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ sq_nonneg _
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hsq_nn) (Real.exp_pos _).le
    linarith
  have m1 := mul_le_mul_of_nonneg_left hΘt_E (by positivity : 0 ≤ V₀ + R)
  have m2 := mul_le_mul_of_nonneg_left hvxt_E hBΘ_nn
  have m3 := mul_le_mul_of_nonneg_left hvx_E (by positivity : 0 ≤ B_Θx * (V₀ + R))
  dsimp only [E, c₁] at m1 m2 m3 ⊢
  linarith [show (V₀ + R) * (2 * sol.maxDensity * sol.nsfTotalEnergy μ κ t) +
      B_Θx * sol.nsfTotalEnergy μ κ t + (B_Θx * (V₀ + R)) * sol.nsfTotalEnergy μ κ t =
      sol.nsfTotalEnergy μ κ t * ((V₀ + R) * (2 * sol.maxDensity) + B_Θx * (1 + V₀ + R)) by ring]

end LagrangianNSFSol

end
end

end Papers.arxiv_2504_05130
