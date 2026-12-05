module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Velimir Todorovski, Miroslav
   Krstić, "Inverse Optimal Feedback and Gain Margins for Unicycle Stabilization",
   arXiv:2509.25563, https://arxiv.org/abs/2509.25563v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_25563.AdaptiveUnicycle
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Global Existence and Counterexamples for Theorem 2 (Section VI)

This module complements `Papers/arxiv_2509_25563/AdaptiveUnicycle.lean` for Section VI
(Theorem 2, Eqs. `(20)`–`(33)`) of Kim, Todorovski, and Krstić (*Inverse Optimal Feedback and
Gain Margins for Unicycle Stabilization*, `arXiv:2509.25563v1`) under standard Lean axioms:

- **Global forward existence (`theorem2_exists_global_solution`)**: for every
  $n \in \mathcal{K}_\infty \cap C^1([0, \infty))$, positive parameters $b_1, b_2, \mu_1, \mu_2 >
  0$,
  and initial state $(\Xi_0, \hat{\varepsilon}_{1,0}, \hat{\varepsilon}_{2,0})$ with
  $\rho(\Xi_0) > 0$, there exists a global forward closed-loop solution on $[0, \infty)$ satisfying
  $\rho(\Xi(t)) > 0$ and $V_{\mathrm{a}}(t) \le V_{\mathrm{a}}(0)$ for all $t \ge 0$, constructed by
  applying `ODE.exists_globalForward_of_continuous_lyapunov` to the desingularized dynamics on
  `PolarState × ℝ × ℝ`.
- **Inflection counterexample (`theorem2_inflection_counterexample`)**: shows that bare
  $n \in \mathcal{K}_\infty \cap C^1([0, \infty))$ without strict positivity $n' > 0$ on $(0,
  \infty)$
  does not imply $\Xi(t) \to 0$ (using $n(r) = (r - 1)^3 + 1$ at the equilibrium $\Xi \equiv
  (1,0,0)$).
- **Counterexamples to literal Eq. `(32)`**: static sublevel counterexample
  (`theorem2_eq32_sublevel_counterexample`) and genuine closed-loop trajectory counterexample
  (`theorem2_eq32_trajectory_counterexample`) demonstrating violation of the literal Eq. `(32)`
  overshoot constants $M = \max\{1, c_2/c_1\}$, $m = \max\{c_2, 1/c_2\}$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open MeasureTheory Set Filter Topology

private theorem paramErr_eq (b epsHat : ℝ) : paramErr b epsHat = 1 / b - epsHat := rfl

private theorem adaptForwardVel_eq (Ξ : PolarState) (epsHat1 : ℝ) :
    adaptForwardVel Ξ epsHat1 = -epsHat1 * rho Ξ * lieDerivBarG1 Ξ := rfl

private theorem adaptSteerRate_eq (Ξ : PolarState) (epsHat2 : ℝ) :
    adaptSteerRate Ξ epsHat2 = -epsHat2 * lieDerivG2 Ξ := rfl

private theorem adaptiveCLF_eq (n : ℝ → ℝ) (b₁ b₂ μ₁ μ₂ : ℝ)
    (Ξ : PolarState) (epsHat1 epsHat2 : ℝ) :
    adaptiveCLF n b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2 =
      Real.log (1 + n (globalCLF Ξ)) + (b₁ / (2 * μ₁)) * (paramErr b₁ epsHat1) ^ 2 +
        (b₂ / (2 * μ₂)) * (paramErr b₂ epsHat2) ^ 2 := rfl

private theorem adaptUpdate1_eq (n n' : ℝ → ℝ) (μ₁ : ℝ) (Ξ : PolarState) :
    adaptUpdate1 n n' μ₁ Ξ =
      μ₁ * (n' (globalCLF Ξ) / (1 + n (globalCLF Ξ))) * (lieDerivBarG1 Ξ) ^ 2 := rfl

private theorem adaptUpdate2_eq (n n' : ℝ → ℝ) (μ₂ : ℝ) (Ξ : PolarState) :
    adaptUpdate2 n n' μ₂ Ξ =
      μ₂ * (n' (globalCLF Ξ) / (1 + n (globalCLF Ξ))) * (lieDerivG2 Ξ) ^ 2 := rfl

private theorem adaptTotalNorm_eq (Ξ : PolarState) (epsTilde1 epsTilde2 : ℝ) :
    adaptTotalNorm Ξ epsTilde1 epsTilde2 =
      Real.sqrt (‖Ξ‖ ^ 2 + epsTilde1 ^ 2 + epsTilde2 ^ 2) := rfl

private theorem adaptWeightMin_eq (b₁ b₂ μ₁ μ₂ : ℝ) :
    adaptWeightMin b₁ b₂ μ₁ μ₂ = min (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂)) := rfl

private theorem adaptWeightMax_eq (b₁ b₂ μ₁ μ₂ : ℝ) :
    adaptWeightMax b₁ b₂ μ₁ μ₂ = max (b₁ / (2 * μ₁)) (b₂ / (2 * μ₂)) := rfl

private theorem adaptClassKLower_eq (n α₁ : ℝ → ℝ) (r : ℝ) :
    adaptClassKLower n α₁ r = min (n (α₁ r)) (r ^ 2) := rfl

private theorem adaptClassKUpper_eq (n α₂ : ℝ → ℝ) (r : ℝ) :
    adaptClassKUpper n α₂ r = max (n (α₂ r)) (r ^ 2) := rfl

/-! ### Global Forward Solution Existence for the Adaptive Closed-Loop System -/

private theorem forward_invariant_rho_of_desingularized {b₁ b₂ : ℝ}
    {Ξ : ℝ → PolarState} {epsHat1 epsHat2 : ℝ → ℝ}
    (hΞ : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (desingularizedRhs (Ξ t) (-b₁ * epsHat1 t * lieDerivBarG1 (Ξ t))
        (-b₂ * epsHat2 t * lieDerivG2 (Ξ t))) (Ici 0) t)
    (hepsHat1_cont : ContinuousOn epsHat1 (Ici 0)) (hρ₀ : 0 < rho (Ξ 0)) :
    ∀ t ≥ 0, 0 < rho (Ξ t) := by
  have hΞ_cont : ContinuousOn Ξ (Ici 0) := fun t ht ↦ (hΞ t ht).continuousWithinAt
  let ϕ : ℝ → ℝ := fun s ↦ b₁ * epsHat1 s * lieDerivBarG1 (Ξ s) * Real.cos (gamma (Ξ s))
  let ϕ_ext : ℝ → ℝ := fun s ↦ ϕ (max s 0)
  have hϕ_ext_cont : Continuous ϕ_ext :=
    (((continuousOn_const.mul hepsHat1_cont).mul
      (continuous_lieDerivBarG1.comp_continuousOn hΞ_cont)).mul
      (Real.continuous_cos.comp_continuousOn
        ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp_continuousOn hΞ_cont)))
      |>.comp_continuous (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
  let I : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, ϕ_ext s)
  have hint_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, ϕ_ext s) (ϕ_ext t) t :=
    fun t ↦ intervalIntegral.integral_hasDerivAt_right (hϕ_ext_cont.intervalIntegrable 0 t)
      (hϕ_ext_cont.stronglyMeasurableAtFilter volume (nhds t)) hϕ_ext_cont.continuousAt
  have hI_deriv : ∀ t ≥ 0, HasDerivWithinAt I (-ϕ t * I t) (Ici 0) t := fun t ht ↦ by
    have h := hint_deriv t; rw [show ϕ_ext t = ϕ t by simp [ϕ_ext, max_eq_left ht]] at h
    exact (by simpa [I, mul_comm] using h.neg.exp : HasDerivAt I (-ϕ t * I t) t).hasDerivWithinAt
  have hρ_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ rho (Ξ s)) (ϕ t * rho (Ξ t)) (Ici 0) t :=
    fun t ht ↦
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt).comp_hasDerivWithinAt t
        (hΞ t ht)).congr_deriv (by
          change rho (desingularizedRhs (Ξ t) (-b₁ * epsHat1 t * lieDerivBarG1 (Ξ t))
            (-b₂ * epsHat2 t * lieDerivG2 (Ξ t))) = ϕ t * rho (Ξ t)
          rw [rho_desingularizedRhs]; dsimp only [ϕ]; ring)
  have hprod_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ rho (Ξ s) * I s) 0 (Ici 0) t :=
    fun t ht ↦ ((hρ_deriv t ht).mul (hI_deriv t ht)).congr_deriv (by ring)
  have hprod_cont : ContinuousOn (fun s ↦ rho (Ξ s) * I s) (Ici 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hΞ_cont).mul
      (Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hint_deriv t).continuousAt).neg).continuousOn
  have hconst_Ioi : ∀ t ∈ Ioi (0 : ℝ), rho (Ξ t) * I t = rho (Ξ 1) * I 1 := fun t ht ↦
    isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun y hy ↦ ((hprod_deriv y hy.le).hasDerivAt
        (Ici_mem_nhds hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ((hprod_deriv y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv) ht zero_lt_one
  have h10 : rho (Ξ 1) * I 1 = rho (Ξ 0) * I 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr'
      (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst_Ioi x hx).symm))
    ((hprod_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
  intro t ht
  have hprod_eq : rho (Ξ t) * I t = rho (Ξ 0) := by
    have hI0 : I 0 = 1 := by simp [I]
    rcases eq_or_lt_of_le ht with rfl | hpos
    · simp [hI0]
    · rw [hconst_Ioi t hpos, h10, hI0, mul_one]
  have hI_pos : 0 < I t := Real.exp_pos _; nlinarith

private theorem c1ClassKInf_ext_hasDerivAt {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n') :
    let n_ext : ℝ → ℝ := fun r ↦ if 0 ≤ r then n r else n' 0 * r
    let n'_ext : ℝ → ℝ := fun r ↦ if 0 ≤ r then n' r else n' 0
    ∀ r : ℝ, HasDerivAt n_ext (n'_ext r) r := by
  intro n_ext n'_ext r
  rcases lt_trichotomy r 0 with hr_lt | rfl | hr_gt
  · rw [show n'_ext r = n' 0 by simp [n'_ext, hr_lt.not_ge]]
    have heq : n_ext =ᶠ[𝓝 r] fun x ↦ n' 0 * x :=
      Filter.eventually_of_mem (Iio_mem_nhds hr_lt) fun x hx ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h hx.not_ge
    simpa using ((hasDerivAt_id' r).const_mul (n' 0)).congr_of_eventuallyEq heq
  · rw [show n'_ext 0 = n' 0 by simp [n'_ext]]
    have hright : HasDerivWithinAt n_ext (n' 0) (Ici 0) 0 :=
      (hn.hasDerivWithinAt 0 le_rfl).congr
        (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
        (ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h)
    have hleft : HasDerivWithinAt n_ext (n' 0) (Iic 0) 0 := by
      have h0 : n 0 = 0 := hn.classK.isClassK.map_zero
      simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul (n' 0)).hasDerivWithinAt.congr
        (fun x hx ↦ by
          rcases eq_or_lt_of_le hx with rfl | hlt
          · simp [n_ext, h0]
          · simp [n_ext, hlt.not_ge])
        (by simp [n_ext, h0])
    have hu := hleft.union hright
    rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
  · rw [show n'_ext r = n' r by simp [n'_ext, hr_gt.le]]
    have heq : n_ext =ᶠ[𝓝 r] n :=
      Filter.eventually_of_mem (Ioi_mem_nhds hr_gt) fun x hx ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hx.le h
    exact ((hn.hasDerivWithinAt r hr_gt.le).hasDerivAt
      (Ici_mem_nhds hr_gt)).congr_of_eventuallyEq heq

/-- **Theorem 2 (Global forward existence)**: for every
$n \in \mathcal{K}_\infty \cap C^1([0, \infty))$,
any positive plant and adaptation gains $b_1, b_2, \mu_1, \mu_2 > 0$, and any initial state
$(\Xi_0, \hat{\varepsilon}_{1,0}, \hat{\varepsilon}_{2,0})$ with $\rho(\Xi_0) > 0$, there exists a
global forward solution $(\Xi, \hat{\varepsilon}_1, \hat{\varepsilon}_2)$ on $[0, \infty)$
satisfying the adaptive closed-loop system `(20)`–`(22)` and `(26)`–`(27)`, maintaining
$\rho(\Xi(t)) > 0$ and $V_{\mathrm{a}}(t) \le V_{\mathrm{a}}(0)$ for all $t \ge 0$. -/
theorem theorem2_exists_global_solution {n n' : ℝ → ℝ} (hn : IsC1ClassKInf n n')
    {b₁ b₂ μ₁ μ₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (Ξ₀ : PolarState) (hρ₀ : 0 < rho Ξ₀) (epsHat1₀ epsHat2₀ : ℝ) :
    ∃ (Ξ : ℝ → PolarState) (epsHat1 epsHat2 : ℝ → ℝ),
      Ξ 0 = Ξ₀ ∧ epsHat1 0 = epsHat1₀ ∧ epsHat2 0 = epsHat2₀ ∧
      IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2 ∧
      (∀ t ≥ 0, 0 < rho (Ξ t)) ∧
      (∀ t ≥ 0, adaptiveCLF n b₁ b₂ μ₁ μ₂ (Ξ t) (epsHat1 t) (epsHat2 t) ≤
        adaptiveCLF n b₁ b₂ μ₁ μ₂ Ξ₀ epsHat1₀ epsHat2₀) := by
  let E := PolarState × ℝ × ℝ
  let n_ext : ℝ → ℝ := fun r ↦ if 0 ≤ r then n r else n' 0 * r
  let n'_ext : ℝ → ℝ := fun r ↦ if 0 ≤ r then n' r else n' 0
  have hn_ext_deriv : ∀ r, HasDerivAt n_ext (n'_ext r) r := c1ClassKInf_ext_hasDerivAt hn
  have hn_ext_eq : ∀ x : PolarState, n_ext (globalCLF x) = n (globalCLF x) := fun x ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (globalCLF_nonneg x) h
  have hn'_ext_eq : ∀ x : PolarState, n'_ext (globalCLF x) = n' (globalCLF x) := fun x ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (globalCLF_nonneg x) h
  let v : E → E := fun p ↦
    (desingularizedRhs p.1 (-b₁ * p.2.1 * lieDerivBarG1 p.1) (-b₂ * p.2.2 * lieDerivG2 p.1),
      adaptUpdate1 n n' μ₁ p.1, adaptUpdate2 n n' μ₂ p.1)
  have hv_cont : Continuous v := by
    have hfst : Continuous (Prod.fst : E → PolarState) := continuous_fst
    have hV : Continuous (fun p : E ↦ globalCLF p.1) := continuous_globalCLF.comp hfst
    have hn_comp : Continuous (fun p : E ↦ n (globalCLF p.1)) :=
      hn.classK.isClassK.continuousOn.comp_continuous hV fun p ↦ globalCLF_nonneg p.1
    have hn'_comp : Continuous (fun p : E ↦ n' (globalCLF p.1)) :=
      hn.continuousOn_deriv.comp_continuous hV fun p ↦ globalCLF_nonneg p.1
    have hfrac : Continuous (fun p : E ↦ n' (globalCLF p.1) / (1 + n (globalCLF p.1))) :=
      hn'_comp.div (continuous_const.add hn_comp) fun p ↦
        (hn.one_add_pos (globalCLF_nonneg p.1)).ne'
    have h1 : Continuous (fun p : E ↦
        desingularizedRhs p.1 (-b₁ * p.2.1 * lieDerivBarG1 p.1) (-b₂ * p.2.2 * lieDerivG2 p.1)) :=
      (((continuous_const.mul continuous_snd.fst).mul
        (continuous_lieDerivBarG1.comp hfst)).smul
        (continuous_desingularizedVecField1.comp hfst)).add
        (((continuous_const.mul continuous_snd.snd).mul
          (continuous_lieDerivG2.comp hfst)).smul continuous_const)
    have h2 : Continuous (fun p : E ↦ adaptUpdate1 n n' μ₁ p.1) :=
      (continuous_const.mul hfrac).mul ((continuous_lieDerivBarG1.comp hfst).pow 2)
    have h3 : Continuous (fun p : E ↦ adaptUpdate2 n n' μ₂ p.1) :=
      (continuous_const.mul hfrac).mul ((continuous_lieDerivG2.comp hfst).pow 2)
    exact h1.prodMk (h2.prodMk h3)
  let W : E → ℝ := fun p ↦
    Real.log (1 + n_ext (globalCLF p.1)) + (b₁ / (2 * μ₁)) * (paramErr b₁ p.2.1) ^ 2 +
      (b₂ / (2 * μ₂)) * (paramErr b₂ p.2.2) ^ 2
  have hW_eq : ∀ p : E, W p = adaptiveCLF n b₁ b₂ μ₁ μ₂ p.1 p.2.1 p.2.2 := fun p ↦ by
    simp only [W, adaptiveCLF_eq, hn_ext_eq]
  let pFst : E →L[ℝ] PolarState := ContinuousLinearMap.fst ℝ PolarState (ℝ × ℝ)
  let pSnd1 : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PolarState (ℝ × ℝ))
  let pSnd2 : E →L[ℝ] ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ PolarState (ℝ × ℝ))
  let W' : E → E →L[ℝ] ℝ := fun p ↦
    (n'_ext (globalCLF p.1) / (1 + n_ext (globalCLF p.1))) • ((globalCLFFDeriv p.1).comp pFst) +
      (-(b₁ / μ₁) * paramErr b₁ p.2.1) • pSnd1 +
      (-(b₂ / μ₂) * paramErr b₂ p.2.2) • pSnd2
  have hW_fderiv : ∀ p : E, HasFDerivAt W (W' p) p := fun p ↦ by
    have hV : HasFDerivAt (fun q : E ↦ globalCLF q.1) ((globalCLFFDeriv p.1).comp pFst) p :=
      (hasFDerivAt_globalCLF p.1).comp p pFst.hasFDerivAt
    have hnV : HasFDerivAt (fun q : E ↦ n_ext (globalCLF q.1))
        (n'_ext (globalCLF p.1) • ((globalCLFFDeriv p.1).comp pFst)) p := by
      simpa [Function.comp_def] using (hn_ext_deriv (globalCLF p.1)).comp_hasFDerivAt p hV
    have hlog : HasFDerivAt (fun q : E ↦ Real.log (1 + n_ext (globalCLF q.1)))
        ((n'_ext (globalCLF p.1) / (1 + n_ext (globalCLF p.1))) •
          ((globalCLFFDeriv p.1).comp pFst)) p := by
      have hpos : 1 + n_ext (globalCLF p.1) ≠ 0 := by
        rw [hn_ext_eq]; exact (hn.one_add_pos (globalCLF_nonneg p.1)).ne'
      refine ((hnV.const_add (1 : ℝ)).log hpos).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun h ↦ by
        simp [smul_apply, smul_eq_mul, div_eq_inv_mul, mul_assoc]
    have herr1 : HasFDerivAt (fun q : E ↦ (b₁ / (2 * μ₁)) * (paramErr b₁ q.2.1) ^ 2)
        ((-(b₁ / μ₁) * paramErr b₁ p.2.1) • pSnd1) p := by
      have hp1 : HasFDerivAt (fun q : E ↦ paramErr b₁ q.2.1) (-pSnd1) p := by
        have heq : (fun q : E ↦ paramErr b₁ q.2.1) =ᶠ[𝓝 p] fun x ↦ 1 / b₁ + (-⇑pSnd1) x :=
          Filter.Eventually.of_forall fun q ↦ by change 1 / b₁ - q.2.1 = 1 / b₁ + -q.2.1; ring
        exact ((pSnd1.hasFDerivAt (x := p)).neg.const_add (1 / b₁ : ℝ)).congr_of_eventuallyEq heq
      refine ((hp1.pow 2).const_mul (b₁ / (2 * μ₁))).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun h ↦ by
        simp [smul_apply, smul_eq_mul, nsmul_eq_mul]; field_simp [hμ₁.ne']
    have herr2 : HasFDerivAt (fun q : E ↦ (b₂ / (2 * μ₂)) * (paramErr b₂ q.2.2) ^ 2)
        ((-(b₂ / μ₂) * paramErr b₂ p.2.2) • pSnd2) p := by
      have hp2 : HasFDerivAt (fun q : E ↦ paramErr b₂ q.2.2) (-pSnd2) p := by
        have heq : (fun q : E ↦ paramErr b₂ q.2.2) =ᶠ[𝓝 p] fun x ↦ 1 / b₂ + (-⇑pSnd2) x :=
          Filter.Eventually.of_forall fun q ↦ by change 1 / b₂ - q.2.2 = 1 / b₂ + -q.2.2; ring
        exact ((pSnd2.hasFDerivAt (x := p)).neg.const_add (1 / b₂ : ℝ)).congr_of_eventuallyEq heq
      refine ((hp2.pow 2).const_mul (b₂ / (2 * μ₂))).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun h ↦ by
        simp [smul_apply, smul_eq_mul, nsmul_eq_mul]; field_simp [hμ₂.ne']
    exact (hlog.add herr1).add herr2
  have hWv : ∀ p : E, W' p (v p) ≤ 0 := fun p ↦ by
    have hV_deriv : globalCLFFDeriv p.1
        (desingularizedRhs p.1 (-b₁ * p.2.1 * lieDerivBarG1 p.1) (-b₂ * p.2.2 * lieDerivG2 p.1)) =
        -b₁ * p.2.1 * (lieDerivBarG1 p.1) ^ 2 - b₂ * p.2.2 * (lieDerivG2 p.1) ^ 2 := by
      rw [desingularizedRhs_def, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        ← lieDerivBarG1_def, ← lieDerivG2_def]
      ring
    have heval : W' p (v p) =
        -(n' (globalCLF p.1) / (1 + n (globalCLF p.1))) *
          ((lieDerivBarG1 p.1) ^ 2 + (lieDerivG2 p.1) ^ 2) := by
      have hfst_v : pFst (v p) = desingularizedRhs p.1 (-b₁ * p.2.1 * lieDerivBarG1 p.1)
          (-b₂ * p.2.2 * lieDerivG2 p.1) := rfl
      have hsnd1_v : pSnd1 (v p) = adaptUpdate1 n n' μ₁ p.1 := rfl
      have hsnd2_v : pSnd2 (v p) = adaptUpdate2 n n' μ₂ p.1 := rfl
      simp only [W', add_apply, smul_apply, ContinuousLinearMap.comp_apply, hfst_v, hsnd1_v,
        hsnd2_v, smul_eq_mul, hn_ext_eq, hn'_ext_eq, hV_deriv]
      simp only [adaptUpdate1_eq, adaptUpdate2_eq, paramErr_eq]
      field_simp [hμ₁.ne', hμ₂.ne']
      ring
    rw [heval]
    have := hn.deriv_nonneg (globalCLF_nonneg p.1)
    have := hn.one_add_pos (globalCLF_nonneg p.1)
    have hpos : 0 ≤ (n' (globalCLF p.1) / (1 + n (globalCLF p.1))) *
        ((lieDerivBarG1 p.1) ^ 2 + (lieDerivG2 p.1) ^ 2) := by positivity
    linarith
  let p₀ : E := (Ξ₀, epsHat1₀, epsHat2₀)
  have hW_cont : Continuous W := continuous_iff_continuousAt.mpr fun p ↦ (hW_fderiv p).continuousAt
  let φ : E →L[ℝ] ℝ := 0
  have hK : IsCompact {p : E | φ p = φ p₀ ∧ W p ≤ W p₀} := by
    have hcl : IsClosed {p : E | φ p = φ p₀ ∧ W p ≤ W p₀} :=
      (isClosed_eq φ.continuous continuous_const).inter (isClosed_le hW_cont continuous_const)
    obtain ⟨M₁, hM₁⟩ := Filter.eventually_atTop.mp
      (Filter.tendsto_atTop.mp hn.classK.tendsto_atTop (Real.exp (W p₀)))
    let M₁' := max M₁ 0
    have hR1_pos : 0 ≤ 3 * M₁' := by positivity
    let R₁ := Real.sqrt (3 * M₁')
    have hWp₀_nonneg : 0 ≤ W p₀ := by
      rw [hW_eq]; exact adaptiveCLF_nonneg hn hb₁ hb₂ hμ₁ hμ₂ _ _ _
    let R₂ := 1 / b₁ + Real.sqrt (W p₀ * (2 * μ₁ / b₁))
    let R₃ := 1 / b₂ + Real.sqrt (W p₀ * (2 * μ₂ / b₂))
    let R := max R₁ (max R₂ R₃)
    refine (isCompact_closedBall (0 : E) R).of_isClosed_subset hcl fun p hp ↦ ?_
    have hWp : W p ≤ W p₀ := hp.2
    rw [hW_eq, adaptiveCLF_eq] at hWp
    have hlog_nonneg : 0 ≤ Real.log (1 + n (globalCLF p.1)) :=
      Real.log_nonneg (by linarith [hn.nonneg (globalCLF_nonneg p.1)])
    have ht1_nonneg : 0 ≤ (b₁ / (2 * μ₁)) * (paramErr b₁ p.2.1) ^ 2 := by positivity
    have ht2_nonneg : 0 ≤ (b₂ / (2 * μ₂)) * (paramErr b₂ p.2.2) ^ 2 := by positivity
    have hlog_le : Real.log (1 + n (globalCLF p.1)) ≤ W p₀ := by linarith
    have hn_le : 1 + n (globalCLF p.1) ≤ Real.exp (W p₀) := by
      have := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (hn.one_add_pos (globalCLF_nonneg p.1))] at this
    have hV_le : globalCLF p.1 ≤ M₁' := by
      by_contra hlt
      have hge : M₁ ≤ globalCLF p.1 := le_trans (le_max_left M₁ 0) (not_le.mp hlt).le
      linarith [hM₁ (globalCLF p.1) hge]
    have hnorm1 : ‖p.1‖ ≤ R₁ := by
      have hsq : ‖p.1‖ ^ 2 ≤ 3 * M₁' := by linarith [one_third_norm_sq_le_globalCLF p.1]
      exact Real.le_sqrt_of_sq_le hsq
    have hnorm2 : ‖p.2.1‖ ≤ R₂ := by
      have hsq : (paramErr b₁ p.2.1) ^ 2 ≤ W p₀ * (2 * μ₁ / b₁) := by
        have h1 : (b₁ / (2 * μ₁)) * (paramErr b₁ p.2.1) ^ 2 ≤ W p₀ := by linarith
        have hpos : 0 < b₁ / (2 * μ₁) := by positivity
        calc (paramErr b₁ p.2.1) ^ 2
            = ((b₁ / (2 * μ₁)) * (paramErr b₁ p.2.1) ^ 2) * (2 * μ₁ / b₁) := by
                field_simp [hb₁.ne', hμ₁.ne']
          _ ≤ W p₀ * (2 * μ₁ / b₁) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have habs : |paramErr b₁ p.2.1| ≤ Real.sqrt (W p₀ * (2 * μ₁ / b₁)) :=
        Real.abs_le_sqrt hsq
      rw [paramErr_eq] at habs
      have htri : |p.2.1| ≤ |1 / b₁| + |1 / b₁ - p.2.1| := by
        simpa using norm_sub_le (1 / b₁) (1 / b₁ - p.2.1)
      rw [abs_of_pos (one_div_pos.mpr hb₁)] at htri
      rw [Real.norm_eq_abs]; linarith
    have hnorm3 : ‖p.2.2‖ ≤ R₃ := by
      have hsq : (paramErr b₂ p.2.2) ^ 2 ≤ W p₀ * (2 * μ₂ / b₂) := by
        have h1 : (b₂ / (2 * μ₂)) * (paramErr b₂ p.2.2) ^ 2 ≤ W p₀ := by linarith
        calc (paramErr b₂ p.2.2) ^ 2
            = ((b₂ / (2 * μ₂)) * (paramErr b₂ p.2.2) ^ 2) * (2 * μ₂ / b₂) := by
                field_simp [hb₂.ne', hμ₂.ne']
          _ ≤ W p₀ * (2 * μ₂ / b₂) := mul_le_mul_of_nonneg_right h1 (by positivity)
      have habs : |paramErr b₂ p.2.2| ≤ Real.sqrt (W p₀ * (2 * μ₂ / b₂)) :=
        Real.abs_le_sqrt hsq
      rw [paramErr_eq] at habs
      have htri : |p.2.2| ≤ |1 / b₂| + |1 / b₂ - p.2.2| := by
        simpa using norm_sub_le (1 / b₂) (1 / b₂ - p.2.2)
      rw [abs_of_pos (one_div_pos.mpr hb₂)] at htri
      rw [Real.norm_eq_abs]; linarith
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Prod.norm_def]
    exact max_le (le_trans hnorm1 (le_max_left _ _))
      (le_trans (max_le (le_trans hnorm2 (le_max_left _ _)) (le_trans hnorm3 (le_max_right _ _)))
        (le_max_right _ _))
  obtain ⟨γ, hγ0, hγ⟩ := ODE.exists_globalForward_of_continuous_lyapunov hv_cont hW_fderiv hWv 0
    (fun _ ↦ rfl) hK
  let Ξ : ℝ → PolarState := fun t ↦ (γ t).1
  let epsHat1 : ℝ → ℝ := fun t ↦ (γ t).2.1
  let epsHat2 : ℝ → ℝ := fun t ↦ (γ t).2.2
  have hΞ0 : Ξ 0 = Ξ₀ := congrArg Prod.fst hγ0
  have heps1_0 : epsHat1 0 = epsHat1₀ := congrArg (fun p : E ↦ p.2.1) hγ0
  have heps2_0 : epsHat2 0 = epsHat2₀ := congrArg (fun p : E ↦ p.2.2) hγ0
  have hΞ_desing : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (desingularizedRhs (Ξ t) (-b₁ * epsHat1 t * lieDerivBarG1 (Ξ t))
        (-b₂ * epsHat2 t * lieDerivG2 (Ξ t))) (Ici 0) t := fun t ht ↦
    pFst.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2.2.1
  have heps1_deriv : ∀ t ≥ 0, HasDerivWithinAt epsHat1 (adaptUpdate1 n n' μ₁ (Ξ t)) (Ici 0) t :=
    fun t ht ↦ pSnd1.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2.2.1
  have heps2_deriv : ∀ t ≥ 0, HasDerivWithinAt epsHat2 (adaptUpdate2 n n' μ₂ (Ξ t)) (Ici 0) t :=
    fun t ht ↦ pSnd2.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2.2.1
  have hρ_pos : ∀ t ≥ 0, 0 < rho (Ξ t) :=
    forward_invariant_rho_of_desingularized hΞ_desing
      (fun t ht ↦ (heps1_deriv t ht).continuousWithinAt) (hΞ0.symm ▸ hρ₀)
  have hΞ_plant : ∀ t ≥ 0, HasDerivWithinAt Ξ
      (adaptivePlantRhs b₁ b₂ (Ξ t) (adaptForwardVel (Ξ t) (epsHat1 t))
        (adaptSteerRate (Ξ t) (epsHat2 t))) (Ici 0) t := by
    intro t ht
    convert hΞ_desing t ht using 1
    rw [adaptivePlantRhs_eq_desingularizedRhs (hρ_pos t ht).ne', mul_div_assoc,
      adaptForwardVel_div_rho (hρ_pos t ht).ne', adaptSteerRate_eq]
    ring_nf
  refine ⟨Ξ, epsHat1, epsHat2, hΞ0, heps1_0, heps2_0, ⟨hΞ_plant, heps1_deriv, heps2_deriv⟩, hρ_pos,
    fun t ht ↦ ?_⟩
  have hW_le := (hγ t ht).2.1
  rw [hW_eq, hW_eq] at hW_le
  exact hW_le

/-! ### Inflection Counterexample to Bare $n \in \mathcal{K}_\infty \cap C^1$ Convergence -/

/-- Counterexample showing that bare $n \in \mathcal{K}_\infty \cap C^1([0, \infty))$ (without
strict positivity $n' > 0$ on $(0, \infty)$) is not sufficient for $\Xi(t) \to 0$ in Theorem 2:
with $n(r) = (r - 1)^3 + 1$ ($n'(1) = 0$) and $\Xi(t) \equiv (1, 0, 0)$, the system remains at
the nonzero equilibrium $(1, 0, 0)$ for all $t \ge 0$. -/
theorem theorem2_inflection_counterexample :
    ∃ (n n' : ℝ → ℝ) (Ξ : ℝ → PolarState) (epsHat1 epsHat2 : ℝ → ℝ),
      IsC1ClassKInf n n' ∧
      IsAdaptiveClosedLoop n n' 1 1 1 1 Ξ epsHat1 epsHat2 ∧
      0 < rho (Ξ 0) ∧ ¬ Tendsto Ξ atTop (𝓝 0) := by
  let n : ℝ → ℝ := fun r ↦ (r - 1) ^ 3 + 1
  let n' : ℝ → ℝ := fun r ↦ 3 * (r - 1) ^ 2
  have hn_classK : ODE.IsClassKInf n := by
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · exact (((continuousOn_id.sub continuousOn_const).pow 3).add continuousOn_const)
    · norm_num [n]
    · intro x _ y _ hxy
      have hsub : x - 1 < y - 1 := sub_lt_sub_right hxy 1
      have hpow : (x - 1) ^ 3 < (y - 1) ^ 3 :=
        (Odd.strictMono_pow (⟨1, rfl⟩ : Odd 3)) hsub
      dsimp only [n]; linarith
    · have hsub : Tendsto (fun r : ℝ ↦ r - 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop (-1) tendsto_id
      have hpow : Tendsto (fun r : ℝ ↦ (r - 1) ^ 3) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp hsub
      exact tendsto_atTop_add_const_right atTop 1 hpow
  have hn : IsC1ClassKInf n n' := {
    classK := hn_classK
    continuousOn_deriv :=
      (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
    hasDerivWithinAt := fun r _ ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ x - 1) 1 r := by
        simpa using (hasDerivAt_id' r).sub_const (1 : ℝ)
      have h2 := (h1.pow 3).add_const (1 : ℝ)
      have h3 : HasDerivAt n (n' r) r := by
        convert h2 using 1; dsimp only [n']; ring
      exact h3.hasDerivWithinAt }
  let Ξ₀ := mkPolarState 1 0 0
  let Ξ : ℝ → PolarState := fun _ ↦ Ξ₀
  let epsHat1 : ℝ → ℝ := fun _ ↦ 0
  let epsHat2 : ℝ → ℝ := fun _ ↦ 0
  have hV0 : globalCLF Ξ₀ = 1 := by simp [Ξ₀, globalCLF_mkPolarState]
  have hn'1 : n' 1 = 0 := by norm_num [n']
  have hup1 : adaptUpdate1 n n' 1 Ξ₀ = 0 := by simp [adaptUpdate1_eq, hV0, hn'1]
  have hup2 : adaptUpdate2 n n' 1 Ξ₀ = 0 := by simp [adaptUpdate2_eq, hV0, hn'1]
  have hrhs0 : adaptivePlantRhs 1 1 Ξ₀ (adaptForwardVel Ξ₀ 0) (adaptSteerRate Ξ₀ 0) = 0 := by
    simp [adaptivePlantRhs_def, adaptForwardVel_eq, adaptSteerRate_eq]
  refine ⟨n, n', Ξ, epsHat1, epsHat2, hn, ⟨?_, ?_, ?_⟩, by simp [Ξ, Ξ₀], ?_⟩
  · intro t _; rw [hrhs0]; exact hasDerivWithinAt_const t (Ici 0) Ξ₀
  · intro t _; rw [hup1]; exact hasDerivWithinAt_const t (Ici 0) 0
  · intro t _; rw [hup2]; exact hasDerivWithinAt_const t (Ici 0) 0
  · intro htend
    have hEq : Ξ₀ = 0 := tendsto_nhds_unique tendsto_const_nhds htend
    have hρ : rho Ξ₀ = 0 := by rw [hEq, rho_zero]
    simp [Ξ₀] at hρ

/-! ### Counterexamples to Literal Eq. `(32)` Overshoot Constants -/

private noncomputable def eq32N (r : ℝ) : ℝ :=
  10000 * r / (1 + 9999 * r) + r / 1500000

private noncomputable def eq32NDeriv (r : ℝ) : ℝ :=
  10000 / (1 + 9999 * max 0 r) ^ 2 + 1 / 1500000

private theorem isClassKInf_eq32N : ODE.IsClassKInf eq32N := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · exact ((continuousOn_const.mul continuousOn_id).div
      (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun x hx ↦ by
        have hx0 : 0 ≤ x := hx
        simp only [Pi.add_apply, Pi.mul_apply, id_eq]
        linarith).add
      (continuousOn_id.div_const (1500000 : ℝ))
  · norm_num [eq32N]
  · intro x hx y hy hxy
    have hx0 : 0 ≤ x := hx
    have hy0 : 0 ≤ y := hy
    dsimp only [eq32N]
    have h1 : 10000 * x / (1 + 9999 * x) < 10000 * y / (1 + 9999 * y) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · refine Filter.tendsto_atTop.mpr fun M ↦
      Filter.eventually_atTop.mpr ⟨max 0 (1500000 * M), fun r hr ↦ ?_⟩
    have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr
    have h1 : 0 ≤ 10000 * r / (1 + 9999 * r) := by positivity
    have h2 : M ≤ r / 1500000 := by linarith [le_trans (le_max_right (0 : ℝ) (1500000 * M)) hr]
    dsimp only [eq32N]; linarith

private theorem eq32N_hasDerivAt {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt eq32N (eq32NDeriv r) r := by
  have hd1 : HasDerivAt (fun x : ℝ ↦ 10000 * x) 10000 r := by
    simpa using (hasDerivAt_id' r).const_mul (10000 : ℝ)
  have hd2 : HasDerivAt (fun x : ℝ ↦ 1 + 9999 * x) 9999 r := by
    simpa using ((hasDerivAt_id' r).const_mul (9999 : ℝ)).const_add (1 : ℝ)
  have hd3 : HasDerivAt (fun x : ℝ ↦ x / 1500000) (1 / 1500000) r := by
    simpa using (hasDerivAt_id' r).div_const (1500000 : ℝ)
  refine ((hd1.fun_div hd2 (by linarith)).fun_add hd3).congr_deriv ?_
  rw [eq32NDeriv, max_eq_right hr]; field_simp [show 1 + 9999 * r ≠ 0 by linarith]; ring

private theorem isC1ClassKInf_eq32N : IsC1ClassKInf eq32N eq32NDeriv := {
  classK := isClassKInf_eq32N
  continuousOn_deriv := ((continuous_const.div
    ((continuous_const.add (continuous_const.mul
      (continuous_const.max continuous_id))).pow 2)
    fun x ↦ by
      have hpos : 0 < (1 + 9999 * max 0 x) ^ 2 :=
        sq_pos_of_pos (by linarith [le_max_left (0 : ℝ) x])
      exact hpos.ne').add continuous_const).continuousOn
  hasDerivWithinAt := fun r hr ↦ (eq32N_hasDerivAt hr).hasDerivWithinAt }

private theorem eq32_exp_60_lt : Real.exp (60 / 100 : ℝ) < 1 + eq32N (1 / 300) := by
  have h88 : (88 / 100 : ℝ) ≤ (Real.exp (12 / 100 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(12 / 100 : ℝ))]
  have hinv : Real.exp (12 / 100 : ℝ) ≤ (88 / 100 : ℝ)⁻¹ :=
    (le_inv_comm₀ (by norm_num : (0 : ℝ) < 88 / 100) (Real.exp_pos _)).mp h88
  have hpow : Real.exp (60 / 100 : ℝ) ≤ ((88 / 100 : ℝ)⁻¹) ^ 5 := by
    have h60 : (60 / 100 : ℝ) = (5 : ℕ) * (12 / 100 : ℝ) := by norm_num
    rw [h60, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hinv 5
  have hpow_lt : ((88 / 100 : ℝ)⁻¹) ^ 5 < 1 + 97 / 100 := by
    have heq : ((88 / 100 : ℝ)⁻¹) ^ 5 = (25 / 22 : ℝ) ^ 5 := by norm_num
    rw [heq]; norm_num
  have hn1300 : 97 / 100 < eq32N (1 / 300) := by norm_num [eq32N]
  linarith

private theorem eq32_exp_158_ge : (48 / 10 : ℝ) ≤ Real.exp (158 / 100 : ℝ) := by
  have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 158 / 1000 by norm_num) 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have h1 : (117 / 100 : ℝ) ≤ Real.exp (158 / 1000 : ℝ) := by norm_num at hsum; linarith
  have h10 : (117 / 100 : ℝ) ^ 10 ≤ (Real.exp (158 / 1000 : ℝ)) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) h1 10
  rw [← Real.exp_nat_mul] at h10
  have hnum : (48 / 10 : ℝ) ≤ (117 / 100 : ℝ) ^ 10 := by norm_num
  norm_num at h10; linarith

private theorem eq32_exp_102_sub_one_lt : Real.exp (102 / 100 : ℝ) - 1 < 181 / 100 := by
  have h98 : (98 / 100 : ℝ) ≤ (Real.exp (2 / 100 : ℝ))⁻¹ := by
    rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-(2 / 100 : ℝ))]
  have hinv : Real.exp (2 / 100 : ℝ) ≤ (98 / 100 : ℝ)⁻¹ :=
    (le_inv_comm₀ (by norm_num : (0 : ℝ) < 98 / 100) (Real.exp_pos _)).mp h98
  have hpow : Real.exp (102 / 100 : ℝ) ≤ ((98 / 100 : ℝ)⁻¹) ^ 51 := by
    have h102 : (102 / 100 : ℝ) = (51 : ℕ) * (2 / 100 : ℝ) := by norm_num
    rw [h102, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le hinv 51
  have hpow_lt : ((98 / 100 : ℝ)⁻¹) ^ 51 < 281 / 100 := by
    have heq : ((98 / 100 : ℝ)⁻¹) ^ 51 = (50 / 49 : ℝ) ^ 51 := by norm_num
    rw [heq]; norm_num
  linarith

/-- Static sublevel counterexample showing that the adaptive CLF sublevel inequality Eq. `(29)`
($V_{\mathrm{a}}(\Xi_1, \hat{\varepsilon}_{1,1}, \hat{\varepsilon}_{2,1}) \le
V_{\mathrm{a}}(\Xi_0, \hat{\varepsilon}_{1,0}, \hat{\varepsilon}_{2,0})$) does not in general
imply the literal Eq. `(32)` overshoot bound
$\Upsilon_1 \le a_1^{-1}(M(e^{m\,a_2(\Upsilon_0)} - 1))$ with
$M = \max\{1, c_2/c_1\}$ and $m = \max\{c_2, 1/c_2\}$. -/
theorem theorem2_eq32_sublevel_counterexample :
    ∃ (n n' α₁ α₂ : ℝ → ℝ) (b₁ b₂ μ₁ μ₂ : ℝ)
      (Ξ₀ Ξ₁ : PolarState) (epsHat1₀ epsHat2₀ epsHat1₁ epsHat2₁ : ℝ),
      IsC1ClassKInf n n' ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      (∀ Ξ : PolarState, α₁ ‖Ξ‖ ≤ globalCLF Ξ) ∧
      (∀ Ξ : PolarState, globalCLF Ξ ≤ α₂ ‖Ξ‖) ∧
      0 < b₁ ∧ 0 < b₂ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
      0 < rho Ξ₀ ∧ 0 < rho Ξ₁ ∧
      adaptiveCLF n b₁ b₂ μ₁ μ₂ Ξ₁ epsHat1₁ epsHat2₁ ≤
        adaptiveCLF n b₁ b₂ μ₁ μ₂ Ξ₀ epsHat1₀ epsHat2₀ ∧
      invClassKInfty (adaptClassKLower n α₁)
        (max 1 (adaptWeightMax b₁ b₂ μ₁ μ₂ / adaptWeightMin b₁ b₂ μ₁ μ₂) *
          (Real.exp (max (adaptWeightMax b₁ b₂ μ₁ μ₂) (1 / adaptWeightMax b₁ b₂ μ₁ μ₂) *
            adaptClassKUpper n α₂
              (adaptTotalNorm Ξ₀ (paramErr b₁ epsHat1₀) (paramErr b₂ epsHat2₀))) - 1)) <
        adaptTotalNorm Ξ₁ (paramErr b₁ epsHat1₁) (paramErr b₂ epsHat2₁) := by
  have hα₁ : ODE.IsClassKInf (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 2) :=
    isClassKInfty_const_mul_sq (by norm_num)
  have hα₂ : ODE.IsClassKInf (fun r : ℝ ↦ 3 * r ^ 2) :=
    isClassKInfty_const_mul_sq (by norm_num)
  obtain ⟨u₁, hu₁_dom, hu₁_eq⟩ :=
    (isClassKInftyOn_top_iff_isClassKInf.mpr isClassKInf_eq32N).surjOn_Ici
      (show 0 ≤ Real.exp (158 / 100 : ℝ) - 1 by linarith [eq32_exp_158_ge])
  have hu₁_nonneg : 0 ≤ u₁ := (inDomain_top u₁).mp hu₁_dom
  have hu₁_large : (4185000 : ℝ) < u₁ := by
    have hrat : 10000 * u₁ / (1 + 9999 * u₁) < 101 / 100 := by
      rw [div_lt_iff₀ (by linarith)]; linarith
    have hn_u₁ : 10000 * u₁ / (1 + 9999 * u₁) + u₁ / 1500000 = Real.exp (158 / 100 : ℝ) - 1 :=
      hu₁_eq
    linarith [eq32_exp_158_ge]
  have hu₁_pos : 0 < u₁ := by linarith
  set ρ₁ := Real.sqrt u₁
  have hρ₁_pos : 0 < ρ₁ := Real.sqrt_pos.mpr hu₁_pos
  have hρ₁_sq : ρ₁ ^ 2 = u₁ := Real.sq_sqrt hu₁_nonneg
  let Ξ₀ := mkPolarState (Real.sqrt (1 / 300)) 0 0
  let Ξ₁ := mkPolarState ρ₁ 0 0
  refine ⟨eq32N, eq32NDeriv, (fun r ↦ (1 / 3 : ℝ) * r ^ 2), (fun r ↦ 3 * r ^ 2), 2, 2, 1, 1,
    Ξ₀, Ξ₁, 1 / 2 - Real.sqrt (299 / 300), 1 / 2, 1 / 2, 1 / 2,
    isC1ClassKInf_eq32N, hα₁, hα₂,
    one_third_norm_sq_le_globalCLF, globalCLF_le_three_mul_norm_sq,
    by norm_num, by norm_num, zero_lt_one, zero_lt_one,
    by simp [Ξ₀], by simp [Ξ₁, hρ₁_pos], ?_, ?_⟩
  · have hV₀ : globalCLF Ξ₀ = 1 / 300 := by simp [Ξ₀, globalCLF_mkPolarState]
    have hV₁ : globalCLF Ξ₁ = u₁ := by simp [Ξ₁, globalCLF_mkPolarState, hρ₁_sq]
    have herr1₀ : paramErr 2 (1 / 2 - Real.sqrt (299 / 300)) = Real.sqrt (299 / 300) := by
      rw [paramErr_eq]; ring
    have herr2₀ : paramErr 2 (1 / 2 : ℝ) = 0 := paramErr_one_div 2
    rw [adaptiveCLF_eq, adaptiveCLF_eq, hV₀, hV₁, herr1₀, herr2₀,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 299 / 300), hu₁_eq, add_sub_cancel, Real.log_exp]
    have hlog0 : 60 / 100 < Real.log (1 + eq32N (1 / 300)) := by
      have := Real.log_lt_log (Real.exp_pos _) eq32_exp_60_lt; rwa [Real.log_exp] at this
    linarith
  · have hnorm₀ : ‖Ξ₀‖ ^ 2 = 1 / 300 := by simp [Ξ₀]
    have herr1₀ : paramErr 2 (1 / 2 - Real.sqrt (299 / 300)) = Real.sqrt (299 / 300) := by
      rw [paramErr_eq]; ring
    have herr2₀ : paramErr 2 (1 / 2 : ℝ) = 0 := paramErr_one_div 2
    have hups₀ :
        adaptTotalNorm Ξ₀ (paramErr 2 (1 / 2 - Real.sqrt (299 / 300))) (paramErr 2 (1 / 2)) =
          1 := by
      rw [adaptTotalNorm_eq, hnorm₀, herr1₀, herr2₀,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 299 / 300)]
      norm_num
    have ha₂₀ : adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2) 1 ≤ 102 / 100 := by
      rw [adaptClassKUpper_eq]; norm_num [eq32N]
    have hc₁ : adaptWeightMin 2 2 1 1 = 1 := by rw [adaptWeightMin_eq]; norm_num
    have hc₂ : adaptWeightMax 2 2 1 1 = 1 := by rw [adaptWeightMax_eq]; norm_num
    have hnorm₁ : ‖Ξ₁‖ ^ 2 = u₁ := by simp [Ξ₁, hρ₁_sq]
    have hups₁ : adaptTotalNorm Ξ₁ (paramErr 2 (1 / 2)) (paramErr 2 (1 / 2)) = ρ₁ := by
      rw [adaptTotalNorm_eq, hnorm₁, paramErr_one_div, zero_pow two_ne_zero, add_zero, add_zero,
        ← hρ₁_sq, Real.sqrt_sq hρ₁_pos.le]
    have ha₁_low := isClassKInfty_adaptClassKLower isC1ClassKInf_eq32N hα₁
    have hexp_le :
        Real.exp (1 * adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2) 1) - 1 < 181 / 100 := by
      have h1 : Real.exp (1 * adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2) 1) ≤
          Real.exp (102 / 100 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      linarith [eq32_exp_102_sub_one_lt]
    have hmin_gt :
        (181 / 100 : ℝ) < adaptClassKLower eq32N (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 2) ρ₁ := by
      rw [adaptClassKLower_eq, hρ₁_sq, lt_min_iff]
      refine ⟨?_, by linarith⟩
      dsimp only [eq32N]
      have hr : (99 / 100 : ℝ) ≤ 10000 * (1 / 3 * u₁) / (1 + 9999 * (1 / 3 * u₁)) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      linarith
    have hpos_a2 : 0 ≤ adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2) 1 := by
      rw [adaptClassKUpper_eq]; norm_num
    rw [hups₀, hc₁, hc₂, hups₁]
    norm_num at hexp_le ⊢
    by_contra hle; push Not at hle
    have hbound :=
      (le_invClassKInfty_iff ha₁_low hρ₁_pos.le
        (by linarith [Real.one_le_exp hpos_a2])).mp hle
    linarith

/-- **Genuine closed-loop trajectory counterexample to literal Eq. `(32)`**:
constructs an actual solution of `IsAdaptiveClosedLoop` (starting at
$\Xi_0 = (\sqrt{1/300}, 0, 0)$, $\hat{\varepsilon}_1(0) = -1$, $\hat{\varepsilon}_2(0) = 1/2$
with $b_1 = 200, b_2 = 2, \mu_1 = 100, \mu_2 = 1$) whose overshoot at the crossing time
$\hat{\varepsilon}_1(t) = 0$ strictly violates the literal Eq. `(32)` bound with
$M = \max\{1, c_2/c_1\} = 1$ and $m = \max\{c_2, 1/c_2\} = 1$. -/
theorem theorem2_eq32_trajectory_counterexample :
    ∃ (n n' α₁ α₂ : ℝ → ℝ) (b₁ b₂ μ₁ μ₂ : ℝ)
      (Ξ : ℝ → PolarState) (epsHat1 epsHat2 : ℝ → ℝ),
      IsC1ClassKInf n n' ∧ ODE.IsClassKInf α₁ ∧ ODE.IsClassKInf α₂ ∧
      (∀ x : PolarState, α₁ ‖x‖ ≤ globalCLF x) ∧
      (∀ x : PolarState, globalCLF x ≤ α₂ ‖x‖) ∧
      0 < b₁ ∧ 0 < b₂ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧
      0 < rho (Ξ 0) ∧
      IsAdaptiveClosedLoop n n' b₁ b₂ μ₁ μ₂ Ξ epsHat1 epsHat2 ∧
      ∃ t ≥ 0,
        invClassKInfty (adaptClassKLower n α₁)
          (max 1 (adaptWeightMax b₁ b₂ μ₁ μ₂ / adaptWeightMin b₁ b₂ μ₁ μ₂) *
            (Real.exp (max (adaptWeightMax b₁ b₂ μ₁ μ₂) (1 / adaptWeightMax b₁ b₂ μ₁ μ₂) *
              adaptClassKUpper n α₂
                (adaptTotalNorm (Ξ 0) (paramErr b₁ (epsHat1 0)) (paramErr b₂ (epsHat2 0)))) -
              1)) <
          adaptTotalNorm (Ξ t) (paramErr b₁ (epsHat1 t)) (paramErr b₂ (epsHat2 t)) := by
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let p0 : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0
  let p1 : E₂ →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
  let v₂ : E₂ → E₂ := fun q ↦
    !₂[-400 * q 1 * (q 0) ^ 3, 400 * (eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (q 0) ^ 4]
  have hv₂_cont : Continuous v₂ := by
    have hq0 : Continuous p0 := p0.continuous
    have hq1 : Continuous p1 := p1.continuous
    have hn_sq : Continuous (fun q : E₂ ↦ eq32N ((q 0) ^ 2)) :=
      isClassKInf_eq32N.isClassK.continuousOn.comp_continuous (hq0.pow 2) fun q ↦ sq_nonneg (q 0)
    have hn'_sq : Continuous (fun q : E₂ ↦ eq32NDeriv ((q 0) ^ 2)) :=
      isC1ClassKInf_eq32N.continuousOn_deriv.comp_continuous (hq0.pow 2) fun q ↦ sq_nonneg (q 0)
    have hfrac : Continuous (fun q : E₂ ↦ eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) :=
      hn'_sq.div (continuous_const.add hn_sq) fun q ↦
        (isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (q 0))).ne'
    have hpi : Continuous (fun q : E₂ ↦
        ![-400 * q 1 * (q 0) ^ 3,
          400 * (eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (q 0) ^ 4]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact ((continuous_const.mul hq1).mul (hq0.pow 3))
      · exact ((continuous_const.mul hfrac).mul (hq0.pow 4))
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi
  let W₂ : E₂ → ℝ := fun q ↦ Real.log (1 + eq32N ((q 0) ^ 2)) + (1 / 200 - q 1) ^ 2
  let W₂' : E₂ → E₂ →L[ℝ] ℝ := fun q ↦
    ((eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (2 * q 0)) • p0 +
      (-2 * (1 / 200 - q 1)) • p1
  have hW₂_fderiv : ∀ q : E₂, HasFDerivAt W₂ (W₂' q) q := fun q ↦ by
    have hq0 : HasFDerivAt (fun x : E₂ ↦ x 0) p0 q := p0.hasFDerivAt
    have hq1 : HasFDerivAt (fun x : E₂ ↦ x 1) p1 q := p1.hasFDerivAt
    have hsq : HasFDerivAt (fun x : E₂ ↦ (x 0) ^ 2) ((2 * q 0) • p0) q := by
      simpa only [pow_two, two_mul, add_smul] using hq0.fun_mul hq0
    have hn_comp : HasFDerivAt (fun x : E₂ ↦ eq32N ((x 0) ^ 2))
        ((eq32NDeriv ((q 0) ^ 2) * (2 * q 0)) • p0) q := by
      simpa [Function.comp_def, smul_smul] using
        (eq32N_hasDerivAt (sq_nonneg (q 0))).comp_hasFDerivAt q hsq
    have hlog : HasFDerivAt (fun x : E₂ ↦ Real.log (1 + eq32N ((x 0) ^ 2)))
        (((eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (2 * q 0)) • p0) q := by
      refine ((hn_comp.const_add (1 : ℝ)).log
        (isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (q 0))).ne').congr_fderiv ?_
      ext h; simp [smul_apply, smul_eq_mul]; ring
    have herr : HasFDerivAt (fun x : E₂ ↦ (1 / 200 - x 1) ^ 2) ((-2 * (1 / 200 - q 1)) • p1) q := by
      have hp : HasFDerivAt (fun x : E₂ ↦ 1 / 200 - x 1) (-p1) q := by
        have h := hq1.neg.const_add (1 / 200 : ℝ)
        exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp [sub_eq_add_neg])
      refine (hp.pow 2).congr_fderiv ?_
      ext h; simp [smul_apply, smul_eq_mul, nsmul_eq_mul]
    exact hlog.add herr
  have hW₂_cont : Continuous W₂ :=
    continuous_iff_continuousAt.mpr fun q ↦ (hW₂_fderiv q).continuousAt
  have hW₂_v : ∀ q : E₂, W₂' q (v₂ q) ≤ 0 := fun q ↦ by
    have h0 : p0 (v₂ q) = -400 * q 1 * (q 0) ^ 3 := rfl
    have h1 : p1 (v₂ q) = 400 * (eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (q 0) ^ 4 :=
      rfl
    have heval : W₂' q (v₂ q) =
        -4 * (eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (q 0) ^ 4 := by
      simp only [W₂', add_apply, smul_apply, smul_eq_mul, h0, h1]
      ring
    rw [heval]
    have hn'_pos : 0 ≤ eq32NDeriv ((q 0) ^ 2) :=
      isC1ClassKInf_eq32N.deriv_nonneg (sq_nonneg (q 0))
    have h1n_pos : 0 < 1 + eq32N ((q 0) ^ 2) := isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (q 0))
    have hprod : 0 ≤ 4 * (eq32NDeriv ((q 0) ^ 2) / (1 + eq32N ((q 0) ^ 2))) * (q 0) ^ 4 := by
      positivity
    linarith
  let q₀ : E₂ := !₂[Real.sqrt (1 / 300), -1]
  let φ₂ : E₂ →L[ℝ] ℝ := 0
  have hK₂ : IsCompact {q : E₂ | φ₂ q = φ₂ q₀ ∧ W₂ q ≤ W₂ q₀} := by
    have hcl : IsClosed {q : E₂ | φ₂ q = φ₂ q₀ ∧ W₂ q ≤ W₂ q₀} :=
      (isClosed_eq φ₂.continuous continuous_const).inter (isClosed_le hW₂_cont continuous_const)
    let B₀ := Real.sqrt (1500000 * Real.exp (W₂ q₀))
    let B₁ := 1 / 200 + Real.sqrt (W₂ q₀)
    let R := Real.sqrt (B₀ ^ 2 + B₁ ^ 2)
    refine (isCompact_closedBall (0 : E₂) R).of_isClosed_subset hcl fun q hq ↦ ?_
    have hWq : W₂ q ≤ W₂ q₀ := hq.2
    dsimp only [W₂] at hWq
    have hlog_nonneg : 0 ≤ Real.log (1 + eq32N ((q 0) ^ 2)) :=
      Real.log_nonneg (by linarith [isC1ClassKInf_eq32N.nonneg (sq_nonneg (q 0))])
    have hsq_nonneg : 0 ≤ (1 / 200 - q 1) ^ 2 := sq_nonneg _
    have hlog_le : Real.log (1 + eq32N ((q 0) ^ 2)) ≤ W₂ q₀ := by
      dsimp only [W₂]; linarith
    have hn_le : 1 + eq32N ((q 0) ^ 2) ≤ Real.exp (W₂ q₀) := by
      have := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (q 0)))] at this
    have hq0_sq : (q 0) ^ 2 ≤ 1500000 * Real.exp (W₂ q₀) := by
      have hrat : 0 ≤ 10000 * (q 0) ^ 2 / (1 + 9999 * (q 0) ^ 2) := by positivity
      dsimp only [eq32N] at hn_le
      linarith
    have hq1_abs : |q 1| ≤ B₁ := by
      have h1 : (1 / 200 - q 1) ^ 2 ≤ W₂ q₀ := by
        dsimp only [W₂]; linarith
      have habs := Real.abs_le_sqrt h1
      have htri : |q 1| ≤ |1 / 200| + |1 / 200 - q 1| := by
        simpa using norm_sub_le (1 / 200 : ℝ) (1 / 200 - q 1)
      norm_num at htri
      dsimp only [B₁]
      linarith
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    refine Real.sqrt_le_sqrt ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have h1 : (q 0) ^ 2 ≤ B₀ ^ 2 := by
      rwa [Real.sq_sqrt (by positivity)]
    have h2 : (q 1) ^ 2 ≤ B₁ ^ 2 := by
      rw [← sq_abs (q 1)]
      exact pow_le_pow_left₀ (abs_nonneg _) hq1_abs 2
    linarith
  obtain ⟨γ, hγ0, hγ⟩ := ODE.exists_globalForward_of_continuous_lyapunov hv₂_cont hW₂_fderiv hW₂_v 0
    (fun _ ↦ rfl) hK₂
  let ρ : ℝ → ℝ := fun t ↦ (γ t) 0
  let epsHat1 : ℝ → ℝ := fun t ↦ (γ t) 1
  let epsHat2 : ℝ → ℝ := fun _ ↦ 1 / 2
  let Ξ : ℝ → PolarState := fun t ↦ mkPolarState (ρ t) 0 0
  have hρ_init : ρ 0 = Real.sqrt (1 / 300) := by simp [ρ, hγ0, q₀]
  have heps1_init : epsHat1 0 = -1 := by simp [epsHat1, hγ0, q₀]
  have hρ_deriv : ∀ t ≥ 0, HasDerivWithinAt ρ (-400 * epsHat1 t * (ρ t) ^ 3) (Ici 0) t :=
    fun t ht ↦ p0.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2.2.1
  have heps1_deriv : ∀ t ≥ 0, HasDerivWithinAt epsHat1
      (400 * (eq32NDeriv ((ρ t) ^ 2) / (1 + eq32N ((ρ t) ^ 2))) * (ρ t) ^ 4) (Ici 0) t :=
    fun t ht ↦ p1.hasFDerivAt.comp_hasDerivWithinAt t (hγ t ht).2.2.1
  have hρ_pos : ∀ t ≥ 0, 0 < ρ t := by
    have hρ_cont : ContinuousOn ρ (Ici 0) := fun t ht ↦ (hρ_deriv t ht).continuousWithinAt
    have heps1_cont : ContinuousOn epsHat1 (Ici 0) :=
      fun t ht ↦ (heps1_deriv t ht).continuousWithinAt
    let ϕ : ℝ → ℝ := fun s ↦ -400 * epsHat1 s * (ρ s) ^ 2
    let ϕ_ext : ℝ → ℝ := fun s ↦ ϕ (max s 0)
    have hϕ_ext_cont : Continuous ϕ_ext :=
      ((continuousOn_const.mul heps1_cont).mul (hρ_cont.pow 2)).comp_continuous
        (continuous_id.max continuous_const) fun s ↦ le_max_right s 0
    let I : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in (0 : ℝ)..t, ϕ_ext s)
    have hint_deriv : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, ϕ_ext s) (ϕ_ext t) t :=
      fun t ↦ intervalIntegral.integral_hasDerivAt_right (hϕ_ext_cont.intervalIntegrable 0 t)
        (hϕ_ext_cont.stronglyMeasurableAtFilter volume (nhds t)) hϕ_ext_cont.continuousAt
    have hI_deriv : ∀ t ≥ 0, HasDerivWithinAt I (-ϕ t * I t) (Ici 0) t := fun t ht ↦ by
      have h := hint_deriv t; rw [show ϕ_ext t = ϕ t by simp [ϕ_ext, max_eq_left ht]] at h
      exact (by simpa [I, mul_comm] using h.neg.exp : HasDerivAt I (-ϕ t * I t) t).hasDerivWithinAt
    have hprod_deriv : ∀ t ≥ 0, HasDerivWithinAt (fun s ↦ ρ s * I s) 0 (Ici 0) t := fun t ht ↦
      (((hρ_deriv t ht).congr_deriv (show -400 * epsHat1 t * (ρ t) ^ 3 = ϕ t * ρ t by
        dsimp only [ϕ]; ring)).mul (hI_deriv t ht)).congr_deriv (by ring)
    have hprod_cont : ContinuousOn (fun s ↦ ρ s * I s) (Ici 0) :=
      hρ_cont.mul (Real.continuous_exp.comp
        (continuous_iff_continuousAt.mpr fun t ↦ (hint_deriv t).continuousAt).neg).continuousOn
    have hconst_Ioi : ∀ t ∈ Ioi (0 : ℝ), ρ t * I t = ρ 1 * I 1 := fun t ht ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy ↦ ((hprod_deriv y hy.le).hasDerivAt
          (Ici_mem_nhds hy)).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ((hprod_deriv y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv) ht zero_lt_one
    have h10 : ρ 1 * I 1 = ρ 0 * I 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst_Ioi x hx).symm))
      ((hprod_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    intro t ht
    have hprod_eq : ρ t * I t = ρ 0 := by
      have hI0 : I 0 = 1 := by simp [I]
      rcases eq_or_lt_of_le ht with rfl | hpos
      · simp [hI0]
      · rw [hconst_Ioi t hpos, h10, hI0, mul_one]
    have hρ₀_pos : 0 < ρ 0 := by rw [hρ_init]; positivity
    have hI_pos : 0 < I t := Real.exp_pos _
    nlinarith
  have hcl : IsAdaptiveClosedLoop eq32N eq32NDeriv 200 2 100 1 Ξ epsHat1 epsHat2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      have hmk : HasDerivWithinAt Ξ (mkPolarState (-400 * epsHat1 t * (ρ t) ^ 3) 0 0)
        (Ici 0) t := by
        refine (((hρ_deriv t ht).smul_const (mkPolarState 1 0 0)).congr (fun s _ ↦ ?_)
          ?_).congr_deriv ?_
        · ext i; fin_cases i <;> simp [Ξ, mkPolarState_def]
        · ext i; fin_cases i <;> simp [Ξ, mkPolarState_def]
        · ext i; fin_cases i <;> simp [mkPolarState_def]
      convert hmk using 1
      rw [adaptivePlantRhs_eq_desingularizedRhs (by simp [Ξ, (hρ_pos t ht).ne']), mul_div_assoc,
        adaptForwardVel_div_rho (by simp [Ξ, (hρ_pos t ht).ne']), adaptSteerRate_eq]
      have hg1 : lieDerivBarG1 (Ξ t) = -2 * (ρ t) ^ 2 := by
        have h := neg_half_lieDerivBarG1 (Ξ t)
        simp only [Ξ, rho_mkPolarState, delta_mkPolarState, gamma_mkPolarState, Real.cos_zero,
          mul_one, Real.sin_zero, zero_mul, sub_zero] at h
        linarith
      have hg2 : lieDerivG2 (Ξ t) = 0 := by
        have h := neg_half_lieDerivG2 (Ξ t)
        simp only [Ξ, delta_mkPolarState, gamma_mkPolarState, auxAngle_def, mul_zero,
          Real.arctan_zero, zero_div, add_zero] at h
        linarith
      rw [hg1, hg2]
      ext i; fin_cases i <;>
        simp [Ξ, desingularizedRhs_def, desingularizedVecField1_def, mkPolarState_def, rho_def,
          gamma_def]
      ring
    · intro t ht
      convert heps1_deriv t ht using 1
      have hg1 : lieDerivBarG1 (Ξ t) = -2 * (ρ t) ^ 2 := by
        have h := neg_half_lieDerivBarG1 (Ξ t)
        simp only [Ξ, rho_mkPolarState, delta_mkPolarState, gamma_mkPolarState, Real.cos_zero,
          mul_one, Real.sin_zero, zero_mul, sub_zero] at h
        linarith
      have hV : globalCLF (Ξ t) = (ρ t) ^ 2 := by simp [Ξ, globalCLF_mkPolarState]
      rw [adaptUpdate1_eq, hV, hg1]; ring
    · intro t ht
      have hg2 : lieDerivG2 (Ξ t) = 0 := by
        have h := neg_half_lieDerivG2 (Ξ t)
        simp only [Ξ, delta_mkPolarState, gamma_mkPolarState, auxAngle_def, mul_zero,
          Real.arctan_zero, zero_div, add_zero] at h
        linarith
      have hup : adaptUpdate2 eq32N eq32NDeriv 1 (Ξ t) = 0 := by rw [adaptUpdate2_eq, hg2]; ring
      rw [hup]; exact hasDerivWithinAt_const t (Ici 0) (1 / 2)
  have hfirst_int : ∀ t ≥ 0, W₂ (γ t) + (1 / 100 : ℝ) * epsHat1 t =
    W₂ q₀ + (1 / 100 : ℝ) * (-1) := by
    intro t ht
    let Φ : ℝ → ℝ := fun s ↦ W₂ (γ s) + (1 / 100 : ℝ) * epsHat1 s
    have hΦ_deriv : ∀ s ≥ 0, HasDerivWithinAt Φ 0 (Ici 0) s := fun s hs ↦ by
      have hW_s : HasDerivWithinAt (fun u ↦ W₂ (γ u)) (W₂' (γ s) (v₂ (γ s))) (Ici 0) s :=
        (hW₂_fderiv (γ s)).comp_hasDerivWithinAt s (hγ s hs).2.2.1
      have heps_s : HasDerivWithinAt (fun u ↦ (1 / 100 : ℝ) * epsHat1 u)
          ((1 / 100 : ℝ) *
            (400 * (eq32NDeriv ((ρ s) ^ 2) / (1 + eq32N ((ρ s) ^ 2))) * (ρ s) ^ 4)) (Ici 0) s :=
        (heps1_deriv s hs).const_mul (1 / 100)
      refine (hW_s.add heps_s).congr_deriv ?_
      have heval : W₂' (γ s) (v₂ (γ s)) =
          -4 * (eq32NDeriv ((ρ s) ^ 2) / (1 + eq32N ((ρ s) ^ 2))) * (ρ s) ^ 4 := by
        have h0 : p0 (v₂ (γ s)) = -400 * (γ s) 1 * ((γ s) 0) ^ 3 := rfl
        have h1 : p1 (v₂ (γ s)) =
            400 * (eq32NDeriv (((γ s) 0) ^ 2) / (1 + eq32N (((γ s) 0) ^ 2))) * ((γ s) 0) ^ 4 :=
          rfl
        simp only [W₂', add_apply, smul_apply, smul_eq_mul, h0, h1, ρ]
        ring
      rw [heval]; ring
    have hΦ_cont : ContinuousOn Φ (Ici 0) :=
      (hW₂_cont.comp_continuousOn fun s hs ↦ (hγ s hs).2.2.1.continuousWithinAt).add
        (continuousOn_const.mul fun s hs ↦ (heps1_deriv s hs).continuousWithinAt)
    have hconst_Ioi : ∀ s ∈ Ioi (0 : ℝ), Φ s = Φ 1 := fun s hs ↦
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
        (fun y hy ↦ ((hΦ_deriv y hy.le).hasDerivAt
          (Ici_mem_nhds hy)).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ ((hΦ_deriv y hy.le).hasDerivAt (Ici_mem_nhds hy)).deriv) hs zero_lt_one
    have h10 : Φ 1 = Φ 0 := tendsto_nhds_unique
      (tendsto_const_nhds.congr'
        (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx ↦ (hconst_Ioi x hx).symm))
      ((hΦ_cont 0 self_mem_Ici).tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self))
    have hΦ_eq : Φ t = Φ 0 := by
      rcases eq_or_lt_of_le ht with rfl | hpos
      · rfl
      · rw [hconst_Ioi t hpos, h10]
    simpa [Φ, epsHat1, hγ0, q₀] using hΦ_eq
  have hexists_nonneg : ∃ T ≥ 0, 0 ≤ epsHat1 T := by
    by_contra hneg; push Not at hneg
    have hρ_mono : MonotoneOn ρ (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun t ht ↦ (hρ_deriv t ht).continuousWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          exact ((hρ_deriv t ht.le).hasDerivAt
            (Ici_mem_nhds ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [interior_Ici] at ht
          rw [((hρ_deriv t ht.le).hasDerivAt (Ici_mem_nhds ht)).deriv]
          have h1 : epsHat1 t < 0 := hneg t ht.le
          have h2 : 0 < ρ t := hρ_pos t ht.le
          nlinarith [pow_pos h2 3])
    have hρ_ge : ∀ s ≥ 0, Real.sqrt (1 / 300) ≤ ρ s := fun s hs ↦
      hρ_init ▸ hρ_mono self_mem_Ici hs hs
    let c₀ : ℝ := 400 * ((1 / 1500000 : ℝ) / Real.exp (W₂ q₀)) * (1 / 90000 : ℝ)
    have hc₀_pos : 0 < c₀ := by positivity
    have heps1_slope : ∀ s ≥ 0, c₀ ≤ 400 * (eq32NDeriv ((ρ s) ^ 2) / (1 + eq32N ((ρ s) ^ 2))) *
        (ρ s) ^ 4 := fun s hs ↦ by
      have h1n_le : 1 + eq32N ((ρ s) ^ 2) ≤ Real.exp (W₂ q₀) := by
        have hW_le := (hγ s hs).2.1
        have hsq_nonneg : 0 ≤ (1 / 200 - (γ s) 1) ^ 2 := sq_nonneg _
        have hlog_le : Real.log (1 + eq32N ((ρ s) ^ 2)) ≤ W₂ q₀ := by
          dsimp only [W₂, ρ] at hW_le ⊢; linarith
        have hexp := Real.exp_le_exp.mpr hlog_le
        rwa [Real.exp_log (isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (ρ s)))] at hexp
      have hn'_ge : (1 / 1500000 : ℝ) ≤ eq32NDeriv ((ρ s) ^ 2) := by
        have hp : 0 ≤ 10000 / (1 + 9999 * max 0 ((ρ s) ^ 2)) ^ 2 := by positivity
        dsimp only [eq32NDeriv]; linarith
      have hρ4_ge : (1 / 90000 : ℝ) ≤ (ρ s) ^ 4 := by
        have hsq : (1 / 300 : ℝ) ≤ (ρ s) ^ 2 := by
          have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hρ_ge s hs) 2
          rwa [Real.sq_sqrt (by norm_num)] at this
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 300) hsq 2
        norm_num at this ⊢; linarith
      have h1n_pos : 0 < 1 + eq32N ((ρ s) ^ 2) := isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (ρ s))
      have hfrac_ge : (1 / 1500000 : ℝ) / Real.exp (W₂ q₀) ≤
          eq32NDeriv ((ρ s) ^ 2) / (1 + eq32N ((ρ s) ^ 2)) :=
        div_le_div₀ (by positivity) hn'_ge h1n_pos h1n_le
      have h400 : 400 * ((1 / 1500000 : ℝ) / Real.exp (W₂ q₀)) ≤
          400 * (eq32NDeriv ((ρ s) ^ 2) / (1 + eq32N ((ρ s) ^ 2))) := by linarith
      exact mul_le_mul h400 hρ4_ge (by positivity) (by positivity)
    let T := 2 / c₀
    have hT_pos : 0 < T := by positivity
    have hsub_mono : MonotoneOn (fun s ↦ epsHat1 s - c₀ * s) (Icc 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
        (fun s hs ↦ ((heps1_deriv s hs.1).fun_sub
          ((hasDerivAt_id' s).const_mul c₀).hasDerivWithinAt).continuousWithinAt.mono
          Icc_subset_Ici_self)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          exact (((heps1_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).fun_sub
            ((hasDerivAt_id' s).const_mul c₀)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          rw [interior_Icc] at hs
          have hd := ((heps1_deriv s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)).fun_sub
            ((hasDerivAt_id' s).const_mul c₀)
          rw [hd.deriv]
          have := heps1_slope s hs.1.le; linarith)
    have hle := hsub_mono ⟨le_rfl, hT_pos.le⟩ ⟨hT_pos.le, le_rfl⟩ hT_pos.le
    simp only [mul_zero, sub_zero, heps1_init] at hle
    have hcT : c₀ * T = 2 := by dsimp only [T]; field_simp [hc₀_pos.ne']
    have hepsT : 1 ≤ epsHat1 T := by linarith
    linarith [hneg T hT_pos.le]
  obtain ⟨T, hT_nonneg, hT_ge⟩ := hexists_nonneg
  have heps1_cont_Icc : ContinuousOn epsHat1 (Icc 0 T) :=
    fun s hs ↦ (heps1_deriv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc hT_nonneg heps1_cont_Icc
    ⟨by linarith [heps1_init], hT_ge⟩
  have ht_nonneg : 0 ≤ t := ht_mem.1
  have hlog_t : Real.log (1 + eq32N ((ρ t) ^ 2)) = Real.log (1 + eq32N (1 / 300)) + 1 := by
    have hfi := hfirst_int t ht_nonneg
    have hW0 : W₂ q₀ = Real.log (1 + eq32N (1 / 300)) + (1 / 200 - (-1)) ^ 2 := by
      simp [W₂, q₀]
    have hWt : W₂ (γ t) = Real.log (1 + eq32N ((ρ t) ^ 2)) + (1 / 200 - 0) ^ 2 := by
      simp [W₂, ρ, show (γ t) 1 = 0 from ht_eq]
    rw [ht_eq, hW0, hWt] at hfi
    linarith
  have hlog_gt : 158 / 100 < Real.log (1 + eq32N ((ρ t) ^ 2)) := by
    have hlog0 : 60 / 100 < Real.log (1 + eq32N (1 / 300)) := by
      have := Real.log_lt_log (Real.exp_pos _) eq32_exp_60_lt; rwa [Real.log_exp] at this
    linarith
  have hn_gt : (48 / 10 : ℝ) - 1 < eq32N ((ρ t) ^ 2) := by
    have hexp := Real.exp_lt_exp.mpr hlog_gt
    rw [Real.exp_log (isC1ClassKInf_eq32N.one_add_pos (sq_nonneg (ρ t)))] at hexp
    linarith [eq32_exp_158_ge]
  have hρ_sq_large : (4185000 : ℝ) < (ρ t) ^ 2 := by
    have hrat : 10000 * (ρ t) ^ 2 / (1 + 9999 * (ρ t) ^ 2) < 101 / 100 := by
      rw [div_lt_iff₀ (by linarith [sq_nonneg (ρ t)])]; linarith [sq_nonneg (ρ t)]
    dsimp only [eq32N] at hn_gt
    linarith
  have hα₁ : ODE.IsClassKInf (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 2) :=
    isClassKInfty_const_mul_sq (by norm_num)
  have hα₂ : ODE.IsClassKInf (fun r : ℝ ↦ 3 * r ^ 2) :=
    isClassKInfty_const_mul_sq (by norm_num)
  refine ⟨eq32N, eq32NDeriv, (fun r ↦ (1 / 3 : ℝ) * r ^ 2), (fun r ↦ 3 * r ^ 2),
    200, 2, 100, 1, Ξ, epsHat1, epsHat2, isC1ClassKInf_eq32N, hα₁, hα₂,
    one_third_norm_sq_le_globalCLF, globalCLF_le_three_mul_norm_sq,
    by norm_num, by norm_num, by norm_num, zero_lt_one, by simp [Ξ, hρ_init], hcl, t, ht_nonneg, ?_⟩
  have hnorm0 : ‖Ξ 0‖ ^ 2 = 1 / 300 := by
    simp [Ξ, hρ_init]
  have herr10 : paramErr 200 (epsHat1 0) = 201 / 200 := by
    rw [heps1_init, paramErr_eq]; norm_num
  have herr20 : paramErr 2 (epsHat2 0) = 0 := by
    simp [epsHat2]
  have hups0_sq : (adaptTotalNorm (Ξ 0) (paramErr 200 (epsHat1 0)) (paramErr 2 (epsHat2 0))) ^ 2 =
      121603 / 120000 := by
    rw [adaptTotalNorm_eq, Real.sq_sqrt (by positivity), hnorm0, herr10, herr20]
    norm_num
  have ha₂_le : adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2)
      (adaptTotalNorm (Ξ 0) (paramErr 200 (epsHat1 0)) (paramErr 2 (epsHat2 0))) ≤ 102 / 100 := by
    rw [adaptClassKUpper_eq, max_le_iff]
    refine ⟨?_, by linarith⟩
    have h3 : 3 * (adaptTotalNorm (Ξ 0) (paramErr 200 (epsHat1 0))
        (paramErr 2 (epsHat2 0))) ^ 2 = 121603 / 40000 := by linarith
    rw [h3]; norm_num [eq32N]
  have hc₁ : adaptWeightMin 200 2 100 1 = 1 := by rw [adaptWeightMin_eq]; norm_num
  have hc₂ : adaptWeightMax 200 2 100 1 = 1 := by rw [adaptWeightMax_eq]; norm_num
  have hexp_le :
      Real.exp (1 * adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2)
        (adaptTotalNorm (Ξ 0) (paramErr 200 (epsHat1 0)) (paramErr 2 (epsHat2 0)))) - 1 <
        181 / 100 := by
    have h1 := Real.exp_le_exp.mpr (by linarith : 1 * adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2)
      (adaptTotalNorm (Ξ 0) (paramErr 200 (epsHat1 0)) (paramErr 2 (epsHat2 0))) ≤ 102 / 100)
    linarith [eq32_exp_102_sub_one_lt]
  have hups_t_ge : ρ t ≤
    adaptTotalNorm (Ξ t) (paramErr 200 (epsHat1 t)) (paramErr 2 (epsHat2 t)) := by
    have h1 : ‖Ξ t‖ = ρ t := by
      have hsq : ‖Ξ t‖ ^ 2 = (ρ t) ^ 2 := by simp [Ξ]
      rw [← Real.sqrt_sq (norm_nonneg (Ξ t)), hsq, Real.sqrt_sq (hρ_pos t ht_nonneg).le]
    exact h1 ▸ norm_le_adaptTotalNorm (Ξ t) (paramErr 200 (epsHat1 t)) (paramErr 2 (epsHat2 t))
  set U := adaptTotalNorm (Ξ t) (paramErr 200 (epsHat1 t)) (paramErr 2 (epsHat2 t))
  have hU_pos : 0 < U := lt_of_lt_of_le (hρ_pos t ht_nonneg) hups_t_ge
  have hU_sq : (4185000 : ℝ) < U ^ 2 := by
    have := pow_le_pow_left₀ (hρ_pos t ht_nonneg).le hups_t_ge 2
    linarith
  have hmin_gt : (181 / 100 : ℝ) < adaptClassKLower eq32N (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 2) U := by
    rw [adaptClassKLower_eq, lt_min_iff]
    refine ⟨?_, by linarith⟩
    dsimp only [eq32N]
    have hr : (99 / 100 : ℝ) ≤ 10000 * (1 / 3 * U ^ 2) / (1 + 9999 * (1 / 3 * U ^ 2)) := by
      rw [le_div_iff₀ (by linarith)]; linarith
    linarith
  have ha₁_low := isClassKInfty_adaptClassKLower isC1ClassKInf_eq32N hα₁
  have hpos_a2 : 0 ≤ adaptClassKUpper eq32N (fun r : ℝ ↦ 3 * r ^ 2)
      (adaptTotalNorm (Ξ 0) (paramErr 200 (epsHat1 0)) (paramErr 2 (epsHat2 0))) := by
    rw [adaptClassKUpper_eq]; exact le_max_of_le_right (sq_nonneg _)
  rw [hc₁, hc₂]
  norm_num at hexp_le ⊢
  by_contra hle; push Not at hle
  have hbound :=
    (le_invClassKInfty_iff ha₁_low hU_pos.le
      (by linarith [Real.one_le_exp hpos_a2])).mp hle
  linarith

end Papers.arxiv_2509_25563

end
