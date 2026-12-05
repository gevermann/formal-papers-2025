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

public import Papers.arxiv_2509_25563.LegendreFenchel
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Concrete Cost-on-Control Penalty Functions (Examples 1–4)

This module formalizes the four cost-on-control penalty functions $\eta(r)$ from Section IV
(Examples 1–4 and Fig. 1) of Kim, Todorovski, and Krstić (*Inverse Optimal Feedback and Gain
Margins for Unicycle Stabilization*, `arXiv:2509.25563v1`) under standard Lean axioms:

- **Example 1 (Quadratic penalty)**: $\eta(r) = r^2 / 2$ on $[0, \infty)$, with
  $(\eta')^{-1}(s) = s$, $\ell\eta(r) = r^2 / 2$, and $\ell\eta(r)/r = r / 2$.
- **Example 2 (Hyperbolic cosine penalty)**: $\eta(r) = \cosh(r) - 1$ on $[0, \infty)$, with
  $\eta_{\mathrm{quad}}(r) \le \eta_{\mathrm{cosh}}(r)$, $(\eta')^{-1}(s) = \mathrm{arsinh}(s)$
  satisfying $\mathrm{arsinh}(r)/r \to 0$ as $r \to \infty$,
  $\ell\eta(r) = r\,\mathrm{arsinh}(r) - \sqrt{r^2 + 1} + 1$, and
  $\ell\eta(r)/r = \mathrm{arsinh}(r) - r / (1 + \sqrt{r^2 + 1})$.
- **Example 3 (Logarithmic-cosine bounded penalty)**: $\eta(r) = -\ln(\cos(r))$ on $[0, \pi/2)$,
  with $(\eta')^{-1}(s) = \arctan(s)$, $\ell\eta(r) = r\arctan(r) - \ln(1 + r^2)/2$, and
  $\ell\eta(r)/r = \arctan(r) - \ln(1 + r^2)/(2r)$.
- **Example 4 (Relay-approximating bounded penalty)**: $\eta(r) = \int_0^r e / (e^{1/u} - e)\,du$
  on $[0, 1)$, with $(\eta')^{-1}(s) = 1 / (1 + \ln(1 + 1/s))$ for `s > 0`, boundedness
  $(\eta')^{-1}(s) < 1$ and $\ell\eta(r)/r < 1$, integral representation of $\ell\eta(r)$ and
  $\ell\eta(r)/r$, and `erratum_example4_naive_eta_deriv_ne` verifying directly that
  $r \mapsto e/(e^{1/r} - e)$ does not have derivative $1/(e - 1)$ at $r = 1/2$.
-/

@[expose] public section

namespace Papers.arxiv_2509_25563

open MeasureTheory Set Filter Topology

/-! #### Example 1: Quadratic Penalty $\eta(r) = r^2 / 2$ -/

/-- Quadratic control-effort penalty $\eta(r) = r^2 / 2$. -/
noncomputable def quadEta (r : ℝ) : ℝ := r ^ 2 / 2

/-- Derivative $\eta'(r) = r$ of the quadratic control-effort penalty. -/
def quadEta' (r : ℝ) : ℝ := r

theorem admissibleCostPenalty_quad : AdmissibleCostPenalty ⊤ quadEta quadEta' := by
  refine ⟨⟨⟨EReal.zero_lt_top, ((continuous_pow 2).div_const 2).continuousOn,
    by norm_num [quadEta], fun x hx y hy hxy ↦ ?_⟩, fun M ↦ ?_⟩,
    ⟨⟨EReal.zero_lt_top, continuous_id.continuousOn, rfl, fun _ _ _ _ hxy ↦ hxy⟩,
      fun M ↦ ⟨max 0 M, (inDomain_top _).mpr (le_max_left _ _), le_max_right _ _⟩⟩,
    fun r _ ↦ ?_⟩
  · change inDomain ⊤ x at hx
    change inDomain ⊤ y at hy
    rw [inDomain_top] at hx hy
    dsimp only [quadEta]
    nlinarith
  · refine ⟨max 1 (2 * M), (inDomain_top _).mpr (by linarith [le_max_left (1 : ℝ) (2 * M)]), ?_⟩
    have h1 : 1 ≤ max 1 (2 * M) := le_max_left _ _
    have h2 : 2 * M ≤ max 1 (2 * M) := le_max_right _ _
    dsimp only [quadEta]
    nlinarith
  · refine HasDerivAt.hasDerivWithinAt ?_
    convert (hasDerivAt_pow 2 r).div_const 2 using 1
    · rfl
    · dsimp only [quadEta']
      ring

theorem derivInv_quad {s : ℝ} (hs : 0 ≤ s) :
    derivInv ⊤ quadEta' s = s :=
  derivInv_eq_of_eq admissibleCostPenalty_quad ((inDomain_top s).mpr hs) rfl

theorem legendreTransform_quad {r : ℝ} (hr : 0 ≤ r) :
    legendreTransform ⊤ quadEta' r = r ^ 2 / 2 := by
  have heq : EqOn (derivInv ⊤ quadEta') quadEta' (uIcc 0 r) := fun s hs ↦ by
    rw [uIcc_of_le hr] at hs
    exact derivInv_quad hs.1
  rw [legendreTransform_def, intervalIntegral.integral_congr heq]
  have hderiv : ∀ s ∈ uIcc 0 r, HasDerivAt quadEta (quadEta' s) s := fun s _ ↦ by
    convert (hasDerivAt_pow 2 s).div_const 2 using 1
    · rfl
    · dsimp only [quadEta']
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_id.intervalIntegrable 0 r)]
  norm_num [quadEta]

theorem legendreQuot_quad {r : ℝ} (hr : 0 ≤ r) :
    legendreQuot ⊤ quadEta' r = r / 2 := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [legendreQuot_of_pos hpos, legendreTransform_quad hr]
    field_simp [hpos.ne']

/-! #### Example 2: Hyperbolic Cosine Penalty $\eta(r) = \cosh(r) - 1$ -/

/-- Hyperbolic cosine control-effort penalty $\eta(r) = \cosh(r) - 1$. -/
noncomputable def coshEta (r : ℝ) : ℝ := Real.cosh r - 1

/-- Derivative $\eta'(r) = \sinh(r)$ of the hyperbolic cosine penalty. -/
noncomputable def coshEta' (r : ℝ) : ℝ := Real.sinh r

theorem admissibleCostPenalty_cosh : AdmissibleCostPenalty ⊤ coshEta coshEta' := by
  refine ⟨⟨⟨EReal.zero_lt_top, (Real.continuous_cosh.fun_sub continuous_const).continuousOn,
    by simp [coshEta], ?_⟩, fun M ↦ ?_⟩,
    ⟨⟨EReal.zero_lt_top, Real.continuous_sinh.continuousOn, Real.sinh_zero,
      fun _ _ _ _ hxy ↦ Real.sinh_strictMono hxy⟩, fun M ↦ ?_⟩,
    fun r _ ↦ ?_⟩
  · rw [ODE.classKInterval_top]
    refine strictMonoOn_of_deriv_pos (convex_Ici 0)
      (Real.continuous_cosh.fun_sub continuous_const).continuousOn fun x hx ↦ ?_
    rw [interior_Ici] at hx
    have hd : HasDerivAt coshEta (Real.sinh x) x := (Real.hasDerivAt_cosh x).sub_const (1 : ℝ)
    rw [hd.deriv]
    exact Real.sinh_pos_iff.mpr hx
  · refine ⟨max 0 (2 * M + 1), (inDomain_top _).mpr (le_max_left _ _), ?_⟩
    set r := max 0 (2 * M + 1)
    have hexp1 : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
    have hexp2 : 0 ≤ Real.exp (-r) := (Real.exp_pos _).le
    have hr : 2 * M + 1 ≤ r := le_max_right _ _
    dsimp only [coshEta]
    rw [Real.cosh_eq]
    linarith
  · refine ⟨max 0 (2 * M + 1), (inDomain_top _).mpr (le_max_left _ _), ?_⟩
    set r := max 0 (2 * M + 1)
    have hr0 : 0 ≤ r := le_max_left _ _
    have hexp1 : r + 1 ≤ Real.exp r := Real.add_one_le_exp r
    have hexp2 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hr : 2 * M + 1 ≤ r := le_max_right _ _
    dsimp only [coshEta']
    rw [Real.sinh_eq]
    linarith
  · exact ((Real.hasDerivAt_cosh r).sub_const (1 : ℝ)).hasDerivWithinAt

theorem quadEta_le_coshEta (r : ℝ) : quadEta r ≤ coshEta r := by
  have hnonneg : ∀ x : ℝ, 0 ≤ x → quadEta x ≤ coshEta x := by
    intro x hx
    let g : ℝ → ℝ := fun t ↦ Real.sinh t - t
    have hg_mono : Monotone g := by
      refine monotone_of_deriv_nonneg (Real.differentiable_sinh.sub differentiable_id) fun t ↦ ?_
      have hd : HasDerivAt g (Real.cosh t - 1) t :=
        (Real.hasDerivAt_sinh t).sub (hasDerivAt_id' t)
      rw [hd.deriv]
      exact sub_nonneg.mpr (Real.one_le_cosh t)
    have hsinh : ∀ t : ℝ, 0 ≤ t → t ≤ Real.sinh t := fun t ht ↦ by
      have := hg_mono ht
      simp only [g, Real.sinh_zero, sub_zero] at this
      linarith
    let f : ℝ → ℝ := fun t ↦ Real.cosh t - 1 - t ^ 2 / 2
    have hf_cont : ContinuousOn f (Ici 0) :=
      ((Real.continuous_cosh.sub continuous_const).sub
        ((continuous_pow 2).div_const 2)).continuousOn
    have hf_mono : MonotoneOn f (Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont
        ((Real.differentiable_cosh.sub (differentiable_const 1)).sub
          ((differentiable_pow 2).div_const 2)).differentiableOn fun t ht ↦ ?_
      rw [interior_Ici] at ht
      have hd : HasDerivAt f (Real.sinh t - t) t := by
        convert ((Real.hasDerivAt_cosh t).sub_const 1).sub
          ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      rw [hd.deriv]
      exact sub_nonneg.mpr (hsinh t ht.le)
    have hfx := hf_mono self_mem_Ici hx hx
    simp only [f, Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_self] at hfx
    dsimp only [quadEta, coshEta]
    linarith
  rcases le_total 0 r with hr | hr
  · exact hnonneg r hr
  · have h := hnonneg (-r) (neg_nonneg.mpr hr)
    simpa [quadEta, coshEta, Real.cosh_neg] using h

theorem tendsto_arsinh_div_self_atTop :
    Tendsto (fun r : ℝ ↦ Real.arsinh r / r) atTop (𝓝 0) := by
  have hlog : Tendsto (fun r : ℝ ↦ Real.log r / r) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hconst : Tendsto (fun r : ℝ ↦ Real.log 3 / r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hupper : Tendsto (fun r : ℝ ↦ Real.log 3 / r + Real.log r / r) atTop (𝓝 0) := by
    simpa only [add_zero] using hconst.add hlog
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    exact div_nonneg (Real.arsinh_nonneg_iff.mpr (by linarith)) (by linarith)
  · refine Filter.eventually_atTop.mpr ⟨1, fun r hr ↦ ?_⟩
    have hr0 : 0 < r := by linarith
    have hsqrt_le : Real.sqrt (1 + r ^ 2) ≤ r + 1 := by
      refine (Real.sqrt_le_iff).mpr ⟨by linarith, by nlinarith⟩
    have hsum_pos : 0 < r + Real.sqrt (1 + r ^ 2) := by positivity
    have hsum_le : r + Real.sqrt (1 + r ^ 2) ≤ 3 * r := by linarith
    have harsinh_le : Real.arsinh r ≤ Real.log 3 + Real.log r := by
      change Real.log (r + Real.sqrt (1 + r ^ 2)) ≤ Real.log 3 + Real.log r
      rw [← Real.log_mul (by norm_num) hr0.ne']
      exact Real.log_le_log hsum_pos hsum_le
    calc Real.arsinh r / r ≤ (Real.log 3 + Real.log r) / r :=
          div_le_div_of_nonneg_right harsinh_le hr0.le
      _ = Real.log 3 / r + Real.log r / r := add_div _ _ _

theorem derivInv_cosh {s : ℝ} (hs : 0 ≤ s) :
    derivInv ⊤ coshEta' s = Real.arsinh s :=
  derivInv_eq_of_eq admissibleCostPenalty_cosh
    ((inDomain_top _).mpr (Real.arsinh_nonneg_iff.mpr hs)) (Real.sinh_arsinh s)

theorem legendreTransform_cosh {r : ℝ} (hr : 0 ≤ r) :
    legendreTransform ⊤ coshEta' r = r * Real.arsinh r - Real.sqrt (r ^ 2 + 1) + 1 := by
  have heq : EqOn (derivInv ⊤ coshEta') Real.arsinh (uIcc 0 r) := fun s hs ↦ by
    rw [uIcc_of_le hr] at hs
    exact derivInv_cosh hs.1
  rw [legendreTransform_def, intervalIntegral.integral_congr heq]
  let F : ℝ → ℝ := fun s ↦ s * Real.arsinh s - Real.sqrt (s ^ 2 + 1) + 1
  have hderiv : ∀ s ∈ uIcc 0 r, HasDerivAt F (Real.arsinh s) s := by
    intro s _
    have h1 := (hasDerivAt_id' s).mul (Real.hasDerivAt_arsinh s)
    have h2 := ((hasDerivAt_pow 2 s).add_const 1).sqrt (by positivity)
    have hcomm : Real.sqrt (s ^ 2 + 1) = Real.sqrt (1 + s ^ 2) := by rw [add_comm]
    have hne : Real.sqrt (1 + s ^ 2) ≠ 0 := by positivity
    convert (h1.fun_sub h2).add_const 1 using 1
    rw [hcomm]
    field_simp [hne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Real.continuous_arsinh.intervalIntegrable 0 r)]
  simp [F]

theorem legendreQuot_cosh {r : ℝ} (hr : 0 ≤ r) :
    legendreQuot ⊤ coshEta' r = Real.arsinh r - r / (1 + Real.sqrt (r ^ 2 + 1)) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [legendreQuot_of_pos hpos, legendreTransform_cosh hr]
    have hsqrt_pos : 0 < 1 + Real.sqrt (r ^ 2 + 1) := by positivity
    have hsq : (Real.sqrt (r ^ 2 + 1) - 1) * (1 + Real.sqrt (r ^ 2 + 1)) = r ^ 2 := by
      nlinarith [Real.sq_sqrt (show 0 ≤ r ^ 2 + 1 by positivity)]
    have hrat : (Real.sqrt (r ^ 2 + 1) - 1) / r = r / (1 + Real.sqrt (r ^ 2 + 1)) := by
      rw [div_eq_div_iff hpos.ne' hsqrt_pos.ne']
      linarith
    calc (r * Real.arsinh r - Real.sqrt (r ^ 2 + 1) + 1) / r
        = Real.arsinh r - (Real.sqrt (r ^ 2 + 1) - 1) / r := by
            field_simp [hpos.ne']
            ring
      _ = Real.arsinh r - r / (1 + Real.sqrt (r ^ 2 + 1)) := by rw [hrat]

/-! #### Example 3: Logarithmic-Cosine Bounded Penalty $\eta(r) = -\ln(\cos(r))$ -/

/-- Logarithmic-cosine control-effort penalty $\eta(r) = -\ln(\cos(r))$ on $[0, \pi/2)$. -/
noncomputable def logCosEta (r : ℝ) : ℝ := -Real.log (Real.cos r)

/-- Derivative $\eta'(r) = \tan(r)$ of the logarithmic-cosine penalty on $[0, \pi/2)$. -/
noncomputable def logCosEta' (r : ℝ) : ℝ := Real.tan r

private theorem inDomain_pi_div_two_iff (r : ℝ) :
    inDomain ((Real.pi / 2 : ℝ) : EReal) r ↔ 0 ≤ r ∧ r < Real.pi / 2 :=
  inDomain_coe r

private theorem cos_pos_of_inDomain_pi {r : ℝ}
    (hr : inDomain ((Real.pi / 2 : ℝ) : EReal) r) : 0 < Real.cos r := by
  rw [inDomain_pi_div_two_iff] at hr
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hr.2⟩

theorem admissibleCostPenalty_logCos :
    AdmissibleCostPenalty ((Real.pi / 2 : ℝ) : EReal) logCosEta logCosEta' := by
  have hpos : (0 : EReal) < ((Real.pi / 2 : ℝ) : EReal) :=
    EReal.coe_pos.mpr (half_pos Real.pi_pos)
  have hset : ODE.classKInterval ((Real.pi / 2 : ℝ) : EReal) = Ico 0 (Real.pi / 2) := by
    ext r; exact inDomain_pi_div_two_iff r
  refine ⟨⟨⟨hpos, (Real.continuous_cos.continuousOn.log fun x hx ↦
    (cos_pos_of_inDomain_pi hx).ne').neg, by simp [logCosEta], ?_⟩, fun M ↦ ?_⟩,
    ⟨⟨hpos, fun x hx ↦
      (Real.continuousAt_tan.mpr (cos_pos_of_inDomain_pi hx).ne').continuousWithinAt,
      Real.tan_zero, ?_⟩, fun M ↦ ?_⟩,
    fun r hr ↦ ?_⟩
  · rw [hset]
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
      ((Real.continuous_cos.continuousOn.log fun x hx ↦
        (cos_pos_of_inDomain_pi ((inDomain_pi_div_two_iff x).mpr hx)).ne').neg)
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hc := cos_pos_of_inDomain_pi ((inDomain_pi_div_two_iff x).mpr ⟨hx.1.le, hx.2⟩)
    have hder : HasDerivAt logCosEta (Real.tan x) x := by
      convert ((Real.hasDerivAt_cos x).log hc.ne').fun_neg using 1
      · rfl
      · rw [Real.tan_eq_sin_div_cos]
        ring
    rw [hder.deriv]
    exact Real.tan_pos_of_pos_of_lt_pi_div_two hx.1 hx.2
  · set c := Real.exp (-max 1 M)
    have hc0 : 0 < c := Real.exp_pos _
    have hc1 : c < 1 := Real.exp_lt_one_iff.mpr (by linarith [le_max_left (1 : ℝ) M])
    refine ⟨Real.arccos c, (inDomain_pi_div_two_iff _).mpr
      ⟨Real.arccos_nonneg c, Real.arccos_lt_pi_div_two.mpr hc0⟩, ?_⟩
    dsimp only [logCosEta]
    rw [Real.cos_arccos (by linarith) hc1.le]
    simp only [c, Real.log_exp, neg_neg]
    exact le_max_right 1 M
  · rw [hset]
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.pi / 2))
      (fun x hx ↦ (Real.continuousAt_tan.mpr
        (cos_pos_of_inDomain_pi ((inDomain_pi_div_two_iff x).mpr hx)).ne').continuousWithinAt)
      fun x hx ↦ ?_
    rw [interior_Ico] at hx
    have hc := cos_pos_of_inDomain_pi ((inDomain_pi_div_two_iff x).mpr ⟨hx.1.le, hx.2⟩)
    have hder : HasDerivAt logCosEta' (1 / Real.cos x ^ 2) x := Real.hasDerivAt_tan hc.ne'
    rw [hder.deriv]
    positivity
  · set N := max 1 M
    refine ⟨Real.arctan N, (inDomain_pi_div_two_iff _).mpr
      ⟨Real.arctan_nonneg.mpr (by linarith [le_max_left (1 : ℝ) M]),
        Real.arctan_lt_pi_div_two N⟩, ?_⟩
    dsimp only [logCosEta']
    rw [Real.tan_arctan]
    exact le_max_right 1 M
  · have hc := cos_pos_of_inDomain_pi hr
    refine HasDerivAt.hasDerivWithinAt ?_
    convert ((Real.hasDerivAt_cos r).log hc.ne').fun_neg using 1
    · rfl
    · dsimp only [logCosEta']
      rw [Real.tan_eq_sin_div_cos]
      ring

theorem derivInv_logCos {s : ℝ} (hs : 0 ≤ s) :
    derivInv ((Real.pi / 2 : ℝ) : EReal) logCosEta' s = Real.arctan s :=
  derivInv_eq_of_eq admissibleCostPenalty_logCos
    ((inDomain_pi_div_two_iff _).mpr ⟨Real.arctan_nonneg.mpr hs, Real.arctan_lt_pi_div_two s⟩)
    (Real.tan_arctan s)

theorem legendreTransform_logCos {r : ℝ} (hr : 0 ≤ r) :
    legendreTransform ((Real.pi / 2 : ℝ) : EReal) logCosEta' r =
      r * Real.arctan r - Real.log (1 + r ^ 2) / 2 := by
  have heq : EqOn (derivInv ((Real.pi / 2 : ℝ) : EReal) logCosEta')
      Real.arctan (uIcc 0 r) := fun s hs ↦ by
    rw [uIcc_of_le hr] at hs
    exact derivInv_logCos hs.1
  rw [legendreTransform_def, intervalIntegral.integral_congr heq]
  let G : ℝ → ℝ := fun s ↦ s * Real.arctan s - Real.log (1 + s ^ 2) / 2
  have hderiv : ∀ s ∈ uIcc 0 r, HasDerivAt G (Real.arctan s) s := by
    intro s _
    have h1 := (hasDerivAt_id' s).mul (Real.hasDerivAt_arctan s)
    have h2 := (((hasDerivAt_pow 2 s).const_add 1).log (by positivity)).div_const 2
    have hne : 1 + s ^ 2 ≠ 0 := by positivity
    convert h1.fun_sub h2 using 1
    field_simp [hne]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Real.continuous_arctan.intervalIntegrable 0 r)]
  simp [G]

theorem legendreQuot_logCos {r : ℝ} (hr : 0 ≤ r) :
    legendreQuot ((Real.pi / 2 : ℝ) : EReal) logCosEta' r =
      Real.arctan r - Real.log (1 + r ^ 2) / (2 * r) := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [legendreQuot_of_pos hpos, legendreTransform_logCos hr]
    field_simp [hpos.ne']

/-! #### Example 4: Relay-Approximating Bounded Penalty on `[0, 1)` -/

/-- Derivative $\eta'(r) = e / (e^{1/r} - e)$ (extended by `0` on `(-∞, 0]`) for the
relay-approximating bounded control penalty on `[0, 1)`. -/
noncomputable def relayEtaDeriv (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else Real.exp 1 / (Real.exp (1 / r) - Real.exp 1)

/-- Relay-approximating control-effort penalty $\eta(r) = \int_0^r \eta'(u)\,du$ on `[0, 1)`. -/
noncomputable def relayEta (r : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..r, relayEtaDeriv u

private theorem relayEtaDeriv_denom_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < Real.exp (1 / r) - Real.exp 1 :=
  sub_pos.mpr (Real.exp_lt_exp.mpr (one_lt_one_div hr0 hr1))

private theorem relayEtaDeriv_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 < relayEtaDeriv r := by
  rw [relayEtaDeriv, ite_eq_right (not_le.mpr hr0)]
  exact div_pos (Real.exp_pos 1) (relayEtaDeriv_denom_pos hr0 hr1)

private theorem relayEtaDeriv_le_two_mul {r : ℝ} (hr : r ≤ 1 / 2) :
    relayEtaDeriv r ≤ max 0 (2 * r) := by
  by_cases hr0 : r ≤ 0
  · simp [relayEtaDeriv, hr0]
  · push Not at hr0
    rw [relayEtaDeriv, ite_eq_right (not_le.mpr hr0)]
    have hsplit : Real.exp (1 / r) = Real.exp 1 * Real.exp (1 / r - 1) := by
      rw [← Real.exp_add]; ring_nf
    have hexp : 1 / r ≤ Real.exp (1 / r - 1) := by
      linarith [Real.add_one_le_exp (1 / r - 1)]
    have hden : Real.exp 1 * (1 / r - 1) ≤ Real.exp (1 / r) - Real.exp 1 := by
      rw [hsplit]
      nlinarith [Real.exp_pos 1]
    have hhalf : 1 / (2 * r) ≤ 1 / r - 1 := by
      rw [le_sub_iff_add_le, div_add_one (by linarith), div_le_div_iff₀ (by linarith) hr0]
      nlinarith
    have hden2 : Real.exp 1 / (2 * r) ≤ Real.exp (1 / r) - Real.exp 1 := by
      calc Real.exp 1 / (2 * r) = Real.exp 1 * (1 / (2 * r)) := by ring
        _ ≤ Real.exp 1 * (1 / r - 1) :=
            mul_le_mul_of_nonneg_left hhalf (Real.exp_pos 1).le
        _ ≤ Real.exp (1 / r) - Real.exp 1 := hden
    have hbound : Real.exp 1 / (Real.exp (1 / r) - Real.exp 1) ≤ 2 * r := by
      rw [div_le_iff₀ (relayEtaDeriv_denom_pos hr0 (by linarith))]
      have hmul := mul_le_mul_of_nonneg_left hden2 (by linarith : 0 ≤ 2 * r)
      rwa [mul_div_cancel₀ _ (by linarith)] at hmul
    exact le_trans hbound (le_max_right _ _)

private theorem continuousOn_relayEtaDeriv_Iio : ContinuousOn relayEtaDeriv (Iio 1) := by
  intro r hr
  rcases lt_trichotomy r 0 with hlt | rfl | hgt
  · have hev : relayEtaDeriv =ᶠ[nhds r] fun _ : ℝ ↦ (0 : ℝ) :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds hlt) fun x hx ↦ by simp [relayEtaDeriv, hx.le]
    exact (continuousAt_const.congr (x := r) hev.symm).continuousWithinAt
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, relayEtaDeriv, ite_eq_left le_rfl]
    have hupper : Tendsto (fun x : ℝ ↦ max 0 (2 * x)) (nhds 0) (nhds 0) := by
      have hcont : Continuous (fun x : ℝ ↦ max (0 : ℝ) (2 * x)) :=
        continuous_const.max (continuous_const.mul continuous_id)
      have hca := hcont.continuousAt (x := 0)
      rwa [ContinuousAt, max_eq_left (by norm_num : (2 : ℝ) * 0 ≤ 0)] at hca
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
    · refine Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)) fun x hx ↦ ?_
      have hx12 : x < 1 / 2 := hx
      by_cases hx0 : x ≤ 0
      · simp [relayEtaDeriv, hx0]
      · exact (relayEtaDeriv_pos (not_le.mp hx0) (by linarith)).le
    · exact Filter.eventually_of_mem (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        fun _ hx ↦ relayEtaDeriv_le_two_mul hx.le
  · have hnhds : Ioo 0 1 ∈ nhds r := Ioo_mem_nhds hgt hr
    have hev : relayEtaDeriv =ᶠ[nhds r]
        fun x ↦ Real.exp 1 / (Real.exp (1 / x) - Real.exp 1) :=
      Filter.eventuallyEq_of_mem hnhds fun x hx ↦ by
        rw [relayEtaDeriv, ite_eq_right (not_le.mpr hx.1)]
    have hcont_at : ContinuousAt (fun x ↦ Real.exp 1 / (Real.exp (1 / x) - Real.exp 1)) r :=
      continuousAt_const.div
        (((Real.continuous_exp.continuousAt.comp
          (continuousAt_const.div continuousAt_id hgt.ne')).sub continuousAt_const))
        (relayEtaDeriv_denom_pos hgt hr).ne'
    exact (hcont_at.congr hev.symm).continuousWithinAt

private theorem relayEtaDeriv_unbounded (M : ℝ) :
    ∃ r ∈ ODE.classKInterval (1 : EReal), M ≤ relayEtaDeriv r := by
  set s := max 1 M
  have hs : 0 < s := by linarith [le_max_left (1 : ℝ) M]
  have hlog : 0 < Real.log (1 + 1 / s) := Real.log_pos (by linarith [one_div_pos.mpr hs])
  set r := 1 / (1 + Real.log (1 + 1 / s))
  have hr0 : 0 < r := one_div_pos.mpr (by linarith)
  have hr1 : r < 1 := by
    dsimp only [r]
    rw [div_lt_one (by linarith)]
    linarith
  refine ⟨r, (inDomain_one r).mpr ⟨hr0.le, hr1⟩, ?_⟩
  rw [relayEtaDeriv, ite_eq_right (not_le.mpr hr0)]
  have hinv : 1 / r = 1 + Real.log (1 + 1 / s) := one_div_one_div _
  rw [hinv, Real.exp_add, Real.exp_log (by linarith [one_div_pos.mpr hs])]
  have hcalc : Real.exp 1 / (Real.exp 1 * (1 + 1 / s) - Real.exp 1) = s := by
    field_simp [(Real.exp_pos 1).ne', hs.ne']
    ring
  rw [hcalc]
  exact le_max_right 1 M

private theorem relayEtaDeriv_lower_bound {u : ℝ} (hu0 : 2 / 3 ≤ u) (hu1 : u < 1) :
    (1 / 3) * (1 - u)⁻¹ ≤ relayEtaDeriv u := by
  have hupos : 0 < u := by linarith
  rw [relayEtaDeriv, ite_eq_right (not_le.mpr hupos)]
  set t := (1 - u) / u
  have ht0 : 0 < t := div_pos (by linarith) hupos
  have ht_half : t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hupos zero_lt_two]; linarith
  have hexp_neg : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have hexp_le : Real.exp t ≤ (1 - t)⁻¹ := by
    rw [Real.exp_neg] at hexp_neg
    exact (le_inv_comm₀ (by linarith) (Real.exp_pos t)).mp hexp_neg
  have hexp_sub : Real.exp t - 1 ≤ 2 * t := by
    have : Real.exp t - 1 ≤ t / (1 - t) := by
      have : (1 - t)⁻¹ - 1 = t / (1 - t) := by field_simp [(by linarith : 1 - t ≠ 0)]; ring
      linarith
    have h2t : t / (1 - t) ≤ 2 * t := by
      rw [div_le_iff₀ (by linarith)]; nlinarith
    linarith
  have hsplit : Real.exp (1 / u) - Real.exp 1 = Real.exp 1 * (Real.exp t - 1) := by
    have h1u : 1 / u = 1 + t := by
      dsimp only [t]; field_simp [hupos.ne']; ring
    rw [h1u, Real.exp_add]; ring
  have hden_bound : Real.exp (1 / u) - Real.exp 1 ≤ 3 * Real.exp 1 * (1 - u) := by
    rw [hsplit]
    have h2t_u : 2 * t ≤ 3 * (1 - u) := by
      dsimp only [t]
      rw [mul_div_assoc', div_le_iff₀ hupos]
      nlinarith
    nlinarith [Real.exp_pos 1]
  rw [le_div_iff₀ (relayEtaDeriv_denom_pos hupos hu1)]
  calc (1 / 3) * (1 - u)⁻¹ * (Real.exp (1 / u) - Real.exp 1)
      ≤ (1 / 3) * (1 - u)⁻¹ * (3 * Real.exp 1 * (1 - u)) := by gcongr
    _ = Real.exp 1 := by
        field_simp [(by linarith : 1 - u ≠ 0)]

theorem admissibleCostPenalty_relay : AdmissibleCostPenalty 1 relayEta relayEtaDeriv := by
  refine ⟨⟨⟨zero_lt_one, fun r hr ↦ ?_, intervalIntegral.integral_same, fun x hx y hy hxy ↦ ?_⟩,
    fun M ↦ ?_⟩,
    ⟨⟨zero_lt_one, continuousOn_relayEtaDeriv_Iio.mono fun r hr ↦ ((inDomain_one r).mp hr).2,
      by simp [relayEtaDeriv], fun x hx y hy hxy ↦ ?_⟩, relayEtaDeriv_unbounded⟩,
    fun r hr ↦ ?_⟩
  · change inDomain 1 r at hr
    rw [inDomain_one] at hr
    have hint := (continuousOn_relayEtaDeriv_Iio.mono fun z hz ↦ by
      rw [uIcc_of_le hr.1] at hz
      exact lt_of_le_of_lt hz.2 hr.2).intervalIntegrable (μ := volume)
    have hcont_at : ContinuousAt relayEtaDeriv r :=
      (continuousOn_relayEtaDeriv_Iio r hr.2).continuousAt (Iio_mem_nhds hr.2)
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (continuousOn_relayEtaDeriv_Iio.stronglyMeasurableAtFilter isOpen_Iio r hr.2)
      hcont_at).continuousAt.continuousWithinAt
  · change inDomain 1 x at hx
    change inDomain 1 y at hy
    rw [inDomain_one] at hx hy
    have hint_x := (continuousOn_relayEtaDeriv_Iio.mono fun z hz ↦ by
      rw [uIcc_of_le hx.1] at hz
      exact lt_of_le_of_lt hz.2 hx.2).intervalIntegrable (μ := volume)
    have hint_xy := (continuousOn_relayEtaDeriv_Iio.mono fun z hz ↦ by
      rw [uIcc_of_le hxy.le] at hz
      exact lt_of_le_of_lt hz.2 hy.2).intervalIntegrable (μ := volume)
    have hadd : relayEta x + ∫ u in x..y, relayEtaDeriv u = relayEta y :=
      intervalIntegral.integral_add_adjacent_intervals hint_x hint_xy
    have hpos : 0 < ∫ u in x..y, relayEtaDeriv u :=
      intervalIntegral.integral_pos hxy
        (continuousOn_relayEtaDeriv_Iio.mono fun _ hz ↦ lt_of_le_of_lt hz.2 hy.2)
        (fun u hu ↦ by
          by_cases hu0 : u ≤ 0
          · simp [relayEtaDeriv, hu0]
          · exact (relayEtaDeriv_pos (not_le.mp hu0) (lt_of_le_of_lt hu.2 hy.2)).le)
        ⟨y, right_mem_Icc.mpr hxy.le, relayEtaDeriv_pos (lt_of_le_of_lt hx.1 hxy) hy.2⟩
    linarith
  · set B := max 1 M
    set r := 1 - (1 / 3) * Real.exp (-3 * B)
    have hexp_lt : Real.exp (-3 * B) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith [le_max_left (1 : ℝ) M])
    have hexp_pos : 0 < Real.exp (-3 * B) := Real.exp_pos _
    have hr_ge : 2 / 3 ≤ r := by dsimp only [r]; linarith
    have hr1 : r < 1 := by dsimp only [r]; linarith
    refine ⟨r, (inDomain_one r).mpr ⟨by linarith, hr1⟩, ?_⟩
    have hseg0 : uIcc (0 : ℝ) (2 / 3) ⊆ Iio 1 := fun u hu ↦ by
      rw [uIcc_of_le (by norm_num)] at hu
      exact lt_of_le_of_lt hu.2 (by norm_num)
    have hseg : uIcc (2 / 3) r ⊆ Iio 1 := fun u hu ↦ by
      rw [uIcc_of_le hr_ge] at hu
      exact lt_of_le_of_lt hu.2 hr1
    have hsplit : relayEta r = relayEta (2 / 3) + ∫ u in (2 / 3 : ℝ)..r, relayEtaDeriv u :=
      (intervalIntegral.integral_add_adjacent_intervals
        (continuousOn_relayEtaDeriv_Iio.mono hseg0).intervalIntegrable
        (continuousOn_relayEtaDeriv_Iio.mono hseg).intervalIntegrable).symm
    have h0_le : 0 ≤ relayEta (2 / 3) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u hu ↦ by
        by_cases hu0 : u ≤ 0
        · simp [relayEtaDeriv, hu0]
        · exact (relayEtaDeriv_pos (not_le.mp hu0) (by linarith [hu.2])).le
    have hint_low : ∫ u in (2 / 3 : ℝ)..r, (1 / 3) * (1 - u)⁻¹ ≤
        ∫ u in (2 / 3 : ℝ)..r, relayEtaDeriv u :=
      intervalIntegral.integral_mono_on hr_ge
        (ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [uIcc_of_le hr_ge] at hu
          have hu1 : u < 1 := lt_of_le_of_lt hu.2 hr1
          exact (continuousAt_const.mul
            ((continuousAt_const.fun_sub continuousAt_id).inv₀
              (show 1 - u ≠ 0 by linarith))).continuousWithinAt)
        (continuousOn_relayEtaDeriv_Iio.mono hseg).intervalIntegrable
        fun u hu ↦ relayEtaDeriv_lower_bound hu.1 (lt_of_le_of_lt hu.2 hr1)
    let H : ℝ → ℝ := fun u ↦ -(1 / 3) * Real.log (1 - u)
    have hH_deriv : ∀ u ∈ uIcc (2 / 3) r, HasDerivAt H ((1 / 3) * (1 - u)⁻¹) u := by
      intro u hu
      rw [uIcc_of_le hr_ge] at hu
      have h1u : 1 - u ≠ 0 := by linarith [hu.2]
      have hd := (((hasDerivAt_id' u).const_sub 1).log h1u).const_mul (-(1 / 3))
      convert hd using 1
      ring
    have hH_eval : ∫ u in (2 / 3 : ℝ)..r, (1 / 3) * (1 - u)⁻¹ = H r - H (2 / 3) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hH_deriv
        (ContinuousOn.intervalIntegrable fun u hu ↦ by
          rw [uIcc_of_le hr_ge] at hu
          have hu1 : u < 1 := lt_of_le_of_lt hu.2 hr1
          exact (continuousAt_const.mul
            ((continuousAt_const.fun_sub continuousAt_id).inv₀
              (show 1 - u ≠ 0 by linarith))).continuousWithinAt)
    have h1r : 1 - r = (1 / 3) * Real.exp (-3 * B) := by dsimp only [r]; ring
    have h123 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
    have hlog_eval : H r - H (2 / 3) = B := by
      dsimp only [H]
      rw [h1r, h123, Real.log_mul (by norm_num) hexp_pos.ne', Real.log_exp]
      ring
    linarith [le_max_right (1 : ℝ) M]
  · change inDomain 1 x at hx
    change inDomain 1 y at hy
    rw [inDomain_one] at hx hy
    rcases eq_or_lt_of_le hx.1 with rfl | hx0
    · rw [show relayEtaDeriv 0 = 0 by simp [relayEtaDeriv]]
      exact relayEtaDeriv_pos hxy hy.2
    · rw [relayEtaDeriv, ite_eq_right (not_le.mpr hx0), relayEtaDeriv,
        ite_eq_right (not_le.mpr (lt_trans hx0 hxy))]
      exact div_lt_div_of_pos_left (Real.exp_pos 1)
        (relayEtaDeriv_denom_pos (lt_trans hx0 hxy) hy.2)
        (sub_lt_sub_right (Real.exp_lt_exp.mpr (one_div_lt_one_div_of_lt hx0 hxy)) _)
  · change inDomain 1 r at hr
    rw [inDomain_one] at hr
    have hint := (continuousOn_relayEtaDeriv_Iio.mono fun z hz ↦ by
      rw [uIcc_of_le hr.1] at hz
      exact lt_of_le_of_lt hz.2 hr.2).intervalIntegrable (μ := volume)
    have hcont_at : ContinuousAt relayEtaDeriv r :=
      (continuousOn_relayEtaDeriv_Iio r hr.2).continuousAt (Iio_mem_nhds hr.2)
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (continuousOn_relayEtaDeriv_Iio.stronglyMeasurableAtFilter isOpen_Iio r hr.2)
      hcont_at).hasDerivWithinAt

theorem derivInv_relay (s : ℝ) :
    derivInv 1 relayEtaDeriv s =
      if s ≤ 0 then 0 else 1 / (1 + Real.log (1 + 1 / s)) := by
  by_cases hs : s ≤ 0
  · rw [derivInv_of_nonpos hs, ite_eq_left hs]
  · rw [ite_eq_right hs]
    push Not at hs
    have hlog : 0 < Real.log (1 + 1 / s) := Real.log_pos (by linarith [one_div_pos.mpr hs])
    set r := 1 / (1 + Real.log (1 + 1 / s))
    have hr0 : 0 < r := one_div_pos.mpr (by linarith)
    have hr1 : r < 1 := by
      dsimp only [r]
      rw [div_lt_one (by linarith)]
      linarith
    refine derivInv_eq_of_eq admissibleCostPenalty_relay ((inDomain_one r).mpr ⟨hr0.le, hr1⟩) ?_
    rw [relayEtaDeriv, ite_eq_right (not_le.mpr hr0)]
    have hinv : 1 / r = 1 + Real.log (1 + 1 / s) := one_div_one_div _
    rw [hinv, Real.exp_add, Real.exp_log (by linarith [one_div_pos.mpr hs])]
    field_simp [(Real.exp_pos 1).ne', hs.ne']
    ring

theorem derivInv_relay_lt_one (s : ℝ) :
    derivInv 1 relayEtaDeriv s < 1 :=
  ((inDomain_one _).mp (derivInv_inDomain admissibleCostPenalty_relay s)).2

theorem legendreTransform_relay {r : ℝ} (hr : 0 ≤ r) :
    legendreTransform 1 relayEtaDeriv r =
      ∫ s in (0 : ℝ)..r, 1 / (1 + Real.log (1 + 1 / s)) := by
  rw [legendreTransform_def]
  refine intervalIntegral.integral_congr_ae ?_
  refine Filter.Eventually.of_forall fun s hs ↦ ?_
  rw [uIoc_of_le hr] at hs
  rw [derivInv_relay, ite_eq_right (not_le.mpr hs.1)]

theorem legendreQuot_relay {r : ℝ} (hr : 0 < r) :
    legendreQuot 1 relayEtaDeriv r =
      (∫ s in (0 : ℝ)..r, 1 / (1 + Real.log (1 + 1 / s))) / r := by
  rw [legendreQuot_of_pos hr, legendreTransform_relay hr.le]

theorem legendreQuot_relay_lt_one (r : ℝ) :
    legendreQuot 1 relayEtaDeriv r < 1 := by
  by_cases hr : r ≤ 0
  · rw [legendreQuot_of_nonpos hr]
    exact zero_lt_one
  · push Not at hr
    exact lt_of_le_of_lt (legendreQuot_le_derivInv admissibleCostPenalty_relay hr.le)
      (derivInv_relay_lt_one r)

/-- Evaluation of `relayEtaDeriv` at `1 / 2`: $e / (e^2 - e) = 1 / (e - 1)$. -/
theorem relayEtaDeriv_one_half :
    relayEtaDeriv (1 / 2) = 1 / (Real.exp 1 - 1) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  rw [relayEtaDeriv, ite_eq_right (by norm_num), show (1 : ℝ) / (1 / 2) = 2 by norm_num, he2]
  field_simp [he_pos.ne', (show Real.exp 1 - 1 ≠ 0 by linarith)]

/-- Verification that $s \mapsto 1 / (1 + \ln(1 + 1/s))$ maps $1 / (e - 1)$ back to $1 / 2$,
confirming $r \mapsto e / (e^{1/r} - e)$ is its inverse rather than its antiderivative. -/
theorem relay_naive_eta_is_inverse_at_one_half :
    1 / (1 + Real.log (1 + 1 / (1 / (Real.exp 1 - 1)))) = 1 / 2 := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hsub : Real.exp 1 - 1 ≠ 0 := by linarith
  rw [one_div_one_div, add_sub_cancel, Real.log_exp]
  norm_num

/-- Derivative check for Example 4: differentiating $r \mapsto e / (e^{1/r} - e)$ directly at
$r = 1/2$ yields $4 e^3 / (e^2 - e)^2 \neq 1 / (e - 1)$ (so
$r \mapsto e / (e^{1/r} - e)$ is the inverse of $s \mapsto 1 / (1 + \ln(1 + 1/s))$, whereas
the actual cost penalty is $\eta(r) = \int_0^r e / (e^{1/u} - e)\,du$). -/
theorem erratum_example4_naive_eta_deriv_ne :
    ¬ HasDerivAt (fun r ↦ Real.exp 1 / (Real.exp (1 / r) - Real.exp 1))
      (1 / (Real.exp 1 - 1)) (1 / 2) := by
  have h12 : (1 : ℝ) / 2 ≠ 0 := by norm_num
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have he3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have hnum : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hden_ne : Real.exp (1 / (1 / 2 : ℝ)) - Real.exp 1 ≠ 0 := by
    rw [hnum, he2]
    nlinarith
  have hactual : HasDerivAt (fun r ↦ Real.exp 1 / (Real.exp (1 / r) - Real.exp 1))
      (4 * Real.exp 3 / (Real.exp 2 - Real.exp 1) ^ 2) (1 / 2) := by
    have hinv : HasDerivAt (fun r : ℝ ↦ 1 / r) (-(1 / (1 / 2 : ℝ) ^ 2)) (1 / 2) := by
      convert (hasDerivAt_id' (1 / 2 : ℝ)).fun_inv h12 using 1 <;> norm_num
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (1 / r) - Real.exp 1)
        (Real.exp (1 / (1 / 2 : ℝ)) * (-(1 / (1 / 2 : ℝ) ^ 2))) (1 / 2) :=
      ((Real.hasDerivAt_exp _).comp (1 / 2 : ℝ) hinv).sub_const (Real.exp 1)
    have hquot := (hasDerivAt_const (1 / 2 : ℝ) (Real.exp 1)).fun_div hexp hden_ne
    convert hquot using 1
    rw [hnum, he2, he3]
    ring
  intro hnaive
  have heq := hactual.unique hnaive
  rw [he2, he3] at heq
  have hden2 : (Real.exp 1 * Real.exp 1 - Real.exp 1) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by nlinarith)
  rw [div_eq_div_iff hden2 (by linarith)] at heq
  ring_nf at heq
  nlinarith [sq_nonneg (Real.exp 1 - 1)]

end Papers.arxiv_2509_25563
