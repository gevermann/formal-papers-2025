module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Nobile, Sébastien Riffaud, "High-order
   BUG dynamical low-rank integrators based on explicit Runge--Kutta methods",
   arXiv:2502.07040 (v7), https://arxiv.org/abs/2502.07040. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_07040.ErrorEstimation

/-!
# Convergence Regularity and Bounded-Domain Counterexamples

Concrete counterexamples clarifying the regularity and bounded-domain hypotheses in
`ErrorEstimation` and `Convergence` relative to the literal wording of
`main.tex` (`arXiv:2502.07040 (v7)`):

1. `not_rk_local_error_of_literal_A2`: literal Assumption 2 (`HasFlowTimeDeriv`, continuous flow
   time-derivatives up to order `p`) plus Assumption 1 (`HasLipschitzRHS`) fails already at
   `p = 1` (Forward Euler) for `F(t, X) = min(√(max t 0), 1) • E`, where the local truncation
   error is `(2/3) h^{3/2} ≰ C_L h^2`, showing why Hairer–Nørsett–Wanner Theorem II.3.1
   (Proposition 5) and Theorems 1–2
   require joint `C^p` smoothness (`HasSmoothFlowRHS`).
2. `not_rk_local_error_unbounded_Z`: even for globally `C^∞` bounded-Lipschitz vector fields
   (`HasLipschitzRHS oscField 1 1` and `HasSmoothFlowRHS 2 1 oscField`), Proposition 5
   (`\label{theo:P5}`, `main.tex:903-910`) fails without a bounded-domain restriction
   `Z ∈ Metric.closedBall 0 R`, proved using Heun's method (`p = 2`) on `oscField` with kernel
   `oscSmooth x = sin(x^2) / (4 √(1 + x^2))`; whereas in v7, Propositions 1–2
   (`\label{theo:P1}`, `main.tex:527, 701-717`) localize trajectories to the compact
   neighborhood
   `V_r` automatically.

## Main declarations

- `oscSmooth`, `oscField`
- `not_rk_local_error_of_literal_A2`
- `not_rk_local_error_unbounded_Z`

## Source correspondence

- `main.tex` (`arXiv:2502.07040v7`): Assumption 2
  (`\label{theo:A2}`, `542-545`), Propositions 1–2 (`\label{theo:P1}`,
  `527, 701-717`), Proposition 5 (`\label{theo:P5}`, `903-910`), and Theorems 1–2
  (`\label{theo:T1}`, `996-1140`).
-/

public section

open scoped Matrix Matrix.Norms.Frobenius ContDiff

namespace Papers.arxiv_2502_07040

section Counterexamples

private def matrixEntryCLM {ι κ : Type*} (i : ι) (j : κ) : Matrix ι κ ℝ →L[ℝ] ℝ where
  toFun A := A i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (continuous_apply j).comp (continuous_apply i)

@[simp]
private lemma matrixEntryCLM_apply {ι κ : Type*} (i : ι) (j : κ) (A : Matrix ι κ ℝ) :
    matrixEntryCLM i j A = A i j :=
  rfl

private lemma hasDerivWithinAt_mul_sqrt (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun τ : ℝ ↦ (2 / 3 : ℝ) * τ * Real.sqrt τ)
      (Real.sqrt t) (Set.Ici 0) t := by
  by_cases ht0 : t = 0
  · subst ht0
    rw [hasDerivWithinAt_iff_tendsto]
    simp only [mul_zero, Real.sqrt_zero, sub_zero, smul_zero]
    have hcont : Continuous (fun x' : ℝ ↦ |(2 / 3 : ℝ) * Real.sqrt x'|) :=
      (continuous_const.mul Real.continuous_sqrt).abs
    have hlim : Filter.Tendsto (fun x' : ℝ ↦ |(2 / 3 : ℝ) * Real.sqrt x'|)
        (nhdsWithin (0 : ℝ) (Set.Ici 0)) (nhds 0) := by
      have ht0' := hcont.continuousAt (x := (0 : ℝ))
      have hz : |(2 / 3 : ℝ) * Real.sqrt 0| = 0 := by simp
      rw [ContinuousAt, hz] at ht0'
      exact ht0'.mono_left nhdsWithin_le_nhds
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hsp : (2 / 3 : ℝ) * Real.sqrt x = x⁻¹ * ((2 / 3 : ℝ) * x * Real.sqrt x) := by
        field_simp [hxp.ne']
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← abs_inv, ← abs_mul]
      exact congrArg abs hsp
  · have htp : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hmul : HasDerivAt (fun τ : ℝ ↦ τ * Real.sqrt τ)
        (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_sqrt htp.ne')
    have hcm := hmul.const_mul (2 / 3 : ℝ)
    have hval : (2 / 3 : ℝ) * (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t))) = Real.sqrt t := by
      have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht
      have hspos : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr htp).ne'
      calc (2 / 3 : ℝ) * (1 * Real.sqrt t + t * (1 / (2 * Real.sqrt t)))
          = (2 / 3 : ℝ) * (Real.sqrt t + (Real.sqrt t * Real.sqrt t) / (2 * Real.sqrt t)) := by
            rw [hsq]; ring
        _ = Real.sqrt t := by field_simp [hspos]; ring
    simpa only [mul_assoc] using (hcm.congr_deriv hval).hasDerivWithinAt

/-- **Counterexample for literal Assumption 2 (`HasFlowTimeDeriv`)**: for `p = 1`, `T_end = 1`,
`forwardEulerTableau` (`s = 1`, `IsExplicit`, `HasFaaButcherOrder 1`, `c_0 ∈ [0, 1]`), and
`F(t, X) := (min (Real.sqrt (max t 0)) 1) • Matrix.of (fun _ _ ↦ 1)` on `Matrix (Fin 1) (Fin 1) ℝ`,
both Assumption 1 (`HasLipschitzRHS F 1 1`) and literal Assumption 2 (`HasFlowTimeDeriv F 1 1`,
`main.tex:542-545`, since `t ↦ X + (2/3) t √t • E` is `C^1` on `[0, 1]`) hold,
yet at `t_k = 0` and `Z = 0` the Forward Euler local truncation error is `(2/3) h √h`, violating
`≤ C_L * h ^ 2` for every `C_L > 0` and `h₀ > 0`. This proves why `HasSmoothFlowRHS` (`F ∈ C^p`)
is required in Proposition 5 (`\label{theo:P5}`, `main.tex:903-910`) and Theorems 1–2. -/
theorem not_rk_local_error_of_literal_A2 :
    let E : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let F : ℝ → Matrix (Fin 1) (Fin 1) ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t _ ↦ (min (Real.sqrt (max t 0)) 1) • E
    HasLipschitzRHS F 1 1 ∧
      HasFlowTimeDeriv F 1 1 ∧
      (∀ h₀ > 0, ∀ C_L > 0, ∃ h ∈ Set.Ioc 0 h₀, 0 + h ≤ 1 ∧
        C_L * h ^ (1 + 1) <
          ‖forwardEulerTableau.explicitStepNonauto F 0 h 0 - exactFlow F 1 0 (0 + h) 0‖) := by
  intro E F
  have hE_norm : ‖E‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp [E]
  have hphi_cont : Continuous (fun t : ℝ ↦ min (Real.sqrt (max t 0)) 1) :=
    ((continuous_id.max continuous_const).sqrt).min continuous_const
  have hF : HasLipschitzRHS F 1 1 := by
    refine HasLipschitzRHS.mk zero_le_one zero_lt_one ?_ ?_
    · intro t _ X Z
      simp only [F, sub_self, norm_zero]
      exact mul_nonneg zero_le_one (norm_nonneg _)
    · intro _
      exact (hphi_cont.smul continuous_const).continuousOn
  have hphi_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, min (Real.sqrt (max t 0)) 1 = Real.sqrt t :=
    fun t ht ↦ by
    rw [max_eq_left ht.1]
    exact min_eq_left (Real.sqrt_le_one.mpr ht.2)
  have hflow_eq : ∀ (X : Matrix (Fin 1) (Fin 1) ℝ) {t : ℝ}, t ∈ Set.Icc 0 1 →
      exactFlow F 1 0 t X = X + ((2 / 3 : ℝ) * t * Real.sqrt t) • E := by
    intro X t ht
    let γ : ℝ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun τ ↦ X + ((2 / 3 : ℝ) * τ * Real.sqrt τ) • E
    have hγ0 : γ 0 = X := by simp [γ]
    have hγ_ode : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt γ (F τ (γ τ)) (Set.Icc 0 1) τ := by
      intro τ hτ
      have hd_sub : HasDerivWithinAt (fun τ : ℝ ↦ (2 / 3 : ℝ) * τ * Real.sqrt τ)
          (Real.sqrt τ) (Set.Icc 0 1) τ :=
        (hasDerivWithinAt_mul_sqrt τ hτ.1).mono (fun _ hx ↦ hx.1)
      have hd := hd_sub.smul_const E
      have hFτ : F τ (γ τ) = Real.sqrt τ • E := by
        dsimp only [F]
        rw [hphi_Icc τ hτ]
      rw [hFτ]
      exact hd.const_add X
    have heq := eq_exactFlow_of_hasDerivWithinAt hF ⟨le_rfl, zero_le_one⟩
      (fun τ hτ ↦ (hγ_ode τ hτ).continuousWithinAt) hγ0 hγ_ode ht
    simpa [γ] using heq.symm
  have hA2 : HasFlowTimeDeriv F 1 1 := by
    refine HasFlowTimeDeriv.mk fun X ↦ ?_
    have hderiv_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun τ ↦ exactFlow F 1 0 τ X)
          (Real.sqrt t • E) (Set.Icc 0 1) t := fun t ht ↦ by
      have hd := hasDerivWithinAt_exactFlow hF ⟨le_rfl, zero_le_one⟩ X ht
      have hFt : F t (exactFlow F 1 0 t X) = Real.sqrt t • E := by
        dsimp only [F]; rw [hphi_Icc t ht]
      rwa [hFt] at hd
    have hcont : ContinuousOn (fun t : ℝ ↦ Real.sqrt t • E) (Set.Icc 0 1) :=
      (Real.continuous_sqrt.continuousOn).smul continuousOn_const
    exact (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc zero_lt_one)).mpr
      ⟨fun t ht ↦ (hderiv_eq t ht).differentiableWithinAt, hcont.congr fun t ht ↦
        (hderiv_eq t ht).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)⟩
  refine ⟨hF, hA2, fun h₀ hh₀ C_L hCL ↦ ?_⟩
  let h : ℝ := min h₀ (min 1 (1 / (4 * (C_L + 1) ^ 2)))
  have hh_pos : 0 < h := lt_min hh₀ (lt_min zero_lt_one (by positivity))
  have hh_le_h0 : h ≤ h₀ := min_le_left _ _
  have hh_le_one : h ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hh_le_bnd : h ≤ 1 / (4 * (C_L + 1) ^ 2) :=
    (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨h, ⟨hh_pos, hh_le_h0⟩, by linarith, ?_⟩
  have hstep0 : forwardEulerTableau.explicitStepNonauto F 0 h 0 = 0 := by
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_one]
    simp only [Fin.isValue, forwardEulerTableau_weights_apply, forwardEulerTableau_nodes_apply,
      ButcherTableau.explicitStagesNonauto_zero, mul_zero, add_zero, F, max_self,
      Real.sqrt_zero, min_eq_left zero_le_one, zero_smul, smul_zero]
  have hflow_h : exactFlow F 1 0 (0 + h) 0 = ((2 / 3 : ℝ) * h * Real.sqrt h) • E := by
    rw [zero_add]
    simpa using hflow_eq 0 ⟨hh_pos.le, hh_le_one⟩
  have hnorm_err :
      ‖forwardEulerTableau.explicitStepNonauto F 0 h 0 - exactFlow F 1 0 (0 + h) 0‖ =
        (2 / 3 : ℝ) * h * Real.sqrt h := by
    rw [hstep0, hflow_h, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, hE_norm, mul_one,
      abs_of_nonneg (by positivity)]
  have hsqrt_le : Real.sqrt h ≤ 1 / (2 * (C_L + 1)) := by
    have hne : C_L + 1 ≠ 0 := by linarith
    have hrhs : 1 / (4 * (C_L + 1) ^ 2) = (1 / (2 * (C_L + 1))) ^ 2 := by
      field_simp [hne]; ring
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, hrhs ▸ hh_le_bnd⟩
  have hCL_sqrt : C_L * Real.sqrt h ≤ 1 / 2 := by
    have hmul : C_L * Real.sqrt h ≤ (C_L + 1) * (1 / (2 * (C_L + 1))) := by
      gcongr; linarith
    have hne : C_L + 1 ≠ 0 := by linarith
    have hinv : (C_L + 1) * (1 / (2 * (C_L + 1))) = 1 / 2 := by field_simp [hne]
    exact hmul.trans_eq hinv
  have hsqrt_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh_pos
  have hlt_main : C_L * h < (2 / 3 : ℝ) * Real.sqrt h := by
    calc C_L * h = C_L * (Real.sqrt h * Real.sqrt h) := by
          rw [Real.mul_self_sqrt hh_pos.le]
      _ = (C_L * Real.sqrt h) * Real.sqrt h := by ring
      _ ≤ (1 / 2 : ℝ) * Real.sqrt h := by gcongr
      _ < (2 / 3 : ℝ) * Real.sqrt h := by linarith
  rw [hnorm_err]
  calc C_L * h ^ (1 + 1) = (C_L * h) * h := by ring
    _ < ((2 / 3 : ℝ) * Real.sqrt h) * h := mul_lt_mul_of_pos_right hlt_main hh_pos
    _ = (2 / 3 : ℝ) * h * Real.sqrt h := by ring

/-- Smooth globally bounded-Lipschitz oscillatory kernel `sin(x^2) / (4 √(1 + x^2))`. -/
noncomputable def oscSmooth (x : ℝ) : ℝ :=
  Real.sin (x ^ 2) / (4 * Real.sqrt (1 + x ^ 2))

private lemma hasDerivAt_oscSmooth (x : ℝ) :
    HasDerivAt oscSmooth
      ((2 * x * Real.cos (x ^ 2)) / (4 * Real.sqrt (1 + x ^ 2)) -
        (Real.sin (x ^ 2) * x) / (4 * (Real.sqrt (1 + x ^ 2)) ^ 3)) x := by
  have hden_pos : 0 < 4 * Real.sqrt (1 + x ^ 2) := by positivity
  have h1x_pos : 0 < 1 + x ^ 2 := by positivity
  have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2))
      (x / Real.sqrt (1 + x ^ 2)) x := by
    have hpow : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    have hsqrt := hpow.sqrt h1x_pos.ne'
    refine hsqrt.congr_deriv ?_
    ring
  have hden : HasDerivAt (fun t : ℝ ↦ 4 * Real.sqrt (1 + t ^ 2))
      (4 * (x / Real.sqrt (1 + x ^ 2))) x := hsq.const_mul 4
  have hnum : HasDerivAt (fun t : ℝ ↦ Real.sin (t ^ 2)) (Real.cos (x ^ 2) * (2 * x)) x := by
    simpa [mul_comm] using (hasDerivAt_pow 2 x).sin
  have hdiv := hnum.div hden hden_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq2 : Real.sqrt (1 + x ^ 2) ^ 2 = 1 + x ^ 2 := Real.sq_sqrt h1x_pos.le
  have hsne : Real.sqrt (1 + x ^ 2) ≠ 0 := by positivity
  rw [show Real.sqrt (1 + x ^ 2) ^ 3 = Real.sqrt (1 + x ^ 2) ^ 2 * Real.sqrt (1 + x ^ 2) by ring,
    hsq2]
  field_simp [hden_pos.ne', h1x_pos.ne', hsne]
  ring_nf
  rw [hsq2]
  ring

private lemma abs_oscSmooth_sub_le (x y : ℝ) : |oscSmooth x - oscSmooth y| ≤ |x - y| := by
  have hbnd : ∀ z ∈ (Set.univ : Set ℝ), ‖deriv oscSmooth z‖ ≤ 1 := fun z _ ↦ by
    have hder := (hasDerivAt_oscSmooth z).deriv
    rw [hder, Real.norm_eq_abs]
    have hs_pos : 0 < Real.sqrt (1 + z ^ 2) := by positivity
    have hz_le_s : |z| ≤ Real.sqrt (1 + z ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith)
    have hs_ge_one : 1 ≤ Real.sqrt (1 + z ^ 2) := by
      simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg z] : (1 : ℝ) ≤ 1 + z ^ 2)
    have hcos : |Real.cos (z ^ 2)| ≤ 1 := Real.abs_cos_le_one _
    have hsin : |Real.sin (z ^ 2)| ≤ 1 := Real.abs_sin_le_one _
    have ht1 : |2 * z * Real.cos (z ^ 2) / (4 * Real.sqrt (1 + z ^ 2))| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (1 + z ^ 2)),
        div_le_iff₀ (by positivity)]
      calc |2 * z * Real.cos (z ^ 2)| = 2 * |z| * |Real.cos (z ^ 2)| := by
            simp only [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ ≤ 2 * Real.sqrt (1 + z ^ 2) * 1 := by gcongr
        _ = 1 / 2 * (4 * Real.sqrt (1 + z ^ 2)) := by ring
    have ht2 : |Real.sin (z ^ 2) * z / (4 * Real.sqrt (1 + z ^ 2) ^ 3)| ≤ 1 / 4 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (1 + z ^ 2) ^ 3),
        div_le_iff₀ (by positivity)]
      have hs3 : Real.sqrt (1 + z ^ 2) ≤ Real.sqrt (1 + z ^ 2) ^ 3 := by
        have : Real.sqrt (1 + z ^ 2) ≤ Real.sqrt (1 + z ^ 2) * (Real.sqrt (1 + z ^ 2) ^ 2) := by
          refine le_mul_of_one_le_right hs_pos.le ?_
          nlinarith [hs_ge_one]
        simpa [pow_succ'] using this
      calc |Real.sin (z ^ 2) * z| = |Real.sin (z ^ 2)| * |z| := abs_mul _ _
        _ ≤ 1 * Real.sqrt (1 + z ^ 2) := by gcongr
        _ ≤ Real.sqrt (1 + z ^ 2) ^ 3 := by linarith
        _ = 1 / 4 * (4 * Real.sqrt (1 + z ^ 2) ^ 3) := by ring
    calc |2 * z * Real.cos (z ^ 2) / (4 * Real.sqrt (1 + z ^ 2)) -
          Real.sin (z ^ 2) * z / (4 * Real.sqrt (1 + z ^ 2) ^ 3)|
        ≤ |2 * z * Real.cos (z ^ 2) / (4 * Real.sqrt (1 + z ^ 2))| +
          |Real.sin (z ^ 2) * z / (4 * Real.sqrt (1 + z ^ 2) ^ 3)| := abs_sub _ _
      _ ≤ 1 / 2 + 1 / 4 := add_le_add ht1 ht2
      _ ≤ 1 := by norm_num
  have hlip := Convex.norm_image_sub_le_of_norm_deriv_le (f := oscSmooth) (C := 1)
    (fun z _ ↦ (hasDerivAt_oscSmooth z).differentiableAt) hbnd convex_univ
    (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs, one_mul] using hlip

private lemma contDiff_oscSmooth (n : ℕ∞) : ContDiff ℝ n oscSmooth := by
  unfold oscSmooth
  have hden : ContDiff ℝ n (fun x : ℝ ↦ 4 * Real.sqrt (1 + x ^ 2)) :=
    contDiff_const.mul ((contDiff_const.add (contDiff_id.pow 2)).sqrt
      fun x ↦ by positivity)
  exact (Real.contDiff_sin.comp (contDiff_id.pow 2)).div hden fun x ↦ by positivity

private lemma oscSmooth_norm_le (x : ℝ) : |oscSmooth x| ≤ 1 / 4 := by
  dsimp only [oscSmooth]
  rw [abs_div, abs_of_pos (by positivity : 0 < 4 * Real.sqrt (1 + x ^ 2)),
    div_le_iff₀ (by positivity)]
  have hs1 : 1 ≤ Real.sqrt (1 + x ^ 2) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg x] : (1 : ℝ) ≤ 1 + x ^ 2)
  calc |Real.sin (x ^ 2)| ≤ 1 := Real.abs_sin_le_one _
    _ ≤ Real.sqrt (1 + x ^ 2) := hs1
    _ = 1 / 4 * (4 * Real.sqrt (1 + x ^ 2)) := by ring

/-- Globally smooth bounded-Lipschitz autonomous 1×2 vector field `(1, oscSmooth (Z 0 0))`
used in `not_rk_local_error_unbounded_Z` to show why Proposition 5 requires
a bounded domain `Z ∈ Metric.closedBall 0 R`. -/
noncomputable def oscField :
    ℝ → Matrix (Fin 1) (Fin 2) ℝ → Matrix (Fin 1) (Fin 2) ℝ :=
  fun _ Z ↦ Matrix.of fun _ j ↦ if j.1 = 0 then (1 : ℝ) else oscSmooth (Z 0 0)

private lemma oscField_hasLipschitzRHS : HasLipschitzRHS oscField 1 1 := by
  refine HasLipschitzRHS.mk zero_le_one zero_lt_one ?_ ?_
  · intro t _ X Z
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      one_mul, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [oscField, Matrix.sub_apply, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.isValue, Fin.val_zero, ↓reduceIte, sub_self, mul_zero, Fin.val_one, one_ne_zero,
      zero_add]
    have hsub := abs_oscSmooth_sub_le (X 0 0) (Z 0 0)
    have hsq : (oscSmooth (X 0 0) - oscSmooth (Z 0 0)) ^ 2 ≤ (X 0 0 - Z 0 0) ^ 2 := by
      simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg _) (abs_nonneg _) |>.mpr hsub
    nlinarith [sq_nonneg (X 0 1 - Z 0 1)]
  · intro _
    exact continuousOn_const

private lemma oscField_norm_le (t : ℝ) (X : Matrix (Fin 1) (Fin 2) ℝ) :
    ‖oscField t X‖ ≤ 2 := by
  refine (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp ?_
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [oscField, Matrix.of_apply, Fin.sum_univ_one, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, ↓reduceIte, mul_one, Fin.val_one, one_ne_zero]
  have hb : oscSmooth (X 0 0) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
    simpa only [sq_abs] using sq_le_sq₀ (abs_nonneg _) (by norm_num) |>.mpr (oscSmooth_norm_le _)
  linarith

private lemma oscField_contDiff : ContDiff ℝ ∞ (Function.uncurry oscField) := by
  let E₁ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then (1 : ℝ) else 0
  let E₂ : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then (0 : ℝ) else 1
  have hfun : Function.uncurry oscField =
      fun p : ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦ E₁ + oscSmooth (p.2 0 0) • E₂ := by
    funext ⟨t, X⟩
    ext i j
    fin_cases i; fin_cases j <;> simp [oscField, E₁, E₂, Matrix.add_apply]
  rw [hfun]
  have h00 : ContDiff ℝ ∞ (fun p : ℝ × Matrix (Fin 1) (Fin 2) ℝ ↦ p.2 0 0) :=
    (matrixEntryCLM (0 : Fin 1) (0 : Fin 2)).contDiff.comp contDiff_snd
  exact contDiff_const.add (((contDiff_oscSmooth (⊤ : ℕ∞)).comp h00).smul contDiff_const)

private lemma oscField_hasSmoothFlow : HasSmoothFlowRHS 2 1 oscField :=
  HasSmoothFlowRHS.of_contDiff
    (oscField_contDiff.of_le (WithTop.coe_le_coe.mpr le_top))

private lemma oscField_flow_00 (Z : Matrix (Fin 1) (Fin 2) ℝ) {τ : ℝ}
    (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    exactFlow oscField 1 0 τ Z 0 0 = Z 0 0 + τ := by
  have hsol : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ exactFlow oscField 1 0 s Z 0 0) 1 (Set.Icc 0 1) t := by
    intro t ht
    have hd := hasDerivWithinAt_exactFlow oscField_hasLipschitzRHS ⟨le_rfl, zero_le_one⟩ Z ht
    have hc := (matrixEntryCLM (0 : Fin 1) (0 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt t hd
    change HasDerivWithinAt (fun s ↦ exactFlow oscField 1 0 s Z 0 0)
      (oscField t (exactFlow oscField 1 0 t Z) 0 0) (Set.Icc 0 1) t at hc
    simpa [oscField] using hc
  have hder_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s ↦ exactFlow oscField 1 0 s Z 0 0 - (Z 0 0 + s))
        0 (Set.Icc 0 1) t := by
    intro t ht
    have h1 := hsol t ht
    have h2 := (hasDerivWithinAt_const t (Set.Icc 0 1) (Z 0 0)).add
      (hasDerivWithinAt_id t (Set.Icc 0 1))
    have hsub := h1.sub h2
    have hfun : ((fun s ↦ exactFlow oscField 1 0 s Z 0 0) - ((fun _ ↦ Z 0 0) + id)) =
        (fun s ↦ exactFlow oscField 1 0 s Z 0 0 - (Z 0 0 + s)) := rfl
    rw [hfun] at hsub
    simpa using hsub
  have hbnd := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 0) hder_eq (fun _ _ ↦ by simp) hτ ⟨le_rfl, zero_le_one⟩
  have h0 : exactFlow oscField 1 0 0 Z 0 0 = Z 0 0 := by
    rw [exactFlow_self oscField ⟨le_rfl, zero_le_one⟩ Z]
  simp only [add_zero, h0, sub_self, zero_sub, norm_neg, zero_mul, norm_le_zero_iff] at hbnd
  exact sub_eq_zero.mp hbnd

private lemma oscField_flow_01_ge (k : ℕ) (hk : 10 < k) :
    let x₀ : ℝ := Real.sqrt (2 * Real.pi * (k : ℝ))
    let x₁ : ℝ := Real.sqrt (2 * Real.pi * (k : ℝ) + Real.pi)
    let h : ℝ := x₁ - x₀
    let Z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then x₀ else 0
    h ≤ 1 ∧ (1 / (160 * Real.sqrt (1 + 10 * (k : ℝ)))) * h ≤
      exactFlow oscField 1 0 h Z 0 1 := by
  intro x₀ x₁ h Z
  have hk_ge_ten : (10 : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hx₁_gt : x₀ < x₁ :=
    Real.sqrt_lt_sqrt (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hh_pos : 0 < h := sub_pos.mpr hx₁_gt
  have hx₀_sq : x₀ ^ 2 = 2 * Real.pi * (k : ℝ) := Real.sq_sqrt (by positivity [Real.pi_pos])
  have hx₁_sq : x₁ ^ 2 = 2 * Real.pi * (k : ℝ) + Real.pi :=
    Real.sq_sqrt (by positivity [Real.pi_pos])
  have hx_sum : x₁ + x₀ = Real.pi / h := by
    have hfac : (x₁ + x₀) * (x₁ - x₀) = Real.pi := by linarith [hx₀_sq, hx₁_sq]
    exact (eq_div_iff hh_pos.ne').mpr (by simpa [h] using hfac)
  have hh_le_pi : h ≤ Real.pi / (2 * x₀) := by
    have h2 : 2 * x₀ ≤ Real.pi / h := by linarith
    exact (le_div_iff₀ (by linarith : 0 < 2 * x₀)).mpr
      (by nlinarith [(le_div_iff₀ hh_pos).mp h2])
  have hh_le_one : h ≤ 1 := by
    have hx₀_ge : 2 ≤ x₀ := by
      have hsq4 : (2 ^ 2 : ℝ) ≤ 2 * Real.pi * (k : ℝ) := by
        nlinarith [Real.two_le_pi, hk_ge_ten]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hsq4
    have h2x₀ : (4 : ℝ) ≤ 2 * x₀ := by linarith
    have hpi4 : Real.pi / (2 * x₀) ≤ Real.pi / 4 := by gcongr
    exact hh_le_pi.trans (hpi4.trans (by linarith [Real.pi_le_four]))
  refine ⟨hh_le_one, ?_⟩
  have hflow_deriv : ∀ τ ∈ Set.Icc (0 : ℝ) h,
      HasDerivWithinAt (fun s ↦ exactFlow oscField 1 0 s Z 0 1)
        (oscSmooth (x₀ + τ)) (Set.Icc 0 h) τ := by
    intro τ hτ
    have hτ1 : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1, hτ.2.trans hh_le_one⟩
    have hd := (hasDerivWithinAt_exactFlow oscField_hasLipschitzRHS
      ⟨le_rfl, zero_le_one⟩ Z hτ1).mono (Set.Icc_subset_Icc_right hh_le_one)
    have hc := (matrixEntryCLM (0 : Fin 1) (1 : Fin 2)).hasFDerivAt.comp_hasDerivWithinAt τ hd
    change HasDerivWithinAt (fun s ↦ exactFlow oscField 1 0 s Z 0 1)
      (oscField τ (exactFlow oscField 1 0 τ Z) 0 1) (Set.Icc 0 h) τ at hc
    have h00 : exactFlow oscField 1 0 τ Z 0 0 = x₀ + τ := by
      simpa [Z] using oscField_flow_00 Z hτ1
    simpa [oscField, h00] using hc
  have hflow_cont : ContinuousOn (fun s ↦ exactFlow oscField 1 0 s Z 0 1)
      (Set.Icc 0 h) := fun τ hτ ↦ (hflow_deriv τ hτ).continuousWithinAt
  have hosc_nonneg : ∀ τ ∈ Set.Icc (0 : ℝ) h, 0 ≤ oscSmooth (x₀ + τ) := by
    intro τ hτ
    dsimp only [oscSmooth]
    refine div_nonneg ?_ (by positivity)
    have hlo : 2 * Real.pi * (k : ℝ) ≤ (x₀ + τ) ^ 2 := by nlinarith [hx₀_sq, hτ.1, hx₀_pos]
    have hhi : (x₀ + τ) ^ 2 ≤ 2 * Real.pi * (k : ℝ) + Real.pi := by
      have : x₀ + τ ≤ x₁ := by linarith [hτ.2]
      nlinarith [hx₁_sq, hτ.1, hx₀_pos]
    have hshift : (x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ) ∈ Set.Icc 0 Real.pi :=
      ⟨by linarith, by linarith⟩
    have hsin := Real.sin_nonneg_of_mem_Icc hshift
    rwa [show (x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ) =
      (x₀ + τ) ^ 2 - (k : ℝ) * (2 * Real.pi) by ring, Real.sin_sub_nat_mul_two_pi] at hsin
  have hmono : MonotoneOn (fun s ↦ exactFlow oscField 1 0 s Z 0 1) (Set.Icc 0 h) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 h) hflow_cont
      (f' := fun τ ↦ oscSmooth (x₀ + τ)) ?_ ?_
    · intro τ hτ
      exact ((hflow_deriv τ (interior_subset hτ)).mono interior_subset)
    · intro τ hτ
      exact hosc_nonneg τ (interior_subset hτ)
  have h01_0 : exactFlow oscField 1 0 0 Z 0 1 = 0 := by
    rw [exactFlow_self oscField ⟨le_rfl, zero_le_one⟩ Z]
    simp [Z]
  have hq1_ge : 0 ≤ exactFlow oscField 1 0 (3 * h / 8) Z 0 1 := by
    have h_res : exactFlow oscField 1 0 0 Z 0 1 ≤
        exactFlow oscField 1 0 (3 * h / 8) Z 0 1 :=
      hmono ⟨le_rfl, hh_pos.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    rwa [h01_0] at h_res
  have hq3_le : exactFlow oscField 1 0 (5 * h / 8) Z 0 1 ≤
      exactFlow oscField 1 0 h Z 0 1 :=
    hmono ⟨by linarith, by linarith⟩ ⟨hh_pos.le, le_rfl⟩ (by linarith)
  have hmid_lb : ∀ τ ∈ Set.Icc (3 * h / 8) (5 * h / 8),
      1 / (40 * Real.sqrt (1 + 10 * (k : ℝ))) ≤ oscSmooth (x₀ + τ) := by
    intro τ hτ
    have hx₁_lt : x₁ ≤ 2 * x₀ := by
      have hsq_le : 2 * Real.pi * (k : ℝ) + Real.pi ≤ 4 * (2 * Real.pi * (k : ℝ)) := by
        nlinarith [Real.pi_pos, hk_ge_ten]
      have hmul : (2 : ℝ) * x₀ = Real.sqrt (4 * (2 * Real.pi * (k : ℝ))) := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_mul (by norm_num),
          Real.sqrt_sq (by norm_num)]
      rw [hmul]
      exact Real.sqrt_le_sqrt hsq_le
    have h_num : Real.pi = h * (x₁ + x₀) := by linarith [hx₀_sq, hx₁_sq]
    have hlo : 2 * Real.pi * (k : ℝ) + Real.pi / 4 ≤ (x₀ + τ) ^ 2 := by
      have hx_lb : x₀ + 3 * h / 8 ≤ x₀ + τ := by linarith [hτ.1]
      have hsum_h : (x₀ + 3 * h / 8) ^ 2 - x₀ ^ 2 = (3 * h / 8) * (2 * x₀ + 3 * h / 8) := by
        ring
      have h3x₀ : 2 * (x₁ + x₀) ≤ 3 * (2 * x₀) := by linarith
      have hpi4 : Real.pi / 4 ≤ (3 * h / 8) * (2 * x₀) := by nlinarith [hh_pos]
      have hge1 : 2 * Real.pi * (k : ℝ) + Real.pi / 4 ≤ (x₀ + 3 * h / 8) ^ 2 := by
        nlinarith [hx₀_sq, hh_pos, hsum_h, hpi4]
      have hle_tau : (x₀ + 3 * h / 8) ^ 2 ≤ (x₀ + τ) ^ 2 :=
        sq_le_sq₀ (by positivity) (by linarith [hx₀_pos, hτ.1]) |>.mpr hx_lb
      linarith
    have hhi : (x₀ + τ) ^ 2 ≤ 2 * Real.pi * (k : ℝ) + 3 * Real.pi / 4 := by
      have hx_ub : x₀ + τ ≤ x₀ + 5 * h / 8 := by linarith [hτ.2]
      have hx_nn : 0 ≤ x₀ + τ := by linarith [hx₀_pos, hτ.1]
      have hsq_diff : x₁ ^ 2 - (x₀ + 5 * h / 8) ^ 2 =
          (3 * h / 8) * (x₀ + 5 * h / 8 + x₁) := by
        have hx1h : x₁ = x₀ + h := by simp [h]
        rw [hx1h]; ring
      have hq : Real.pi / 4 ≤ (3 * h / 8) * (x₀ + 5 * h / 8 + x₁) := by
        have h5 : x₁ + x₀ ≤ x₀ + 5 * h / 8 + x₁ := by linarith [hh_pos]
        nlinarith [hh_pos]
      have hle_ub : (x₀ + τ) ^ 2 ≤ (x₀ + 5 * h / 8) ^ 2 :=
        sq_le_sq₀ hx_nn (by positivity) |>.mpr hx_ub
      linarith [hx₁_sq, hsq_diff, hq, hle_ub]
    have hshift :
        (x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ) ∈ Set.Icc (Real.pi / 4) (3 * Real.pi / 4) :=
      ⟨by linarith, by linarith⟩
    have hsin_ge : 1 / 2 ≤ Real.sin ((x₀ + τ) ^ 2) := by
      have hsin1 :
          Real.sin (Real.pi / 4) ≤ Real.sin ((x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ)) := by
        by_cases hm : (x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ) ≤ Real.pi / 2
        · exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], hm⟩ hshift.1
        · push Not at hm
          have hsym : Real.sin (Real.pi - ((x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ))) =
              Real.sin ((x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ)) := Real.sin_pi_sub _
          rw [← hsym]
          exact Real.strictMonoOn_sin.monotoneOn
            ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
            ⟨by linarith [Real.pi_pos], by linarith⟩ (by linarith)
      have hpi4 : 1 / 2 ≤ Real.sin (Real.pi / 4) := by
        rw [Real.sin_pi_div_four]
        have hsq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
          rw [← Real.sqrt_one]
          exact Real.sqrt_le_sqrt (by norm_num)
        linarith
      rw [show (x₀ + τ) ^ 2 - 2 * Real.pi * (k : ℝ) =
        (x₀ + τ) ^ 2 - (k : ℝ) * (2 * Real.pi) by ring, Real.sin_sub_nat_mul_two_pi] at hsin1
      exact hpi4.trans hsin1
    have hden_le : 4 * Real.sqrt (1 + (x₀ + τ) ^ 2) ≤ 20 * Real.sqrt (1 + 10 * (k : ℝ)) := by
      have hx_le_x₁ : x₀ + τ ≤ x₁ := by linarith [hτ.2]
      have hx2_le : (x₀ + τ) ^ 2 ≤ 10 * (k : ℝ) := by
        have hx0t_nn : 0 ≤ x₀ + τ := by linarith [hx₀_pos, hτ.1]
        have hx1_nn : 0 ≤ x₁ := by linarith [hx₀_pos, hx₁_gt]
        have hle_x1 : (x₀ + τ) ^ 2 ≤ x₁ ^ 2 := sq_le_sq₀ hx0t_nn hx1_nn |>.mpr hx_le_x₁
        have h2pik : 2 * Real.pi * (k : ℝ) ≤ 8 * (k : ℝ) := by
          nlinarith [Real.pi_le_four, hk_ge_ten]
        have hpik : Real.pi ≤ (k : ℝ) := by linarith [Real.pi_le_four, hk_ge_ten]
        linarith
      have hsq_le : Real.sqrt (1 + (x₀ + τ) ^ 2) ≤ Real.sqrt (1 + 10 * (k : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith)
      linarith [Real.sqrt_nonneg (1 + 10 * (k : ℝ))]
    dsimp only [oscSmooth]
    rw [le_div_iff₀ (by positivity)]
    calc (1 / (40 * Real.sqrt (1 + 10 * (k : ℝ)))) * (4 * Real.sqrt (1 + (x₀ + τ) ^ 2))
        ≤ (1 / (40 * Real.sqrt (1 + 10 * (k : ℝ)))) * (20 * Real.sqrt (1 + 10 * (k : ℝ))) := by
          gcongr
      _ = 1 / 2 := by
          have hs_pos : 0 < Real.sqrt (1 + 10 * (k : ℝ)) := by positivity
          field_simp [hs_pos.ne']
          norm_num
      _ ≤ Real.sin ((x₀ + τ) ^ 2) := hsin_ge
  have hdiff_ge : (1 / (40 * Real.sqrt (1 + 10 * (k : ℝ)))) * (5 * h / 8 - 3 * h / 8) ≤
      exactFlow oscField 1 0 (5 * h / 8) Z 0 1 -
        exactFlow oscField 1 0 (3 * h / 8) Z 0 1 := by
    have hsub_sub : Set.Icc (3 * h / 8) (5 * h / 8) ⊆ Set.Icc 0 h := fun τ hτ ↦
      ⟨by linarith [hh_pos, hτ.1], by linarith [hh_pos, hτ.2]⟩
    have hmvt := exists_hasDerivAt_eq_slope
      (fun s ↦ exactFlow oscField 1 0 s Z 0 1)
      (fun s ↦ oscSmooth (x₀ + s)) (by linarith : 3 * h / 8 < 5 * h / 8)
      (hflow_cont.mono hsub_sub) ?_
    · obtain ⟨c, hc, hslope⟩ := hmvt
      have hcl : 1 / (40 * Real.sqrt (1 + 10 * (k : ℝ))) ≤ oscSmooth (x₀ + c) :=
        hmid_lb c ⟨hc.1.le, hc.2.le⟩
      have hdiv_pos : 0 < 5 * h / 8 - 3 * h / 8 := by linarith
      rw [hslope, eq_div_iff hdiv_pos.ne'] at *
      have := mul_le_mul_of_nonneg_right hcl hdiv_pos.le
      linarith
    · intro τ hτ
      have hmem : Set.Icc 0 h ∈ nhds τ :=
        Icc_mem_nhds (by linarith [hh_pos, hτ.1]) (by linarith [hh_pos, hτ.2])
      exact (hflow_deriv τ (hsub_sub ⟨hτ.1.le, hτ.2.le⟩)).hasDerivAt hmem
  have hstep_eq : (1 / (40 * Real.sqrt (1 + 10 * (k : ℝ)))) * (5 * h / 8 - 3 * h / 8) =
      (1 / (160 * Real.sqrt (1 + 10 * (k : ℝ)))) * h := by ring
  linarith [hdiff_ge, hq1_ge, hq3_le, hstep_eq]

/-- **Counterexample showing bounded-domain restriction is needed in Proposition 5
(`\label{theo:P5}`, `main.tex:903-910`)**: even when `F` is a globally `C^∞` bounded-Lipschitz
vector field (`HasLipschitzRHS oscField 1 1`, `HasSmoothFlowRHS 2 1 oscField`, and
`‖oscField t X‖ ≤ 2`), no `Z`-independent constant `C_L > 0` can satisfy
`‖Z_{k+1} - Φ^h_F(Z)‖ ≤ C_L * h ^ 3` uniformly across all `Z : Matrix (Fin 1) (Fin 2) ℝ` for
Heun's second-order method (`heunTableau`, `p = 2`). Specifically, along `Z_k = (√(2πk), 0)` with
step `h_k = √(2πk + π) - √(2πk) ~ k^{-1/2}`, Heun's method gives second coordinate `0` while the
exact flow advances by `≳ h_k / √k ~ k^{-1}`, exceeding `C_L * h_k^3 ~ C_L k^{-3/2}` for large
`k`. In `arXiv:2502.07040v7`, Propositions 1–2 (`\label{theo:P1}`,
`main.tex:527, 701-717`) localize trajectories to the compact neighborhood `V_r` automatically,
while `rk_local_error_le` states Proposition 5 on `Metric.closedBall 0 R`. -/
theorem not_rk_local_error_unbounded_Z :
    HasLipschitzRHS oscField 1 1 ∧
      HasSmoothFlowRHS 2 1 oscField ∧
      ContDiff ℝ ∞ (Function.uncurry oscField) ∧
      (∀ t X, ‖oscField t X‖ ≤ 2) ∧
      (∀ h₀ > 0, ∀ C_L > 0, ∃ Z : Matrix (Fin 1) (Fin 2) ℝ,
        ∃ h ∈ Set.Ioc 0 h₀, 0 + h ≤ 1 ∧
          C_L * h ^ (2 + 1) <
            ‖heunTableau.explicitStepNonauto oscField 0 h Z -
              exactFlow oscField 1 0 (0 + h) Z‖) := by
  refine ⟨oscField_hasLipschitzRHS, oscField_hasSmoothFlow, oscField_contDiff,
    oscField_norm_le, fun h₀ hh₀ C_L hCL ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1000000 * (C_L + 1) ^ 2 + 100 / h₀ ^ 2 + 10)
  have hk_ten : 10 < k := by
    have : (10 : ℝ) < (k : ℝ) := by
      have hnn1 : 0 ≤ 1000000 * (C_L + 1) ^ 2 := by positivity
      have hnn2 : 0 ≤ 100 / h₀ ^ 2 := by positivity
      linarith
    exact Nat.cast_lt.mp this
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  let x₀ : ℝ := Real.sqrt (2 * Real.pi * (k : ℝ))
  let x₁ : ℝ := Real.sqrt (2 * Real.pi * (k : ℝ) + Real.pi)
  let h : ℝ := x₁ - x₀
  have hx₀_pos : 0 < x₀ := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hx₁_gt : x₀ < x₁ :=
    Real.sqrt_lt_sqrt (by positivity [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hh_pos : 0 < h := sub_pos.mpr hx₁_gt
  have hx₀_sq : x₀ ^ 2 = 2 * Real.pi * (k : ℝ) := Real.sq_sqrt (by positivity [Real.pi_pos])
  have hx₁_sq : x₁ ^ 2 = 2 * Real.pi * (k : ℝ) + Real.pi :=
    Real.sq_sqrt (by positivity [Real.pi_pos])
  have hx_sum : x₁ + x₀ = Real.pi / h := by
    have hfac : (x₁ + x₀) * (x₁ - x₀) = Real.pi := by linarith [hx₀_sq, hx₁_sq]
    exact (eq_div_iff hh_pos.ne').mpr (by simpa [h] using hfac)
  have hh_le_pi : h ≤ Real.pi / (2 * x₀) := by
    have h2 : 2 * x₀ ≤ Real.pi / h := by linarith
    exact (le_div_iff₀ (by linarith : 0 < 2 * x₀)).mpr
      (by nlinarith [(le_div_iff₀ hh_pos).mp h2])
  have hh_le_h₀ : h ≤ h₀ := by
    have hsq_k : (100 / h₀ ^ 2 : ℝ) < (k : ℝ) := by
      have hnn1 : 0 ≤ 1000000 * (C_L + 1) ^ 2 := by positivity
      linarith
    have hx₀_ge : 10 / h₀ ≤ x₀ := by
      have h100 : (10 / h₀) ^ 2 ≤ 2 * Real.pi * (k : ℝ) := by
        have : (10 / h₀) ^ 2 = 100 / h₀ ^ 2 := by ring
        nlinarith [Real.two_le_pi]
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 10 / h₀)]
      exact Real.sqrt_le_sqrt h100
    have hdiv : Real.pi / (2 * x₀) ≤ Real.pi * h₀ / 20 := by
      calc Real.pi / (2 * x₀) ≤ Real.pi / (2 * (10 / h₀)) := by gcongr
        _ = Real.pi * h₀ / 20 := by field_simp [hh₀.ne']; ring
    have hlt1 : Real.pi * h₀ / 20 ≤ h₀ := by nlinarith [Real.pi_le_four]
    exact hh_le_pi.trans (hdiv.trans hlt1)
  obtain ⟨hh_le_one, hflow_01_ge⟩ := oscField_flow_01_ge k hk_ten
  let Z : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j.1 = 0 then x₀ else 0
  refine ⟨Z, h, ⟨hh_pos, hh_le_h₀⟩, by linarith, ?_⟩
  have hosc_x₀ : oscSmooth x₀ = 0 := by
    dsimp only [oscSmooth]
    have hsin : Real.sin (x₀ ^ 2) = 0 := by
      rw [hx₀_sq, show (2 * Real.pi * (k : ℝ)) = 0 + (k : ℝ) * (2 * Real.pi) by ring,
        Real.sin_add_nat_mul_two_pi, Real.sin_zero]
    rw [hsin, zero_div]
  have hosc_x₁ : oscSmooth x₁ = 0 := by
    dsimp only [oscSmooth]
    have hsin : Real.sin (x₁ ^ 2) = 0 := by
      rw [hx₁_sq, show (2 * Real.pi * (k : ℝ) + Real.pi) = Real.pi + (k : ℝ) * (2 * Real.pi) by
        ring, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
    rw [hsin, zero_div]
  have hstep_01 : heunTableau.explicitStepNonauto oscField 0 h Z 0 1 = 0 := by
    have hst1 : heunTableau.explicitStagesNonauto oscField 0 h Z 1 0 0 = x₁ := by
      rw [ButcherTableau.explicitStagesNonauto_apply, Fin.sum_univ_two]
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue, Fin.val_zero,
        Fin.val_one, Nat.zero_lt_one, ↓reduceIte, lt_self_iff_false,
        ButcherTableau.explicitStagesNonauto_zero, heunTableau_matrix_one_zero, one_smul,
        add_zero, oscField, Matrix.of_apply, Z, mul_one]
      dsimp only [h]
      ring
    have h0_eval : oscField (0 + h * heunTableau.nodes 0)
        (heunTableau.explicitStagesNonauto oscField 0 h Z 0) 0 1 = 0 := by
      rw [ButcherTableau.explicitStagesNonauto_zero, heunTableau_nodes_zero]
      simp [oscField, Z, hosc_x₀]
    have h1_eval : oscField (0 + h * heunTableau.nodes 1)
        (heunTableau.explicitStagesNonauto oscField 0 h Z 1) 0 1 = 0 := by
      rw [heunTableau_nodes_one]
      dsimp only [oscField]
      rw [Matrix.of_apply]
      simp [hst1, hosc_x₁]
    rw [ButcherTableau.explicitStepNonauto_eq_add_smul, Fin.sum_univ_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.isValue,
      heunTableau_weights_apply, Z, Matrix.of_apply, Fin.val_one, one_ne_zero, ↓reduceIte,
      h0_eval, h1_eval, mul_zero, add_zero]
  have hnorm_ge : (1 / (160 * Real.sqrt (1 + 10 * (k : ℝ)))) * h ≤
      ‖heunTableau.explicitStepNonauto oscField 0 h Z -
        exactFlow oscField 1 0 (0 + h) Z‖ := by
    have hcomp : |heunTableau.explicitStepNonauto oscField 0 h Z 0 1 -
          exactFlow oscField 1 0 (0 + h) Z 0 1| ≤
        ‖heunTableau.explicitStepNonauto oscField 0 h Z -
          exactFlow oscField 1 0 (0 + h) Z‖ := by
      have hsq : |heunTableau.explicitStepNonauto oscField 0 h Z 0 1 -
            exactFlow oscField 1 0 (0 + h) Z 0 1| ^ 2 ≤
          ‖heunTableau.explicitStepNonauto oscField 0 h Z -
            exactFlow oscField 1 0 (0 + h) Z‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
          Fin.sum_univ_one, Fin.sum_univ_two, sq_abs]
        simp only [Matrix.sub_apply]
        have h00_sq : 0 ≤ (heunTableau.explicitStepNonauto oscField 0 h Z 0 0 -
            exactFlow oscField 1 0 (0 + h) Z 0 0) ^ 2 := sq_nonneg _
        linarith [show (heunTableau.explicitStepNonauto oscField 0 h Z 0 1 -
            exactFlow oscField 1 0 (0 + h) Z 0 1) ^ 2 =
            (heunTableau.explicitStepNonauto oscField 0 h Z 0 1 -
              exactFlow oscField 1 0 (0 + h) Z 0 1) *
            (heunTableau.explicitStepNonauto oscField 0 h Z 0 1 -
              exactFlow oscField 1 0 (0 + h) Z 0 1) from sq _]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp hsq
    rw [zero_add] at hcomp ⊢
    rw [hstep_01, zero_sub, abs_neg,
      abs_of_nonneg (le_trans (by positivity) hflow_01_ge)] at hcomp
    exact hflow_01_ge.trans hcomp
  have hk_big : C_L * h ^ 2 < 1 / (160 * Real.sqrt (1 + 10 * (k : ℝ))) := by
    have hh2_le : h ^ 2 ≤ (Real.pi / (2 * x₀)) ^ 2 :=
      sq_le_sq₀ hh_pos.le (by positivity) |>.mpr hh_le_pi
    have hpi_sq : (Real.pi / (2 * x₀)) ^ 2 = Real.pi ^ 2 / (4 * x₀ ^ 2) := by ring
    have hh2_ub : h ^ 2 ≤ 1 / (k : ℝ) := by
      rw [hpi_sq, hx₀_sq] at hh2_le
      refine hh2_le.trans ?_
      rw [div_le_div_iff₀ (by positivity [Real.pi_pos]) hk_pos]
      nlinarith [Real.pi_pos, Real.pi_le_four]
    have hC_ub : C_L * h ^ 2 ≤ C_L / (k : ℝ) := by
      calc C_L * h ^ 2 ≤ C_L * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left hh2_ub hCL.le
        _ = C_L / (k : ℝ) := by ring
    have hsqrt_ub : Real.sqrt (1 + 10 * (k : ℝ)) ≤ 4 * Real.sqrt (k : ℝ) := by
      have h16 : 1 + 10 * (k : ℝ) ≤ 16 * (k : ℝ) := by
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := by
          linarith [show (10 : ℝ) < (k : ℝ) from Nat.cast_lt.mpr hk_ten]
        linarith
      simpa [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4 ^ 2),
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)] using Real.sqrt_le_sqrt h16
    have hinv_lb :
        1 / (640 * Real.sqrt (k : ℝ)) ≤ 1 / (160 * Real.sqrt (1 + 10 * (k : ℝ))) := by
      have hpos1 : 0 < 160 * Real.sqrt (1 + 10 * (k : ℝ)) := by positivity
      have : 160 * Real.sqrt (1 + 10 * (k : ℝ)) ≤ 640 * Real.sqrt (k : ℝ) := by linarith
      exact one_div_le_one_div_of_le hpos1 this
    have hk_sqrt_gt : 640 * C_L < Real.sqrt (k : ℝ) := by
      have hsq_gt : (640 * C_L) ^ 2 < (k : ℝ) := by
        have hnn2 : 0 ≤ 100 / h₀ ^ 2 := by positivity
        nlinarith
      have hnonneg : 0 ≤ 640 * C_L := by positivity
      rw [← Real.sqrt_sq hnonneg]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_gt
    have hk_eq : (k : ℝ) = Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
      (Real.mul_self_sqrt hk_pos.le).symm
    have hfrac_lt : C_L / (k : ℝ) < 1 / (640 * Real.sqrt (k : ℝ)) := by
      rw [div_lt_div_iff₀ hk_pos (by positivity)]
      calc C_L * (640 * Real.sqrt (k : ℝ)) = (640 * C_L) * Real.sqrt (k : ℝ) := by ring
        _ < Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) :=
            mul_lt_mul_of_pos_right hk_sqrt_gt (Real.sqrt_pos.mpr hk_pos)
        _ = 1 * (k : ℝ) := by rw [one_mul, ← hk_eq]
    exact (hC_ub.trans_lt hfrac_lt).trans_le hinv_lb
  calc C_L * h ^ (2 + 1) = (C_L * h ^ 2) * h := by ring
    _ < (1 / (160 * Real.sqrt (1 + 10 * (k : ℝ)))) * h := by gcongr
    _ ≤ ‖heunTableau.explicitStepNonauto oscField 0 h Z -
          exactFlow oscField 1 0 (0 + h) Z‖ := hnorm_ge

end Counterexamples

end Papers.arxiv_2502_07040
