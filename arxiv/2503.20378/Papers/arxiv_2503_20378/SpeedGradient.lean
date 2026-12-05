module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fradkov, "Estimated optimality
   and robustness of nonlinear adaptive control systems under bounded disturbances",
   arXiv:2503.20378 (v1), https://arxiv.org/abs/2503.20378. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2503_20378.Basic
public import Papers.arxiv_2503_20378.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Proposition 1 and Theorem 1: Estimated optimality and robustified speed-gradient control

Formalizes Proposition 1, Theorem 1, its Corollary, and the L-dissipativity (ultimate boundedness)
and exactness/witness checks from Section 3 of Alexander Fradkov, *Estimated optimality and
robustness of nonlinear adaptive control systems under bounded disturbances* (`arXiv:2503.20378v1`):

* `proposition1`, `proposition1_isEstimateOfOptimum`, `proposition1_isEstimatedOptimal`, and
  `proposition1_sharpness` (bound `(Δ_f α₁ / α₀)^(1/(1 - σ)) ≤ Δ_*` and exactness witness);
* `theorem1`, `theorem1_ultimateBounded` (uniform-in-initial-data absorbing set),
  `theorem1_additiveFeedback` (`ψ = 0`, law (`2.43`)), `theorem1_corollary`,
  `theorem1_estimatedEpsOptimal`, `tendsto_theta_of_gradW_eq_zero` (zero-gradient drift
  remark), and `theorem1_witness` (joint non-vacuity check).

## Main declarations

* `Papers.«arxiv-2503.20378».proposition1`,
  `Papers.«arxiv-2503.20378».proposition1_isEstimateOfOptimum`,
  `Papers.«arxiv-2503.20378».proposition1_isEstimatedOptimal`,
  `Papers.«arxiv-2503.20378».proposition1_sharpness`.
* `Papers.«arxiv-2503.20378».theorem1`,
  `Papers.«arxiv-2503.20378».theorem1_ultimateBounded`,
  `Papers.«arxiv-2503.20378».theorem1_additiveFeedback`,
  `Papers.«arxiv-2503.20378».theorem1_corollary`,
  `Papers.«arxiv-2503.20378».theorem1_estimatedEpsOptimal`,
  `Papers.«arxiv-2503.20378».tendsto_theta_of_gradW_eq_zero`,
  `Papers.«arxiv-2503.20378».theorem1_witness`.
-/

public section

namespace Papers.arxiv_2503_20378

open Filter Matrix Real Set
open scoped Topology InnerProductSpace

section Proposition1AndTheorem1

/-- Chain rule for `Q ∘ x` along a disturbed plant solution (`sg4`). -/
private lemma hasDerivAt_Q_comp {n m : ℕ} {ξ : ControlProblem n m}
    {α₀ α₁ σ Δf : ℝ} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    {t : ℝ} (hxt : HasDerivAt x (ξ.F (x t) (θ t) t + ξ.f t) t) :
    HasDerivAt (fun s ↦ ξ.Q (x s))
      (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ) t := by
  have hQ : HasFDerivAt ξ.Q (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
      (gradient ξ.Q (x t))) (x t) :=
    (hA.Q_diff (x t)).hasGradientAt.hasFDerivAt
  have hcomp := hQ.comp_hasDerivAt t hxt
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, inner_add_right, speedFunction_def] using hcomp

/-- **Proposition 1** (Section 3, `2.46`): any `Δ_* ≥ (Δ_f α₁ / α₀)^(1/(1 - σ))` gives
`goalLimsup ξ Θstar ≤ (Δ_* : EReal)` for the constant control `Θstar` (`θ(t) ≡ θ_*`) in `A_ξ`. -/
theorem proposition1 {n m : ℕ} {α₀ α₁ σ Δf Δstar : ℝ}
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar) :
    ∃ Θ, ξ.admissible Θ ∧ goalLimsup ξ Θ ≤ (Δstar : EReal) := by
  let Θstar : (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop :=
    fun _ θ ↦ ∀ t, θ t = θstar
  refine ⟨Θstar, (hA.admissible_iff_const Θstar).2 ⟨θstar, fun _ _ ↦ Iff.rfl⟩, ?_⟩
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  refine goalLimsup_le_of_achievesUltimateBoundedness fun x θ hx hθ ↦ ?_
  have hθeq : θ = fun _ ↦ θstar := funext hθ
  subst hθeq
  let α := α₀ * (1 - σ)
  have hα_pos : 0 < α := mul_pos hA.alpha0_pos h1σ
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt (fun s ↦ ξ.Q (x s))
      (speedFunction ξ.F ξ.Q (x t) θstar t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ) t :=
    fun t ht ↦ hasDerivAt_Q_comp hA (θ := fun _ ↦ θstar)
      ((isDisturbedPlantSol_iff ξ.F ξ.f x (fun _ ↦ θstar)).1 hx t ht)
  have hineq : ∀ t ∈ Ici (0 : ℝ),
      speedFunction ξ.F ξ.Q (x t) θstar t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ ≤
        -α * ξ.Q (x t) + α * Δstar := by
    intro t ht
    have hw : speedFunction ξ.F ξ.Q (x t) θstar t ≤ -α₀ * ξ.Q (x t) :=
      hA.attainability (x t) t ht
    have hcs : ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ ≤ ‖gradient ξ.Q (x t)‖ * ‖ξ.f t‖ :=
      real_inner_le_norm _ _
    have hgf : ‖gradient ξ.Q (x t)‖ * ‖ξ.f t‖ ≤ Δf * α₁ * (ξ.Q (x t)) ^ σ := by
      have h1 := mul_le_mul (hA.gradQ_bound (x t)) (hA.f_bound t ht)
        (norm_nonneg _) (mul_nonneg hA.alpha1_pos.le (rpow_nonneg (hA.Q_nonneg _) _))
      linarith
    have hy : -α₀ * ξ.Q (x t) + Δf * α₁ * (ξ.Q (x t)) ^ σ ≤
        -α₀ * (1 - σ) * (ξ.Q (x t) - (Δf * α₁ / α₀) ^ (1 - σ)⁻¹) :=
      neg_mul_add_mul_rpow_le hA.alpha0_pos hA.alpha1_pos.le hA.deltaF_nonneg
        hA.sigma_nonneg hA.sigma_lt_one (hA.Q_nonneg (x t))
    have hstep : -α * (ξ.Q (x t) - (Δf * α₁ / α₀) ^ (1 - σ)⁻¹) ≤
        -α * ξ.Q (x t) + α * Δstar := by
      have : α * (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ α * Δstar :=
        mul_le_mul_of_nonneg_left hΔ hα_pos.le
      linarith
    linarith
  have hQ_bdd : ∀ t ≥ 0, ξ.Q (x t) ≤ max (ξ.Q (x 0)) Δstar := by
    intro t ht
    have hd := le_add_exp_of_hasDerivAt_le hα_pos hderiv hineq ht
    have hdiv : (α * Δstar) / α = Δstar := mul_div_cancel_left₀ _ hα_pos.ne'
    rw [hdiv] at hd
    have hexp0 : 0 ≤ Real.exp (-α * t) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc ξ.Q (x t)
        ≤ ξ.Q (x 0) * Real.exp (-α * t) + Δstar * (1 - Real.exp (-α * t)) := hd
      _ ≤ max (ξ.Q (x 0)) Δstar * Real.exp (-α * t) +
            max (ξ.Q (x 0)) Δstar * (1 - Real.exp (-α * t)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp0)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hexp1))
      _ = max (ξ.Q (x 0)) Δstar := by ring
  have hlim : limsup (fun t ↦ ξ.Q (x t)) atTop ≤ (α * Δstar) / α :=
    limsup_le_div_of_hasDerivAt_le hα_pos hderiv hineq
      (Eventually.of_forall fun t ↦ hA.Q_nonneg (x t))
  rw [achievesUltimateBoundedness_iff]
  refine ⟨⟨max (ξ.Q (x 0)) Δstar, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hQ_bdd t ht⟩,
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun t ↦ hA.Q_nonneg (x t)), ?_⟩
  simpa [mul_div_cancel_left₀ _ hα_pos.ne'] using hlim

/-- **Proposition 1** (Definition 1 form): every `Δ_* ≥ (Δ_f α₁ / α₀)^(1/(1 - σ))` is an estimate
of the optimum over `XiClass n m α₀ α₁ σ Δf` (`Ξ`). -/
theorem proposition1_isEstimateOfOptimum (n m : ℕ) {α₀ α₁ σ Δf Δstar : ℝ}
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar) :
    IsEstimateOfOptimum (XiClass n m α₀ α₁ σ Δf) Δstar := by
  rw [isEstimateOfOptimum_iff]
  intro ξ hξ
  obtain ⟨θstar, hA⟩ := (mem_XiClass_iff).1 hξ
  exact proposition1 hΔ hA

/-- **Proposition 1** (estimated-optimal selector form): under `(Δ_f α₁ / α₀)^(1/(1 - σ)) ≤ Δ_*`,
there exists a family `Θstar` assigning to each `ξ ∈ Ξ` (`XiClass`) an admissible constant control
achieving `goalLimsup ξ (Θstar ξ) ≤ (Δ_* : EReal)`. -/
theorem proposition1_isEstimatedOptimal (n m : ℕ) {α₀ α₁ σ Δf Δstar : ℝ}
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar) :
    ∃ Θstar, IsEstimatedOptimal (XiClass n m α₀ α₁ σ Δf) Δstar Θstar := by
  classical
  have hspec := (isEstimateOfOptimum_iff (XiClass n m α₀ α₁ σ Δf) Δstar).1
    (proposition1_isEstimateOfOptimum n m hΔ)
  let Θstar : ControlProblem n m →
      (ℝ → EuclideanSpace ℝ (Fin n)) → (ℝ → EuclideanSpace ℝ (Fin m)) → Prop :=
    fun ξ ↦ if h : ξ ∈ XiClass n m α₀ α₁ σ Δf
      then Classical.choose (hspec ξ h)
      else fun _ _ ↦ False
  refine ⟨Θstar, (isEstimatedOptimal_iff (XiClass n m α₀ α₁ σ Δf) Δstar Θstar).2 ?_⟩
  intro ξ hξ
  simp only [Θstar, hξ, ↓reduceDIte]
  exact Classical.choose_spec (hspec ξ hξ)

/-- Sharpness witness for Proposition 1 (`2.46`): in dimension `n = m = 1`, with
`F(x, θ, t) = -x + θ`, `Q(x) = ‖x‖² / 2`, `σ = 1/2`, `α₀ = 2`, `α₁ = √2`, `θ_* = 0`, and
constant disturbance `f(t) ≡ Δ_f`, the trajectory `x(t) ≡ Δ_f` attains exact equality
`limsup_{t → ∞} Q(x(t)) = (Δ_f α₁ / α₀)^(1/(1 - σ)) = Δ_f² / 2`. -/
theorem proposition1_sharpness {Δf : ℝ} (hΔf : 0 ≤ Δf) :
    let F : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x θ _ ↦ -x + θ
    let Q : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let f : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ Δf)
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ WithLp.toLp 2 (fun _ ↦ Δf)
    let admissible :
        ((ℝ → EuclideanSpace ℝ (Fin 1)) → (ℝ → EuclideanSpace ℝ (Fin 1)) → Prop) → Prop :=
      fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀
    let ξ : ControlProblem 1 1 := ⟨F, f, Q, admissible⟩
    ProblemAssumptions ξ 2 (√2) (1 / 2) Δf 0 ∧
      IsDisturbedPlantSol F f x (fun _ ↦ 0) ∧
      limsup (fun t ↦ Q (x t)) atTop = (Δf * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ := by
  intro F Q f x admissible ξ
  have hnorm_const :
      ∀ c : ℝ, ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ c) : EuclideanSpace ℝ (Fin 1))‖ = |c| := by
    intro c
    rw [PiLp.norm_eq_of_L2]
    simp [Real.sqrt_sq_eq_abs]
  have hQ_grad : ∀ y : EuclideanSpace ℝ (Fin 1), HasGradientAt Q y y := by
    intro y
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasFDerivAt_id y (𝕜 := ℝ)).inner ℝ (hasFDerivAt_id y (𝕜 := ℝ))
    have h2 := h1.const_smul (2 : ℝ)⁻¹
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [Q, div_eq_inv_mul])
    ext v
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm v y]
    ring
  have hw_formula : ∀ y θ t, speedFunction F Q y θ t = -‖y‖ ^ 2 + ⟪y, θ⟫_ℝ := by
    intro y θ t
    rw [speedFunction_def, (hQ_grad y).gradient]
    simp only [F, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
  have hw_grad_theta : ∀ y θ t,
      HasGradientAt (fun ϑ ↦ speedFunction F Q y ϑ t) y θ := by
    intro y θ t
    rw [hasGradientAt_iff_hasFDerivAt]
    have hlin : HasFDerivAt (fun ϑ ↦ -‖y‖ ^ 2 + ⟪y, ϑ⟫_ℝ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) y) θ := by
      have h1 := (hasFDerivAt_const (-‖y‖ ^ 2) θ).add
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) y).hasFDerivAt
      refine (h1.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
        (Eventually.of_forall fun ϑ ↦ by simp [InnerProductSpace.toDual_apply_apply])
    exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun ϑ ↦ hw_formula y ϑ t)
  have hA : ProblemAssumptions ξ 2 (√2) (1 / 2) Δf 0 := by
    refine
      { Q_nonneg := fun y ↦ by dsimp [ξ, Q]; positivity
        Q_diff := fun y ↦ (hQ_grad y).differentiableAt
        w_diff_theta := fun y t _ θ ↦ (hw_grad_theta y θ t).differentiableAt
        F_loc_bdd := fun R ↦ ⟨|R| + |R|, fun y θ _ hy hθ _ ↦ by
          have hy' : ‖y‖ ≤ |R| := hy.trans (le_abs_self R)
          have hθ' : ‖θ‖ ≤ |R| := hθ.trans (le_abs_self R)
          simpa [ξ, F] using
            (norm_add_le (-y) θ).trans (by rw [norm_neg]; exact add_le_add hy' hθ')⟩
        gradQ_loc_bdd := fun R ↦ ⟨max R 0, fun y hy ↦ by
          rw [show gradient ξ.Q y = y from (hQ_grad y).gradient]
          exact hy.trans (le_max_left R 0)⟩
        gradW_loc_bdd := fun R ↦ ⟨max R 0, fun y θ t hy _ _ ↦ by
          dsimp [ξ]
          rw [(hw_grad_theta y θ t).gradient]
          exact hy.trans (le_max_left R 0)⟩
        Q_continuous := by dsimp [ξ, Q]; fun_prop
        Q_coercive := by
          dsimp [ξ, Q]
          have hnorm : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖)
              (cocompact (EuclideanSpace ℝ (Fin 1))) atTop := tendsto_norm_cocompact_atTop
          have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2)
              (cocompact (EuclideanSpace ℝ (Fin 1))) atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hnorm
          exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
        w_convex := fun y θ θ' t _ ↦ by
          dsimp [ξ]
          rw [(hw_grad_theta y θ t).gradient, hw_formula, hw_formula, inner_sub_right]
          linarith
        alpha0_pos := by norm_num
        attainability := fun y t _ ↦ by
          rw [hw_formula]
          simp only [inner_zero_right, add_zero, ξ, Q]
          linarith
        alpha1_pos := by positivity
        sigma_nonneg := by norm_num
        sigma_lt_one := by norm_num
        gradQ_bound := fun y ↦ by
          rw [show gradient ξ.Q y = y from (hQ_grad y).gradient]
          dsimp [ξ, Q]
          have hs : √(‖y‖ ^ 2 / 2) = ‖y‖ / √2 := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          rw [← Real.sqrt_eq_rpow, hs, mul_div_cancel₀ _ (by positivity)]
        deltaF_nonneg := hΔf
        f_bound := fun _ _ ↦ by
          dsimp [ξ, f]
          rw [hnorm_const, abs_of_nonneg hΔf]
        admissible_iff_const := fun _ ↦ Iff.rfl }
  refine ⟨hA, (isDisturbedPlantSol_iff F f x (fun _ ↦ 0)).2 fun t _ ↦ ?_, ?_⟩
  · have hsum : F (x t) 0 t + f t = 0 := by
      ext i
      simp [F, x, f]
    rw [hsum]
    exact hasDerivAt_const t _
  · have hQ_eq : ∀ t, Q (x t) = Δf ^ 2 / 2 := by
      intro t
      simp [Q, x, hnorm_const, abs_of_nonneg hΔf]
    simp_rw [hQ_eq, limsup_const]
    have hpow_exp : (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) := by norm_num
    rw [hpow_exp, Real.rpow_two, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    ring

/-- Lyapunov auxiliary derivative and comparison inequality shared by `theorem1` and
`theorem1_ultimateBounded`. -/
private lemma theorem1_lyapunov_decay {n m : ℕ} [NeZero m] {α₀ α₁ σ Δf Δstar : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {k : ℝ} (hk : 0 < k)
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ ρ' : ℝ} (hNF : ConditionNF ζ θstar ρ ρ')
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hpseudo : PseudogradientCondition ξ.F ξ.Q ψ)
    (hcond : α₀ * (1 - σ) ≤ 2 * ρ * hΓ.isHermitian.minEigenvalue)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    (hθ : IsCombinedFeedbackSGLaw ξ.F ξ.Q Γ k ζ ψ x θ) :
    let z : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ t + ψ (x t) (θ t) t - θstar
    let V : ℝ → ℝ := fun t ↦ ξ.Q (x t) + (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
    let α := α₀ * (1 - σ)
    let β := ρ' / k + α * Δstar
    0 < α ∧
    (∀ t, 0 ≤ V t) ∧
    (∀ t ≥ 0, V t ≤ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t))) ∧
    limsup V atTop ≤ β / α := by
  let _ : Invertible Γ := hΓ.isUnit.invertible
  let z : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ t + ψ (x t) (θ t) t - θstar
  let V : ℝ → ℝ := fun t ↦ ξ.Q (x t) + (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
  let α := α₀ * (1 - σ)
  let β := ρ' / k + α * Δstar
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  have hα_pos : 0 < α := mul_pos hA.alpha0_pos h1σ
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  have hV_nonneg : ∀ t, 0 ≤ V t := fun t ↦
    add_nonneg (hA.Q_nonneg (x t))
      (mul_nonneg (inv_nonneg.mpr (by positivity))
        (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp))
  let V' : ℝ → ℝ := fun t ↦
    (speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ) +
      (2 * k)⁻¹ * (2 * ⟪z t, Γ⁻¹.toEuclideanLin
        (-Γ.toEuclideanLin (k • gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q (x t) ϑ t) (θ t) +
          ζ (θ t + ψ (x t) (θ t) t)))⟫_ℝ)
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t := by
    intro t ht
    have hQd := hasDerivAt_Q_comp hA ((isDisturbedPlantSol_iff ξ.F ξ.f x θ).1 hx t ht)
    let gW := gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q (x t) ϑ t) (θ t)
    have hz_deriv : HasDerivAt z
        (-Γ.toEuclideanLin (k • gW + ζ (θ t + ψ (x t) (θ t) t))) t :=
      ((isCombinedFeedbackSGLaw_iff ξ.F ξ.Q Γ k ζ ψ x θ).1 hθ t ht).sub_const θstar
    have hquad_eq : (fun s ↦ (z s).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z s).ofLp) =
        fun s ↦ ⟪z s, Γ⁻¹.toEuclideanLin (z s)⟫_ℝ := by
      ext s
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct_comm]
    let z' := -Γ.toEuclideanLin (k • gW + ζ (θ t + ψ (x t) (θ t) t))
    have hGz_deriv : HasDerivAt (fun s ↦ Γ⁻¹.toEuclideanLin (z s))
        (Γ⁻¹.toEuclideanLin z') t :=
      Γ⁻¹.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz_deriv
    have hquad_deriv_raw := HasDerivAt.inner ℝ hz_deriv hGz_deriv
    have hquad_deriv : HasDerivAt (fun s ↦ (z s).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z s).ofLp)
        (2 * ⟪z t, Γ⁻¹.toEuclideanLin z'⟫_ℝ) t := by
      have hsym : ⟪z', Γ⁻¹.toEuclideanLin (z t)⟫_ℝ = ⟪z t, Γ⁻¹.toEuclideanLin z'⟫_ℝ := by
        have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓinv.isHermitian) z' (z t)
        simpa [real_inner_comm] using this.symm
      rw [hquad_eq]
      convert hquad_deriv_raw using 1
      linarith
    have hV_eq : V =
        (fun s ↦ ξ.Q (x s)) + fun s ↦ (2 * k)⁻¹ * (z s).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z s).ofLp := by
      ext s
      simp [V]
    rw [hV_eq]
    exact HasDerivAt.add hQd (HasDerivAt.const_mul (2 * k)⁻¹ hquad_deriv)
  have hV'_le : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -α * V t + β := by
    intro t ht
    let gW := gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q (x t) ϑ t) (θ t)
    let z' := -Γ.toEuclideanLin (k • gW + ζ (θ t + ψ (x t) (θ t) t))
    have hinv_cancel : Γ⁻¹.toEuclideanLin z' = -(k • gW + ζ (θ t + ψ (x t) (θ t) t)) := by
      apply WithLp.ofLp_injective 2
      dsimp [z']
      simp [Matrix.mulVec_neg]
    have h_inner_simplify :
        (2 * k)⁻¹ * (2 * ⟪z t, Γ⁻¹.toEuclideanLin z'⟫_ℝ) =
          -⟪z t, gW⟫_ℝ - k⁻¹ * ⟪ζ (θ t + ψ (x t) (θ t) t), z t⟫_ℝ := by
      rw [hinv_cancel, inner_neg_right, inner_add_right, inner_smul_right,
        real_inner_comm (z t) (ζ _)]
      field_simp [hk.ne']
      ring
    have hconv := hA.w_convex (x t) (θ t) θstar t ht
    have hatt : speedFunction ξ.F ξ.Q (x t) θstar t ≤ -α₀ * ξ.Q (x t) :=
      hA.attainability (x t) t ht
    have hpseudo_t : 0 ≤ ⟪ψ (x t) (θ t) t, gW⟫_ℝ :=
      (pseudogradientCondition_iff ξ.F ξ.Q ψ).1 hpseudo (x t) (θ t) t ht
    have hz_split : ⟪z t, gW⟫_ℝ = ⟪θ t - θstar, gW⟫_ℝ + ⟪ψ (x t) (θ t) t, gW⟫_ℝ := by
      have : z t = (θ t - θstar) + ψ (x t) (θ t) t := by dsimp [z]; abel
      rw [this, inner_add_left]
    have hw_comb :
        speedFunction ξ.F ξ.Q (x t) (θ t) t - ⟪z t, gW⟫_ℝ ≤ -α₀ * ξ.Q (x t) := by
      have hsub : speedFunction ξ.F ξ.Q (x t) (θ t) t - ⟪θ t - θstar, gW⟫_ℝ ≤
          speedFunction ξ.F ξ.Q (x t) θstar t := by
        have hneg : θstar - θ t = -(θ t - θstar) := by abel
        have hcomm : ⟪gradient (fun ϑ ↦ speedFunction ξ.F ξ.Q (x t) ϑ t) (θ t),
            θ t - θstar⟫_ℝ = ⟪θ t - θstar, gW⟫_ℝ := real_inner_comm _ _
        rw [hneg, inner_neg_right, hcomm] at hconv
        linarith
      linarith
    have hnf_t : ρ * ‖z t‖ ^ 2 - ρ' ≤ ⟪ζ (θ t + ψ (x t) (θ t) t), z t⟫_ℝ := by
      have : (θ t + ψ (x t) (θ t) t) - θstar = z t := rfl
      simpa only [this] using hNF.bound (θ t + ψ (x t) (θ t) t)
    have hnf_scaled :
        -k⁻¹ * ⟪ζ (θ t + ψ (x t) (θ t) t), z t⟫_ℝ ≤ -ρ * k⁻¹ * ‖z t‖ ^ 2 + ρ' / k := by
      have := mul_le_mul_of_nonneg_left hnf_t (inv_nonneg.mpr hk.le)
      nlinarith [div_eq_inv_mul ρ' k]
    have hdist : ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ ≤ Δf * α₁ * (ξ.Q (x t)) ^ σ := by
      have h1 := (real_inner_le_norm (gradient ξ.Q (x t)) (ξ.f t)).trans
        (mul_le_mul (hA.gradQ_bound (x t)) (hA.f_bound t ht)
          (norm_nonneg _) (mul_nonneg hA.alpha1_pos.le (rpow_nonneg (hA.Q_nonneg _) _)))
      linarith
    have hyoung : -α₀ * ξ.Q (x t) + Δf * α₁ * (ξ.Q (x t)) ^ σ ≤
        -α * ξ.Q (x t) + α * Δstar := by
      have hy := neg_mul_add_mul_rpow_le hA.alpha0_pos hA.alpha1_pos.le hA.deltaF_nonneg
        hA.sigma_nonneg hA.sigma_lt_one (hA.Q_nonneg (x t))
      have hstep : -α * (ξ.Q (x t) - (Δf * α₁ / α₀) ^ (1 - σ)⁻¹) ≤
          -α * ξ.Q (x t) + α * Δstar := by
        have : α * (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ α * Δstar :=
          mul_le_mul_of_nonneg_left hΔ hα_pos.le
        linarith
      linarith
    have hray : α * ((2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) ≤
        ρ * k⁻¹ * ‖z t‖ ^ 2 := by
      have hinv := minEigenvalue_mul_dotProduct_inv_mulVec_le hΓ (z t)
      have hmul : α * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) ≤ (2 * ρ) * ‖z t‖ ^ 2 := by
        have h1 : α * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) ≤
            (2 * ρ * hΓ.isHermitian.minEigenvalue) * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) :=
          mul_le_mul_of_nonneg_right hcond (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp)
        have h2 : (2 * ρ * hΓ.isHermitian.minEigenvalue) * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) =
            (2 * ρ) * (hΓ.isHermitian.minEigenvalue * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp)) := by
          ring
        have h3 : (2 * ρ) * (hΓ.isHermitian.minEigenvalue * ((z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp)) ≤
            (2 * ρ) * ‖z t‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hinv (by linarith [hNF.rho_pos])
        exact h1.trans (h2 ▸ h3)
      have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * k))
      have hk_id : (2 * k)⁻¹ * (2 * ρ * ‖z t‖ ^ 2) = ρ * k⁻¹ * ‖z t‖ ^ 2 := by
        field_simp [hk.ne']
      nlinarith
    change speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ +
        (2 * k)⁻¹ * (2 * ⟪z t, Γ⁻¹.toEuclideanLin z'⟫_ℝ) ≤ -α * V t + β
    rw [h_inner_simplify]
    calc
      speedFunction ξ.F ξ.Q (x t) (θ t) t + ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ +
          (-⟪z t, gW⟫_ℝ - k⁻¹ * ⟪ζ (θ t + ψ (x t) (θ t) t), z t⟫_ℝ)
          = (speedFunction ξ.F ξ.Q (x t) (θ t) t - ⟪z t, gW⟫_ℝ) +
              ⟪gradient ξ.Q (x t), ξ.f t⟫_ℝ +
              (-k⁻¹ * ⟪ζ (θ t + ψ (x t) (θ t) t), z t⟫_ℝ) := by ring
      _ ≤ -α₀ * ξ.Q (x t) + Δf * α₁ * (ξ.Q (x t)) ^ σ +
            (-ρ * k⁻¹ * ‖z t‖ ^ 2 + ρ' / k) := add_le_add (add_le_add hw_comb hdist) hnf_scaled
      _ ≤ (-α * ξ.Q (x t) + α * Δstar) + (-ρ * k⁻¹ * ‖z t‖ ^ 2 + ρ' / k) :=
          add_le_add hyoung le_rfl
      _ ≤ -α * (ξ.Q (x t) + (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) + β := by
          dsimp [β]; linarith
  exact ⟨hα_pos, hV_nonneg,
    fun _ ht ↦ le_add_exp_of_hasDerivAt_le hα_pos hV_deriv hV'_le ht,
    limsup_le_div_of_hasDerivAt_le hα_pos hV_deriv hV'_le (Eventually.of_forall hV_nonneg)⟩

/-- **Theorem 1** (Section 3): Under the combined speed-gradient law (`2.44`), pseudogradient
condition (`2.19`), Condition NF (`ConditionNF`), and `2 ρ λ_min(Γ) ≥ α₀ (1 - σ)` (for
`0 < m` so `λ_min(Γ)` is well-defined and positive), every trajectory `(x, θ)` starting at `t = 0`
has:
1. Ultimate boundedness of `Q(x(t))` (`limsup Q(x(t)) ≤ Δ_* + ρ' / [k α₀ (1 - σ)]`),
2. Boundedness of `x(t)` (via A2 coercivity) and of `θ(t) + ψ(x(t), θ(t), t)` on `[0, ∞)`,
3. When `k > k₀ = 2 ρ' / [ε α₀ (1 - σ)]` (for `ε > 0`), `limsup Q(x(t)) ≤ Δ_* + ε`.
For (`2.43`) (`ψ = 0`), boundedness of `θ + ψ` specializes directly to boundedness of `θ(t)`
itself (`theorem1_additiveFeedback`). -/
theorem theorem1 {n m : ℕ} [NeZero m] {α₀ α₁ σ Δf Δstar : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {k : ℝ} (hk : 0 < k)
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ ρ' : ℝ} (hNF : ConditionNF ζ θstar ρ ρ')
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hpseudo : PseudogradientCondition ξ.F ξ.Q ψ)
    (hcond : α₀ * (1 - σ) ≤ 2 * ρ * hΓ.isHermitian.minEigenvalue)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    (hθ : IsCombinedFeedbackSGLaw ξ.F ξ.Q Γ k ζ ψ x θ) :
    (limsup (fun t ↦ ξ.Q (x t)) atTop ≤ Δstar + ρ' / (k * α₀ * (1 - σ))) ∧
      (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      (∃ Bz : ℝ, ∀ t ≥ 0, ‖θ t + ψ (x t) (θ t) t - θstar‖ ≤ Bz) ∧
      (∀ ε > 0, 2 * ρ' / (ε * α₀ * (1 - σ)) < k →
        limsup (fun t ↦ ξ.Q (x t)) atTop ≤ Δstar + ε) := by
  let _ : Invertible Γ := hΓ.isUnit.invertible
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  let z : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ t + ψ (x t) (θ t) t - θstar
  let V : ℝ → ℝ := fun t ↦ ξ.Q (x t) + (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
  let α := α₀ * (1 - σ)
  let β := ρ' / k + α * Δstar
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  obtain ⟨hα_pos, _, hV_decay, hV_lim⟩ :=
    theorem1_lyapunov_decay hA hΔ hΓ hk hNF hpseudo hcond hx hθ
  have hV_bound : ∀ t ≥ 0, V t ≤ max (V 0) (β / α) := by
    intro t ht
    have hdecay := hV_decay t ht
    have hexp0 : 0 ≤ Real.exp (-α * t) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc
      V t ≤ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t)) := hdecay
      _ ≤ max (V 0) (β / α) * Real.exp (-α * t) + max (V 0) (β / α) * (1 - Real.exp (-α * t)) :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hexp0)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sub_nonneg.mpr hexp1))
      _ = max (V 0) (β / α) := by ring
  let M : ℝ := max (V 0) (β / α)
  have hQ_bdd : ∀ t ≥ 0, ξ.Q (x t) ≤ M := by
    intro t ht
    have h2 : 0 ≤ (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp :=
      mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * k))
        (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp)
    have hVt := hV_bound t ht
    dsimp [V] at hVt
    linarith
  have hx_bdd : ∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx := by
    obtain ⟨K, hK, hKM⟩ := hasBasis_cocompact.eventually_iff.mp
      (hA.Q_coercive.eventually (eventually_gt_atTop M))
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    refine ⟨max R 0, fun t ht ↦ ?_⟩
    by_contra hnot
    have hnot_le : ¬ ‖x t‖ ≤ max R 0 := hnot
    have hyK : x t ∉ K :=
      fun hyK ↦ hnot_le ((mem_closedBall_zero_iff.mp (hR hyK)).trans (le_max_left _ _))
    linarith [hKM hyK, hQ_bdd t ht]
  have hz_bdd : ∃ Bz : ℝ, ∀ t ≥ 0, ‖z t‖ ≤ Bz := by
    have hmax_pos : 0 < hΓ.isHermitian.maxEigenvalue :=
      hΓ.minEigenvalue_pos.trans_le hΓ.isHermitian.minEigenvalue_le_maxEigenvalue
    let C := 2 * k * hΓ.isHermitian.maxEigenvalue * max M 0
    refine ⟨√C, fun t ht ↦ ?_⟩
    have hquad_le : (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp ≤ M := by
      have hq := hA.Q_nonneg (x t)
      have hVt := hV_bound t ht
      dsimp [V] at hVt
      linarith
    have hlam : ‖z t‖ ^ 2 / hΓ.isHermitian.maxEigenvalue ≤ (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp :=
      norm_sq_div_maxEigenvalue_le_dotProduct_inv_mulVec hΓ (z t)
    have hsq_le : ‖z t‖ ^ 2 ≤ C := by
      have h1 : (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp ≤ 2 * k * max M 0 := by
        have hM : M ≤ max M 0 := le_max_left _ _
        have hmul := mul_le_mul_of_nonneg_left (hquad_le.trans hM) (by positivity : 0 ≤ 2 * k)
        calc
          (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
              = (2 * k) * ((2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) := by
                field_simp [hk.ne']
          _ ≤ 2 * k * max M 0 := hmul
      have h2 := hlam.trans h1
      rw [div_le_iff₀ hmax_pos] at h2
      linarith
    exact Real.le_sqrt_of_sq_le hsq_le
  have hQ_limsup_le : limsup (fun t ↦ ξ.Q (x t)) atTop ≤ Δstar + ρ' / (k * α₀ * (1 - σ)) := by
    have hQ_le_V : ∀ᶠ t in atTop, ξ.Q (x t) ≤ V t := Eventually.of_forall fun t ↦ by
      have h2 : 0 ≤ (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp :=
        mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * k))
          (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp)
      dsimp [V]
      linarith
    have hV_ev_bdd : ∀ᶠ t in atTop, V t ≤ M :=
      (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hV_bound t ht
    have hQV : limsup (fun t ↦ ξ.Q (x t)) atTop ≤ limsup V atTop :=
      limsup_le_limsup_of_eventually_le hQ_le_V
        (Eventually.of_forall fun t ↦ hA.Q_nonneg (x t)) hV_ev_bdd
    have h_eq : β / α = Δstar + ρ' / (k * α₀ * (1 - σ)) := by
      dsimp [β, α]
      field_simp [hα_pos.ne', hk.ne', hA.alpha0_pos.ne', h1σ.ne']
      ring
    exact (hQV.trans hV_lim).trans_eq h_eq
  refine ⟨hQ_limsup_le, hx_bdd, hz_bdd, ?_⟩
  intro ε hε hk0
  have hdiv : ρ' / (k * α₀ * (1 - σ)) < ε / 2 := by
    have hden : 0 < ε * α₀ * (1 - σ) := mul_pos (mul_pos hε hA.alpha0_pos) h1σ
    rw [div_lt_iff₀ hden] at hk0
    have hden2 : 0 < k * α₀ * (1 - σ) := mul_pos (mul_pos hk hA.alpha0_pos) h1σ
    rw [div_lt_iff₀ hden2]
    linarith
  exact hQ_limsup_le.trans (by linarith)

/-- **Uniform ultimate boundedness (`L`-dissipativity) in Theorem 1**: there exist absorbing radii
`Rx, Rz` depending only on the problem parameters `(ξ, Δ_*, Γ, k, ρ')` (and NOT on the trajectory
initial condition `(x(0), θ(0))`) such that every solution `(x, θ)` of (`sg4`), (`2.44`)
eventually satisfies `‖x t‖ ≤ Rx` and `‖θ t + ψ (x t) (θ t) t - θ_*‖ ≤ Rz`. -/
theorem theorem1_ultimateBounded {n m : ℕ} [NeZero m] {α₀ α₁ σ Δf Δstar : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {k : ℝ} (hk : 0 < k)
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ ρ' : ℝ} (hNF : ConditionNF ζ θstar ρ ρ')
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hpseudo : PseudogradientCondition ξ.F ξ.Q ψ)
    (hcond : α₀ * (1 - σ) ≤ 2 * ρ * hΓ.isHermitian.minEigenvalue) :
    ∃ Rx Rz : ℝ, ∀ (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : ℝ → EuclideanSpace ℝ (Fin m)),
      IsDisturbedPlantSol ξ.F ξ.f x θ →
      IsCombinedFeedbackSGLaw ξ.F ξ.Q Γ k ζ ψ x θ →
      ∀ᶠ t in atTop, ‖x t‖ ≤ Rx ∧ ‖θ t + ψ (x t) (θ t) t - θstar‖ ≤ Rz := by
  let _ : Invertible Γ := hΓ.isUnit.invertible
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  let M_ult : ℝ := Δstar + ρ' / (k * α₀ * (1 - σ)) + 1
  obtain ⟨K, hK, hKM⟩ := hasBasis_cocompact.eventually_iff.mp
    (hA.Q_coercive.eventually (eventually_gt_atTop M_ult))
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  have hmax_pos : 0 < hΓ.isHermitian.maxEigenvalue :=
    hΓ.minEigenvalue_pos.trans_le hΓ.isHermitian.minEigenvalue_le_maxEigenvalue
  let Rx : ℝ := max R 0
  let Rz : ℝ := √(2 * k * hΓ.isHermitian.maxEigenvalue * max M_ult 0)
  refine ⟨Rx, Rz, fun x θ hx hθ ↦ ?_⟩
  obtain ⟨hα_pos, _, hV_decay, _⟩ :=
    theorem1_lyapunov_decay hA hΔ hΓ hk hNF hpseudo hcond hx hθ
  let z : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ t + ψ (x t) (θ t) t - θstar
  let V : ℝ → ℝ := fun t ↦ ξ.Q (x t) + (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
  let α := α₀ * (1 - σ)
  let β := ρ' / k + α * Δstar
  have h_eq : β / α = Δstar + ρ' / (k * α₀ * (1 - σ)) := by
    dsimp [β, α]
    field_simp [hα_pos.ne', hk.ne', hA.alpha0_pos.ne', h1σ.ne']
    ring
  have hB_lim : Tendsto (fun t ↦ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t)))
      atTop (𝓝 (β / α)) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_neg_iff_pos.mpr hα_pos)
        tendsto_id)
    have hsub : Tendsto (fun t : ℝ ↦ V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t)))
        atTop (𝓝 (V 0 * 0 + (β / α) * (1 - 0))) :=
      (tendsto_const_nhds.mul hexp).add (tendsto_const_nhds.mul (tendsto_const_nhds.sub hexp))
    simpa using hsub
  have hB_ev : ∀ᶠ t in atTop,
      V 0 * Real.exp (-α * t) + (β / α) * (1 - Real.exp (-α * t)) < M_ult :=
    hB_lim.eventually (Iio_mem_nhds (by dsimp [M_ult]; linarith))
  have hV_ev : ∀ᶠ t in atTop, V t < M_ult := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hB_ev] with t ht hBt
    exact (hV_decay t ht).trans_lt hBt
  filter_upwards [hV_ev] with t ht
  have hz_nn : 0 ≤ (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp :=
    mul_nonneg (inv_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * k))
      (hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp)
  have hQt : ξ.Q (x t) ≤ M_ult := by dsimp [V] at ht; linarith
  have hx_t : ‖x t‖ ≤ Rx := by
    by_contra hnot
    have hyK : x t ∉ K :=
      fun hyK ↦ hnot ((mem_closedBall_zero_iff.mp (hR hyK)).trans (le_max_left _ _))
    linarith [hKM hyK]
  have hz_t : ‖z t‖ ≤ Rz := by
    have hquad : (2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp ≤ M_ult := by
      have hq := hA.Q_nonneg (x t)
      dsimp [V] at ht
      linarith
    have hlam : ‖z t‖ ^ 2 / hΓ.isHermitian.maxEigenvalue ≤ (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp :=
      norm_sq_div_maxEigenvalue_le_dotProduct_inv_mulVec hΓ (z t)
    have h1 : (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp ≤ 2 * k * max M_ult 0 := by
      have hmul := mul_le_mul_of_nonneg_left (hquad.trans (le_max_left M_ult 0))
        (by positivity : 0 ≤ 2 * k)
      calc (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
          = (2 * k) * ((2 * k)⁻¹ * (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp) := by
            field_simp [hk.ne']
        _ ≤ 2 * k * max M_ult 0 := hmul
    have h2 := hlam.trans h1
    rw [div_le_iff₀ hmax_pos] at h2
    exact Real.le_sqrt_of_sq_le (by linarith)
  exact ⟨hx_t, hz_t⟩

/-- Specialization of Theorem 1 to the additive feedback law (`2.43`) (`ψ = 0`), yielding
boundedness of `x(t)` and of the parameter vector `θ(t)` itself, plus estimated `ε`-optimality
in class `Ξ₁(Δ_*)`. -/
theorem theorem1_additiveFeedback {n m : ℕ} [NeZero m] {α₀ α₁ σ Δf Δstar : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {κ : ℝ} (hκ : 0 < κ)
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ ρ' : ℝ} (hNF : ConditionNF ζ θstar ρ ρ')
    (hcond : α₀ * (1 - σ) ≤ 2 * ρ * hΓ.isHermitian.minEigenvalue)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    (hθ : IsAdditiveFeedbackSGLaw ξ.F ξ.Q Γ κ ζ x θ) :
    (limsup (fun t ↦ ξ.Q (x t)) atTop ≤ Δstar + ρ' / (κ * α₀ * (1 - σ))) ∧
      (∃ Bx : ℝ, ∀ t ≥ 0, ‖x t‖ ≤ Bx) ∧
      (∃ Bθ : ℝ, ∀ t ≥ 0, ‖θ t‖ ≤ Bθ) ∧
      (∀ ε > 0, 2 * ρ' / (ε * α₀ * (1 - σ)) < κ →
        limsup (fun t ↦ ξ.Q (x t)) atTop ≤ Δstar + ε) := by
  have hcomb : IsCombinedFeedbackSGLaw ξ.F ξ.Q Γ κ ζ (fun _ _ _ ↦ 0) x θ :=
    (isAdditiveFeedbackSGLaw_iff_zero_psi ξ.F ξ.Q Γ κ ζ x θ).1 hθ
  have hpseudo : PseudogradientCondition ξ.F ξ.Q (fun _ _ _ ↦ 0) :=
    (pseudogradientCondition_iff ξ.F ξ.Q (fun _ _ _ ↦ 0)).2 fun _ _ _ _ ↦ by simp
  obtain ⟨h1, h2, ⟨Bz, hBz⟩, h4⟩ := theorem1 hA hΔ hΓ hκ hNF hpseudo hcond hx hcomb
  refine ⟨h1, h2, ⟨Bz + ‖θstar‖, fun t ht ↦ ?_⟩, h4⟩
  have hsub : θ t = (θ t + 0 - θstar) + θstar := by abel
  rw [hsub]
  exact (norm_add_le _ _).trans (add_le_add (hBz t ht) le_rfl)

/-- **Corollary to Theorem 1** (Section 3): in class `Ξ₁(Δ_*)`, under (`2.19`),
Condition NF (`ConditionNF`), and `2 ρ λ_min(Γ) ≥ α₀ (1 - σ)`, every trajectory satisfies
guarded ultimate boundedness `achievesUltimateBoundedness ξ.Q (Δ_* + 2 ρ' / [k α₀ (1 - σ)]) x`. -/
theorem theorem1_corollary {n m : ℕ} [NeZero m] {α₀ α₁ σ Δf Δstar : ℝ}
    {ξ : ControlProblem n m} {θstar : EuclideanSpace ℝ (Fin m)}
    (hA : ProblemAssumptions ξ α₀ α₁ σ Δf θstar)
    (hΔ : (Δf * α₁ / α₀) ^ (1 - σ)⁻¹ ≤ Δstar)
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    {k : ℝ} (hk : 0 < k)
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ρ ρ' : ℝ} (hNF : ConditionNF ζ θstar ρ ρ')
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    (hpseudo : PseudogradientCondition ξ.F ξ.Q ψ)
    (hcond : α₀ * (1 - σ) ≤ 2 * ρ * hΓ.isHermitian.minEigenvalue)
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : IsDisturbedPlantSol ξ.F ξ.f x θ)
    (hθ : IsCombinedFeedbackSGLaw ξ.F ξ.Q Γ k ζ ψ x θ) :
    achievesUltimateBoundedness ξ.Q (Δstar + 2 * ρ' / (k * α₀ * (1 - σ))) x := by
  obtain ⟨h1, ⟨Bx, hBx⟩, _, _⟩ := theorem1 hA hΔ hΓ hk hNF hpseudo hcond hx hθ
  have hQ_bdd : IsBoundedUnder (· ≤ ·) atTop (fun t ↦ ξ.Q (x t)) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Bx).bddAbove_image
      hA.Q_continuous.continuousOn
    refine ⟨M, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ hM ?_⟩
    exact ⟨x t, by simpa [Metric.mem_closedBall, dist_zero_right] using hBx t ht, rfl⟩
  have h1σ : 0 < 1 - σ := sub_pos.mpr hA.sigma_lt_one
  have hden : 0 < k * α₀ * (1 - σ) := mul_pos (mul_pos hk hA.alpha0_pos) h1σ
  have hle : ρ' / (k * α₀ * (1 - σ)) ≤ 2 * ρ' / (k * α₀ * (1 - σ)) := by
    gcongr
    linarith [hNF.rhoPrime_pos]
  rw [achievesUltimateBoundedness_iff]
  exact ⟨hQ_bdd,
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun t ↦ hA.Q_nonneg (x t)),
    h1.trans (by linarith)⟩

/-- Class-level `IsEstimatedEpsOptimal` statement for Theorem 1 (`2.44`): over the NF-compatible
problem class `Xi1NFClass n m α₀ α₁ σ Δf Δstar ζ ρ ρ'` with problem-indexed pseudogradient `ψ ξ`
satisfying (`2.19`), every `k > 2 ρ' / [ε α₀ (1 - σ)]` achieves
`goalLimsup ξ (Θ_k ξ) ≤ ((Δ_* + ε : ℝ) : EReal)`. -/
theorem theorem1_estimatedEpsOptimal {n m : ℕ} [NeZero m] {α₀ α₁ σ Δf Δstar : ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef)
    (k : ℝ) (hk : 0 < k)
    {ζ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m)}
    {ψ : ControlProblem n m →
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin m)}
    {ρ ρ' ε : ℝ} (hε : 0 < ε) (hk0 : 2 * ρ' / (ε * α₀ * (1 - σ)) < k)
    (hpseudo_all : ∀ ξ ∈ Xi1NFClass n m α₀ α₁ σ Δf Δstar ζ ρ ρ',
      PseudogradientCondition ξ.F ξ.Q (ψ ξ))
    (hcond : α₀ * (1 - σ) ≤ 2 * ρ * hΓ.isHermitian.minEigenvalue) :
    IsEstimatedEpsOptimal (Xi1NFClass n m α₀ α₁ σ Δf Δstar ζ ρ ρ') Δstar ε
      (fun ξ x θ ↦ IsCombinedFeedbackSGLaw ξ.F ξ.Q Γ k ζ (ψ ξ) x θ) := by
  rw [isEstimatedEpsOptimal_iff]
  intro ξ hξ
  obtain ⟨θstar, hA, hΔ, hNF⟩ := (mem_Xi1NFClass_iff).1 hξ
  refine goalLimsup_le_of_achievesUltimateBoundedness fun x θ hx hθ ↦ ?_
  obtain ⟨_, ⟨Bx, hBx⟩, _, h4⟩ :=
    theorem1 hA hΔ hΓ hk hNF (hpseudo_all ξ hξ) hcond hx hθ
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) Bx).bddAbove_image
    hA.Q_continuous.continuousOn
  rw [achievesUltimateBoundedness_iff]
  exact ⟨⟨M, (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦
      hM ⟨x t, by simpa [Metric.mem_closedBall, dist_zero_right] using hBx t ht, rfl⟩⟩,
    Filter.isCoboundedUnder_le_of_eventually_le atTop
      (Eventually.of_forall fun t ↦ hA.Q_nonneg (x t)),
    h4 ε hε hk0⟩

/-- Zero-speed-gradient distortion remark (Section 3): if `∇_θ w(x(t), θ(t), t) = 0` for
`t ≥ 0` and `ζ(θ) = α • (θ - θ̄)` with `α > 0` and `Γ > 0` (for `0 < m`), then any solution `θ` of
(`2.43`) converges exponentially to `θ̄` regardless of `x(t)`. -/
theorem tendsto_theta_of_gradW_eq_zero {n m : ℕ} [NeZero m]
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {Q : EuclideanSpace ℝ (Fin n) → ℝ}
    {Γ : Matrix (Fin m) (Fin m) ℝ} (hΓ : Γ.PosDef) {κ α : ℝ} (hα : 0 < α)
    (θbar : EuclideanSpace ℝ (Fin m))
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {θ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hgrad : ∀ t ∈ Ici (0 : ℝ), gradient (fun ϑ ↦ speedFunction F Q (x t) ϑ t) (θ t) = 0)
    (hθ : IsAdditiveFeedbackSGLaw F Q Γ κ (fun ϑ ↦ α • (ϑ - θbar)) x θ) :
    Tendsto θ atTop (𝓝 θbar) := by
  let _ : Invertible Γ := hΓ.isUnit.invertible
  have hΓinv : Γ⁻¹.PosDef := hΓ.inv
  let z : ℝ → EuclideanSpace ℝ (Fin m) := fun t ↦ θ t - θbar
  let V : ℝ → ℝ := fun t ↦ (z t).ofLp ⬝ᵥ Γ⁻¹ *ᵥ (z t).ofLp
  let V' : ℝ → ℝ := fun t ↦ -2 * α * ‖z t‖ ^ 2
  have hV_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt V (V' t) t := by
    intro t ht
    have hθt := (isAdditiveFeedbackSGLaw_iff F Q Γ κ (fun ϑ ↦ α • (ϑ - θbar)) x θ).1 hθ t ht
    rw [hgrad t ht, smul_zero, zero_add] at hθt
    have hz_deriv : HasDerivAt z (-Γ.toEuclideanLin (α • z t)) t := hθt.sub_const θbar
    have hquad_eq : V = fun s ↦ ⟪z s, Γ⁻¹.toEuclideanLin (z s)⟫_ℝ := by
      ext s
      simp only [V, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
        dotProduct_comm]
    let z' := -Γ.toEuclideanLin (α • z t)
    have hGz_deriv : HasDerivAt (fun s ↦ Γ⁻¹.toEuclideanLin (z s))
        (Γ⁻¹.toEuclideanLin z') t :=
      Γ⁻¹.toEuclideanLin.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hz_deriv
    have hraw := HasDerivAt.inner ℝ hz_deriv hGz_deriv
    have hsym : ⟪z', Γ⁻¹.toEuclideanLin (z t)⟫_ℝ = ⟪z t, Γ⁻¹.toEuclideanLin z'⟫_ℝ := by
      have := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓinv.isHermitian) z' (z t)
      simpa [real_inner_comm] using this.symm
    have hinv_cancel : Γ⁻¹.toEuclideanLin z' = -(α • z t) := by
      apply WithLp.ofLp_injective 2
      dsimp [z']
      simp [Matrix.mulVec_neg]
    have hval : 2 * ⟪z t, Γ⁻¹.toEuclideanLin z'⟫_ℝ = V' t := by
      rw [hinv_cancel, inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
      dsimp [V']
      ring
    rw [hquad_eq, ← hval]
    convert hraw using 1
    linarith
  let c : ℝ := 2 * α * hΓ.isHermitian.minEigenvalue
  have hc_pos : 0 < c := by
    have := hΓ.minEigenvalue_pos
    positivity
  have hV_le : ∀ t ∈ Ici (0 : ℝ), V' t ≤ -c * V t + 0 := by
    intro t _
    have hinv := minEigenvalue_mul_dotProduct_inv_mulVec_le hΓ (z t)
    have hmul : (2 * α) * (hΓ.isHermitian.minEigenvalue * V t) ≤ (2 * α) * ‖z t‖ ^ 2 :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    dsimp [V', c]
    nlinarith
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have hexp_lim : Tendsto (fun t ↦ V 0 * Real.exp (-c * t)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_neg_iff_pos.mpr hc_pos)
          tendsto_id)
      simpa using tendsto_const_nhds.mul hexp
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_lim
      (Eventually.of_forall fun t ↦ hΓinv.posSemidef.dotProduct_mulVec_nonneg (z t).ofLp) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hd := le_add_exp_of_hasDerivAt_le hc_pos hV_deriv hV_le ht
    simpa using hd
  have hmax_pos : 0 < hΓ.isHermitian.maxEigenvalue :=
    hΓ.minEigenvalue_pos.trans_le hΓ.isHermitian.minEigenvalue_le_maxEigenvalue
  have hnorm_lim : Tendsto (fun t ↦ ‖θ t - θbar‖ ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hV_lim.const_mul hΓ.isHermitian.maxEigenvalue)
      (fun t ↦ sq_nonneg _) fun t ↦ ?_
    have hlam := norm_sq_div_maxEigenvalue_le_dotProduct_inv_mulVec hΓ (z t)
    rw [div_le_iff₀ hmax_pos] at hlam
    simpa [V, mul_comm] using hlam
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun t ↦ √(‖θ t - θbar‖ ^ 2)) atTop (𝓝 √0) :=
    continuous_sqrt.continuousAt.tendsto.comp hnorm_lim
  simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq

/-- Joint non-vacuity witness for `theorem1`, `theorem1_additiveFeedback`, `theorem1_corollary`,
and `theorem1_estimatedEpsOptimal`: exhibits two distinct 2D problems `ξ, ξ' ∈ Xi1NFClass` (with
distinct ideal parameters `θ_* = 0` and `θ_* = e₀`), nonzero disturbance `Δ_f = 1`, stationary
trajectory `x(t) ≡ e₀`, parameter `θ(t) ≡ 0`, negative feedback `ζ(θ) = 2 (θ - θ̄)`, and
problem-dependent nonzero pseudogradient `ψ_η(x, θ, t) = ∇_θ w_η(x, θ, t)` satisfying all
hypotheses of (`2.43`), (`2.44`), and `IsEstimatedEpsOptimal` jointly. -/
theorem theorem1_witness :
    let F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x θ _ ↦ -x + θ
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i ↦ if i = 0 then (1 : ℝ) else 0)
    let F' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun x θ _ ↦ -x + (θ - e₀)
    let Q : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    let f : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let x : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ e₀
    let θ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let admissible :
        ((ℝ → EuclideanSpace ℝ (Fin 2)) → (ℝ → EuclideanSpace ℝ (Fin 2)) → Prop) → Prop :=
      fun Θ ↦ ∃ θ₀, ∀ x' θ', Θ x' θ' ↔ ∀ t, θ' t = θ₀
    let ξ : ControlProblem 2 2 := ⟨F, f, Q, admissible⟩
    let ξ' : ControlProblem 2 2 := ⟨F', f, Q, admissible⟩
    let ζ₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ϑ ↦ (2 : ℝ) • (ϑ - (3 / 2 : ℝ) • e₀)
    let ψ_fam : ControlProblem 2 2 →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun η y ϑ t ↦ gradient (fun u ↦ speedFunction η.F η.Q y u t) ϑ
    let ζ₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ϑ ↦ (2 : ℝ) • (ϑ - (5 / 2 : ℝ) • e₀)
    ∃ hΓ : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef,
      ξ ≠ ξ' ∧
      ξ ∈ Xi1NFClass 2 2 2 (√2) (1 / 2) 1 (1 / 2) ζ₂ 1 (25 / 4) ∧
      ξ' ∈ Xi1NFClass 2 2 2 (√2) (1 / 2) 1 (1 / 2) ζ₂ 1 (25 / 4) ∧
      ψ_fam ξ (x 0) (θ 0) 0 ≠ 0 ∧
      ConditionNF ζ₁ 0 1 (9 / 4) ∧
      (∀ η ∈ Xi1NFClass 2 2 2 (√2) (1 / 2) 1 (1 / 2) ζ₂ 1 (25 / 4),
        PseudogradientCondition η.F η.Q (ψ_fam η)) ∧
      2 * (1 : ℝ) * (1 / 2 : ℝ) ≤ 2 * (1 : ℝ) * hΓ.isHermitian.minEigenvalue ∧
      IsDisturbedPlantSol F f x θ ∧
      IsAdditiveFeedbackSGLaw F Q 1 3 ζ₁ x θ ∧
      IsCombinedFeedbackSGLaw F Q 1 3 ζ₂ (ψ_fam ξ) x θ ∧
      IsEstimatedEpsOptimal (Xi1NFClass 2 2 2 (√2) (1 / 2) 1 (1 / 2) ζ₂ 1 (25 / 4))
        (1 / 2) 1 (fun η y ϑ ↦ IsCombinedFeedbackSGLaw η.F η.Q 1 13 ζ₂ (ψ_fam η) y ϑ) := by
  intro F e₀ F' Q f x θ admissible ξ ξ' ζ₁ ψ_fam ζ₂
  have hI : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef :=
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun v hv ↦ by
      simp only [star_trivial, one_mulVec, dotProduct, Fin.sum_univ_two]
      have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hv (funext fun i ↦ by fin_cases i <;> simp_all)
      rcases hne with h0 | h1
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h0) (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h1)⟩
  have he₀_norm : ‖e₀‖ = 1 := by rw [PiLp.norm_eq_of_L2]; simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by simp [h0] at he₀_norm
  have hQ_grad : ∀ y : EuclideanSpace ℝ (Fin 2), HasGradientAt Q y y := fun y ↦ by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h1 := (hasFDerivAt_id y (𝕜 := ℝ)).inner ℝ (hasFDerivAt_id y (𝕜 := ℝ))
    have h2 := h1.const_smul (2 : ℝ)⁻¹
    refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [Q, div_eq_inv_mul])
    ext v
    simp [fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm v y]
    ring
  have hshift : ∀ θstar : EuclideanSpace ℝ (Fin 2),
      let η : ControlProblem 2 2 := ⟨fun y ϑ _ ↦ -y + (ϑ - θstar), f, Q, admissible⟩
      ProblemAssumptions η 2 (√2) (1 / 2) 1 θstar ∧
        ∀ y ϑ t, HasGradientAt (fun u ↦ speedFunction η.F η.Q y u t) y ϑ := by
    intro θstar η
    have hw_f : ∀ y ϑ t, speedFunction η.F η.Q y ϑ t = -‖y‖ ^ 2 + ⟪y, ϑ - θstar⟫_ℝ :=
      fun y ϑ t ↦ by
        rw [speedFunction_def, (hQ_grad y).gradient]
        simp only [η, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq]
    have hw_g : ∀ y ϑ t, HasGradientAt (fun u ↦ speedFunction η.F η.Q y u t) y ϑ :=
      fun y ϑ t ↦ by
        rw [hasGradientAt_iff_hasFDerivAt]
        have hlin : HasFDerivAt (fun u ↦ (-‖y‖ ^ 2 - ⟪y, θstar⟫_ℝ) + ⟪y, u⟫_ℝ)
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y) ϑ := by
          have h1 := (hasFDerivAt_const (-‖y‖ ^ 2 - ⟪y, θstar⟫_ℝ) ϑ).add
            (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) y).hasFDerivAt
          refine (h1.congr_fderiv (by ext v; simp)).congr_of_eventuallyEq
            (Eventually.of_forall fun u ↦ by simp [InnerProductSpace.toDual_apply_apply])
        exact hlin.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by
          dsimp only
          rw [hw_f y u t, inner_sub_right]
          ring)
    refine ⟨?_, hw_g⟩
    exact
      { Q_nonneg := fun y ↦ by dsimp [η, Q]; positivity
        Q_diff := fun y ↦ (hQ_grad y).differentiableAt
        w_diff_theta := fun y t _ ϑ ↦ (hw_g y ϑ t).differentiableAt
        F_loc_bdd := fun R ↦ ⟨|R| + (|R| + ‖θstar‖), fun y ϑ _ hy hϑ _ ↦ by
          have hy' : ‖y‖ ≤ |R| := hy.trans (le_abs_self R)
          have hϑ' : ‖ϑ‖ ≤ |R| := hϑ.trans (le_abs_self R)
          have hsub : ‖ϑ - θstar‖ ≤ |R| + ‖θstar‖ :=
            (norm_sub_le ϑ θstar).trans (add_le_add hϑ' le_rfl)
          simpa [η] using (norm_add_le (-y) (ϑ - θstar)).trans
            (by rw [norm_neg]; exact add_le_add hy' hsub)⟩
        gradQ_loc_bdd := fun R ↦ ⟨max R 0, fun y hy ↦ by
          rw [show gradient η.Q y = y from (hQ_grad y).gradient]
          exact hy.trans (le_max_left R 0)⟩
        gradW_loc_bdd := fun R ↦ ⟨max R 0, fun y ϑ t hy _ _ ↦ by
          rw [(hw_g y ϑ t).gradient]
          exact hy.trans (le_max_left R 0)⟩
        Q_continuous := by dsimp [η, Q]; fun_prop
        Q_coercive := by
          dsimp [η, Q]
          have hsq : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
              (cocompact (EuclideanSpace ℝ (Fin 2))) atTop :=
            (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_norm_cocompact_atTop
          exact Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) hsq
        w_convex := fun y ϑ ϑ' t _ ↦ by
          rw [(hw_g y ϑ t).gradient, hw_f, hw_f, inner_sub_right, inner_sub_right, inner_sub_right]
          linarith
        alpha0_pos := by norm_num
        attainability := fun y t _ ↦ by
          rw [hw_f]
          simp only [sub_self, inner_zero_right, add_zero, η, Q]
          linarith
        alpha1_pos := by positivity
        sigma_nonneg := by norm_num
        sigma_lt_one := by norm_num
        gradQ_bound := fun y ↦ by
          rw [show gradient η.Q y = y from (hQ_grad y).gradient]
          dsimp [η, Q]
          have hs : √(‖y‖ ^ 2 / 2) = ‖y‖ / √2 := by
            rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
          rw [← Real.sqrt_eq_rpow, hs, mul_div_cancel₀ _ (by positivity)]
        deltaF_nonneg := zero_le_one
        f_bound := fun _ _ ↦ by dsimp [η, f]; rw [he₀_norm]
        admissible_iff_const := fun _ ↦ Iff.rfl }
  have hξ_eq : (⟨fun y ϑ _ ↦ -y + (ϑ - 0), f, Q, admissible⟩ : ControlProblem 2 2) = ξ := by
    ext <;> simp [ξ, F]
  obtain ⟨hA0, hw_grad_theta⟩ := hshift 0
  rw [hξ_eq] at hA0 hw_grad_theta
  obtain ⟨hA1, _⟩ := hshift e₀
  have hΔ : ((1 : ℝ) * √2 / 2) ^ (1 - (1 / 2 : ℝ))⁻¹ ≤ (1 / 2 : ℝ) := by
    rw [show (1 - (1 / 2 : ℝ))⁻¹ = (2 : ℝ) by norm_num, one_mul, Real.rpow_two, div_pow,
      Real.sq_sqrt (by norm_num)]
    norm_num
  have hNF1 : ConditionNF ζ₁ 0 1 (9 / 4) := by
    simpa [ζ₁, show (2 : ℝ) / 2 = 1 by norm_num] using
      conditionNF_smul_sub (α := 2) zero_lt_two ((3 / 2 : ℝ) • e₀) 0 (ρ' := (9 / 4 : ℝ))
        (by norm_num) (by
          rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num)
  have hNF2_0 : ConditionNF ζ₂ 0 1 (25 / 4) := by
    simpa [ζ₂, show (2 : ℝ) / 2 = 1 by norm_num] using
      conditionNF_smul_sub (α := 2) zero_lt_two ((5 / 2 : ℝ) • e₀) 0 (ρ' := (25 / 4 : ℝ))
        (by norm_num) (by
          rw [sub_zero, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num)
  have hNF2_1 : ConditionNF ζ₂ e₀ 1 (25 / 4) := by
    have hsub_e : (5 / 2 : ℝ) • e₀ - e₀ = (3 / 2 : ℝ) • e₀ := by module
    simpa [ζ₂, show (2 : ℝ) / 2 = 1 by norm_num] using
      conditionNF_smul_sub (α := 2) zero_lt_two ((5 / 2 : ℝ) • e₀) e₀ (ρ' := (25 / 4 : ℝ))
        (by norm_num) (by
          rw [hsub_e, norm_smul, he₀_norm, mul_one, Real.norm_of_nonneg (by norm_num)]; norm_num)
  have hξ_ne : ξ ≠ ξ' := by
    intro heq
    have hF := congr_fun (congr_fun (congr_fun (congrArg ControlProblem.F heq) 0) 0) 0
    have hF0 : (0 : EuclideanSpace ℝ (Fin 2)) = -e₀ := by simpa [ξ, ξ', F, F'] using hF
    exact he₀_ne (neg_eq_zero.mp hF0.symm)
  have hpseudo_all : ∀ η ∈ Xi1NFClass 2 2 2 (√2) (1 / 2) 1 (1 / 2) ζ₂ 1 (25 / 4),
      PseudogradientCondition η.F η.Q (ψ_fam η) :=
    fun η _ ↦ (pseudogradientCondition_iff η.F η.Q (ψ_fam η)).2 fun _ _ _ _ ↦ real_inner_self_nonneg
  have hcond : 2 * (1 : ℝ) * (1 / 2 : ℝ) ≤ 2 * (1 : ℝ) * hI.isHermitian.minEigenvalue := by
    rw [Matrix.IsHermitian.minEigenvalue_one]; norm_num
  have hplant : IsDisturbedPlantSol F f x θ :=
    (isDisturbedPlantSol_iff F f x θ).2 fun t _ ↦ by
      rw [show F (x t) (θ t) t + f t = 0 by simp [F, x, θ, f]]
      exact hasDerivAt_const t _
  have hadd : IsAdditiveFeedbackSGLaw F Q 1 3 ζ₁ x θ :=
    (isAdditiveFeedbackSGLaw_iff F Q 1 3 ζ₁ x θ).2 fun t _ ↦ by
      have hg : gradient (fun u ↦ speedFunction F Q (x t) u t) (θ t) = e₀ :=
        (hw_grad_theta (x t) (θ t) t).gradient
      have hzero : -(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          ((3 : ℝ) • gradient (fun u ↦ speedFunction F Q (x t) u t) (θ t) + ζ₁ (θ t)) = 0 := by
        rw [hg]; dsimp [ζ₁, θ]
        rw [zero_sub, smul_neg, smul_smul, show (2 : ℝ) * (3 / 2 : ℝ) = 3 by norm_num,
          add_neg_cancel, map_zero, neg_zero]
      rw [hzero]; exact hasDerivAt_const t _
  have hcomb : IsCombinedFeedbackSGLaw F Q 1 3 ζ₂ (ψ_fam ξ) x θ :=
    (isCombinedFeedbackSGLaw_iff F Q 1 3 ζ₂ (ψ_fam ξ) x θ).2 fun t _ ↦ by
      have hg : ∀ s, gradient (fun u ↦ speedFunction F Q (x s) u s) (θ s) = e₀ :=
        fun s ↦ (hw_grad_theta (x s) (θ s) s).gradient
      have hconst : (fun s ↦ θ s + ψ_fam ξ (x s) (θ s) s) = fun _ ↦ e₀ := by
        ext s; simp [ψ_fam, ξ, θ, hg s]
      have hzero : -(1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin
          ((3 : ℝ) • gradient (fun u ↦ speedFunction F Q (x t) u t) (θ t) +
            ζ₂ (θ t + ψ_fam ξ (x t) (θ t) t)) = 0 := by
        rw [hg t]; dsimp [ζ₂, ψ_fam, ξ, θ]; rw [hg t, zero_add]
        have hcalc : (3 : ℝ) • e₀ + (2 : ℝ) • (e₀ - (5 / 2 : ℝ) • e₀) = 0 := by
          rw [smul_sub, smul_smul]; norm_num; module
        rw [hcalc, map_zero, neg_zero]
      rw [hconst, hzero]; exact hasDerivAt_const t _
  have heps : IsEstimatedEpsOptimal (Xi1NFClass 2 2 2 (√2) (1 / 2) 1 (1 / 2) ζ₂ 1 (25 / 4))
      (1 / 2) 1 (fun η y ϑ ↦ IsCombinedFeedbackSGLaw η.F η.Q 1 13 ζ₂ (ψ_fam η) y ϑ) :=
    theorem1_estimatedEpsOptimal hI 13 (by norm_num) zero_lt_one (by norm_num) hpseudo_all
      (by rw [Matrix.IsHermitian.minEigenvalue_one]; norm_num)
  have hψ_ne : ψ_fam ξ (x 0) (θ 0) 0 ≠ 0 := by
    dsimp [ψ_fam, ξ]
    rw [(hw_grad_theta (x 0) (θ 0) 0).gradient]
    exact he₀_ne
  exact ⟨hI, hξ_ne, mem_Xi1NFClass_iff.mpr ⟨0, hA0, hΔ, hNF2_0⟩,
    mem_Xi1NFClass_iff.mpr ⟨e₀, hA1, hΔ, hNF2_1⟩, hψ_ne,
    hNF1, hpseudo_all, hcond, hplant, hadd, hcomb, heps⟩

end Proposition1AndTheorem1

end Papers.arxiv_2503_20378
