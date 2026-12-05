module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bonafini, Giulia Cavagnari, Antonio
   Marigonda, "Optimal control for multiagent systems with simultaneous aggregation",
   arXiv:2503.09168, https://arxiv.org/abs/2503.09168v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_09168.Defs
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Convex
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Example 2.4: Sticky Particles and Time-Horizon Dependence

This module formalizes Example 2.4 of Mauro Bonafini, Giulia Cavagnari, and
Antonio Marigonda, *"Optimal control for multiagent systems with simultaneous aggregation"*
(`arXiv:2503.09168v1`).

## Main declarations

- `Papers.arxiv_2503_09168.examplePointP`, `examplePointQ`: the points $P_{\pm 1} = (0, \pm 1)$
  and $Q_\alpha = (\alpha, 0)$ in $\mathbb{R}^2$.
- `Papers.arxiv_2503_09168.exampleNoSolution_of_lt`: when $T < \sqrt{1 + R^2}$, there is no
  $1$-Lipschitz curve connecting $P_{\pm 1}$ to $Q_R$ within time $T$.
- `Papers.arxiv_2503_09168.exampleAlphaBar`, `exampleSBar`: the optimal meeting coordinate
  $\bar{\alpha} = \max\left\{0, \frac{1 - (T - R)^2}{2(T - R)}\right\}$ and meeting time
  $\bar{s} = \sqrt{1 + \bar{\alpha}^2}$.
- `Papers.arxiv_2503_09168.exampleAlphaBar_eq_zero_of_ge`: for $T \ge R + 1$,
  $\bar{\alpha} = 0$.
- `Papers.arxiv_2503_09168.exampleAlphaBar_isLeast_feasible`: for $T \ge \sqrt{1 + R^2}$,
  $\bar{\alpha}$ is the minimum non-negative $\alpha \in [0, R]$ satisfying
  $\sqrt{1 + \alpha^2} + (R - \alpha) \le T$.
- `Papers.arxiv_2503_09168.exampleTraj`, `examplePath`, `lipschitzWith_examplePath`: the
  $1$-Lipschitz optimal agent trajectories $\gamma_1, \gamma_{-1} \in \Gamma_{[0,T]}$.
- `Papers.arxiv_2503_09168.exampleF`, `examplePsi`, `examplePhi`, `exampleL`, `exampleG`,
  `exampleMu0`, `exampleMuT`: the Example 2.4 variational problem data and admissibility proofs.
- `Papers.arxiv_2503_09168.example_infeasible_of_lt`: Case 1 infeasibility and infinite total
  cost for $T < \sqrt{1 + R^2}$.
- `Papers.arxiv_2503_09168.examplePlan`, `runningCost_examplePlan`,
  `example_totalCost_lower_bound`, `examplePlan_isOptimalMultiagentPlan`: Case 2 optimality of
  $\boldsymbol{\eta}^* = \frac{1}{2}(\delta_{\gamma_1} + \delta_{\gamma_{-1}})$ for
  $T \ge \sqrt{1 + R^2}$.
-/

public section

namespace Papers.arxiv_2503_09168

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal Topology

/-! ## Example 2.4 -/

/-- The points $P_{\pm 1} = (0, \pm 1) \in \mathbb{R}^2$ in Example 2.4. -/
noncomputable def examplePointP (sign : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, sign]

theorem examplePointP_def (sign : ℝ) :
    examplePointP sign = !₂[0, sign] := by
  rfl

@[simp]
theorem examplePointP_zero (sign : ℝ) : examplePointP sign 0 = 0 := by
  rfl

@[simp]
theorem examplePointP_one (sign : ℝ) : examplePointP sign 1 = sign := by
  rfl

/-- The points $Q_\alpha = (\alpha, 0) \in \mathbb{R}^2$ along the $x$-axis in Example 2.4. -/
noncomputable def examplePointQ (α : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[α, 0]

theorem examplePointQ_def (α : ℝ) :
    examplePointQ α = !₂[α, 0] := by
  rfl

@[simp]
theorem examplePointQ_zero (α : ℝ) : examplePointQ α 0 = α := by
  rfl

@[simp]
theorem examplePointQ_one (α : ℝ) : examplePointQ α 1 = 0 := by
  rfl

/-- The Euclidean distance $\|Q_\alpha - P_{\pm 1}\| = \sqrt{1 + \alpha^2}$ in Example 2.4. -/
theorem dist_examplePointQ_examplePointP (α : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    dist (examplePointQ α) (examplePointP s) = Real.sqrt (1 + α ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [examplePointQ_def, examplePointP_def, hs, add_comm]

/-- First case of Example 2.4: if $T < \sqrt{1 + R^2}$, there is no
$1$-Lipschitz curve $\gamma : [0, T] \to \mathbb{R}^2$ connecting $P_{\pm 1}$ to $Q_R$ within
time $T$. -/
theorem exampleNoSolution_of_lt {T R s : ℝ} (hT : 0 ≤ T) (hs : s ^ 2 = 1)
    (hTR : T < Real.sqrt (1 + R ^ 2)) :
    ¬ ∃ γ : PathSpace 0 T 2,
      LipschitzWith 1 γ ∧
      γ ⟨0, Set.left_mem_Icc.mpr hT⟩ = examplePointP s ∧
      γ ⟨T, Set.right_mem_Icc.mpr hT⟩ = examplePointQ R := by
  rintro ⟨γ, hLip, h0, h1⟩
  have hdist : dist (γ ⟨T, Set.right_mem_Icc.mpr hT⟩) (γ ⟨0, Set.left_mem_Icc.mpr hT⟩) ≤ T := by
    calc
      dist (γ ⟨T, Set.right_mem_Icc.mpr hT⟩) (γ ⟨0, Set.left_mem_Icc.mpr hT⟩)
        ≤ (1 : ℝ≥0) * dist (⟨T, Set.right_mem_Icc.mpr hT⟩ : Set.Icc 0 T)
            ⟨0, Set.left_mem_Icc.mpr hT⟩ := hLip.dist_le_mul _ _
      _ = |T - 0| := by simp [Subtype.dist_eq]
      _ = T := by rw [sub_zero, abs_of_nonneg hT]
  rw [h0, h1, dist_examplePointQ_examplePointP R hs] at hdist
  exact not_lt_of_ge hdist hTR

/-- Optimal meeting coordinate
$\bar{\alpha} := \max\left\{0, \frac{1 - (T - R)^2}{2(T - R)}\right\}$ in Example 2.4. -/
noncomputable def exampleAlphaBar (T R : ℝ) : ℝ :=
  max 0 ((1 - (T - R) ^ 2) / (2 * (T - R)))

theorem exampleAlphaBar_def (T R : ℝ) :
    exampleAlphaBar T R = max 0 ((1 - (T - R) ^ 2) / (2 * (T - R))) := by
  rfl

/-- Optimal meeting time $\bar{s} := \sqrt{1 + \bar{\alpha}^2}$ in Example 2.4. -/
noncomputable def exampleSBar (T R : ℝ) : ℝ :=
  Real.sqrt (1 + (exampleAlphaBar T R) ^ 2)

theorem exampleSBar_def (T R : ℝ) :
    exampleSBar T R = Real.sqrt (1 + (exampleAlphaBar T R) ^ 2) := by
  rfl

theorem exampleAlphaBar_nonneg (T R : ℝ) : 0 ≤ exampleAlphaBar T R :=
  le_max_left 0 _

/-- In Example 2.4, when $T \ge R + 1$ and $R > 0$, we have $\bar{\alpha} = 0$ and $\bar{s} = 1$:
the two populations meet at the origin $(0, 0)$ at time $\bar{s} = 1$. -/
theorem exampleAlphaBar_eq_zero_of_ge {T R : ℝ} (hTR : R + 1 ≤ T) :
    exampleAlphaBar T R = 0 := by
  rw [exampleAlphaBar_def, max_eq_left_iff]
  have h1 : 1 ≤ T - R := by linarith
  have h2 : 1 - (T - R) ^ 2 ≤ 0 := by nlinarith
  have h3 : 0 < 2 * (T - R) := by linarith
  exact div_nonpos_of_nonpos_of_nonneg h2 h3.le

/-- Second case of Example 2.4: for $R > 0$ and $T \ge \sqrt{1 + R^2}$,
$\bar{\alpha}$ is the least element of the set of non-negative meeting coordinates
$\alpha \in [0, R]$ satisfying the reachability inequality
$\sqrt{1 + \alpha^2} + (R - α) \le T$. -/
theorem exampleAlphaBar_isLeast_feasible {T R : ℝ} (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    IsLeast {α : ℝ | 0 ≤ α ∧ α ≤ R ∧ Real.sqrt (1 + α ^ 2) + (R - α) ≤ T}
      (exampleAlphaBar T R) := by
  have hR_lt_sqrt : R < Real.sqrt (1 + R ^ 2) := by
    nth_rw 1 [← Real.sqrt_sq hR.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg R) (by linarith)
  have hTR_pos : 0 < T - R := by linarith
  have h_iff : ∀ α : ℝ, 0 ≤ α →
      (Real.sqrt (1 + α ^ 2) + (R - α) ≤ T ↔
        (1 - (T - R) ^ 2) / (2 * (T - R)) ≤ α) := by
    intro α hα
    have h_rhs_pos : 0 < T - R + α := by linarith
    have h_sqrt_pos : 0 ≤ Real.sqrt (1 + α ^ 2) := Real.sqrt_nonneg _
    calc
      Real.sqrt (1 + α ^ 2) + (R - α) ≤ T
        ↔ Real.sqrt (1 + α ^ 2) ≤ T - R + α := by constructor <;> intro h <;> linarith
      _ ↔ (Real.sqrt (1 + α ^ 2)) ^ 2 ≤ (T - R + α) ^ 2 := by
        rw [sq_le_sq, abs_of_nonneg h_sqrt_pos, abs_of_pos h_rhs_pos]
      _ ↔ 1 + α ^ 2 ≤ (T - R + α) ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]
      _ ↔ 1 - (T - R) ^ 2 ≤ α * (2 * (T - R)) := by
        constructor <;> intro h <;> linarith
      _ ↔ (1 - (T - R) ^ 2) / (2 * (T - R)) ≤ α := by
        rw [div_le_iff₀ (by linarith)]
  have hR_feas : (1 - (T - R) ^ 2) / (2 * (T - R)) ≤ R := by
    rw [← h_iff R hR.le]
    linarith
  refine ⟨⟨exampleAlphaBar_nonneg T R, max_le hR.le hR_feas, ?_⟩, ?_⟩
  · rw [h_iff (exampleAlphaBar T R) (exampleAlphaBar_nonneg T R)]
    exact le_max_right 0 _
  · rintro α ⟨hα0, _, hαT⟩
    rw [exampleAlphaBar_def]
    exact max_le hα0 ((h_iff α hα0).mp hαT)

/-- The optimal piecewise trajectory $\gamma_i(t)$ ($i \in \{\pm 1\}$) of Example 2.4:
$\gamma_i(t) = P_i + t \frac{Q_{\bar{\alpha}} - P_i}{\|Q_{\bar{\alpha}} - P_i\|}$ for
$t \in [0, \bar{s}]$, and $\gamma_i(t) = Q_{\min\{\bar{\alpha} + t - \bar{s}, R\}}$ for
$t \in [\bar{s}, T]$. -/
noncomputable def exampleTraj (T R sign : ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let α_bar := exampleAlphaBar T R
  let s_bar := exampleSBar T R
  if t ≤ s_bar then
    examplePointP sign + (t / s_bar) • (examplePointQ α_bar - examplePointP sign)
  else
    examplePointQ (min (α_bar + t - s_bar) R)

theorem exampleTraj_def (T R sign : ℝ) (t : ℝ) :
    exampleTraj T R sign t =
      let α_bar := exampleAlphaBar T R
      let s_bar := exampleSBar T R
      if t ≤ s_bar then
        examplePointP sign + (t / s_bar) • (examplePointQ α_bar - examplePointP sign)
      else
        examplePointQ (min (α_bar + t - s_bar) R) := by
  rfl

@[simp]
theorem exampleTraj_zero (T R sign : ℝ) :
    exampleTraj T R sign 0 = examplePointP sign := by
  have hs : 0 ≤ exampleSBar T R := Real.sqrt_nonneg _
  simp [exampleTraj, hs]

theorem exampleTraj_at_sBar (T R sign : ℝ) :
    exampleTraj T R sign (exampleSBar T R) = examplePointQ (exampleAlphaBar T R) := by
  have hs : 0 < exampleSBar T R := by
    rw [exampleSBar_def]
    exact Real.sqrt_pos.mpr (by positivity)
  simp [exampleTraj, div_self hs.ne']

theorem exampleTraj_after_sBar_eq (T R s₁ s₂ t : ℝ) (ht : exampleSBar T R ≤ t) :
    exampleTraj T R s₁ t = exampleTraj T R s₂ t := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · rw [exampleTraj_at_sBar, exampleTraj_at_sBar]
  · simp [exampleTraj, not_le.mpr hlt]

theorem exampleTraj_ne_before_sBar (T R t : ℝ) (ht : t < exampleSBar T R) :
    exampleTraj T R 1 t ≠ exampleTraj T R (-1) t := by
  intro h_eq
  have hs_pos : 0 < exampleSBar T R := by
    rw [exampleSBar_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hcoord := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h_eq
  simp only [exampleTraj, ht.le, ↓reduceIte, PiLp.add_apply, PiLp.smul_apply,
    PiLp.sub_apply, examplePointP_one, examplePointQ_one, zero_sub, smul_eq_mul] at hcoord
  have h1 : 0 < 1 - t / exampleSBar T R := by
    rw [sub_pos, div_lt_one hs_pos]
    exact ht
  linarith

theorem exampleTraj_terminal {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    (sign : ℝ) :
    exampleTraj T R sign T = examplePointQ R := by
  have hleast := exampleAlphaBar_isLeast_feasible hR hTR
  obtain ⟨⟨hα0, hαR, hfeas⟩, _⟩ := hleast
  have hs_le_T : exampleSBar T R ≤ T := by
    rw [exampleSBar_def] at *
    linarith
  have hR_le : R ≤ exampleAlphaBar T R + T - exampleSBar T R := by
    rw [exampleSBar_def]
    linarith
  rcases eq_or_lt_of_le hs_le_T with h_eq | h_lt
  · have hα_eq_R : exampleAlphaBar T R = R := by
      rw [exampleSBar_def] at h_eq
      linarith
    have h_at := exampleTraj_at_sBar T R sign
    rwa [h_eq, hα_eq_R] at h_at
  · simp [exampleTraj, not_le.mpr h_lt, min_eq_right hR_le]

theorem dist_examplePointQ (α₁ α₂ : ℝ) :
    dist (examplePointQ α₁) (examplePointQ α₂) = |α₁ - α₂| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [examplePointQ_def, Real.dist_eq, Real.sqrt_sq_eq_abs]

theorem continuous_exampleTraj {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    (sign : ℝ) :
    Continuous (exampleTraj T R sign) := by
  have hαR : exampleAlphaBar T R ≤ R := (exampleAlphaBar_isLeast_feasible hR hTR).1.2.1
  have hs : 0 < exampleSBar T R := by
    rw [exampleSBar_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hQ : Continuous examplePointQ :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun α₁ α₂ ↦ by
      simp [dist_examplePointQ, Real.dist_eq]).continuous
  refine continuous_if_le continuous_id continuous_const
    (Continuous.continuousOn (by fun_prop))
    (Continuous.continuousOn (hQ.comp (by fun_prop))) ?_
  intro t ht
  subst ht
  rw [div_self hs.ne', one_smul, add_sub_cancel, add_sub_cancel_right, min_eq_left hαR]

/-- The trajectory $\gamma_i \in \Gamma_{[0,T]}$ ($i \in \{\pm 1\}$) of Example 2.4 as an
element of `PathSpace 0 T 2`. -/
noncomputable def examplePath {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    (sign : ℝ) : PathSpace 0 T 2 :=
  ⟨fun t : Set.Icc 0 T ↦ exampleTraj T R sign (t : ℝ),
    (continuous_exampleTraj hR hTR sign).comp continuous_subtype_val⟩

@[simp]
theorem examplePath_apply {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    (sign : ℝ) (t : Set.Icc 0 T) :
    examplePath hR hTR sign t = exampleTraj T R sign (t : ℝ) := by
  rfl

theorem examplePath_initial {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) (sign : ℝ) :
    examplePath hR hTR sign ⟨0, Set.left_mem_Icc.mpr hT⟩ = examplePointP sign := by
  simp [examplePath]

theorem examplePath_terminal {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) (sign : ℝ) :
    examplePath hR hTR sign ⟨T, Set.right_mem_Icc.mpr hT⟩ = examplePointQ R := by
  simp [examplePath, exampleTraj_terminal hR hTR sign]

/-- Each trajectory $\gamma_i$ ($i \in \{\pm 1\}$) in Example 2.4 is
$1$-Lipschitz continuous on $[0, T]$. -/
theorem lipschitzWith_exampleTraj {T R sign : ℝ} (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) (hs : sign ^ 2 = 1) :
    LipschitzWith 1 (exampleTraj T R sign) := by
  have hαR : exampleAlphaBar T R ≤ R := (exampleAlphaBar_isLeast_feasible hR hTR).1.2.1
  have hs_pos : 0 < exampleSBar T R := by
    rw [exampleSBar_def]
    exact Real.sqrt_pos.mpr (by positivity)
  have hnorm_diff : ‖examplePointQ (exampleAlphaBar T R) - examplePointP sign‖ =
      exampleSBar T R := by
    rw [← dist_eq_norm, dist_examplePointQ_examplePointP _ hs, ← exampleSBar_def]
  have h_left : ∀ t₁ t₂ : ℝ, t₁ ≤ exampleSBar T R → t₂ ≤ exampleSBar T R →
      dist (exampleTraj T R sign t₁) (exampleTraj T R sign t₂) ≤ |t₁ - t₂| := by
    intro t₁ t₂ ht₁ ht₂
    simp only [exampleTraj, ht₁, ht₂, ↓reduceIte, dist_add_left]
    rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, hnorm_diff, ← sub_div,
      abs_div, abs_of_pos hs_pos, div_mul_cancel₀ _ hs_pos.ne']
  have h_right : ∀ t₁ t₂ : ℝ, exampleSBar T R ≤ t₁ → exampleSBar T R ≤ t₂ →
      dist (exampleTraj T R sign t₁) (exampleTraj T R sign t₂) ≤ |t₁ - t₂| := by
    intro t₁ t₂ ht₁ ht₂
    have h_form : ∀ t : ℝ, exampleSBar T R ≤ t →
        exampleTraj T R sign t =
          examplePointQ (min (exampleAlphaBar T R + t - exampleSBar T R) R) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | hlt
      · rw [exampleTraj_at_sBar, add_sub_cancel_right, min_eq_left hαR]
      · simp [exampleTraj, not_le.mpr hlt]
    rw [h_form t₁ ht₁, h_form t₂ ht₂, dist_examplePointQ]
    cases le_total (exampleAlphaBar T R + t₁ - exampleSBar T R) R <;>
      cases le_total (exampleAlphaBar T R + t₂ - exampleSBar T R) R <;>
      simp only [min_eq_left, min_eq_right, *] <;>
       rw [abs_le] <;> constructor <;>
      cases le_total t₁ t₂ <;>
      simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] <;> linarith
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
  · rw [dist_comm, abs_sub_comm]
    exact this t₂ t₁ (le_of_not_ge hle)
  rcases le_total t₂ (exampleSBar T R) with ht₂ | ht₂
  · exact h_left t₁ t₂ (hle.trans ht₂) ht₂
  · rcases le_total (exampleSBar T R) t₁ with ht₁ | ht₁
    · exact h_right t₁ t₂ ht₁ ht₂
    · calc
        dist (exampleTraj T R sign t₁) (exampleTraj T R sign t₂)
          ≤ dist (exampleTraj T R sign t₁) (exampleTraj T R sign (exampleSBar T R)) +
            dist (exampleTraj T R sign (exampleSBar T R)) (exampleTraj T R sign t₂) :=
          dist_triangle _ _ _
        _ ≤ |t₁ - exampleSBar T R| + |exampleSBar T R - t₂| :=
          add_le_add (h_left t₁ _ ht₁ le_rfl) (h_right _ t₂ le_rfl ht₂)
        _ = (exampleSBar T R - t₁) + (t₂ - exampleSBar T R) := by
          rw [abs_of_nonpos (sub_nonpos.mpr ht₁), abs_of_nonpos (sub_nonpos.mpr ht₂)]
          ring
        _ = |t₁ - t₂| := by
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]
          ring

theorem lipschitzWith_examplePath {T R sign : ℝ} (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) (hs : sign ^ 2 = 1) :
    LipschitzWith 1 (examplePath hR hTR sign) :=
  LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦
    (lipschitzWith_exampleTraj hR hTR hs).dist_le_mul (t₁ : ℝ) (t₂ : ℝ)

/-! ### Variational Problem Data and Admissibility -/

/-- The constant closed-ball velocity field $F(t, x, \mu) \equiv \overline{B(0, 1)}$ of
Example 2.4. -/
noncomputable def exampleF (T : ℝ) : Set.Icc 0 T → EuclideanSpace ℝ (Fin 2) →
    TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) → Set (EuclideanSpace ℝ (Fin 2)) :=
  fun _ _ _ ↦ Metric.closedBall 0 1

theorem exampleF_def (T : ℝ) : exampleF T = fun _ _ _ ↦ Metric.closedBall 0 1 := by rfl

@[simp]
theorem exampleF_apply (T : ℝ) (t : Set.Icc 0 T) (x : EuclideanSpace ℝ (Fin 2))
    (μ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))) :
    exampleF T t x μ = Metric.closedBall 0 1 := by rfl

/-- The multiplicity weight $\psi(r) = |\log r|$ for $r > 0$ (and $+\infty$ for $r \le 0$) in
Example 2.4. -/
noncomputable def examplePsi (r : ℝ) : ℝ≥0∞ :=
  if r ≤ 0 then ⊤ else ENNReal.ofReal |Real.log r|

theorem examplePsi_def (r : ℝ) :
    examplePsi r = if r ≤ 0 then ⊤ else ENNReal.ofReal |Real.log r| := by rfl

@[simp]
theorem examplePsi_of_nonpos {r : ℝ} (hr : r ≤ 0) : examplePsi r = ⊤ := by
  simp [examplePsi_def, hr]

@[simp]
theorem examplePsi_of_pos {r : ℝ} (hr : 0 < r) :
    examplePsi r = ENNReal.ofReal |Real.log r| := by
  simp [examplePsi_def, not_le.mpr hr]

theorem examplePsi_zero : examplePsi 0 = ⊤ :=
  examplePsi_of_nonpos le_rfl

theorem examplePsi_one : examplePsi 1 = 0 := by
  simp

theorem examplePsi_half : examplePsi (1 / 2 : ℝ) = ENNReal.ofReal (Real.log 2) := by
  rw [examplePsi_of_pos (by norm_num), one_div, Real.log_inv, abs_neg,
    abs_of_pos (Real.log_pos (by norm_num))]

/-- The constant terminal multiplicity weight $\phi(r) \equiv 1$ in Example 2.4. -/
def examplePhi : ℝ → ℝ≥0∞ :=
  fun _ ↦ 1

theorem examplePhi_def : examplePhi = fun _ ↦ (1 : ℝ≥0∞) := by rfl

@[simp]
theorem examplePhi_apply (r : ℝ) : examplePhi r = 1 := by rfl

/-- The constant running Lagrangian $L(t, x, z, \mu) \equiv 1$ in Example 2.4. -/
def exampleL (T : ℝ) : Set.Icc 0 T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
    ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
  fun _ _ _ _ ↦ 1

theorem exampleL_def (T : ℝ) : exampleL T = fun _ _ _ _ ↦ (1 : ℝ≥0∞) := by rfl

@[simp]
theorem exampleL_apply (T : ℝ) (t : Set.Icc 0 T) (x z : EuclideanSpace ℝ (Fin 2))
    (μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
    exampleL T t x z μ = 1 := by rfl

/-- The initial distribution $\mu_0 = \frac{1}{2}(\delta_{P_1} + \delta_{P_{-1}}) \in
\mathscr{P}_2(\mathbb{R}^2)$ in Example 2.4. -/
noncomputable def exampleMu0 : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)) :=
  TauCeti.WassersteinSpace.mk
    (ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two
      (diracProba (examplePointP 1)) (diracProba (examplePointP (-1))))
    (by
      rw [ProbabilityMeasure.toMeasure_convexComb]
      have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
      have := Measure.smul_finite
        (ProbabilityMeasure.toMeasure (diracProba (examplePointP (-1)))) hne
      exact ((TauCeti.hasFiniteMoment_dirac 2 (examplePointP 1)).smul_measure hne).add_measure
        ((TauCeti.hasFiniteMoment_dirac 2 (examplePointP (-1))).smul_measure hne))

theorem exampleMu0_toProbabilityMeasure :
    (exampleMu0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) =
      ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two
        (diracProba (examplePointP 1)) (diracProba (examplePointP (-1))) :=
  TauCeti.WassersteinSpace.coe_mk _ _

theorem exampleMu0_toMeasure :
    ((exampleMu0 : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
      Measure (EuclideanSpace ℝ (Fin 2))) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (examplePointP 1) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (examplePointP (-1)) := by
  rw [exampleMu0_toProbabilityMeasure, ProbabilityMeasure.toMeasure_convexComb]
  rfl

/-- The target distribution $\mu_T = \delta_{Q_R} \in \mathscr{P}(\mathbb{R}^2)$ in Example 2.4. -/
noncomputable def exampleMuT (R : ℝ) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) :=
  diracProba (examplePointQ R)

theorem exampleMuT_def (R : ℝ) : exampleMuT R = diracProba (examplePointQ R) := by rfl

theorem exampleMuT_toMeasure (R : ℝ) :
    ((exampleMuT R : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
      Measure (EuclideanSpace ℝ (Fin 2))) = Measure.dirac (examplePointQ R) := by rfl

/-- The terminal cost $G(x, \mu) = I_{\{\mu_T\}}(\mu)$ (taking value $0$ if $\mu = \mu_T$ and
$+\infty$ otherwise) in Example 2.4. -/
noncomputable def exampleG (R : ℝ) :
    EuclideanSpace ℝ (Fin 2) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) → ℝ≥0∞ :=
  fun p ↦ by classical exact if p.2 = exampleMuT R then (0 : ℝ≥0∞) else ⊤

theorem exampleG_eq_zero {R : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hp : p.2 = exampleMuT R) : exampleG R p = 0 := by
  classical simp [exampleG, hp]

theorem exampleG_eq_top {R : ℝ}
    {p : EuclideanSpace ℝ (Fin 2) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))}
    (hp : p.2 ≠ exampleMuT R) : exampleG R p = ⊤ := by
  classical simp [exampleG, hp]

theorem exampleG_apply (R : ℝ)
    (p : EuclideanSpace ℝ (Fin 2) × ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))
    [Decidable (p.2 = exampleMuT R)] :
    exampleG R p = if p.2 = exampleMuT R then (0 : ℝ≥0∞) else ⊤ := by
  by_cases hp : p.2 = exampleMuT R
  · simp [exampleG_eq_zero hp, hp]
  · simp [exampleG_eq_top hp, hp]

/-- The weight $\psi(r) = |\log r|$ (extended by $+\infty$ on $(-\infty, 0]$) satisfies the
standing admissibility conditions of Definition 2.3. -/
theorem isAdmissibleWeight_examplePsi : IsAdmissibleWeight examplePsi := by
  refine ⟨?_, ?_⟩
  · refine LowerSemicontinuous.lowerSemicontinuousOn ?_ (Set.Icc 0 1)
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro b
    by_cases hb : b = ⊤
    · subst hb; simp
    · have hc : 0 ≤ b.toReal := ENNReal.toReal_nonneg
      have hbc : ENNReal.ofReal b.toReal = b := ENNReal.ofReal_toReal hb
      have hpre : examplePsi ⁻¹' Set.Ioi b =
          Set.Iio (Real.exp (-b.toReal)) ∪ Set.Ioi (Real.exp b.toReal) := by
        ext r
        simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_union, Set.mem_Iio]
        by_cases hr : r ≤ 0
        · rw [examplePsi_of_nonpos hr]
          exact ⟨fun _ ↦ Or.inl (hr.trans_lt (Real.exp_pos _)),
            fun _ ↦ lt_top_iff_ne_top.mpr hb⟩
        · have hr_pos : 0 < r := lt_of_not_ge hr
          rw [examplePsi_of_pos hr_pos]
          nth_rw 1 [← hbc]
          rw [show (ENNReal.ofReal b.toReal < ENNReal.ofReal |Real.log r|) ↔
            b.toReal < |Real.log r| by
            rw [← not_iff_not, not_lt, not_lt, ENNReal.ofReal_le_ofReal_iff hc]]
          by_cases hr1 : r ≤ 1
          · rw [abs_of_nonpos (Real.log_nonpos hr_pos.le hr1), lt_neg,
              Real.log_lt_iff_lt_exp hr_pos]
            exact ⟨Or.inl, fun h ↦ h.elim id fun hgt ↦
              absurd (hgt.trans_le hr1) (not_lt.mpr (Real.one_le_exp hc))⟩
          · have hr1_gt : 1 < r := lt_of_not_ge hr1
            rw [abs_of_pos (Real.log_pos hr1_gt), Real.lt_log_iff_exp_lt hr_pos]
            exact ⟨Or.inr, fun h ↦ h.elim (fun hlt ↦ absurd
              ((Real.exp_le_one_iff.mpr (neg_nonpos.mpr hc)).trans_lt hr1_gt)
              (not_lt.mpr hlt.le)) id⟩
      rw [hpre]
      exact isOpen_Iio.union isOpen_Ioi
  · intro x hx y hy hxy
    by_cases hx0 : x ≤ 0
    · rw [examplePsi_of_nonpos hx0]; exact le_top
    · have hx_pos : 0 < x := lt_of_not_ge hx0
      have hy_pos : 0 < y := hx_pos.trans_le hxy
      rw [examplePsi_of_pos hx_pos, examplePsi_of_pos hy_pos]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonpos (Real.log_nonpos hx_pos.le hx.2),
        abs_of_nonpos (Real.log_nonpos hy_pos.le hy.2)]
      exact neg_le_neg (Real.log_le_log hx_pos hxy)

/-- The constant weight $\phi \equiv 1$ satisfies the standing admissibility conditions of
Definition 2.3. -/
theorem isAdmissibleWeight_examplePhi : IsAdmissibleWeight examplePhi :=
  ⟨(by rw [examplePhi_def]; exact continuous_const.lowerSemicontinuous.lowerSemicontinuousOn _),
    fun _ _ _ _ _ ↦ le_rfl⟩

/-- The constant running Lagrangian $L \equiv 1$ satisfies the standing admissibility conditions
of Definition 2.3. -/
theorem isAdmissibleRunningCost_exampleL (T : ℝ) :
    IsAdmissibleRunningCost 0 T 2 (exampleL T) :=
  { measurable := by simp only [exampleL_apply]; exact measurable_const
    ae_seq_lsc := Filter.Eventually.of_forall fun _ _ ↦ by
      simp only [exampleL_apply]
      exact LowerSemicontinuous.isSeqLowerSemicontinuous continuous_const.lowerSemicontinuous
    aemeasurable_time := fun _ _ _ ↦ by
      simp only [exampleL_apply]; exact measurable_const.aemeasurable
    convex_velocity := fun _ _ _ ↦ isConvexENNReal_iff.mpr fun _ _ a b ha hb hab ↦ by
      simp only [exampleL_apply, mul_one]
      rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one] }

/-- The terminal cost $G(x, \mu) = I_{\{\mu_T\}}(\mu)$ satisfies the standing admissibility
conditions of Definition 2.3. -/
theorem isAdmissibleFinalCost_exampleG (R : ℝ) :
    IsAdmissibleFinalCost 2 (exampleG R) := by
  have h_sing_meas :
      MeasurableSet ({exampleMuT R} : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) := by
    have h_eq : ({exampleMuT R} : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)))) =
        (fun μ : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) ↦
          (μ : Measure (EuclideanSpace ℝ (Fin 2))) {examplePointQ R}) ⁻¹' {1} := by
      ext μ
      simp only [Set.mem_singleton_iff, Set.mem_preimage]
      constructor
      · rintro rfl; rw [exampleMuT_toMeasure, Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
      · intro h1
        apply ProbabilityMeasure.toMeasure_injective
        rw [exampleMuT_toMeasure]
        ext s hs
        rw [Measure.dirac_apply' _ hs]
        by_cases hq : examplePointQ R ∈ s
        · rw [Set.indicator_of_mem hq, Pi.one_apply]
          exact le_antisymm prob_le_one (h1 ▸ measure_mono (Set.singleton_subset_iff.mpr hq))
        · rw [Set.indicator_of_notMem hq]
          have hcompl : (μ : Measure (EuclideanSpace ℝ (Fin 2))) {examplePointQ R}ᶜ = 0 := by
            rw [measure_compl (measurableSet_singleton _) (measure_ne_top _ _),
              measure_univ, h1, tsub_self]
          exact nonpos_iff_eq_zero.mp
            ((measure_mono (Set.subset_compl_singleton_iff.mpr hq)).trans hcompl.le)
    rw [h_eq]
    exact (Measurable.comp (Measure.measurable_coe (measurableSet_singleton _))
      measurable_subtype_coe) (measurableSet_singleton 1)
  have h_set_meas :
      MeasurableSet {p : EuclideanSpace ℝ (Fin 2) ×
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) | p.2 = exampleMuT R} :=
    h_sing_meas.preimage measurable_snd
  have h_set_closed :
      IsClosed {p : EuclideanSpace ℝ (Fin 2) ×
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) | p.2 = exampleMuT R} :=
    isClosed_singleton.preimage continuous_snd
  refine ⟨?_, LowerSemicontinuous.isSeqLowerSemicontinuous ?_⟩
  · classical
    rw [show exampleG R = fun p ↦ if p.2 = exampleMuT R then (0 : ℝ≥0∞) else ⊤ from
      funext fun p ↦ exampleG_apply R p]
    exact Measurable.ite h_set_meas measurable_const measurable_const
  · rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro y
    by_cases hy : y = ⊤
    · subst hy; rw [show exampleG R ⁻¹' Set.Iic ⊤ = Set.univ by ext p; simp]; exact isClosed_univ
    · rw [show exampleG R ⁻¹' Set.Iic y = {p : EuclideanSpace ℝ (Fin 2) ×
          ProbabilityMeasure (EuclideanSpace ℝ (Fin 2)) | p.2 = exampleMuT R} by
        ext p; by_cases hp : p.2 = exampleMuT R <;>
          simp [exampleG_eq_zero, exampleG_eq_top, hy, hp]]
      exact h_set_closed

/-- The constant closed-ball dynamics $F \equiv \overline{B(0, 1)}$ of Example 2.4 has a closed
trajectory solution graph. -/
theorem hasClosedSolutionGraph_exampleF (T : ℝ) (hT : 0 ≤ T) :
    HasClosedSolutionGraph 0 T hT (exampleF T) := by
  rw [exampleF_def]
  exact hasClosedSolutionGraph_const_closedBall 0 T hT zero_le_one

/-! ### Case 1: Infeasibility for $T < \sqrt{1 + R^2}$ -/

private theorem ae_mem_Ioo_restrict_Icc (T : ℝ) :
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), t ∈ Set.Ioo 0 T := by
  filter_upwards [ae_restrict_of_ae MeasureTheory.Ioo_ae_eq_Icc,
    self_mem_ae_restrict measurableSet_Icc] with t ht hmem
  exact ht.mpr hmem

private theorem lipschitzWith_of_mem_trajectorySolutions_exampleF {T : ℝ} (hT : 0 ≤ T)
    {θ : Set.Icc 0 T → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2))}
    {x : EuclideanSpace ℝ (Fin 2)} {γ : PathSpace 0 T 2}
    (hγ : γ ∈ trajectorySolutions 0 T hT (exampleF T) θ x) :
    LipschitzWith 1 γ := by
  refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
  rw [NNReal.coe_one, one_mul]
  wlog hle : (t₁ : ℝ) ≤ (t₂ : ℝ) generalizing t₁ t₂
  · rw [dist_comm, dist_comm t₁ t₂]; exact this t₂ t₁ (le_of_not_ge hle)
  rcases (mem_trajectorySolutions_iff 0 T hT (exampleF T) θ x γ).mp hγ with ⟨hAC, _, hF⟩
  have hsub : Set.uIcc (t₁ : ℝ) (t₂ : ℝ) ⊆ Set.uIcc 0 T :=
    Set.uIcc_subset_uIcc (by rw [Set.uIcc_of_le hT]; exact t₁.2)
      (by rw [Set.uIcc_of_le hT]; exact t₂.2)
  have hFTC := (hAC.mono hsub).integral_deriv_eq_sub_of_finiteDimensional
  rw [extendCurve_coe, extendCurve_coe] at hFTC
  have hsub_Icc : Set.Ioc (t₁ : ℝ) (t₂ : ℝ) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨t₁.2.1.trans ht.1.le, ht.2.trans t₂.2.2⟩
  have hae_Ioc : ∀ᵐ t ∂volume.restrict (Set.Ioc (t₁ : ℝ) (t₂ : ℝ)),
      ‖deriv (extendCurve 0 T hT γ) t‖ ≤ 1 := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_Icc hF,
      ae_restrict_of_ae_restrict_of_subset hsub_Icc (ae_mem_Ioo_restrict_Icc T)] with t htF htIoo
    have htIcc : t ∈ Set.Icc 0 T := Set.Ioo_subset_Icc_self htIoo
    rw [show deriv (extendCurve 0 T hT γ) t = derivEval 0 T hT ⟨t, htIcc⟩ γ from by
      rw [derivEval_def, derivWithin_of_mem_nhds (Icc_mem_nhds htIoo.1 htIoo.2)]]
    simpa [exampleF_apply, Metric.mem_closedBall, dist_zero_right] using htF htIcc
  have hint := (hAC.mono hsub).intervalIntegrable_deriv_of_finiteDimensional
  calc
    dist (γ t₁) (γ t₂) = ‖∫ t in (t₁ : ℝ)..(t₂ : ℝ), deriv (extendCurve 0 T hT γ) t‖ := by
      rw [dist_comm, dist_eq_norm, hFTC]
    _ ≤ ∫ t in (t₁ : ℝ)..(t₂ : ℝ), ‖deriv (extendCurve 0 T hT γ) t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hle
    _ = ∫ t in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), ‖deriv (extendCurve 0 T hT γ) t‖ :=
      intervalIntegral.integral_of_le hle
    _ ≤ ∫ _t in Set.Ioc (t₁ : ℝ) (t₂ : ℝ), (1 : ℝ) :=
      setIntegral_mono_ae_restrict hint.norm.1 (integrableOn_const (by simp)) hae_Ioc
    _ = dist t₁ t₂ := by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le hle, smul_eq_mul, mul_one,
        Subtype.dist_eq, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]

private theorem ae_goodPath_of_mem_liftedSolutions {T R : ℝ} (hT : 0 ≤ T)
    {η : ProbabilityMeasure (PathSpace 0 T 2)}
    (hη : η ∈ liftedSolutions 0 T hT (exampleF T) exampleMu0)
    (hterm : evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ η = exampleMuT R) :
    ∀ᵐ (γ : PathSpace 0 T 2) ∂(η : Measure (PathSpace 0 T 2)),
      LipschitzWith 1 γ ∧
      (γ ⟨0, Set.left_mem_Icc.mpr hT⟩ = examplePointP 1 ∨
        γ ⟨0, Set.left_mem_Icc.mpr hT⟩ = examplePointP (-1)) ∧
      γ ⟨T, Set.right_mem_Icc.mpr hT⟩ = examplePointQ R := by
  let t₀ : Set.Icc 0 T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  let tT : Set.Icc 0 T := ⟨T, Set.right_mem_Icc.mpr hT⟩
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {examplePointP 1, examplePointP (-1)}
  have hS_meas : MeasurableSet S := (measurableSet_singleton _).insert _
  have hae_init : ∀ᵐ γ : PathSpace 0 T 2 ∂(η : Measure (PathSpace 0 T 2)),
      γ t₀ = examplePointP 1 ∨ γ t₀ = examplePointP (-1) := by
    have hnull : (η : Measure (PathSpace 0 T 2)) (evalMap 0 T 2 t₀ ⁻¹' Sᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_evalMap 0 T 2 t₀) hS_meas.compl,
        ← evalPushforward_toMeasure, evalPushforward_initial_of_mem_liftedSolutions hη,
        exampleMu0_toMeasure]
      simp [S, Measure.dirac_apply' _ hS_meas.compl]
    rw [ae_iff]; exact nonpos_iff_eq_zero.mp (hnull ▸ measure_mono fun γ hγ ↦ by
      simpa [S, evalMap_apply, not_or] using hγ)
  have hae_term : ∀ᵐ γ : PathSpace 0 T 2 ∂(η : Measure (PathSpace 0 T 2)),
      γ tT = examplePointQ R := by
    have hnull : (η : Measure (PathSpace 0 T 2))
        (evalMap 0 T 2 tT ⁻¹' ({examplePointQ R} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ) = 0 := by
      rw [← Measure.map_apply (measurable_evalMap 0 T 2 tT) (measurableSet_singleton _).compl,
        ← evalPushforward_toMeasure, hterm, exampleMuT_toMeasure,
        Measure.dirac_apply' _ (measurableSet_singleton _).compl]
      simp
    rw [ae_iff]; exact nonpos_iff_eq_zero.mp (hnull ▸ measure_mono fun γ hγ ↦ by
      simpa [evalMap_apply] using hγ)
  have hfin := hasFiniteMoment_evalPushforward_of_mem_liftedSolutions hη
  filter_upwards [liftedSolutions_subset_ae hη hfin, hae_init, hae_term] with γ hγ h0 h1
  exact ⟨lipschitzWith_of_mem_trajectorySolutions_exampleF hT hγ, h0, h1⟩

private theorem finalCost_exampleG_eq_top_of_ne {T R : ℝ} (hT : 0 ≤ T)
    {η : ProbabilityMeasure (PathSpace 0 T 2)}
    (hne : evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ η ≠ exampleMuT R) :
    finalCost 0 T hT examplePhi (exampleG R) η = ⊤ := by
  rw [finalCost_def]
  simp only [examplePhi_apply, one_mul]
  rw [lintegral_congr fun _ ↦ exampleG_eq_top hne]
  simp

/-- First case of Example 2.4: if $T < \sqrt{1 + R^2}$, no lifted solution
$\boldsymbol{\eta} \in \boldsymbol{S}_{[0,T]}(\mu_0)$ can satisfy the terminal constraint
${\mathsf{e}_T}_\sharp \boldsymbol{\eta} = \mu_T$, and every lifted solution has total cost
$+\infty$. -/
theorem example_infeasible_of_lt {T R : ℝ} (hT : 0 ≤ T)
    (hTR : T < Real.sqrt (1 + R ^ 2))
    {η : ProbabilityMeasure (PathSpace 0 T 2)}
    (hη : η ∈ liftedSolutions 0 T hT (exampleF T) exampleMu0) :
    evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ η ≠ exampleMuT R ∧
      totalCost 0 T hT examplePsi examplePhi (exampleL T) (exampleG R) η = ⊤ := by
  have hne : evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ η ≠ exampleMuT R := by
    intro hterm
    rcases (ae_goodPath_of_mem_liftedSolutions hT hη hterm).exists with ⟨γ, hLip, h0 | h0, h1⟩
    · exact exampleNoSolution_of_lt hT (by norm_num : (1 : ℝ) ^ 2 = 1) hTR ⟨γ, hLip, h0, h1⟩
    · exact exampleNoSolution_of_lt hT (by norm_num : (-1 : ℝ) ^ 2 = 1) hTR ⟨γ, hLip, h0, h1⟩
  exact ⟨hne, by rw [totalCost_def, finalCost_exampleG_eq_top_of_ne hT hne, add_top]⟩

/-! ### Case 2: Optimal Plan and Optimality for $T \ge \sqrt{1 + R^2}$ -/

/-- The candidate optimal multiagent plan $\boldsymbol{\eta}^* = \frac{1}{2}(\delta_{\gamma_1} +
\delta_{\gamma_{-1}}) \in \mathscr{P}(\Gamma_{[0,T]})$ in Example 2.4. -/
noncomputable def examplePlan {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    ProbabilityMeasure (PathSpace 0 T 2) :=
  ProbabilityMeasure.convexComb ENNReal.inv_two_add_inv_two
    (diracProba (examplePath hR hTR 1)) (diracProba (examplePath hR hTR (-1)))

theorem examplePlan_toMeasure {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    ((examplePlan hR hTR : ProbabilityMeasure (PathSpace 0 T 2)) :
      Measure (PathSpace 0 T 2)) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (examplePath hR hTR 1) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (examplePath hR hTR (-1)) := by
  rw [examplePlan, ProbabilityMeasure.toMeasure_convexComb]; rfl

theorem evalPushforward_examplePlan {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    (t : Set.Icc 0 T) :
    ((evalPushforward 0 T t (examplePlan hR hTR) : ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) :
      Measure (EuclideanSpace ℝ (Fin 2))) =
      (2⁻¹ : ℝ≥0∞) • Measure.dirac (exampleTraj T R 1 (t : ℝ)) +
        (2⁻¹ : ℝ≥0∞) • Measure.dirac (exampleTraj T R (-1) (t : ℝ)) := by
  have hm := measurable_evalMap 0 T 2 t
  rw [evalPushforward_toMeasure, examplePlan_toMeasure, Measure.map_add _ _ hm,
    Measure.map_smul _ hm.aemeasurable, Measure.map_smul _ hm.aemeasurable,
    Measure.map_dirac, Measure.map_dirac]
  simp_rw [evalMap_apply, examplePath_apply]

private theorem mem_trajectorySolutions_exampleF_of_lipschitzWith {T : ℝ} (hT : 0 ≤ T)
    (θ : Set.Icc 0 T → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) (γ : PathSpace 0 T 2) (hLip : LipschitzWith 1 γ)
    (hx : γ ⟨0, Set.left_mem_Icc.mpr hT⟩ = x) :
    γ ∈ trajectorySolutions 0 T hT (exampleF T) θ x := by
  have hLip_ext : LipschitzWith 1 (extendCurve 0 T hT γ) := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
    rw [NNReal.coe_one, one_mul, extendCurve_def, extendCurve_def]
    refine (hLip.dist_le_mul _ _).trans ?_
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
      Set.coe_projIcc, Set.coe_projIcc, max_comm 0 (min T s₁), max_comm 0 (min T s₂)]
    refine (abs_max_sub_max_le_abs (min T s₁) (min T s₂) 0).trans ?_
    cases le_total T s₁ <;> cases le_total T s₂ <;>
      simp only [min_eq_left, min_eq_right, *] <;>
      cases le_total s₁ s₂ <;>
      simp only [abs_of_nonneg, abs_of_nonpos, sub_nonneg, sub_nonpos, *] <;>
      try linarith
    all_goals (rw [abs_le]; constructor <;> linarith)
  rw [mem_trajectorySolutions_iff]
  refine ⟨hLip_ext.lipschitzOnWith.absolutelyContinuousOnInterval, hx, ?_⟩
  filter_upwards [ae_mem_Ioo_restrict_Icc T] with t ht_oo ht_cc
  rw [exampleF_apply, Metric.mem_closedBall, dist_zero_right]
  by_cases hdiff : DifferentiableWithinAt ℝ (extendCurve 0 T hT γ) (Set.Icc 0 T) t
  · have hnhds : Set.Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht_oo.1 ht_oo.2
    have hhas : HasDerivAt (extendCurve 0 T hT γ) (derivEval 0 T hT ⟨t, ht_cc⟩ γ) t := by
      rw [derivEval_def, derivWithin_of_mem_nhds hnhds]
      exact (hdiff.differentiableAt hnhds).hasDerivAt
    have h_ev : ∀ᶠ s in 𝓝[≠] t,
        ‖(s - t)⁻¹ • (extendCurve 0 T hT γ s - extendCurve 0 T hT γ t)‖ ≤ 1 := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [norm_smul, norm_inv, Real.norm_eq_abs, ← dist_eq_norm,
        inv_mul_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr hs)), mul_one]
      simpa [Real.dist_eq] using hLip_ext.dist_le_mul s t
    exact le_of_tendsto (hasDerivAt_iff_tendsto_slope.mp hhas).norm h_ev
  · rw [derivEval_of_not_differentiableWithinAt 0 T hT ⟨t, ht_cc⟩ γ hdiff, norm_zero]
    exact zero_le_one

theorem examplePlan_mem_liftedSolutions {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    examplePlan hR hTR ∈ liftedSolutions 0 T hT (exampleF T) exampleMu0 := by
  have hne : (2⁻¹ : ℝ≥0∞) ≠ ⊤ := ENNReal.inv_ne_top.mpr (by norm_num)
  have hη_fin :
      TauCeti.HasFiniteMoment 2
        ((examplePlan hR hTR : ProbabilityMeasure (PathSpace 0 T 2)) :
          Measure (PathSpace 0 T 2)) := by
    rw [examplePlan_toMeasure]
    have := Measure.smul_finite (Measure.dirac (examplePath hR hTR (-1))) hne
    exact ((TauCeti.hasFiniteMoment_dirac 2 _).smul_measure hne).add_measure
      ((TauCeti.hasFiniteMoment_dirac 2 _).smul_measure hne)
  rw [mem_liftedSolutions_iff_ae_of_isClosed (hasClosedSolutionGraph_exampleF T hT) exampleMu0
    (examplePlan hR hTR) hη_fin]
  have hfin : ∀ t : Set.Icc 0 T, TauCeti.HasFiniteMoment 2
      ((evalPushforward 0 T t (examplePlan hR hTR) :
        ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))) : Measure (EuclideanSpace ℝ (Fin 2))) :=
    fun t ↦ by
      rw [evalPushforward_examplePlan hR hTR t]
      have := Measure.smul_finite (Measure.dirac (exampleTraj T R (-1) (t : ℝ))) hne
      exact ((TauCeti.hasFiniteMoment_dirac 2 _).smul_measure hne).add_measure
        ((TauCeti.hasFiniteMoment_dirac 2 _).smul_measure hne)
  have hsol : ∀ {s : ℝ}, s ^ 2 = 1 → examplePath hR hTR s ∈ trajectorySolutions 0 T hT (exampleF T)
      (fun t ↦ TauCeti.WassersteinSpace.mk (evalPushforward 0 T t (examplePlan hR hTR)) (hfin t))
      (examplePath hR hTR s ⟨0, Set.left_mem_Icc.mpr hT⟩) := fun hs ↦
    mem_trajectorySolutions_exampleF_of_lipschitzWith hT _ _ _
      (lipschitzWith_examplePath hR hTR hs) rfl
  refine ⟨hfin, ?_, ?_⟩
  · apply ProbabilityMeasure.toMeasure_injective
    rw [evalPushforward_examplePlan hR hTR ⟨0, Set.left_mem_Icc.mpr hT⟩, exampleMu0_toMeasure]
    simp
  · rw [ae_iff, examplePlan_toMeasure]
    simp only [add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply]
    rw [Set.indicator_of_notMem (not_not.mpr (hsol (by norm_num : (1 : ℝ) ^ 2 = 1))),
      Set.indicator_of_notMem (not_not.mpr (hsol (by norm_num : (-1 : ℝ) ^ 2 = 1)))]
    simp

theorem finalCost_examplePlan {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    finalCost 0 T hT examplePhi (exampleG R) (examplePlan hR hTR) = 0 := by
  have hterm : evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ (examplePlan hR hTR) =
      exampleMuT R := by
    apply ProbabilityMeasure.toMeasure_injective
    rw [evalPushforward_examplePlan hR hTR ⟨T, Set.right_mem_Icc.mpr hT⟩, exampleMuT_toMeasure]
    simp only [exampleTraj_terminal hR hTR, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  rw [finalCost_def]
  simp [hterm, exampleG_eq_zero]

private theorem exampleSBar_le {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    exampleSBar T R ≤ T := by
  obtain ⟨⟨_, hαR, hfeas⟩, _⟩ := exampleAlphaBar_isLeast_feasible hR hTR
  rw [exampleSBar_def]; linarith

private theorem lintegral_examplePlan {T R : ℝ} (hR : 0 < R) (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    (f : PathSpace 0 T 2 → ℝ≥0∞) :
    ∫⁻ γ, f γ ∂(examplePlan hR hTR : Measure (PathSpace 0 T 2)) =
      (2⁻¹ : ℝ≥0∞) * f (examplePath hR hTR 1) +
        (2⁻¹ : ℝ≥0∞) * f (examplePath hR hTR (-1)) := by
  rw [examplePlan_toMeasure, lintegral_add_measure, lintegral_smul_measure,
    lintegral_smul_measure, lintegral_dirac, lintegral_dirac, smul_eq_mul, smul_eq_mul]

private theorem multiplicity_examplePlan_lt {T R : ℝ} (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) {t : Set.Icc 0 T} (ht : (t : ℝ) < exampleSBar T R)
    {sign : ℝ} (hsign : sign = 1 ∨ sign = -1) :
    multiplicity 0 T t (examplePath hR hTR sign t) (examplePlan hR hTR) = 1 / 2 := by
  have hne := exampleTraj_ne_before_sBar T R (t : ℝ) ht
  rw [multiplicity_def, multiplicityENNReal_def, evalPushforward_examplePlan hR hTR t]
  simp only [add_apply, smul_apply, smul_eq_mul, examplePath_apply, Measure.dirac_apply]
  rcases hsign with rfl | rfl
  · rw [Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hne.symm]; simp
  · rw [Set.indicator_of_notMem hne, Set.indicator_of_mem (Set.mem_singleton _)]; simp

private theorem multiplicity_examplePlan_ge {T R : ℝ} (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) {t : Set.Icc 0 T} (ht : exampleSBar T R ≤ (t : ℝ))
    (sign : ℝ) :
    multiplicity 0 T t (examplePath hR hTR sign t) (examplePlan hR hTR) = 1 := by
  have heq := exampleTraj_after_sBar_eq T R 1 (-1) (t : ℝ) ht
  have heq_sign := exampleTraj_after_sBar_eq T R sign (-1) (t : ℝ) ht
  rw [multiplicity_def, multiplicityENNReal_def, evalPushforward_examplePlan hR hTR t]
  simp only [add_apply, smul_apply, smul_eq_mul, examplePath_apply, heq_sign, heq,
    Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, mul_one,
    ENNReal.inv_two_add_inv_two, ENNReal.toReal_one]

theorem runningCost_examplePlan {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    runningCost 0 T hT examplePsi (exampleL T) (examplePlan hR hTR) =
      ENNReal.ofReal (exampleSBar T R * Real.log 2) := by
  have hsub : Set.Ico 0 (exampleSBar T R) ⊆ Set.Icc 0 T := fun t ht ↦
    ⟨ht.1, ht.2.le.trans (exampleSBar_le hR hTR)⟩
  have h_inner : ∀ {sign : ℝ}, sign = 1 ∨ sign = -1 →
      (∫⁻ t in Set.Icc 0 T,
        if ht : t ∈ Set.Icc 0 T then
          examplePsi (multiplicity 0 T ⟨t, ht⟩ (examplePath hR hTR sign ⟨t, ht⟩)
            (examplePlan hR hTR)) *
            exampleL T ⟨t, ht⟩ (examplePath hR hTR sign ⟨t, ht⟩)
              (derivEval 0 T hT ⟨t, ht⟩ (examplePath hR hTR sign))
              (evalPushforward 0 T ⟨t, ht⟩ (examplePlan hR hTR))
        else 0) = ENNReal.ofReal (exampleSBar T R * Real.log 2) := by
    intro sign hsign
    have h_eq : (fun t : ℝ ↦
        if ht : t ∈ Set.Icc 0 T then
          examplePsi (multiplicity 0 T ⟨t, ht⟩ (examplePath hR hTR sign ⟨t, ht⟩)
            (examplePlan hR hTR)) *
            exampleL T ⟨t, ht⟩ (examplePath hR hTR sign ⟨t, ht⟩)
              (derivEval 0 T hT ⟨t, ht⟩ (examplePath hR hTR sign))
              (evalPushforward 0 T ⟨t, ht⟩ (examplePlan hR hTR))
        else 0) =
        (Set.Ico 0 (exampleSBar T R)).indicator (fun _ ↦ ENNReal.ofReal (Real.log 2)) := by
      ext t
      by_cases ht_Ico : t ∈ Set.Ico 0 (exampleSBar T R)
      · rw [Set.indicator_of_mem ht_Ico]
        split_ifs with ht_Icc
        · rw [exampleL_apply, mul_one,
            multiplicity_examplePlan_lt hR hTR ht_Ico.2 hsign, examplePsi_half]
        · exact absurd (hsub ht_Ico) ht_Icc
      · rw [Set.indicator_of_notMem ht_Ico]
        split_ifs with ht_Icc
        · have hge : exampleSBar T R ≤ t := by
            by_contra hlt; exact ht_Ico ⟨ht_Icc.1, lt_of_not_ge hlt⟩
          rw [exampleL_apply, mul_one, multiplicity_examplePlan_ge hR hTR hge sign, examplePsi_one]
        · rfl
    rw [h_eq, lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
      Set.inter_eq_left.mpr hsub, setLIntegral_const, Real.volume_Ico, sub_zero,
      ← ENNReal.ofReal_mul (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le, mul_comm]
  rw [runningCost_def, lintegral_examplePlan hR hTR,
    h_inner (Or.inl rfl), h_inner (Or.inr rfl), ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

private theorem example_not_both_reachable_before_sBar {T R t : ℝ} (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) (ht : t < exampleSBar T R)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ¬ (dist (examplePointP 1) y ≤ t ∧ dist (examplePointP (-1)) y ≤ t ∧
      dist y (examplePointQ R) ≤ T - t) := by
  rintro ⟨h1, h2, h3⟩
  let x : ℝ := y 0; let y₂ : ℝ := y 1
  have hsqrt_le_t : Real.sqrt (1 + x ^ 2) ≤ t := by
    have hd1 : dist (examplePointP 1) y = Real.sqrt (x ^ 2 + (1 - y₂) ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [examplePointP_zero, examplePointP_one, Real.dist_eq, sq_abs, x, y₂]
    have hd2 : dist (examplePointP (-1)) y = Real.sqrt (x ^ 2 + (1 + y₂) ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [examplePointP_zero, examplePointP_one, Real.dist_eq, sq_abs, x, y₂]; ring_nf
    rcases le_total y₂ 0 with hy₂ | hy₂
    · exact (Real.sqrt_le_sqrt (by nlinarith)).trans (hd1 ▸ h1)
    · exact (Real.sqrt_le_sqrt (by nlinarith)).trans (hd2 ▸ h2)
  have habs_le : |x - R| ≤ T - t := by
    have hdQ : dist y (examplePointQ R) = Real.sqrt ((x - R) ^ 2 + y₂ ^ 2) := by
      rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
      simp [examplePointQ_zero, examplePointQ_one, Real.dist_eq, sq_abs, x, y₂]
    have hsq : |x - R| ≤ dist y (examplePointQ R) := by
      rw [hdQ, ← Real.sqrt_sq_eq_abs (x - R)]
      exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg y₂))
    exact hsq.trans h3
  have hge1 : 1 ≤ Real.sqrt (1 + x ^ 2) := Real.one_le_sqrt.mpr (by linarith [sq_nonneg x])
  by_cases hx0 : x < 0
  · by_cases hTR1 : R + 1 ≤ T
    · have hs1 : exampleSBar T R = 1 := by
        rw [exampleSBar_def, exampleAlphaBar_eq_zero_of_ge hTR1]; norm_num
      linarith
    · have : R - x ≤ |x - R| := by rw [abs_of_nonpos (by linarith)]; linarith
      linarith
  · have hx_nonneg : 0 ≤ x := le_of_not_gt hx0
    by_cases hxR : x ≤ R
    · have hα_le_x : exampleAlphaBar T R ≤ x := (exampleAlphaBar_isLeast_feasible hR hTR).2
        ⟨hx_nonneg, hxR, by
          have : R - x ≤ |x - R| := by rw [abs_of_nonpos (by linarith)]; linarith
          linarith⟩
      have hs_le : exampleSBar T R ≤ Real.sqrt (1 + x ^ 2) := by
        rw [exampleSBar_def]; exact Real.sqrt_le_sqrt (by nlinarith [exampleAlphaBar_nonneg T R])
      linarith
    · have hxR_gt : R < x := lt_of_not_ge hxR
      have hαR : exampleAlphaBar T R ≤ R := (exampleAlphaBar_isLeast_feasible hR hTR).1.2.1
      have hs_lt : exampleSBar T R < Real.sqrt (1 + x ^ 2) := by
        rw [exampleSBar_def]
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [exampleAlphaBar_nonneg T R])
      linarith

private theorem multiplicity_le_half_before_sBar {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) {η : ProbabilityMeasure (PathSpace 0 T 2)}
    (hη : η ∈ liftedSolutions 0 T hT (exampleF T) exampleMu0)
    (hterm : evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ η = exampleMuT R)
    {t : Set.Icc 0 T} (ht : (t : ℝ) < exampleSBar T R) (y : EuclideanSpace ℝ (Fin 2)) :
    multiplicity 0 T t y η ≤ 1 / 2 := by
  let t₀ : Set.Icc 0 T := ⟨0, Set.left_mem_Icc.mpr hT⟩
  let tT : Set.Icc 0 T := ⟨T, Set.right_mem_Icc.mpr hT⟩
  let A : Set (PathSpace 0 T 2) :=
    {γ | LipschitzWith 1 γ ∧
      (γ t₀ = examplePointP 1 ∨ γ t₀ = examplePointP (-1)) ∧ γ tT = examplePointQ R}
  let S₁ : Set (PathSpace 0 T 2) := {γ | γ t₀ = examplePointP 1}
  let S₂ : Set (PathSpace 0 T 2) := {γ | γ t₀ = examplePointP (-1)}
  have hPne : examplePointP 1 ≠ examplePointP (-1) := by
    intro h; have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h; simp at h1; linarith
  have hμS : ∀ {s : ℝ}, s = 1 ∨ s = -1 →
      (η : Measure (PathSpace 0 T 2)) {γ | γ t₀ = examplePointP s} = 2⁻¹ := fun {s} hs ↦ by
    have hpre : {γ : PathSpace 0 T 2 | γ t₀ = examplePointP s} =
        evalMap 0 T 2 t₀ ⁻¹' {examplePointP s} := by ext γ; simp
    rw [hpre, ← Measure.map_apply (measurable_evalMap 0 T 2 t₀) (measurableSet_singleton _),
      ← evalPushforward_toMeasure, evalPushforward_initial_of_mem_liftedSolutions hη,
      exampleMu0_toMeasure]
    rcases hs with rfl | rfl <;> simp [hPne, hPne.symm]
  have hae_A := ae_goodPath_of_mem_liftedSolutions hT hη hterm
  have hlip_dist : ∀ γ ∈ A, ∀ s u : Set.Icc 0 T, dist (γ s) (γ u) ≤ |(s : ℝ) - u| :=
    fun γ hγ s u ↦ by simpa [Subtype.dist_eq, Real.dist_eq] using hγ.1.dist_le_mul s u
  have hsplit : {γ ∈ A | γ t = y} ⊆ S₁ ∨ {γ ∈ A | γ t = y} ⊆ S₂ := by
    by_cases h1 : ∃ γ ∈ A, γ t = y ∧ γ t₀ = examplePointP 1
    · rcases h1 with ⟨γ₁, hγ₁A, hγ₁t, hγ₁0⟩
      left; intro γ ⟨hγA, hγt⟩
      rcases hγA.2.1 with h0 | h0
      · exact h0
      · exfalso
        have hd₁ : dist (examplePointP 1) y ≤ (t : ℝ) := by
          simpa [hγ₁0, hγ₁t, t₀, abs_of_nonneg t.2.1] using hlip_dist γ₁ hγ₁A t₀ t
        have hd₂ : dist (examplePointP (-1)) y ≤ (t : ℝ) := by
          simpa [h0, hγt, t₀, abs_of_nonneg t.2.1] using hlip_dist γ hγA t₀ t
        have hdQ : dist y (examplePointQ R) ≤ T - (t : ℝ) := by
          simpa [hγt, hγA.2.2, tT, abs_of_nonpos (sub_nonpos.mpr t.2.2)] using
            hlip_dist γ hγA t tT
        exact example_not_both_reachable_before_sBar hR hTR ht y ⟨hd₁, hd₂, hdQ⟩
    · right; intro γ ⟨hγA, hγt⟩
      rcases hγA.2.1 with h0 | h0
      · exact False.elim (h1 ⟨γ, hγA, hγt, h0⟩)
      · exact h0
  have hENN : multiplicityENNReal 0 T t y η ≤ 2⁻¹ := by
    rw [multiplicityENNReal_eq_setOf]
    have h_le_inter : (η : Measure (PathSpace 0 T 2)) {γ : PathSpace 0 T 2 | y = γ t} ≤
        (η : Measure (PathSpace 0 T 2)) {γ ∈ A | γ t = y} := by
      have hAc : (η : Measure (PathSpace 0 T 2)) Aᶜ = 0 := ae_iff.mp hae_A
      have hsub : {γ : PathSpace 0 T 2 | y = γ t} ⊆ {γ ∈ A | γ t = y} ∪ Aᶜ := fun γ hγ ↦
        (Classical.em (γ ∈ A)).elim (fun hγA ↦ Or.inl ⟨hγA, hγ.symm⟩) Or.inr
      exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hAc, add_zero]))
    rcases hsplit with hsub | hsub
    · exact h_le_inter.trans ((measure_mono hsub).trans (hμS (Or.inl rfl)).le)
    · exact h_le_inter.trans ((measure_mono hsub).trans (hμS (Or.inr rfl)).le)
  rw [multiplicity_def]
  simpa [ENNReal.toReal_inv, one_div] using
    ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (by norm_num)) hENN

/-- Lower bound for Example 2.4: when $R > 0$ and $T \ge \sqrt{1 + R^2}$,
every lifted solution $\boldsymbol{\eta} \in \boldsymbol{S}_{[0,T]}(\mu_0)$ has total cost at
least $\bar{s} \log 2$. -/
theorem example_totalCost_lower_bound {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T)
    {η : ProbabilityMeasure (PathSpace 0 T 2)}
    (hη : η ∈ liftedSolutions 0 T hT (exampleF T) exampleMu0) :
    ENNReal.ofReal (exampleSBar T R * Real.log 2) ≤
      totalCost 0 T hT examplePsi examplePhi (exampleL T) (exampleG R) η := by
  by_cases hterm : evalPushforward 0 T ⟨T, Set.right_mem_Icc.mpr hT⟩ η = exampleMuT R
  · have hsub : Set.Ico 0 (exampleSBar T R) ⊆ Set.Icc 0 T := fun t ht ↦
      ⟨ht.1, ht.2.le.trans (exampleSBar_le hR hTR)⟩
    have h_inner_ge : ∀ γ : PathSpace 0 T 2,
        ENNReal.ofReal (exampleSBar T R * Real.log 2) ≤
          ∫⁻ t in Set.Icc 0 T,
            if ht : t ∈ Set.Icc 0 T then
              examplePsi (multiplicity 0 T ⟨t, ht⟩ (γ ⟨t, ht⟩) η) *
                exampleL T ⟨t, ht⟩ (γ ⟨t, ht⟩) (derivEval 0 T hT ⟨t, ht⟩ γ)
                  (evalPushforward 0 T ⟨t, ht⟩ η)
            else 0 := by
      intro γ
      have h_lhs : ENNReal.ofReal (exampleSBar T R * Real.log 2) =
          ∫⁻ t in Set.Icc 0 T,
            (Set.Ico 0 (exampleSBar T R)).indicator
              (fun _ ↦ ENNReal.ofReal (Real.log 2)) t := by
        rw [lintegral_indicator measurableSet_Ico, Measure.restrict_restrict measurableSet_Ico,
          Set.inter_eq_left.mpr hsub, setLIntegral_const, Real.volume_Ico, sub_zero,
          ← ENNReal.ofReal_mul (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le, mul_comm]
      rw [h_lhs]
      refine lintegral_mono fun t ↦ ?_
      by_cases ht_Ico : t ∈ Set.Ico 0 (exampleSBar T R)
      · rw [Set.indicator_of_mem ht_Ico]
        split_ifs with ht_Icc
        · rw [exampleL_apply, mul_one, ← examplePsi_half]
          exact isAdmissibleWeight_examplePsi.antitone_on
            (multiplicity_mem_Icc 0 T ⟨t, ht_Icc⟩ (γ ⟨t, ht_Icc⟩) η)
            ⟨by norm_num, by norm_num⟩
            (multiplicity_le_half_before_sBar hT hR hTR hη hterm ht_Ico.2 _)
        · exact absurd (hsub ht_Ico) ht_Icc
      · rw [Set.indicator_of_notMem ht_Ico]; exact zero_le
    calc
      ENNReal.ofReal (exampleSBar T R * Real.log 2)
        = ∫⁻ _γ, ENNReal.ofReal (exampleSBar T R * Real.log 2)
            ∂(η : Measure (PathSpace 0 T 2)) := by rw [lintegral_const, measure_univ, mul_one]
      _ ≤ runningCost 0 T hT examplePsi (exampleL T) η := by
          rw [runningCost_def]; exact lintegral_mono h_inner_ge
      _ ≤ totalCost 0 T hT examplePsi examplePhi (exampleL T) (exampleG R) η := by
          rw [totalCost_def]; exact le_self_add
  · rw [totalCost_def, finalCost_exampleG_eq_top_of_ne hT hterm, add_top]; exact le_top

/-- Second case of Example 2.4: when $R > 0$ and $T \ge \sqrt{1 + R^2}$, the
plan $\boldsymbol{\eta}^* = \frac{1}{2}(\delta_{\gamma_1} + \delta_{\gamma_{-1}})$ is an optimal
multiagent plan for problem $(P)$ (`IsOptimalMultiagentPlan`). -/
theorem examplePlan_isOptimalMultiagentPlan {T R : ℝ} (hT : 0 ≤ T) (hR : 0 < R)
    (hTR : Real.sqrt (1 + R ^ 2) ≤ T) :
    IsOptimalMultiagentPlan T hT (exampleF T) examplePsi examplePhi (exampleL T)
      (exampleG R) exampleMu0 (examplePlan hR hTR) := by
  rw [isOptimalMultiagentPlan_iff]
  refine ⟨examplePlan_mem_liftedSolutions hT hR hTR, fun η hη ↦ ?_⟩
  rw [totalCost_def, runningCost_examplePlan hT hR hTR, finalCost_examplePlan hT hR hTR, add_zero]
  exact example_totalCost_lower_bound hT hR hTR hη

end Papers.arxiv_2503_09168

end
